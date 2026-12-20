"""Verify the one registered proof in a fresh build directory."""
import hashlib, json, os, pathlib, re, shutil, subprocess, sys, tempfile
P = pathlib.Path
root = P(__file__).resolve().parents[1]
os.chdir(root)
os.environ["PATH"] += os.pathsep + str(P.home()/".elan/bin")
pin = "leanprover/lean4:v4.33.1"
proof = P("Figure32a.lean")

class Reject(Exception):
    pass

class Inconclusive(Exception):
    pass

ALLOWED_COMMAND = "#print axioms figure32a_saturation"
RESTRICTED = ("sorry admit sorryAx axiom axioms constant native_decide ofReduceBool "
    "ofReduceNat unsafe implemented_by extern run_cmd run_elab run_meta elab elab_rules "
    "macro macro_rules syntax notation infix infixl infixr prefix postfix binop "
    "initialize builtin_initialize init builtin_init command_elab term_elab tactic_elab "
    "set_option").split()

def validate(source):
    if not source.startswith(P("ci/statement.txt").read_text()):
        raise Reject("model or theorem statement changed")
    # Conservative source policy, including comments. Lean audits dependencies below.
    rest = source.replace(ALLOWED_COMMAND, "")
    bad = re.search(r"\b(" + "|".join(RESTRICTED) + r")\b", rest)
    if bad:
        raise Reject("restricted token: " + bad.group())
    # Every # command (#eval, #exit, #check, ...) can run code or end the file
    # early. Only the axiom report above is allowed; any other # is rejected.
    bad = re.search(r"#\S*", rest)
    if bad:
        raise Reject("restricted command: " + bad.group())

def audit_decls(audit_source):
    """Declarations listed in the audit's for loop, in order."""
    decls = re.findall(r"``(Figure32a(?:\.[A-Za-z0-9_']+)+)", audit_source.split("for decl in",1)[1].split("do",1)[0])
    if not decls or len(set(decls)) != len(decls):
        raise Reject("audit declaration list is empty or repeated")
    return decls

def audit(tmp, audit_source):
    """Write the trusted audit after elaboration, run it and check every line."""
    target = P(tmp)/"Audit.lean"
    target.write_text(audit_source)
    if hashlib.sha256(target.read_bytes()).digest() != hashlib.sha256(audit_source.encode()).digest():
        raise Inconclusive("Audit.lean changed before the audit ran")
    out = subprocess.run(["lake","env","lean","-DwarningAsError=true","Audit.lean"],cwd=tmp,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(out.stdout,end="",flush=True)
    if out.returncode:
        raise subprocess.CalledProcessError(out.returncode,out.args,out.stdout)
    lines = re.findall(r"^(?:Audit\.lean:\d+:\d+: )?(?:info: )?(Figure32a\.\S+) checked with ", out.stdout, re.M)
    decls = audit_decls(audit_source)
    if sorted(lines) != sorted(decls):
        raise Inconclusive("axiom audit printed %d of %d 'checked with' lines: %s" % (len(lines),len(decls),lines))
    return out.stdout

def check():
    if P("lean-toolchain").read_text().strip() != pin:
        raise Reject("toolchain pin changed")
    files = {p for p in P(".").rglob("*.lean") if p.parts[0] not in (".lake",".git")}
    if files != {proof, P("ci/Audit.lean")}:
        raise Reject("unregistered or missing Lean files: " + str(files))
    validate(proof.read_text())
    audit_source = P("ci/Audit.lean").read_text()
    audit_decls(audit_source)
    with tempfile.TemporaryDirectory() as tmp:
        # Audit.lean is written only after every step that elaborates the proof.
        for f in [proof, P("lean-toolchain"), P("lakefile.toml"), P("lake-manifest.json")]:
            shutil.copyfile(f, P(tmp)/f.name)
        def run(*args):
            subprocess.run(args,cwd=tmp,check=True)
        run("lean","--version")
        run("lake","build")
        run("lake","env","lean","-DwarningAsError=true",proof.name)
        audit(tmp, audit_source)
        run("lake","env","leanchecker","--verbose","Figure32a")

if __name__ == "__main__":
    result = {"verdict":"accepted","reason":"Lean, axiom audit and kernel replay passed"}
    try:
        result["sha256"] = hashlib.sha256(proof.read_bytes()).hexdigest()
        check()
    except Reject as e:
        result.update(verdict="rejected",reason=str(e))
    except (OSError,subprocess.CalledProcessError,Inconclusive) as e:
        result.update(verdict="inconclusive",reason=str(e))
    print(json.dumps(result),flush=True)
    if os.getenv("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"],"a") as summary:
            print("### Machine verification",json.dumps(result),"Independent review is separate.",sep="\n\n",file=summary)
    sys.exit(0 if result["verdict"]=="accepted" else 1)
