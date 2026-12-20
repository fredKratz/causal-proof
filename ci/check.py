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

def validate(source):
    if not source.startswith(P("ci/statement.txt").read_text()):
        raise Reject("model or theorem statement changed")
    # Conservative source policy, including comments. Lean audits dependencies below.
    bad = re.search(r'\b(sorry|admit|sorryAx|axiom|axioms|constant|native_decide|ofReduceBool|ofReduceNat|unsafe|implemented_by|extern|run_cmd|elab|macro|initialize|set_option)\b',
                    source.replace("#print axioms figure32a_saturation", ""))
    if bad:
        raise Reject("restricted token: " + bad.group())

def check():
    if P("lean-toolchain").read_text().strip() != pin:
        raise Reject("toolchain pin changed")
    files = {p for p in P(".").rglob("*.lean") if p.parts[0] not in (".lake",".git")}
    if files != {proof, P("ci/Audit.lean")}:
        raise Reject("unregistered or missing Lean files: " + str(files))
    validate(proof.read_text())
    with tempfile.TemporaryDirectory() as tmp:
        for f in [proof, P("lean-toolchain"), P("lakefile.toml"), P("lake-manifest.json"), P("ci/Audit.lean")]:
            shutil.copyfile(f, P(tmp)/f.name)
        def run(*args):
            subprocess.run(args,cwd=tmp,check=True)
        run("lean","--version")
        run("lake","build")
        run("lake","env","lean","-DwarningAsError=true",proof.name)
        run("lake","env","lean","-DwarningAsError=true","Audit.lean")
        run("lake","env","leanchecker","--verbose","Figure32a")

if __name__ == "__main__":
    result = {"verdict":"accepted","reason":"Lean, axiom audit and kernel replay passed"}
    try:
        result["sha256"] = hashlib.sha256(proof.read_bytes()).hexdigest()
        check()
    except Reject as e:
        result.update(verdict="rejected",reason=str(e))
    except (OSError,subprocess.CalledProcessError) as e:
        result.update(verdict="inconclusive",reason=str(e))
    print(json.dumps(result),flush=True)
    if os.getenv("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"],"a") as summary:
            print("### Machine verification",json.dumps(result),"Independent review is separate.",sep="\n\n",file=summary)
    sys.exit(0 if result["verdict"]=="accepted" else 1)
