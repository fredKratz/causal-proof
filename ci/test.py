"""Negative tests never edit the working proof."""
import subprocess, tempfile, shutil, sys
sys.dont_write_bytecode = True
from check import P, validate, Reject, Inconclusive, audit, audit_decls, proof

source = proof.read_text()
for token in ["sorry","admit","sorryAx","native_decide","axiom","unsafe","set_option"]:
    try:
        validate(source + "\nexample : True := by " + token)
    except Reject as exc:
        assert token in str(exc)
    else:
        raise RuntimeError("accepted " + token)
try:
    validate(source.replace("support m x ↔ S x", "support m x → S x"))
except Reject as exc:
    assert "statement" in str(exc)
else:
    raise RuntimeError("accepted weakened statement")
for command in ['#eval IO.FS.writeFile "Audit.lean" "import Figure32a\\n"', "#exit",
                "#check figure32a_saturation", "#print axioms lift_exact",
                "macro_rules | `(tactic| trivial) => `(tactic| rfl)",
                "syntax \"foo\" : term", "notation \"foo\" => True"]:
    try:
        validate(source + "\n" + command + "\n")
    except Reject as exc:
        assert "restricted" in str(exc), exc
    else:
        raise RuntimeError("accepted " + command)
# A declaration whose name contains "do" must not cut the audit list short.
listed = audit_decls("for decl in [``Figure32a.x_dominates, ``Figure32a.y] do\n  ``Figure32a.z")
assert listed == ["Figure32a.x_dominates","Figure32a.y"], listed
print("Source policy and statement negative tests passed",flush=True)

# Deliberately bypass source policy. The Lean dependency audit must still fail.
with tempfile.TemporaryDirectory() as tmp:
    for name in ["lakefile.toml","lake-manifest.json","lean-toolchain","ci/Audit.lean"]:
        shutil.copy(name,tmp)
    head, tail = source.split("theorem figure32a_saturation")
    mutant = head + """
axiom fake : BinarySaturation
theorem figure32a_saturation : BinarySaturation := fake
end Figure32a
""" + tail.split("#print axioms figure32a_saturation\nend Figure32a\n",1)[1]
    (P(tmp)/proof).write_text(mutant)
    subprocess.run(["lake","build"],cwd=tmp,check=True)
    result = subprocess.run(["lake","env","lean","Audit.lean"],cwd=tmp,
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if not result.returncode or "forbidden axiom Figure32a.fake" not in result.stdout:
        raise RuntimeError(result.stdout)
print("Lean rejected the fake axiom independently of the source scan")

# Deliberately bypass source policy again. A proof that overwrites Audit.lean
# during elaboration must not shrink the audit, and a missing line must fail.
audit_source = P("ci/Audit.lean").read_text()
with tempfile.TemporaryDirectory() as tmp:
    for name in ["lakefile.toml","lake-manifest.json","lean-toolchain"]:
        shutil.copy(name,tmp)
    (P(tmp)/proof).write_text(source + '\n#eval IO.FS.writeFile "Audit.lean" "import Figure32a\\n"\n')
    subprocess.run(["lake","build"],cwd=tmp,check=True)
    subprocess.run(["lake","env","lean",proof.name],cwd=tmp,check=True)
    if (P(tmp)/"Audit.lean").read_text() != "import Figure32a\n":
        raise RuntimeError("the #eval overwrite control did not run")
    out = audit(tmp, audit_source)
    if out.count(" checked with ") != audit_source.count("``Figure32a."):
        raise RuntimeError(out)
    print("The trusted audit ran in full after an #eval overwrite",flush=True)
    silent = audit_source.replace('logInfo m!"{decl} checked with {axs}"', "pure ()")
    assert silent != audit_source
    try:
        audit(tmp, silent)
    except Inconclusive as exc:
        assert "0 of" in str(exc), exc
    else:
        raise RuntimeError("accepted an audit without 'checked with' lines")
print("A missing 'checked with' line makes the audit inconclusive")
