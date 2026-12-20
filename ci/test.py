"""Negative tests never edit the working proof."""
import subprocess, tempfile, shutil, sys
sys.dont_write_bytecode = True
from check import P, validate, Reject, proof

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
print("Source policy and statement negative tests passed",flush=True)

# Deliberately bypass source policy. The Lean dependency audit must still fail.
with tempfile.TemporaryDirectory() as tmp:
    for name in ["lakefile.toml","lake-manifest.json","lean-toolchain","ci/Audit.lean"]:
        shutil.copy(name,tmp)
    mutant = source.split("theorem figure32a_saturation")[0] + """
axiom fake : BinarySaturation
theorem figure32a_saturation : BinarySaturation := fake
end Figure32a
"""
    (P(tmp)/proof).write_text(mutant)
    subprocess.run(["lake","build"],cwd=tmp,check=True)
    result = subprocess.run(["lake","env","lean","Audit.lean"],cwd=tmp,
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if not result.returncode or "forbidden axiom Figure32a.fake" not in result.stdout:
        raise RuntimeError(result.stdout)
print("Lean rejected the fake axiom independently of the source scan")
