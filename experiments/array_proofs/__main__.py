"""Check the composition and instance theorems together against each array's stated bounds."""
import argparse
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from spire.design_db.lean.proof_check import check_proof
from spire.design_db.verify_lean import _project

from experiments.archive import ROOT

PROOFS = {
    "c3_router": "@RouterArray.done_within, @ArrayInstance.slot_array, ArrayInstance.golden_array",
    "c4_array_upset": ("@RouterArray.upset_array, @ArrayInstance.slot_array_upset, "
                       "@ArrayInstance.slot_array, ArrayInstance.golden_array"),
}


def verify(contract):
    lean = ROOT / "contracts" / contract / "lean"
    files = {f.name: f.read_text() for folder in ("slot", "array") for f in (lean / folder).glob("*.lean")}
    files["ArrayClaim.lean"] = Path(__file__).with_name(contract[:2].upper() + ".lean").read_text()
    challenge = {k: v for k, v in files.items() if k != "ArrayInstance.lean" and not k.endswith("Proof.lean")}
    files["ArrayProof.lean"] = ("import ArrayClaim\nimport ArrayInstance\n"
                                f"theorem arrayProof : ArrayClaim := ⟨{PROOFS[contract]}⟩\n")
    version = (lean / "lean-toolchain").read_text().strip()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        solution = _project(work / "solution", files, toolchain=version)
        check_proof(solution=solution, solution_module="ArrayProof", theorem="arrayProof",
                    statement="ArrayClaim", circuit_module="ArrayClaim", challenge_files=challenge,
                    workdir=work, build_budget_s=1200, toolchain=version, sandbox=False)
    print(f"PASS {contract} array proofs", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    with ThreadPoolExecutor(max_workers=parser.parse_args().jobs) as pool:
        list(pool.map(verify, PROOFS))
