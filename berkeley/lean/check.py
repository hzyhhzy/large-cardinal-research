"""Build the Berkeley proof from sources in an isolated directory."""

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
TARGETS = (
    "Bk.Audit.finite_iff_ZF",
    "Bk.Audit.finite_iff_elementary",
    "Bk.Audit.finite_iff_proto",
    "Bk.Audit.reduction_rel",
    "Bk.Audit.finiteZF_no_relFour",
    "Bk.Audit.finiteZF_no_proto",
    "Bk.zf_proves_no_proto",
    "Bk.zf_proves_obstruction",
    "Bk.zf_completeness",
    "Bk.zf_entails_no_proto",
    "Bk.ModelsZFAxioms.no_proto",
    "Bk.ModelsZFAxioms.no_berkeley",
    "Bk.ModelsZFAxioms.no_club",
    "Bk.zf_entails_obstruction",
    "Bk.ModelsZFAxioms.at_most_one",
    "Bk.ModelsZFAxioms.no_limit_club_berkeley",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def order(files):
    """Topologically sort the local imports starting at Verify."""
    finished = []
    visiting = set()

    def visit(module):
        if module in finished or module == "Init" or module.startswith("Lean."):
            return
        if module in visiting or module not in files:
            raise SystemExit(f"Cycle or missing import: {module}")
        visiting.add(module)
        source = files[module].read_text(encoding="utf-8")
        for dependency in re.findall(r"^import ([\w.]+)", source, re.MULTILINE):
            visit(dependency)
        visiting.remove(module)
        finished.append(module)

    visit("Verify")
    return finished


def check_axioms(output):
    for name in TARGETS:
        report = re.search(rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]", output)
        if not report:
            raise SystemExit(f"Missing #print axioms for {name}")
        axioms = {a.strip() for a in report[1].split(",")}
        if axioms - ALLOWED:
            raise SystemExit(f"Unexpected axioms for {name}: {axioms - ALLOWED}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true",
                        help="Also run leanchecker --fresh Verify")
    args = parser.parse_args()
    toolchain = (HERE / "lean-toolchain").read_text().strip()
    version = subprocess.check_output(["lean", "--version"], cwd=HERE, text=True)
    print(version.strip(), flush=True)
    if f"version {toolchain.split(':v')[-1]}," not in version:
        raise SystemExit(f"Use the pinned toolchain {toolchain}")

    with tempfile.TemporaryDirectory(prefix="berkeley-check-") as directory:
        work = Path(directory)
        shutil.copyfile(HERE / "lean-toolchain", work / "lean-toolchain")
        env = dict(os.environ, LEAN_PATH=str(work))
        files = {file.stem: file for file in HERE.glob("*.lean")}
        modules = order(files)
        for module in modules:
            shutil.copyfile(files[module], work / files[module].name)

        for index, module in enumerate(modules, 1):
            print(f"[{index}/{len(modules)}] {module}", flush=True)
            run = subprocess.run(
                ["lean", "-j2", "-DwarningAsError=true", "-o", f"{module}.olean",
                 f"{module}.lean"],
                cwd=work, env=env, encoding="utf-8", timeout=300,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if run.stdout:
                print(run.stdout, end="", flush=True)
            if run.returncode:
                raise SystemExit(f"Lean failed at {module}")
            if module == "Verify":
                check_axioms(run.stdout)
        if args.replay:
            subprocess.run(["leanchecker", "--fresh", "-v", "Verify"], check=True,
                           cwd=work, env=env, timeout=900)
        print("All checks passed.")


if __name__ == "__main__":
    main()
