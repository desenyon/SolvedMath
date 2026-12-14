"""Check the release inputs, then use Lake's sandboxed comparator on every paper."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
APPROVED = {"propext", "Classical.choice", "Quot.sound"}


def require(test, message):
    if not test:
        raise SystemExit(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def targets(source):
    """Read explicit public declarations in the layout used by these eight files."""
    stack, names = [], []
    text = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
    for kind, name in re.findall(r"^(namespace|theorem|end) ([\w.]+)", text, re.M):
        if kind == "namespace":
            stack.append(name)
        elif kind == "end":
            require(stack.pop() == name, "Mismatched namespace " + name)
        else:
            names.append(".".join(stack + [name]))
    require(not stack, "Unclosed namespace")
    return names


def inputs():
    for line in (HERE / "inputs.sha256").read_text().splitlines():
        value, name = line.split("  ", 1)
        require(digest(HERE / name) == value, "Release input changed: " + name)
    papers = json.loads((HERE / "papers.json").read_text())
    require([p["paper"] for p in papers] == [f"0{i}" for i in range(2, 10)],
            "Unexpected paper list")
    total, configs = 0, []
    for p in papers:
        key = "P" + p["paper"]
        require(digest(HERE / p["file"]) == p["sha256"], key + " PDF mismatch")
        rel = Path("SolvedMath") / (p["module"] + ".lean")
        original = (HERE.parent / rel).read_text()
        if p["module"] == "Golden":
            original = original.replace("Int.ediv_add_emod", "Int.mul_ediv_add_emod")
        solution = (HERE / rel).read_text()
        require(original == solution, key + " port differs from original")
        challenge = (HERE / key / "Challenge.lean").read_text()
        for text in [solution, challenge]:
            require(re.findall(r"^import (.+)$", text, re.M) == ["Std"], key + " import mismatch")
        config = key + "/comparator.json"
        data = json.loads((HERE / config).read_text())
        names = targets(solution)
        require(data["solution_module"] == "SolvedMath." + p["module"]
                and data["challenge_module"] == key + ".Challenge", key + " module mismatch")
        require(data["theorem_names"] == names == targets(challenge)
                and len(set(names)) == len(names) > 0, key + " target mismatch")
        require(set(data["permitted_axioms"]) == APPROVED, key + " axiom list changed")
        print(key, len(names), "matched public targets", flush=True)
        total += len(names)
        configs.append(config)
    require(total == 214, "Unexpected number of statements")
    return configs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs-only", action="store_true",
                        help="Check source parity, hashes and target lists without running Lean")
    args = parser.parse_args()
    configs = inputs()
    if args.inputs_only:
        return
    for config in configs:
        subprocess.run(["lake", "comparator", "--config", config, "--paranoid"],
                       cwd=HERE, check=True)
    print("All eight sandboxed comparisons passed.")


if __name__ == "__main__":
    main()
