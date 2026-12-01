"""Replay the thirteen additional subjects and reject a false claim for each event."""

import argparse
from pathlib import Path
import re
import subprocess


PRELUDE = """import GAlgebra.RemainingEvents
open GAlgebra GAlgebra.Research GAlgebra.Research.Remaining
def majority (a b c : Bool) := (a && b) || (a && c) || (b && c)
"""

# Each false assertion concerns the source data or a boundary of the mathematical result.
CASES = [
    (1, "continuum", "Trial.continuum.measure (false,true) = Trial.continuum.measure (false,false)"),
    (2, "arithmetic", "Nat.succ 1 = Nat.succ 2"),
    (10, "polynomial", "(List.range 4).any (fun k => k*k % 4 == 2) = true"),
    (28, "proofCode", "Trial.proofCode.measure (true,false) = Trial.proofCode.measure (true,true)"),
    (29, "machine", "Logic.orbit (fun x : Bool => !x) false 1 = false"),
    (37, "description", "(List.range 3).contains 0 && (List.range 3).contains 1 && (List.range 3).contains 2 && (List.range 3).contains 3 = true"),
    (33, "landscape", "Trial.landscape.block true (true,false) ≠ Trial.landscape.block true (true,true)"),
    (40, "emergence", "Life.countBits true false ≠ Life.countBits false true"),
    (32, "grounding", "(false ^^ false) = (false ^^ true)"),
    (34, "entropy", "([false,true].count false) * ([false,true].count true) = 0"),
    (44, "report", "Information.reportWorld.signature (false,false) [true,false,true] ≠ Information.reportWorld.signature (false,true) [true,false,true]"),
    (41, "election", "(majority true false true && majority true true false && majority false true true) = false"),
    (43, "supplied", "eventSchedule 43 0 = some .joint"),
    (43, "inferred", "eventSchedule 43 1 = some .feedback"),
    (43, "revision", "Trial.revision.intervene true (true,false) = Trial.revision.intervene false (true,false)"),
]


def run(package: Path, lines: list[str]) -> tuple[int, str]:
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=package,
                          input="\n".join(lines) + "\n", capture_output=True, encoding="utf-8")
    return proc.returncode, proc.stdout + proc.stderr


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, default=Path(__file__).resolve().parents[1] / "GAlgebraPlus")
    package = parser.parse_args().package
    positive = PRELUDE.splitlines()
    negative = PRELUDE.splitlines()
    tested = {}
    for subject, trial, claim in CASES:
        positive.extend([
            f"example : ∃ t : Trial.{trial}.window.Tape, ∃ g : Trial.{trial}.window.protocolOK,",
            f"    Trial.{trial}.window.accepts t (some ⟨g⟩) = true ∧",
            f"    Trial.{trial}.window.replay t (some ⟨g⟩) = some",
            f"      (Trial.{trial}.layout.coordinates Trial.{trial}.layout.profile.get) := remaining_event_replay .{trial}",
            f"example : ¬ ({claim}) := by decide",
        ])
        negative.append(f"example : {claim} := by decide")
        tested[len(negative)] = (subject, trial, claim)
    positive.extend([
        "example (m : Trial) (t : m.window.Tape) : m.window.accepts t none = false := by simp [EventWindow.accepts]",
        "example (m : Trial) (t : m.window.Tape) (gate : Option (PLift m.window.protocolOK))",
        "    (i : Fin m.layout.profile.length) (missing : t i = none) :",
        "    m.window.replay t gate = none := missing_event_atom _ _ _ _ missing",
        "example : ¬ Governance.viable (· ≠ (2 : Fin 3)) (fun _ (_ : Unit) => True) Governance.capacityStep 1 := by",
        "  rw [Governance.capacity_example]; decide",
        "example : Trial.report.postCandidates (true,false) = [(true,false)] := rfl",
        "example : Trial.election.postCandidates (true,false) = [(true,false)] := rfl",
        "example : Trial.revision.postCandidates (true,false) = [(true,false)] := rfl",
    ])
    code, log = run(package, positive)
    if code or "warning:" in log:
        raise RuntimeError("Positive controls failed\n" + log)
    code, log = run(package, negative)
    diagnostics = re.findall(r"^<stdin>:(\d+):\d+: error: ([\s\S]*?)(?=^<stdin>:|\Z)", log, re.M)
    if (code != 1 or [int(n) for n, _ in diagnostics] != list(tested)
            or any("is false" not in message for _, message in diagnostics)):
        raise RuntimeError("Expected rejection of each specific false statement\n" + log)
    for subject, trial, claim in tested.values():
        print(f"FOS-{subject:02}/{trial}: replay verified, opposite rejected: {claim}")
    print("13 subjects, 15 signed event replays and 15 kernel rejections. Missing gate, missing atom and losing state verified.")


if __name__ == "__main__":
    main()
