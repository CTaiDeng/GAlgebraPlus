"""Replay the five physical witnesses and check one falsifiable boundary for each."""
import argparse
from pathlib import Path
import subprocess


PRELUDE = """import GAlgebra.PhysicsEvents
open GAlgebra.Research GAlgebra.Research.Physics
"""

CONTROLS = [
    (6, "sectors", "", """(Trial.sectors.observe (false,false)).2 =
      (Trial.sectors.observe (false,true)).2""", "decide"),
    (25, "gauge", "", "(1:Rat)/4 ≤ 1 - (1-2*((1:Rat)/16))", "grind"),
    (30, "measurement", "def diagonal : Qubit Int := ⟨4,0,0⟩",
     "diagonal.dephase ≠ diagonal", "decide"),
    (31, "radiation", "def whichBit (i k : Bool) : Int := if i = k then 1 else 0",
     "envGram [false,true] whichBit id false true = 1", "decide"),
    (39, "oscillator", "def rot : Transfer Int := ⟨0,1,-1,0⟩",
     "rot.samples (1,0) (0,1) = rot.samples (1,0) (0,-1)", "decide"),
]


def lean(package: Path, source: str, expect_success: bool) -> str:
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=package, input=source,
                          capture_output=True, encoding="utf-8")
    log = proc.stdout + proc.stderr
    if expect_success:
        if proc.returncode or "warning:" in log:
            raise RuntimeError(source + log)
    elif (proc.returncode != 1 or "error:" not in log or
          not any(marker in log for marker in ("is false", "`grind` failed"))):
        raise RuntimeError("Expected the false statement to fail in its proof.\n" + source + log)
    return log


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, default=Path(__file__).resolve().parents[1] / "GAlgebraPlus")
    args = parser.parse_args()
    for subject, trial, setup, claim, tactic in CONTROLS:
        header = PRELUDE + setup + "\n"
        witness = f"""example : ∃ (t : Trial.{trial}.window.Tape) (g : PLift Trial.{trial}.window.protocolOK),
    Trial.{trial}.window.accepts t (some g) = true ∧
    Trial.{trial}.window.replay t (some g) = some
      (Trial.{trial}.schedule.coordinates Trial.{trial}.schedule.profile.get) :=
  physics_event_replay .{trial}
"""
        good = header + witness + f"example : ¬ ({claim}) := by {tactic}\n"
        lean(args.package, good, True)
        bad = header + f"example : {claim} := by {tactic}\n"
        diagnostic = lean(args.package, bad, False)
        print(f"FOS-{subject:02} positive checked\n{good}FOS-{subject:02} negative rejected\n{bad}{diagnostic}")
    missing = PRELUDE + """example (m : Trial) (t : m.window.Tape) :
    m.window.accepts t none = false := by simp [EventWindow.accepts]
example (m : Trial) (t : m.window.Tape) (g : Option (PLift m.window.protocolOK))
    (i : Fin m.schedule.profile.length) (absent : t i = none) :
    m.window.replay t g = none := missing_event_atom _ t g i absent
"""
    lean(args.package, missing, True)
    print("Missing gate and missing atom checked\n" + missing)


if __name__ == "__main__":
    main()
