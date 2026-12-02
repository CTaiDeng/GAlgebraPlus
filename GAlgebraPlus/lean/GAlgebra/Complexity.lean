import Init

namespace GAlgebra.Complexity

abbrev Word := List Bool
abbrev Language := Word → Prop
abbrev Symbol := Option Bool

inductive Motion where
  | left | stay | right

inductive Action (State : Type) where
  | halt (answer : Bool)
  | move (state : State) (write : Symbol) (motion : Motion)

/-- Each entry of the finite table sees only the state, the scanned cell and one choice. -/
structure Machine (Choice : Type) where
  states : Nat
  transition : Fin (states + 1) → Symbol → Choice → Action (Fin (states + 1))

structure Tape where
  left : List Symbol
  head : Symbol
  right : List Symbol

def Tape.input (w : Word) : Tape :=
  ⟨[], w.head?, w.tail.map some⟩

def Tape.writeMove (t : Tape) (s : Symbol) : Motion → Tape
  | .stay => { t with head := s }
  | .left => ⟨t.left.tail, t.left.head?.join, s :: t.right⟩
  | .right => ⟨s :: t.left, t.right.head?.join, t.right.tail⟩

/-- An exhausted clock with no halting instruction has no accepting run. -/
def run (m : Machine ι) : List ι → Fin (m.states + 1) → Tape → Option Bool
  | [], _, _ => none
  | b :: bs, q, t =>
    match m.transition q t.head b with
    | .halt answer => some answer
    | .move r s dir => run m bs r (t.writeMove s dir)

def clock (d : Nat) (w : Word) : Nat := (w.length + 2) ^ d

def InP (L : Language) : Prop :=
  ∃ (m : Machine Unit) (d : Nat), ∀ w,
    L w ↔ run m (List.replicate (clock d w) ()) 0 (.input w) = some true

def InNP (L : Language) : Prop :=
  ∃ (m : Machine Bool) (d : Nat), ∀ w,
    L w ↔ ∃ path : List Bool, path.length = clock d w ∧ run m path 0 (.input w) = some true

/-- The original decision problem, with languages over finite bit strings. -/
def PEqualsNP : Prop := InP = InNP

def ignoreChoice (m : Machine Unit) : Machine Bool :=
  ⟨m.states, fun q s _ => m.transition q s ()⟩

theorem ignore_choice_run (m : Machine Unit) (bs : List Bool) (q : Fin (m.states + 1)) (t : Tape) :
    run (ignoreChoice m) bs q t = run m (List.replicate bs.length ()) q t := by
  induction bs generalizing q t with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, List.replicate_succ, run, ignoreChoice]
    cases h : m.transition q t.head () with
    | halt => rfl
    | move r s dir => exact ih r (t.writeMove s dir)

theorem p_subset_np {L : Language} (h : InP L) : InNP L := by
  obtain ⟨m, d, hm⟩ := h
  refine ⟨ignoreChoice m, d, fun w => ?_⟩
  constructor
  · intro hw
    refine ⟨List.replicate (clock d w) false, by simp, ?_⟩
    exact (ignore_choice_run m (List.replicate (clock d w) false) 0 (.input w)).trans
      (by simpa only [List.length_replicate] using (hm w).mp hw)
  · rintro ⟨bs, hb, yes⟩
    have hit := (ignore_choice_run m bs 0 (.input w)).symm.trans yes
    exact (hm w).mpr (by simpa only [hb] using hit)

theorem equality_iff_np_subset_p : PEqualsNP ↔ ∀ L, InNP L → InP L := by
  constructor
  · intro eq L h
    exact (congrFun eq L).mpr h
  · intro incl
    exact funext fun L => propext ⟨p_subset_np, incl L⟩

end GAlgebra.Complexity
