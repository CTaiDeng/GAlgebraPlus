import GAlgebra.SatSyndromeFusion

namespace GAlgebra.SatReadback.ParityFrame

open AffineJoin Syndrome

/-- Each slot contributes exactly one of its listed vectors. -/
def Takes (value : Nat → Nat) : List (List Nat) → Nat → Prop
  | [], b => b = 0
  | row :: rest, b => ∃ j ∈ row, Takes value rest (b ^^^ value j)

abbrev unitBit (j : Nat) := 2^j

/-- Vertex positions are distinct, including when their lists of labels coincide.
A pair shares a label and is removed from the outstanding positions. -/
inductive Pairable : List (List Nat) → Prop where
  | nil : Pairable []
  | pair {r s pre post} (j : Nat) (hr : j ∈ r) (hs : j ∈ s)
      (tail : Pairable (pre ++ post)) : Pairable (r :: (pre ++ s :: post))

private theorem cancel (a b : Nat) : (a ^^^ b) ^^^ b = a := by simp [Nat.xor_assoc]

private theorem swap (a b c : Nat) : (a ^^^ b) ^^^ c = (a ^^^ c) ^^^ b := by
  rw [Nat.xor_assoc,Nat.xor_comm b c,← Nat.xor_assoc]

private theorem unpair (a b : Nat) : a ^^^ (a ^^^ b) = b := by rw [← Nat.xor_assoc]; simp

private theorem xor_left (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc,Nat.xor_comm a b,Nat.xor_assoc]

private theorem insert_label (pre post : List (List Nat)) (r : List Nat) (j b : Nat)
    (inside : j ∈ r) (ok : Takes unitBit (pre ++ post) b) :
    Takes unitBit (pre ++ r :: post) (b ^^^ unitBit j) := by
  induction pre generalizing b with
  | nil => exact ⟨j,inside,by simpa [cancel] using ok⟩
  | cons head rest ih =>
    obtain ⟨a,ha,h⟩ := ok
    exact ⟨a,ha,by rw [swap]; exact ih _ h⟩

/-- If label j has odd parity, one occurrence can be removed while preserving
all the other chosen labels. -/
private theorem remove_label (rows : List (List Nat)) (b j : Nat)
    (ok : Takes unitBit rows b) (odd : b.testBit j = true) :
    ∃ pre r post, rows = pre ++ r :: post ∧ j ∈ r ∧
      Takes unitBit (pre ++ post) (b ^^^ unitBit j) := by
  induction rows generalizing b with
  | nil => subst b; simp at odd
  | cons row rest ih =>
    obtain ⟨a,ha,h⟩ := ok
    by_cases same : a = j
    · subst a; exact ⟨[],row,rest,rfl,ha,h⟩
    · have bit : (b ^^^ unitBit a).testBit j = true := by
        simp [unitBit,same,odd]
      obtain ⟨pre,r,post,eq,member,tail⟩ := ih _ h bit
      exact ⟨row::pre,r,post,congrArg (row::·) eq,member,a,ha,by rwa [swap]⟩

private theorem to_pairing (rows : List (List Nat)) (ok : Takes unitBit rows 0) : Pairable rows := by
  match rows with
  | [] => exact .nil
  | r::rs =>
    obtain ⟨j,hr,tail⟩ := ok
    have pick : Takes unitBit rs (unitBit j) := by simpa using tail
    obtain ⟨pre,s,post,eq,hs,smaller⟩ := remove_label rs _ j pick Nat.testBit_two_pow_self
    subst rs
    exact .pair j hr hs (to_pairing (pre++post) (by simpa using smaller))
termination_by rows.length
decreasing_by have len := congrArg List.length eq; simp at len ⊢; omega

theorem even_iff_pairable (rows : List (List Nat)) : Takes unitBit rows 0 ↔ Pairable rows := by
  refine ⟨to_pairing rows,fun h => ?_⟩
  induction h with
  | nil => rfl
  | @pair r s pre post j hr hs ok ih =>
    exact ⟨j,hr,insert_label pre post s j 0 hs ih⟩

def parity : List Nat → Nat
  | [] => 0
  | j::js => unitBit j ^^^ parity js

private theorem terminals (js : List Nat) (b : Nat) :
    Takes unitBit (js.map (fun j => [j])) b ↔ b = parity js := by
  induction js generalizing b with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,Takes,List.mem_singleton,ih,parity]
    constructor
    · rintro ⟨i,eq,h⟩
      subst i
      have e := congrArg (· ^^^ unitBit j) h
      simpa [cancel,Nat.xor_comm (parity js)] using e
    · intro h; exact ⟨j,rfl,by rw [h,Nat.xor_comm (unitBit j),cancel]⟩

private theorem append_terminals (rows : List (List Nat)) (js : List Nat) (b : Nat) :
    Takes unitBit (rows ++ js.map (fun j => [j])) b ↔ Takes unitBit rows (b ^^^ parity js) := by
  induction rows generalizing b with
  | nil =>
    simp only [List.nil_append,terminals,Takes]
    constructor
    · rintro rfl; simp
    · intro h; simpa [cancel] using congrArg (· ^^^ parity js) h
  | cons r rows ih =>
    simp only [List.cons_append,Takes]
    exact exists_congr fun j => and_congr_right fun _ => by rw [ih,swap]

/-- Add one forced vertex for each target label. This is an ordinary graph on
the slot and terminal positions, with adjacency given by sharing a label. -/
theorem matching_readback (rows : List (List Nat)) (js : List Nat) :
    Pairable (rows ++ js.map (fun j => [j])) ↔ Takes unitBit rows (parity js) := by
  rw [← even_iff_pairable,append_terminals,Nat.zero_xor]

structure Slot where
  offset : Nat
  labels : List Nat
  deriving Repr

def decode (values : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, b => (if b.testBit n then values n else 0) ^^^ decode values n b

@[simp] theorem decode_zero (v : Nat → Nat) (n : Nat) : decode v n 0 = 0 := by
  induction n with | zero => rfl | succ n ih => simp [decode,ih]

theorem decode_xor (v : Nat → Nat) (n x y : Nat) :
    decode v n (x ^^^ y) = decode v n x ^^^ decode v n y := by
  induction n with
  | zero => simp [decode]
  | succ n ih =>
    cases a : x.testBit n <;> cases b : y.testBit n <;>
      simp [decode,a,b,ih,Nat.xor_assoc,xor_left,unpair]

def offset : List Slot → Nat
  | [] => 0
  | r::rs => r.offset ^^^ offset rs

def alternatives (v : Nat → Nat) (n : Nat) (r : Slot) : List Nat :=
  r.labels.map fun j => r.offset ^^^ decode v n (unitBit j)

/-- A single affine parity fiber describes all terminal choices, including
zero-rank slots, repeated labels and inadmissible target syndromes. -/
theorem frame_readback (v : Nat → Nat) (n : Nat) (rs : List Slot) (b : Nat) :
    Takes id (rs.map (alternatives v n)) b ↔
      ∃ p, Takes unitBit (rs.map Slot.labels) p ∧ decode v n p = b ^^^ offset rs := by
  induction rs generalizing b with
  | nil =>
    change b=0 ↔ ∃ p, p=0 ∧ decode v n p = b ^^^ 0
    simp [eq_comm]
  | cons r rs ih =>
    simp only [List.map_cons,Takes,alternatives,List.mem_map,id_eq,offset]
    constructor
    · rintro ⟨_,⟨j,hj,rfl⟩,good⟩
      obtain ⟨p,hp,eq⟩ := (ih _).mp good
      refine ⟨p ^^^ unitBit j,⟨j,hj,by simpa [cancel] using hp⟩,?_⟩
      rw [decode_xor,eq]
      simp [Nat.xor_assoc,Nat.xor_comm,xor_left,unpair]
    · rintro ⟨p,⟨j,hj,hp⟩,eq⟩
      refine ⟨_,⟨j,hj,rfl⟩,(ih _).mpr ⟨p ^^^ unitBit j,hp,?_⟩⟩
      rw [decode_xor,eq]
      simp [Nat.xor_assoc,Nat.xor_comm,xor_left]

private theorem target_labels (rows : List (List Nat)) (p : Nat) (h : Takes unitBit rows p) :
    ∃ js, parity js=p := by
  induction rows generalizing p with
  | nil => exact ⟨[],h.symm⟩
  | cons r rs ih =>
    obtain ⟨j,_,tail⟩ := h
    obtain ⟨js,eq⟩ := ih _ tail
    exact ⟨j::js,by rw [parity,eq,Nat.xor_comm p,unpair]⟩

theorem matching_fiber (v : Nat → Nat) (n : Nat) (rs : List Slot) (b : Nat) :
    Takes id (rs.map (alternatives v n)) b ↔ ∃ js,
      decode v n (parity js) = b ^^^ offset rs ∧
      Pairable (rs.map Slot.labels ++ js.map (fun j => [j])) := by
  rw [frame_readback]
  constructor
  · rintro ⟨p,h,e⟩
    obtain ⟨js,eq⟩ := target_labels _ _ h
    exact ⟨js,eq ▸ e,(matching_readback ..).mpr (eq ▸ h)⟩
  · rintro ⟨js,e,h⟩
    exact ⟨parity js,(matching_readback ..).mp h,e⟩

theorem decode_unit (v : Nat → Nat) (n j : Nat) :
    decode v n (unitBit j) = if j<n then v j else 0 := by
  induction n with
  | zero => simp [decode]
  | succ n ih =>
    cases Nat.lt_trichotomy j n with
    | inl lt => simp [decode,unitBit,ih,Nat.ne_of_lt lt,lt,Nat.lt_succ_of_lt lt]
    | inr alt =>
      rcases alt with rfl | gt
      · simp [decode,unitBit,ih]
      · have no : ¬j<n+1 := by omega
        simp [decode,unitBit,ih,Nat.ne_of_gt gt,Nat.not_lt_of_ge (Nat.le_of_lt gt),no]

end GAlgebra.SatReadback.ParityFrame
