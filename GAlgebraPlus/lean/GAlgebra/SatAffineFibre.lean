import GAlgebra.SatRigidParity

namespace GAlgebra.SatReadback.AffineFibre

open Eikonal AffineJoin Polynomial

abbrev Equation := List Nat × Bool
def accepts (x : Assignment) (e : Equation) := WindowHull.xorOn x e.1 == e.2
def eqNames (es : List Equation) := (es.flatMap Prod.fst).eraseDups
def pack (names : List Nat) (e : Equation) : Row := (WindowHull.mask names e.1,e.2)

private theorem accepts_congr (es : List Equation) (x y : Assignment)
    (agree : ∀ v∈eqNames es, x v=y v) : es.all (accepts x)=es.all (accepts y) := by
  apply Bool.eq_iff_iff.mpr
  have eq (e : Equation) (he : e∈es) : accepts x e=accepts y e := by
    rw [accepts,accepts,WindowHull.xor_congr x y e.1 (fun v hv =>
      agree v (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨e,he,hv⟩)))]
  simp only [List.all_eq_true]
  exact ⟨fun h e he => (eq e he) ▸ h e he,fun h e he => (eq e he).symm ▸ h e he⟩

theorem pack_read (names : List Nat) (x : Bits names.length) (es : List Equation) :
    Models names.length x (es.map (pack names)) ↔ es.all (accepts (named names x))=true := by
  constructor
  · intro model
    apply List.all_eq_true.mpr
    intro e he
    have h := model _ (List.mem_map.mpr ⟨e,he,rfl⟩)
    simpa only [Holds,pack,WindowHull.mask_read,accepts,beq_iff_eq] using h
  · intro model r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    simpa only [Holds,pack,WindowHull.mask_read,accepts,beq_iff_eq] using List.all_eq_true.mp model e he

def hidden (keep : List Nat) (es : List Equation) := (eqNames es).filter (fun v => !keep.contains v)

def tag (keep rest : List Nat) (e : Equation) : Tagged :=
  ([],⟨WindowHull.mask rest (e.1.filter (fun v => !keep.contains v)),
    (WindowHull.mask keep (e.1.filter keep.contains),e.2)⟩)

def project (keep : List Nat) (es : List Equation) : List Row :=
  let rest := hidden keep es
  let rs := (splitRows rest.length (es.map (tag keep rest))).linear
  (rs.filter (fun r => r != (0,false))).eraseDups

private theorem clean_linear (n : Nat) (x : Bits n) (rs : List Row) :
    Models n x ((rs.filter (fun r => r != (0,false))).eraseDups) ↔ Models n x rs := by
  constructor
  · intro h e he
    by_cases z : e=(0,false)
    · rw [z]; exact Polynomial.dot_zero ..
    · exact h e (List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨he,by simpa using z⟩))
  · intro h e he
    exact h e (List.mem_filter.mp (List.mem_eraseDups.mp he)).1

def combine (keep : List Nat) (x y : Assignment) : Assignment :=
  fun v => if keep.contains v then x v else y v

private theorem split_xor (keep : List Nat) (x y : Assignment) (s : List Nat) :
    WindowHull.xorOn (combine keep x y) s =
      (WindowHull.xorOn y (s.filter (fun v => !keep.contains v)) ^^
       WindowHull.xorOn x (s.filter keep.contains)) := by
  induction s with
  | nil => rfl
  | cons v vs ih =>
    by_cases k : v∈keep <;>
      simp [combine,WindowHull.xorOn,k,ih,Bool.xor_left_comm]

private theorem tag_read (keep rest : List Nat) (x : Bits keep.length) (z : Bits rest.length)
    (e : Equation) : value z x (tag keep rest e).2=false ↔
      accepts (combine keep (named keep x) (named rest z)) e=true := by
  simp only [tag,value,WindowHull.mask_read,accepts,split_xor,beq_iff_eq]
  generalize WindowHull.xorOn _ (e.1.filter (fun v => !keep.contains v)) = a
  generalize WindowHull.xorOn _ (e.1.filter keep.contains) = b
  cases a <;> cases b <;> cases e.2 <;> decide

theorem project_readback (keep : List Nat) (es : List Equation) (x : Bits keep.length) :
    Models keep.length x (project keep es) ↔
      ∃ y : Assignment, es.all (accepts y)=true ∧ ∀ v∈keep, y v=named keep x v := by
  rw [project,clean_linear,← relaxation_projection]
  let rest := hidden keep es
  constructor
  · rintro ⟨z,h⟩
    refine ⟨combine keep (named keep x) (named rest z),List.all_eq_true.mpr ?_,?_⟩
    · intro e he
      exact (tag_read keep rest x z e).mp (h _ (List.mem_map.mpr ⟨e,he,rfl⟩))
    · intro v hv; simp [combine,hv]
  · rintro ⟨y,yes,agree⟩
    let z := encode rest y
    have same (v : Nat) (hv : v∈eqNames es) : combine keep (named keep x) (named rest z) v=y v := by
      by_cases inside : v∈keep
      · simpa [combine,inside] using (agree v inside).symm
      · have hr : v∈rest := List.mem_filter.mpr ⟨hv,by simp [inside]⟩
        simpa [combine,inside,z] using original_bit rest y v hr
    have model := (accepts_congr es _ _ same).trans yes
    refine ⟨z,?_⟩
    rintro row hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    exact (tag_read keep rest x z e).mpr (List.all_eq_true.mp model e he)

def implies (n : Nat) (base target : List Row) :=
  target.all fun r => !feasible n ((r.1,!r.2)::base)

theorem implies_readback (n : Nat) (a b : List Row) :
    implies n a b=true ↔ ∀ x : Bits n, Models n x a → Models n x b := by
  simp only [implies,List.all_eq_true,Bool.not_eq_true']
  constructor
  · intro h x hx r hr
    by_cases ok : Holds n x r
    · exact ok
    exfalso
    have opposite : Holds n x (r.1,!r.2) := by
      unfold Holds at *
      cases t : dot n x r.1 <;> cases s : r.2 <;> simp_all
    have m := (feasible_iff ..).mpr ⟨x,fun s hs => by
      rcases List.mem_cons.mp hs with e|mem; exact e ▸ opposite; exact hx s mem⟩
    simp [h r hr] at m
  · intro h r hr
    cases yes : feasible n ((r.1,!r.2)::a) with
    | false => rfl
    | true =>
      obtain ⟨x,hx⟩ := (feasible_iff ..).mp yes
      have no : dot n x r.1 = !r.2 := hx _ List.mem_cons_self
      have yes' : dot n x r.1 = r.2 := h x (fun s hs => hx s (List.mem_cons_of_mem _ hs)) r hr
      rw [yes'] at no
      cases hbit : r.2 <;> simp [hbit] at no

structure Mixed where
  equations : List Equation
  clauses : Formula
  deriving Inhabited

def Mixed.valid (g : Mixed) (x : Assignment) :=
  g.equations.all (accepts x)=true ∧ ModelCode.Model g.clauses x

def hull (ns : List Nat) (words : List (List Bool)) : List Equation :=
  match words with
  | [] => [([],true)]
  | a::rest => (Hamming.words ns.length).filterMap fun mask =>
    let selected := ns.filter (WindowHull.readWord ns mask)
    let b := WindowHull.xorOn (WindowHull.readWord ns a) selected
    if !selected.isEmpty && rest.all (fun w => WindowHull.xorOn (WindowHull.readWord ns w) selected==b)
      then some (selected,b) else none

/-- Large scopes stay as clauses. The recognition budget for raw 3-SAT is constant. -/
def packet (f : Formula) : Mixed := Id.run do
  let ns := variables f
  if ns.length>3 then return ⟨[],f⟩
  let words := Hamming.words ns.length
  let eqs := hull ns (words.filter (fun w => f.all (evalClause (WindowHull.readWord ns w))))
  if (eqNames eqs).all ns.contains && words.all (fun w =>
      let z := WindowHull.readWord ns w
      (eqs.all (accepts z)) == (f.all (evalClause z))) then return ⟨eqs,[]⟩
  return ⟨[],f⟩

theorem packet_readback (f : Formula) (x : Assignment) : (packet f).valid x ↔ ModelCode.Model f x := by
  unfold packet
  simp only [Id.run,pure]
  split
  · simp [Mixed.valid]
  · split
    next ok =>
      obtain ⟨covered,all⟩ := Bool.and_eq_true_iff.mp ok
      let ns := variables f
      let z := WindowHull.readWord ns (ns.map x)
      have agree (v : Nat) (hv : v∈ns) : z v=x v := WindowHull.read_map ns x v hv
      have hw : ns.map x ∈ Hamming.words ns.length := (Hamming.words_spec ..).mpr (by simp)
      have exactRow := beq_iff_eq.mp (List.all_eq_true.mp all (ns.map x) hw)
      have a := accepts_congr _ z x (fun v hv => agree v (List.contains_iff_mem.mp (List.all_eq_true.mp covered v hv)))
      have b : ModelCode.Model f z ↔ ModelCode.Model f x :=
        ⟨fun h => ModelCode.model_transfer f z x h agree,
         fun h => ModelCode.model_transfer f x z h (fun v hv => (agree v hv).symm)⟩
      simp only [Mixed.valid,ModelCode.Model,List.all_nil,and_true]
      exact (show _=true ↔ ModelCode.Model f z by rw [← a]; exact eq_iff_iff.mp (congrArg (·=true) exactRow)).trans b
    next => simp [Mixed.valid]

def groups (f : Formula) : List Formula :=
  ((f.map (List.map Prod.fst)).eraseDups).map (fun s => f.filter (fun c => c.map Prod.fst==s))

def compile (f : Formula) : Mixed :=
  let ps := (groups (TranslationQuotient.canonical f)).map packet
  ⟨ps.flatMap Mixed.equations,ps.flatMap Mixed.clauses⟩

theorem compile_readback (f : Formula) (x : Assignment) : (compile f).valid x ↔ ModelCode.Model f x := by
  rw [← TranslationQuotient.canonical_read f x]
  let g := TranslationQuotient.canonical f
  have parts : (∀ p∈groups g, ModelCode.Model p x) ↔ ModelCode.Model g x := by
    constructor
    · intro h
      apply List.all_eq_true.mpr
      intro c hc
      have hs : c.map Prod.fst ∈ (g.map (List.map Prod.fst)).eraseDups :=
        List.mem_eraseDups.mpr (List.mem_map.mpr ⟨c,hc,rfl⟩)
      exact List.all_eq_true.mp (h _ (List.mem_map.mpr ⟨_,hs,rfl⟩)) c (List.mem_filter.mpr ⟨hc,by simp⟩)
    · intro h p hp
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hp
      exact List.all_eq_true.mpr fun c hc => List.all_eq_true.mp h c (List.mem_filter.mp hc).1
  rw [← parts]
  change (compile f).valid x ↔ _
  simp only [compile,Mixed.valid,ModelCode.Model,List.all_flatMap,List.all_eq_true,List.mem_map]
  constructor
  · rintro ⟨a,b⟩ p hp
    exact List.all_eq_true.mp ((packet_readback p x).mp
      ⟨List.all_eq_true.mpr (a _ ⟨p,hp,rfl⟩),List.all_eq_true.mpr (b _ ⟨p,hp,rfl⟩)⟩)
  · intro h
    constructor <;> intro q hq <;> obtain ⟨p,hp,e⟩ := hq <;> subst q
    · exact List.all_eq_true.mp ((packet_readback p x).mpr (List.all_eq_true.mpr (h p hp))).1
    · exact List.all_eq_true.mp ((packet_readback p x).mpr (List.all_eq_true.mpr (h p hp))).2

def pinEq (l : Literal) : Equation := ([l.1],l.2)

def pending (pins : List Literal) (f : Formula) :=
  f.filter (fun c => !c.any pins.contains)

structure View where
  clauses : Formula
  linear : List Row
  deriving Inhabited

def View.yes (v : View) :=
  ∃ x : Bits (variables v.clauses).length, ModelCode.Model v.clauses (named (variables v.clauses) x) ∧
    Models (variables v.clauses).length x v.linear

def cut? (g : Mixed) (pins : List Literal) : Option View :=
  let f := pending pins g.clauses
  let k := variables f
  let base := project k g.equations
  let fixed := project k (g.equations ++ pins.map pinEq)
  if implies k.length base fixed then some ⟨f,fixed⟩ else none

/-- On every external word, the projected affine equations and remaining clauses
read exactly the original fibre. The inclusion of projections is computed. -/
theorem cut_fibre (g : Mixed) (pins : List Literal)
    (x : Bits (variables (pending pins g.clauses)).length)
    (ok : implies (variables (pending pins g.clauses)).length
      (project (variables (pending pins g.clauses)) g.equations)
      (project (variables (pending pins g.clauses)) (g.equations ++ pins.map pinEq))=true) :
    let f := pending pins g.clauses
    let k := variables f
    (ModelCode.Model f (named k x) ∧ Models k.length x (project k (g.equations ++ pins.map pinEq))) ↔
      ∃ y, g.valid y ∧ ∀ v∈k, y v=named k x v := by
  let f := pending pins g.clauses
  let k := variables f
  constructor
  · rintro ⟨m,linear⟩
    obtain ⟨y,yes,same⟩ := (project_readback k _ x).mp linear
    rw [List.all_append,Bool.and_eq_true] at yes
    have remnant := ModelCode.model_transfer f _ y m (fun v hv => (same v hv).symm)
    refine ⟨y,⟨yes.1,List.all_eq_true.mpr ?_⟩,same⟩
    intro c hc
    cases hit : c.any pins.contains with
    | false => exact List.all_eq_true.mp remnant c (List.mem_filter.mpr ⟨hc,by simp [hit]⟩)
    | true =>
      obtain ⟨l,hl,p⟩ := List.any_eq_true.mp hit
      have holds := List.all_eq_true.mp yes.2 (pinEq l) (List.mem_map.mpr ⟨l,List.contains_iff_mem.mp p,rfl⟩)
      exact List.any_eq_true.mpr ⟨l,hl,by simpa [pinEq,accepts,WindowHull.xorOn] using holds⟩
  · rintro ⟨y,⟨eqs,m⟩,same⟩
    have residual : ModelCode.Model f y := List.all_eq_true.mpr
      (fun c hc => List.all_eq_true.mp m c (List.mem_filter.mp hc).1)
    exact ⟨ModelCode.model_transfer f y _ residual same,
      (implies_readback ..).mp ok x ((project_readback k _ x).mpr ⟨y,eqs,same⟩)⟩

theorem cut_readback (g : Mixed) (pins : List Literal) (v : View) (done : cut? g pins=some v) :
    v.yes ↔ ∃ y, g.valid y := by
  unfold cut? at done
  dsimp only at done
  split at done
  next ok =>
    obtain rfl := Option.some.inj done
    constructor
    · rintro ⟨x,m,e⟩
      obtain ⟨y,h,_⟩ := (cut_fibre g pins x ok).mp ⟨m,e⟩
      exact ⟨y,h⟩
    · rintro ⟨y,h⟩
      let ns := variables (pending pins g.clauses)
      exact ⟨encode ns y,(cut_fibre g pins _ ok).mpr ⟨y,h,fun i hi => (original_bit ns y i hi).symm⟩⟩
  next => contradiction

private def words : (n : Nat) → List (Bits n)
  | 0 => [()]
  | n+1 =>
    let w := words n
    w.map (Prod.mk false) ++ w.map (Prod.mk true)

private theorem mem_words (n : Nat) (x : Bits n) : x∈words n := by
  induction n with
  | zero => cases x; exact List.mem_cons_self
  | succ n ih =>
    obtain ⟨b,z⟩ := x
    cases b
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨z,ih z,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨z,ih z,rfl⟩)

def View.finish? (cap : Nat) (v : View) : Option Bool :=
  let ns := variables v.clauses
  if v.linear.isEmpty then ScopedFixing.finish? cap v.clauses
  else if !feasible ns.length v.linear then some false
  else if ns.length≤cap then some ((words ns.length).any (fun x =>
    v.clauses.all (evalClause (named ns x)) && v.linear.all (fun r => dot ns.length x r.1==r.2)))
  else none

theorem View.finish_sound (cap : Nat) (v : View) {b : Bool} (done : v.finish? cap=some b) :
    b=true ↔ v.yes := by
  unfold View.finish? at done
  dsimp only at done
  split at done
  next empty =>
    rw [ScopedFixing.finish_sound _ _ done]
    have h : v.linear=[] := List.isEmpty_iff.mp empty
    constructor
    · rintro ⟨y,m⟩
      let ns := variables v.clauses
      exact ⟨encode ns y,ModelCode.model_transfer _ y _ m (fun i hi => (original_bit ns y i hi).symm),
        by simp [h,Models]⟩
    · rintro ⟨x,m,_⟩
      exact ⟨_,m⟩
  next =>
    split at done
    next infeasible =>
      obtain rfl := Option.some.inj done
      constructor
      · intro h; contradiction
      · rintro ⟨x,_,hx⟩
        simp [(feasible_iff ..).mpr ⟨x,hx⟩] at infeasible
    next =>
      split at done
      next =>
        obtain rfl := Option.some.inj done
        simp [View.yes,ModelCode.Model,Models,Holds,List.any_eq_true,List.all_eq_true,mem_words]
      next => contradiction

end GAlgebra.SatReadback.AffineFibre
