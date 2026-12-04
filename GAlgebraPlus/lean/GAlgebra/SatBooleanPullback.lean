import GAlgebra.SatAffineCascade

namespace GAlgebra.SatReadback.BooleanPullback

open Eikonal AffineJoin Polynomial

/-- A monomial is a mask of dense variable positions. The empty mask is one. -/
abbrev Poly := List Nat
def mono (word term : Nat) := term &&& word == term
def value (word : Nat) := WindowHull.xorOn (mono word)
def seen (word : Nat) (ps : List Poly) := ∃ p∈ps, value word p=true

private theorem mono_iff (w t : Nat) : mono w t=true ↔
    ∀ j, t.testBit j=true → w.testBit j=true := by
  rw [mono,beq_iff_eq]
  constructor
  · intro eq j hj
    have bit := congrArg (fun a : Nat => a.testBit j) eq
    simpa [Nat.testBit_and,hj] using bit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    cases hj : t.testBit j <;> simp_all [Nat.testBit_and]

private theorem mono_or (w s t : Nat) : mono w (s ||| t)=(mono w s && mono w t) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,mono_iff,Nat.testBit_or,Bool.or_eq_true]
  exact ⟨fun h => ⟨fun j h' => h j (Or.inl h'),fun j h' => h j (Or.inr h')⟩,
    fun ⟨a,b⟩ j h => h.elim (a j) (b j)⟩

def toggle (t : Nat) : Poly → Poly
  | [] => [t]
  | a::p => if a=t then p else a::toggle t p

private theorem toggle_read (y : Assignment) (t : Nat) (p : Poly) :
    WindowHull.xorOn y (toggle t p)=(y t ^^ WindowHull.xorOn y p) := by
  induction p with
  | nil => simp [toggle,WindowHull.xorOn]
  | cons a p ih =>
    by_cases e : a=t <;> simp [toggle,e,WindowHull.xorOn] at ih ⊢
    simp [ih,Bool.xor_left_comm]

private theorem toggle_mem (u t : Nat) (p : Poly) (h : u∈toggle t p) : u=t ∨ u∈p := by
  induction p with
  | nil => simpa [toggle] using h
  | cons a p ih =>
    by_cases e : a=t
    · exact Or.inr (List.mem_cons_of_mem _ (by simpa [toggle,e] using h))
    · rcases List.mem_cons.mp (show u∈a::toggle t p by simpa [toggle,e] using h) with eq|old
      · exact Or.inr (List.mem_cons.mpr (Or.inl eq))
      · exact (ih old).imp id (List.mem_cons_of_mem _)

private theorem toggle_nodup (t : Nat) (p : Poly) (h : p.Nodup) : (toggle t p).Nodup := by
  induction p with
  | nil => simp [toggle]
  | cons a p ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    by_cases e : a=t
    · simpa [toggle,e] using tail
    · simp only [toggle,e,ite_false,List.nodup_cons]
      exact ⟨fun h => (toggle_mem _ _ _ h).elim e fresh,ih tail⟩

def normal : Poly → Poly
  | [] => []
  | a::p => toggle a (normal p)

private theorem normal_nodup (p : Poly) : (normal p).Nodup := by
  induction p with | nil => simp [normal] | cons a p ih => exact toggle_nodup a _ ih

theorem normal_functional (y : Assignment) (p : Poly) :
    WindowHull.xorOn y (normal p)=WindowHull.xorOn y p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [normal,toggle_read,ih]; rfl

theorem normal_read (w : Nat) (p : Poly) : value w (normal p)=value w p := normal_functional _ _

private theorem append_value (w : Nat) (a b : Poly) : value w (a++b)=(value w a ^^ value w b) := by
  induction a with
  | nil => simp [value,WindowHull.xorOn]
  | cons t a ih => simpa [value,WindowHull.xorOn,Bool.xor_assoc] using congrArg (mono w t ^^ ·) ih

def multiply (a b : Poly) := normal (a.flatMap (fun s => b.map (s ||| ·)))

theorem multiply_read (w : Nat) (a b : Poly) : value w (multiply a b)=(value w a && value w b) := by
  have times (s : Nat) (p : Poly) : value w (p.map (s ||| ·))=(mono w s && value w p) := by
    induction p with
    | nil => simp [value,WindowHull.xorOn]
    | cons t p ih =>
      change (mono w (s ||| t) ^^ value w (p.map _)) = (mono w s && (mono w t ^^ value w p))
      rw [mono_or,ih]; cases mono w s <;> simp
  rw [multiply,normal_read]
  induction a with
  | nil => simp [value,WindowHull.xorOn]
  | cons t a ih =>
    rw [List.flatMap_cons,append_value,times,ih]
    change _ = ((mono w t ^^ value w a) && value w b)
    cases value w b <;> simp

def thin (labels : List Nat) : List Poly → List Poly
  | [] => []
  | p::rest =>
    let basis := thin labels rest
    if feasible labels.length ((WindowHull.mask labels p,true)::basis.map (fun q => (WindowHull.mask labels q,false)))
      then p::basis else basis

private theorem thin_masks (labels : List Nat) (ps : List Poly) :
    (thin labels ps).map (WindowHull.mask labels) =
      independent labels.length (ps.map (WindowHull.mask labels)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [thin,List.map_cons,independent,← ih,List.map_map,Function.comp_def]
    split <;> rfl

private theorem thin_mem (ns : List Nat) (ps : List Poly) {p : Poly} (h : p∈thin ns ps) : p∈ps := by
  induction ps with
  | nil => exact h
  | cons a ps ih =>
    unfold thin at h
    dsimp only at h
    split at h
    · exact List.mem_cons.mpr ((List.mem_cons.mp h).imp id ih)
    · exact List.mem_cons_of_mem _ (ih h)

def basis (ps : List Poly) := thin ps.flatten.eraseDups ps

private def singletonTerm : Poly → Bool
  | [_] => true
  | _ => false

private theorem singletonTerm_read (p : Poly) (h : singletonTerm p=true) : ∃ t, p=[t] := by
  cases p with
  | nil => contradiction
  | cons t rest => cases rest with
    | nil => exact ⟨t,rfl⟩
    | cons => contradiction

private theorem thin_singletons (ns : List Nat) (ps : List Poly)
    (scope : ∀ p∈ps, ∀ v∈p, v∈ns) (single : ∀ p∈ps, singletonTerm p=true) (unique : ps.Nodup) :
    thin ns ps=ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨t,rfl⟩ := singletonTerm_read p (single p List.mem_cons_self)
    have un := List.nodup_cons.mp unique
    have tail := ih (fun p h => scope p (List.mem_cons_of_mem _ h))
      (fun p h => single p (List.mem_cons_of_mem _ h)) un.2
    let name : Assignment := fun v => v==t
    let x := encode ns name
    have atBit (v : Nat) (hv : v∈ns) : dot ns.length x (WindowHull.mask ns [v])=name v := by
      simpa only [WindowHull.mask_read,WindowHull.xorOn,Bool.xor_false] using original_bit ns name v hv
    have possible : feasible ns.length ((WindowHull.mask ns [t],true)::ps.map (fun q => (WindowHull.mask ns q,false)))=true := by
      apply (feasible_iff ..).mpr
      refine ⟨x,?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with e|e
      · subst r
        exact (atBit t (scope [t] List.mem_cons_self t (by simp))).trans (by simp [name])
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp e
        obtain ⟨v,rfl⟩ := singletonTerm_read q (single q (List.mem_cons_of_mem _ hq))
        have ne : v≠t := fun eq => un.1 (eq ▸ hq)
        exact (atBit v (scope [v] (List.mem_cons_of_mem _ hq) v (by simp))).trans (by simp [name,ne])
    simp only [thin,tail,possible,ite_true]

/-- Preserve the very same ordered basis when different one-term rows are already independent. -/
def basisFast (ps : List Poly) :=
  if ps.all singletonTerm && decide ps.Nodup then ps else thin ps.flatten.eraseDups ps

@[csimp] theorem basis_fast_eq : @basis = @basisFast := by
  funext ps
  unfold basis basisFast
  split
  next h =>
    have a := Bool.and_eq_true_iff.mp h
    exact thin_singletons _ ps (fun p hp v hv => List.mem_eraseDups.mpr (List.mem_flatten.mpr ⟨p,hp,hv⟩))
      (List.all_eq_true.mp a.1) (of_decide_eq_true a.2)
  next => rfl

theorem basis_functional (y : Assignment) (ps : List Poly) :
    (∃ p∈basis ps, WindowHull.xorOn y p=true) ↔ ∃ p∈ps, WindowHull.xorOn y p=true := by
  let ns := ps.flatten.eraseDups
  let x := encode ns y
  have mask (p : Poly) (hp : p∈ps) : dot ns.length x (WindowHull.mask ns p)=WindowHull.xorOn y p := by
    rw [WindowHull.mask_read]
    exact WindowHull.xor_congr _ _ _ (fun t ht => original_bit ns _ _ (List.mem_eraseDups.mpr
      (List.mem_flatten.mpr ⟨p,hp,ht⟩)))
  have remap (qs : List Poly) (sub : ∀ p∈qs,p∈ps) :
      (∃ k∈qs.map (WindowHull.mask ns), dot ns.length x k=true) ↔ ∃ p∈qs, WindowHull.xorOn y p=true := by
    constructor
    · rintro ⟨_,hk,yes⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
      exact ⟨p,hp,(mask p (sub p hp)).symm.trans yes⟩
    · rintro ⟨p,hp,yes⟩
      exact ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,(mask p (sub p hp)).trans yes⟩
  rw [basis,← remap _ (fun _ h => thin_mem _ _ h),thin_masks,AffineCascade.any_basis]
  exact remap ps (fun _ h => h)

theorem basis_read (w : Nat) (ps : List Poly) : seen w (basis ps) ↔ seen w ps := basis_functional _ _

def writeBit (w i : Nat) (b : Bool) := if w.testBit i=b then w else w ^^^ 2^i
private theorem write_bit (w i j : Nat) (b : Bool) :
    (writeBit w i b).testBit j = if i=j then b else w.testBit j := by
  by_cases eq : i=j
  · subst j; cases h : w.testBit i <;> cases b <;> simp [writeBit,h,Nat.testBit_xor]
  · by_cases keep : w.testBit i=b <;> simp [writeBit,keep,Nat.testBit_xor,eq]

def removeBit (t i : Nat) := writeBit t i false

private theorem mono_write (w i t : Nat) (b : Bool) :
    mono (writeBit w i b) t = (mono w (removeBit t i) && (!t.testBit i || b)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [mono_iff,Bool.and_eq_true,removeBit,write_bit]
  constructor
  · intro h
    constructor
    · intro j hj
      by_cases eq : i=j
      · simp [eq] at hj
      · simpa [eq] using h j (by simpa [eq] using hj)
    · cases ht : t.testBit i with
      | false => simp
      | true => simpa using h i ht
  · rintro ⟨h,good⟩ j hj
    by_cases eq : i=j
    · subst j; simpa [hj] using good
    · simpa [eq] using h j (by simpa [eq] using hj)

def substitute (i : Nat) (rhs p : Poly) := normal (p.flatMap (fun t =>
  if t.testBit i then rhs.map ((removeBit t i) ||| ·) else [t]))

theorem substitute_read (w i : Nat) (rhs p : Poly) :
    value w (substitute i rhs p)=value (writeBit w i (value w rhs)) p := by
  have times (t : Nat) : value w (rhs.map (t ||| ·))=(mono w t && value w rhs) := by
    have h := multiply_read w [t] rhs
    simp only [multiply,List.flatMap_cons,List.flatMap_nil,List.append_nil,normal_read] at h
    simpa [value,WindowHull.xorOn] using h
  rw [substitute,normal_read]
  induction p with
  | nil => rfl
  | cons t p ih =>
    rw [List.flatMap_cons,append_value,ih]
    change _ = (mono (writeBit w i (value w rhs)) t ^^ _)
    rw [mono_write]
    cases h : t.testBit i with
    | true => simp [times]; rfl
    | false => simp [h,removeBit,writeBit,value,WindowHull.xorOn]

def attachRow (row tail : List Poly) := basis (row.flatMap (fun l => tail.map (multiply l)))

def products : List (List Poly) → List Poly
  | [] => [[0]]
  | row::rest => attachRow row (products rest)

theorem products_read (w : Nat) (rows : List (List Poly)) :
    seen w (products rows) ↔ ∀ c∈rows, seen w c := by
  induction rows with
  | nil => simp [products,seen,value,WindowHull.xorOn,mono]
  | cons c cs ih =>
    rw [products,attachRow,basis_read,List.forall_mem_cons,← ih]
    constructor
    · rintro ⟨_,hp,h⟩
      obtain ⟨l,hl,ht⟩ := List.mem_flatMap.mp hp
      obtain ⟨t,hs,rfl⟩ := List.mem_map.mp ht
      rw [multiply_read,Bool.and_eq_true] at h
      exact ⟨⟨l,hl,h.1⟩,t,hs,h.2⟩
    · rintro ⟨⟨l,hl,h⟩,t,ht,good⟩
      exact ⟨_,List.mem_flatMap.mpr ⟨l,hl,List.mem_map.mpr ⟨t,ht,rfl⟩⟩,by simp [multiply_read,h,good]⟩

abbrev Stage := Nat × List Poly
def reaches (w : Nat) : List Stage → List (List Poly) → Prop
  | [],endRows => ∀ c∈endRows, seen w c
  | (i,choices)::rest,endRows => ∃ rhs∈choices, reaches (writeBit w i (value w rhs)) rest endRows

def preimage (stage : Stage) (following : List Poly) :=
  basis (stage.2.flatMap (fun rhs => following.map (substitute stage.1 rhs)))

def backward : List Stage → List (List Poly) → List Poly
  | [],endRows => products endRows
  | stage::rest,endRows => preimage stage (backward rest endRows)

theorem backward_read (w : Nat) (stages : List Stage) (endRows : List (List Poly)) :
    seen w (backward stages endRows) ↔ reaches w stages endRows := by
  induction stages generalizing w with
  | nil => exact products_read w endRows
  | cons a rest ih =>
    obtain ⟨i,choices⟩ := a
    rw [backward,preimage,basis_read]
    constructor
    · rintro ⟨_,hm,h⟩
      obtain ⟨rhs,hr,ht⟩ := List.mem_flatMap.mp hm
      obtain ⟨t,hp,rfl⟩ := List.mem_map.mp ht
      exact ⟨rhs,hr,(ih _).mp ⟨t,hp,(substitute_read ..).symm.trans h⟩⟩
    · rintro ⟨rhs,hr,h⟩
      obtain ⟨t,ht,good⟩ := (ih _).mpr h
      exact ⟨_,List.mem_flatMap.mpr ⟨rhs,hr,List.mem_map.mpr ⟨t,ht,rfl⟩⟩,(substitute_read ..).trans good⟩

private theorem indicator (t : Nat) (p : Poly) (unique : p.Nodup) :
    WindowHull.xorOn (fun a => a==t) p=p.contains t := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    by_cases eq : a=t
    · subst a; simp [WindowHull.xorOn,ih tail,fresh]
    · have off : (a==t)=false := by simpa using eq
      simp [WindowHull.xorOn,ih tail,off,Ne.symm eq]

/-- The smallest remaining monomial, used as a bit vector, is an explicit
nonzero evaluation of the reduced polynomial. No free assignments are scanned. -/
theorem minimum_model (p : Poly) (t : Nat) (least : (normal p).min?=some t) :
    value t p=true := by
  obtain ⟨member,small⟩ := List.min?_eq_some_iff.mp least
  have bit (a : Nat) (h : a∈normal p) : mono t a=(a==t) := by
    apply Bool.eq_iff_iff.mpr
    simp only [mono,beq_iff_eq]
    constructor
    · intro e
      have le : a≤t := e ▸ (Nat.and_le_right (n:=a) (m:=t))
      exact Nat.le_antisymm le (small a h)
    · rintro rfl; simp
  rw [← normal_read t p,value,WindowHull.xor_congr _ _ _ bit,indicator _ _ (normal_nodup p)]
  exact List.contains_iff_mem.mpr member

def nonzero (p : Poly) := (normal p).min?.isSome

theorem nonzero_read (p : Poly) : nonzero p=true ↔ ∃ w, value w p=true := by
  cases h : (normal p).min? with
  | some t => exact ⟨fun _ => ⟨t,minimum_model p t h⟩,fun _ => by simp [nonzero,h]⟩
  | none =>
    have nil := List.min?_eq_none_iff.mp h
    simp only [nonzero,h,Option.isSome_none,Bool.false_eq_true,false_iff]
    rintro ⟨w,good⟩
    rw [← normal_read w p,nil] at good
    contradiction

def decide (stages : List Stage) (endRows : List (List Poly)) :=
  (backward stages endRows).any nonzero

theorem decide_readback (stages : List Stage) (endRows : List (List Poly)) :
    decide stages endRows=true ↔ ∃ w, reaches w stages endRows := by
  rw [decide,List.any_eq_true]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨w,good⟩ := (nonzero_read p).mp h
    exact ⟨w,(backward_read ..).mp ⟨p,hp,good⟩⟩
  · rintro ⟨w,h⟩
    obtain ⟨p,hp,good⟩ := (backward_read ..).mpr h
    exact ⟨p,hp,(nonzero_read p).mpr ⟨w,good⟩⟩

def literal (ns : List Nat) (l : Literal) : Poly :=
  let t := 2^ns.idxOf l.1
  if l.2 then [t] else [0,t]

private theorem literal_read (w : Nat) (ns : List Nat) (l : Literal) :
    value w (literal ns l)=(w.testBit (ns.idxOf l.1)==l.2) := by
  have unit (i : Nat) : mono w (2^i)=w.testBit i := by
    apply Bool.eq_iff_iff.mpr
    simp [mono_iff,Nat.testBit_two_pow]
  cases h : l.2 <;> simp [literal,h,value,WindowHull.xorOn,unit,show mono w 0=true by simp [mono]]

def rawRows (f : Formula) := f.map (List.map (literal (variables f)))
def solve (f : Formula) := decide [] (rawRows f)

theorem solve_readback (f : Formula) : solve f=true ↔ CutEnergy.HasModel f := by
  rw [solve,decide_readback]
  let ns := variables f
  let read (w v : Nat) := w.testBit (ns.idxOf v)
  have rows (w : Nat) : reaches w [] (rawRows f) ↔ ModelCode.Model f (read w) := by
    constructor
    · intro h
      apply List.all_eq_true.mpr
      intro c hc
      obtain ⟨_,hp,good⟩ := h _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
      exact List.any_eq_true.mpr ⟨l,hl,(literal_read ..).symm.trans good⟩
    · intro m p hp
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
      obtain ⟨l,hl,good⟩ := List.any_eq_true.mp (List.all_eq_true.mp m c hc)
      exact ⟨_,List.mem_map.mpr ⟨l,hl,rfl⟩,(literal_read ..).trans good⟩
  constructor
  · rintro ⟨w,good⟩; exact ⟨_,(rows w).mp good⟩
  · rintro ⟨x,m⟩
    let w := Syndrome.pack (fun r => x r.1) (ns.map (fun v => (v,false)))
    refine ⟨w,(rows w).mpr (ModelCode.model_transfer _ _ _ m ?_)⟩
    intro v hv
    have atV : ns[ns.idxOf v]?=some v := by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hv),List.getElem_idxOf]
    simp [read,w,ParityFrame.pack_at,List.getElem?_map,atV]

def bounded (cap : Nat) (ps : List Poly) : Option (List Poly) :=
  if ps.length≤cap && ps.all (fun p => p.length≤cap) then some ps else none

private theorem bounded_exact (cap : Nat) (a b : List Poly) (h : bounded cap a=some b) : b=a := by
  unfold bounded at h
  split at h
  · exact (Option.some.inj h).symm
  · contradiction

def products? (cap : Nat) : List (List Poly) → Option (List Poly)
  | [] => bounded cap [[0]]
  | row::rest => do
    let tail ← products? cap rest
    bounded cap (attachRow row tail)

private theorem products_exact (cap : Nat) (rows : List (List Poly)) (b : List Poly)
    (done : products? cap rows=some b) : b=products rows := by
  induction rows generalizing b with
  | nil => exact bounded_exact _ _ _ done
  | cons row rest ih =>
    cases h : products? cap rest with
    | none => simp [products?,h] at done
    | some v =>
      have goal := bounded_exact cap (attachRow row v) b (by simpa [products?,h] using done)
      simpa only [ih v h,products] using goal

def backward? (cap : Nat) : List Stage → List (List Poly) → Option (List Poly)
  | [],rows => products? cap rows
  | step::rest,rows => do
    let tail ← backward? cap rest rows
    bounded cap (preimage step tail)

theorem backward_exact (cap : Nat) (steps : List Stage) (rows : List (List Poly)) (b : List Poly)
    (done : backward? cap steps rows=some b) : b=backward steps rows := by
  induction steps generalizing b with
  | nil => exact products_exact _ _ _ done
  | cons step rest ih =>
    cases h : backward? cap rest rows with
    | none => simp [backward?,h] at done
    | some v =>
      have goal := bounded_exact cap (preimage step v) b (by simpa [backward?,h] using done)
      simpa only [ih v h,backward] using goal

def paid? (f : Formula) : Option Bool :=
  ((backward? (1+(f.map List.length).sum) [] (rawRows f))).map (List.any · nonzero)

theorem paid_sound (f : Formula) {b : Bool} (done : paid? f=some b) : b=true ↔ CutEnergy.HasModel f := by
  unfold paid? at done
  cases h : backward? (1+(f.map List.length).sum) [] (rawRows f) with
  | none => simp [h] at done
  | some v =>
    obtain rfl : v.any nonzero=b := by simpa [h] using done
    rw [backward_exact _ _ _ _ h]
    exact solve_readback f

def combined? (f : Formula) : Option Bool :=
  match AffineTransversal.decide? f with
  | some b => some b
  | none => paid? f

theorem combined_sound (f : Formula) {b : Bool} (h : combined? f=some b) : b=true ↔ CutEnergy.HasModel f := by
  cases front : AffineTransversal.decide? f with
  | none => exact paid_sound f (by simpa [combined?,front] using h)
  | some a =>
    obtain rfl : a=b := by simpa [combined?,front] using h
    exact AffineTransversal.decide_sound f front

def total (f : Formula) : Bool :=
  match combined? f with
  | some b => b
  | none => TranslationQuotient.solve f

theorem total_readback (f : Formula) : total f=true ↔ CutEnergy.HasModel f := by
  unfold total
  cases h : combined? f with
  | none => exact TranslationQuotient.solve_readback f
  | some b => exact combined_sound f h

end GAlgebra.SatReadback.BooleanPullback
