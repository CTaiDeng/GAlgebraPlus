import GAlgebra.SatHamming

namespace GAlgebra.SatReadback.Direction

open Eikonal
abbrev Model := ModelCode.Model
abbrev Word := List Bool

def tie (v i : Nat) : Formula := [[(v,false),(i,true)],[(v,true),(i,false)]]
def amplify (f : Formula) (v : Nat) (copies : List Nat) : Formula := f ++ copies.flatMap (tie v)

private theorem tie_iff (x : Assignment) (v i : Nat) : Model (tie v i) x ↔ x i=x v := by
  cases a : x v <;> cases b : x i <;> simp [Model,ModelCode.Model,tie,evalClause,a,b]

theorem amplify_readback (f : Formula) (v : Nat) (copies : List Nat) (x : Assignment) :
    Model (amplify f v copies) x ↔ Model f x ∧ ∀ i ∈ copies, x i=x v := by
  simp only [Model,ModelCode.Model,amplify,List.all_append,Bool.and_eq_true,List.all_flatMap]
  apply and_congr_right
  intro _
  rw [List.all_eq_true]
  exact forall_congr' fun i => forall_congr' fun _ => tie_iff x v i

theorem amplify_extends (f : Formula) (v : Nat) (copies : List Nat) (orig : v ∈ variables f)
    (fresh : ∀ i ∈ variables f, i ∉ copies) :
    (∃ x, Model (amplify f v copies) x) ↔ ∃ x, Model f x := by
  constructor
  · rintro ⟨x,h⟩; exact ⟨x,((amplify_readback ..).mp h).1⟩
  · rintro ⟨x,h⟩
    let y := fun i => if copies.contains i then x v else x i
    have eq (i : Nat) (hi : i ∈ variables f) : y i=x i := by simp [y,fresh i hi]
    refine ⟨y,(amplify_readback ..).mpr ⟨ModelCode.model_transfer _ _ _ h (fun i hi => (eq i hi).symm),?_⟩⟩
    intro i hi
    rw [eq v orig]
    simp [y,hi]

def agree (scope : List Nat) (a b : Assignment) : Nat :=
  (scope.filter fun i => a i == b i).length

def vote (copies : List Nat) (center : Assignment) : Bool :=
  decide (copies.length < 2*(copies.filter center).length)

private theorem split_count (xs : List Nat) (x : Assignment) :
    (xs.filter (fun i => !x i)).length + (xs.filter x).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : x a <;> simp [h] <;> omega

theorem vote_readback (f : Formula) (v : Nat) (vs cs : List Nat) (center y : Assignment)
    (model : Model (amplify f v cs) y)
    (edge : vs.length + (vs++cs).length < 2*agree (vs++cs) center y) :
    vote cs center = y v := by
  have linked := ((amplify_readback ..).mp model).2
  have headroom := List.length_filter_le (fun i => center i == y i) vs
  have same : cs.filter (fun i => center i == y i) = cs.filter (fun i => center i == y v) :=
    List.filter_congr (fun i hi => by rw [linked i hi])
  simp only [agree,List.filter_append,List.length_append,same] at edge
  cases b : y v with
  | true =>
    simp only [b,beq_true] at edge
    change vs.length+(vs.length+cs.length) < 2*((vs.filter (fun i => center i == y i)).length+(cs.filter center).length) at edge
    apply decide_eq_true; omega
  | false =>
    simp only [b,beq_false] at edge
    have both := split_count cs center
    apply decide_eq_false; omega

/-- On the amplified query a constant row has the required strict advantage exactly
when its value is the pivot of the model. -/
theorem constant_direction (f : Formula) (v : Nat) (vs cs : List Nat) (b : Bool) (y : Assignment)
    (model : Model (amplify f v cs) y) (padding : 3*vs.length < (vs++cs).length) :
    vs.length+(vs++cs).length < 2*agree (vs++cs) (fun _ => b) y ↔ b=y v := by
  simp only [List.length_append] at padding
  constructor
  · intro edge
    have voted := vote_readback f v vs cs (fun _ => b) y model edge
    have same : vote cs (fun _ => b) = b := by
      cases b with
      | false =>
        have noneLeft : (cs.filter fun _ => false).length = 0 := by simp
        simp [vote,noneLeft]
      | true =>
        have allLeft : cs.filter (fun _ => true) = cs := List.filter_eq_self.mpr (by intros; rfl)
        apply decide_eq_true
        rw [allLeft]
        omega
    exact same.symm.trans voted
  · intro correct
    have tied := ((amplify_readback ..).mp model).2
    have allCopies : cs.filter (fun i => b == y i) = cs := by
      apply List.filter_eq_self.mpr
      intro i hi
      simp [tied i hi,correct]
    simp only [agree,List.filter_append,List.length_append,allCopies]
    omega

def depth (n m : Nat) : Nat :=
  let goal := max ((n+1)^2) (2*(m+n+1))
  2*((goal-1).log2/2+1)

def freshCopies (vs : List Nat) (count : Nat) : List Nat :=
  let base := vs.foldl max 0 + 1
  (List.range count).map (base+·)

def chooseBit (selector : Formula → List Nat → Nat → Word) (f : Formula) (v : Nat) : Bool :=
  let vs := variables f
  let k := depth vs.length f.length
  let cs := freshCopies vs (2^k-vs.length)
  let scope := vs++cs
  vote cs (Hamming.rowOf scope (selector (amplify f v cs) scope k))

abbrev Feasible (f : Formula) (v : Nat) (b : Bool) := ∃ x : Assignment, Model f x ∧ x v=b

def trace (choose : Formula → Nat → Bool) : Formula → List Nat → List Literal
  | _, [] => []
  | f, v::vs =>
    let b := choose f v
    (v,b)::trace choose ([(v,b)]::f) vs

private theorem trace_names (choose : Formula → Nat → Bool) (f : Formula) (vs : List Nat) :
    (trace choose f vs).map Prod.fst = vs := by
  induction vs generalizing f with
  | nil => rfl
  | cons v vs ih => simp [trace,ih]

private theorem unit_read (f : Formula) (x : Assignment) (v : Nat) (b : Bool) :
    Model ([(v,b)]::f) x ↔ x v=b ∧ Model f x := by
  simp only [Model,ModelCode.Model,List.all_cons,Bool.and_eq_true,evalClause,List.any_cons,List.any_nil]
  simp

abbrev Width3 (f : Formula) := ∀ c ∈ f, c.length ≤ 3

theorem trace_feasible (choose : Formula → Nat → Bool)
    (safe : ∀ f, Width3 f → ∀ v ∈ variables f, (∃ x, Model f x) → Feasible f v (choose f v))
    (f : Formula) (vs : List Nat) (legal : Width3 f) (active : ∀ v ∈ vs, v ∈ variables f)
    (sat : ∃ x, Model f x) : ∃ x, Model f x ∧ Signature.Fits x (trace choose f vs) := by
  induction vs generalizing f with
  | nil => obtain ⟨x,h⟩ := sat; exact ⟨x,h,by simp [trace,Signature.Fits]⟩
  | cons v vs ih =>
    let b := choose f v
    let next : Formula := [(v,b)]::f
    obtain ⟨x,h,bit⟩ := safe f legal v (active v List.mem_cons_self) sat
    have newWidth : Width3 next := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | old
      · exact Nat.le_of_ble_eq_true rfl
      · exact legal c old
    have tailScope (u : Nat) (hu : u ∈ vs) : u ∈ variables next := by
      have old := active u (List.mem_cons_of_mem _ hu)
      simpa [variables,next] using (show u=v ∨ u ∈ variables f from Or.inr old)
    obtain ⟨y,yn,yt⟩ := ih next newWidth tailScope ⟨x,(unit_read ..).mpr ⟨bit,h⟩⟩
    have ⟨yb,yf⟩ := (unit_read ..).mp yn
    exact ⟨y,yf,Signature.fits_cons.mpr ⟨yb,yt⟩⟩

def recover (choose : Formula → Nat → Bool) (f : Formula) : Option (List Nat) :=
  let vs := variables f
  let x := ModelCode.readPins (trace choose f vs)
  WitnessClock.checked f (vs.filter x)

theorem recover_sound (choose : Formula → Nat → Bool) (f : Formula) (xs : List Nat)
    (found : recover choose f = some xs) : Model f xs.contains := by
  simp only [recover,WitnessClock.checked] at found
  split at found
  · rename_i h; cases found; exact h
  · contradiction

theorem recover_complete (choose : Formula → Nat → Bool)
    (safe : ∀ f, Width3 f → ∀ v ∈ variables f, (∃ x, Model f x) → Feasible f v (choose f v))
    (f : Formula) (legal : Width3 f) : (recover choose f).isSome = true ↔ ∃ x, Model f x := by
  constructor
  · intro ok
    obtain ⟨xs,h⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨xs.contains,recover_sound _ _ _ h⟩
  · intro sat
    let vs := variables f
    let p := trace choose f vs
    obtain ⟨x,hm,fit⟩ := trace_feasible choose safe f vs legal (fun _ h => h) sat
    have same (i : Nat) (hi : i ∈ vs) : ModelCode.readPins p i = x i := by
      have occurs : i ∈ p.map Prod.fst := by rw [show p.map Prod.fst=vs from trace_names ..]; exact hi
      obtain ⟨⟨j,b⟩,hb,rfl⟩ := List.mem_map.mp occurs
      have eq : x j=b := fit _ hb
      cases b with
      | true =>
        rw [eq]
        change p.contains (j,true) = true
        exact List.contains_iff_mem.mpr hb
      | false =>
        rw [eq]
        cases val : ModelCode.readPins p j with
        | false => rfl
        | true =>
          have no := fit (j,true) (List.contains_iff_mem.mp val)
          simp_all
    have checked : Model f (vs.filter (ModelCode.readPins p)).contains := by
      apply ModelCode.model_transfer f x _ hm
      intro v hv
      have vv : v ∈ vs := hv
      cases b : x v <;> simp [vv,same v vv,b]
    change (if f.all (evalClause (vs.filter (ModelCode.readPins p)).contains)
      then some (vs.filter (ModelCode.readPins p)) else none).isSome = true
    simp only [show f.all _ = true from checked,ite_true,Option.isSome_some]

/-- A selector only has to have this advantage on the amplified inputs queried by the recovery. -/
def Reliable (select : Formula → List Nat → Nat → Word) : Prop :=
  ∀ f, Width3 f → ∀ v ∈ variables f, (∃ x, Model f x) →
    let vs := variables f
    let k := depth vs.length f.length
    let cs := freshCopies vs (2^k-vs.length)
    let expanded := amplify f v cs
    let row := Hamming.rowOf (vs++cs) (select expanded (vs++cs) k)
    ∃ y, Model expanded y ∧ vs.length+(vs++cs).length < 2*agree (vs++cs) row y

theorem selection_readback (select : Formula → List Nat → Nat → Word) (good : Reliable select)
    (f : Formula) (legal : Width3 f) :
    (recover (chooseBit select) f).isSome = true ↔ ∃ x, Model f x := by
  apply recover_complete _ _ f legal
  intro g arity v hv sat
  obtain ⟨y,hy,bias⟩ := good g arity v hv sat
  exact ⟨y,((amplify_readback ..).mp hy).1,(vote_readback _ _ _ _ _ _ hy bias).symm⟩

def cost (f : Formula) (x : Assignment) : Nat := (f.filter fun c => !evalClause x c).length

theorem amplify_cost (f : Formula) (v : Nat) (cs : List Nat) (x : Assignment) :
    cost (amplify f v cs) x = cost f x + (cs.filter (fun i => x i != x v)).length := by
  have each (i : Nat) : cost (tie v i) x = (x i != x v).toNat := by
    cases a : x v <;> cases b : x i <;> simp [cost,tie,evalClause,a,b]
  have tail : cost (cs.flatMap (tie v)) x = (cs.filter (fun i => x i != x v)).length := by
    induction cs with
    | nil => rfl
    | cons i cs ih =>
      simp only [List.flatMap_cons,cost,List.filter_append,List.length_append]
      change cost (tie v i) x + cost (cs.flatMap (tie v)) x = _
      rw [each i,ih]
      cases b : x i != x v <;> simp [b,Nat.add_comm]
  simp only [amplify,cost,List.filter_append,List.length_append] at tail ⊢
  rw [tail]

private def indexFormula (f : Formula) (scope : List Nat) : Formula :=
  f.map (fun c => c.map (fun (i,b) => (scope.idxOf i,b)))

private def wordCost (indexed : Formula) (w : Word) : Nat :=
  let a := w.toArray
  cost indexed (fun i => a[i]?.getD false)

theorem indexed_cost (f : Formula) (scope : List Nat) (w : Word) :
    wordCost (indexFormula f scope) w = cost f (Hamming.rowOf scope w) := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    have clause : evalClause (fun i => w.toArray[i]?.getD false)
        (c.map (fun (i,b) => (scope.idxOf i,b))) = evalClause (Hamming.rowOf scope w) c := by
      simp [evalClause,Hamming.rowOf,Function.comp_def]
    simp only [indexFormula,wordCost,List.map_cons,cost,List.filter_cons] at ih ⊢
    rw [clause]
    split <;> simp_all

/-- The first row wins ties. The score is read from the actual raw clauses. -/
def fewestMisses (f : Formula) (scope : List Nat) (k : Nat) : Word :=
  let bad := wordCost (indexFormula f scope)
  let zero := List.replicate scope.length false
  ((Hamming.centers k).foldl (fun best w =>
    let count := bad w
    if count < best.1 then (count,w) else best) (bad zero,zero)).2

def force (v a b : Nat) (target : Bool) : Formula :=
  [false,true].flatMap fun s => [false,true].map fun t => [(v,target),(a,s),(b,t)]

theorem force_model (x : Assignment) (v a b : Nat) (target : Bool) :
    Model (force v a b target) x ↔ x v=target := by
  cases h : x v <;> cases i : x a <;> cases j : x b <;> cases target <;>
    simp [force,Model,ModelCode.Model,evalClause,h,i,j]

private theorem force_cost (x : Assignment) (v a b : Nat) (target : Bool) :
    cost (force v a b target) x = (x v != target).toNat := by
  cases h : x v <;> cases i : x a <;> cases j : x b <;> cases target <;>
    simp [force,cost,evalClause,h,i,j]

private def raised (n : Nat) (f : Formula) : Formula := f.map fun c => c.map fun (v,b) => (n+v,b)

private theorem raised_model (f : Formula) (n : Nat) (x : Assignment) :
    Model (raised n f) x ↔ Model f (fun v => x (n+v)) := by
  simp [Model,ModelCode.Model,raised,evalClause,Function.comp_def]

def guardedSource (f : Formula) : Formula :=
  let m := f.length+2
  force 0 1 2 false ++ ((List.range m).flatMap (fun i => force (3*i+3) (3*i+4) (3*i+5) true)) ++
    raised (3+3*m) f

private theorem guard_model (f : Formula) (x : Assignment) :
    Model (guardedSource f) x ↔ (x 0=false ∧ ∀ i < f.length+2, x (3*i+3)=true) ∧
      Model f (fun v => x (3+3*(f.length+2)+v)) := by
  simp only [guardedSource,Model,ModelCode.Model,List.all_append,Bool.and_eq_true,List.all_flatMap]
  rw [show (force 0 1 2 false).all (evalClause x) = true ↔ _ from force_model x 0 1 2 false]
  rw [show (raised _ f).all (evalClause x) = true ↔ _ from raised_model f _ x]
  simp only [List.all_eq_true,List.mem_range]
  apply and_congr_left
  intro _
  apply and_congr_right
  intro _
  exact forall_congr' fun i => forall_congr' fun _ => by
    simpa [Model,ModelCode.Model,List.all_eq_true] using force_model x (3*i+3) (3*i+4) (3*i+5) true

theorem guarded_readback (f : Formula) :
    ((∃ x, Model (guardedSource f) x) ↔ ∃ x, Model f x) ∧
    (∀ y, Model (guardedSource f) y → y 0 = false) := by
  refine ⟨⟨?_,?_⟩,fun y h => ((guard_model f y).mp h).1.1⟩
  · rintro ⟨x,h⟩; exact ⟨_,((guard_model f x).mp h).2⟩
  · rintro ⟨y,hy⟩
    let n := 3+3*(f.length+2)
    let x : Assignment := fun i => if i=0 then false else if i<n then true else y (i-n)
    refine ⟨x,(guard_model ..).mpr ⟨⟨rfl,?_⟩,?_⟩⟩
    · intro i hi; simp [x,n,show 3*i+3 < 3+3*(f.length+2) by omega]
    · apply ModelCode.model_transfer f y _ hy
      intro i _
      change y i = x (n+i)
      simp [x,show ¬n+i < n by omega]

private theorem cost_append (f g : Formula) (x : Assignment) :
    cost (f++g) x = cost f x + cost g x := by simp [cost]

private theorem common_cost (l : List Nat) (b : Bool) :
    cost (l.flatMap (fun i => force (3*i+3) (3*i+4) (3*i+5) true)) (fun _ => b) =
      if b then 0 else l.length := by
  induction l with
  | nil => cases b <;> rfl
  | cons i is ih =>
    rw [List.flatMap_cons,cost_append,force_cost,ih]
    cases b <;> simp [Nat.add_comm]

theorem guarded_constants (f : Formula) :
    cost (guardedSource f) (fun _ => true) < cost (guardedSource f) (fun _ => false) := by
  simp only [guardedSource,cost_append,force_cost,common_cost,List.length_range]
  have bound := List.length_filter_le (fun c => !evalClause (fun _ => true) c)
    (raised (3+3*(f.length+2)) f)
  simp only [raised,List.length_map] at bound
  change cost (raised (3+3*(f.length+2)) f) (fun _ => true) ≤ f.length at bound
  simp only [Bool.bne_false,Bool.toNat_true,Bool.toNat_false,
    ite_true,Bool.false_eq_true,ite_false,Nat.add_zero,Nat.zero_add]
  omega

theorem balanced_cost (f : Formula) (v : Nat) (vs cs : List Nat) (x : Assignment)
    (balanced : 2*((vs++cs).filter x).length = (vs++cs).length)
    (padding : 2*(f.length+vs.length) < (vs++cs).length) :
    cost (amplify f v cs) (fun _ => true) < cost (amplify f v cs) x := by
  have limit : cost f (fun _ => true) ≤ f.length := List.length_filter_le ..
  have size := List.length_filter_le x vs
  have split := split_count cs x
  rw [amplify_cost,amplify_cost]
  simp only [List.filter_append,List.length_append] at balanced padding
  have empty : (cs.filter (fun _ => false)).length = 0 := by simp
  have eta : (cs.filter (fun i => x i)).length = (cs.filter x).length := rfl
  cases bit : x v with
  | false =>
    change cost f (fun _ => true) + (cs.filter (fun _ => false)).length <
      cost f x + (cs.filter (fun i => x i != false)).length
    simp only [Bool.bne_false,eta,empty,Nat.add_zero]
    omega
  | true =>
    change cost f (fun _ => true) + (cs.filter (fun _ => false)).length <
      cost f x + (cs.filter (fun i => x i != true)).length
    simp only [Bool.bne_true,empty,Nat.add_zero]
    omega

/-- With the stated padding the two constant rows alone can minimize raw clause cost.
Ties go to the all-zero initial row. -/
def scoreBit (f : Formula) (_ : Nat) : Bool :=
  decide (cost f (fun _ => true) < cost f (fun _ => false))

theorem guarded_wrong (f : Formula) : scoreBit (guardedSource f) 0 = true ∧
    (∀ y, Model (guardedSource f) y → y 0 ≠ scoreBit (guardedSource f) 0) := by
  have bit : scoreBit (guardedSource f) 0 = true := decide_eq_true (guarded_constants f)
  exact ⟨bit,fun y hy => by rw [(guarded_readback f).2 y hy,bit]; decide⟩

theorem guarded_rejected (f : Formula) : recover scoreBit (guardedSource f) = none := by
  let g := guardedSource f
  have first : ∃ tail, variables g = 0::tail := by
    unfold variables g guardedSource force
    change ∃ tail, (0::_).eraseDups = 0::tail
    rw [List.eraseDups_cons]
    exact ⟨_,rfl⟩
  obtain ⟨tail,head⟩ := first
  let p := trace scoreBit g (variables g)
  have bit : scoreBit g 0 = true := (guarded_wrong f).1
  have marked : ModelCode.readPins p 0 = true := by
    simp [ModelCode.readPins,p,head,trace,bit]
  let xs := (variables g).filter (ModelCode.readPins p)
  have keep : xs.contains 0 = true := List.contains_iff_mem.mpr
    (List.mem_filter.mpr ⟨by rw [head]; exact List.mem_cons_self,marked⟩)
  have invalid : ¬ Model g xs.contains := fun h => by
    have falseAt := (guarded_readback f).2 xs.contains h
    simp_all
  change (if g.all (evalClause xs.contains) then some xs else none) = none
  exact ite_eq_right invalid

end GAlgebra.SatReadback.Direction
