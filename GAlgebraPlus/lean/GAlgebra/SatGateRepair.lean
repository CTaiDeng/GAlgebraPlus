import GAlgebra.SatPatch
import GAlgebra.SatAffineJoin

/-! Raw 3-CNF model repairs under passive Boolean circuit extensions. -/

namespace GAlgebra.SatReadback.GateRepair

open Eikonal
abbrev Column (k : Nat) := Fin k → Bool
abbrev Model (f : Formula) (x : Assignment) := f.all (evalClause x) = true

def meet (u v : Column k) : Column k := fun i => u i && v i
def join (u v : Column k) : Column k := fun i => u i || v i

/-- A Boolean lattice homomorphism from a finite power selects one coordinate. -/
theorem selects_input (f : Column k → Bool) (bottom : f (fun _ => false) = false)
    (top : f (fun _ => true) = true)
    (both : ∀ u v, f (meet u v) = (f u && f v))
    (either : ∀ u v, f (join u v) = (f u || f v)) :
    ∃ i, ∀ u, f u = u i := by
  let atom (i : Fin k) : Column k := fun j => j == i
  have expand (ls : List (Fin k)) : f (fun j => ls.contains j) = ls.any (fun i => f (atom i)) := by
    induction ls with
    | nil => simpa using bottom
    | cons a as ih =>
      have eq : (fun j => (a::as).contains j) = join (atom a) (fun j => as.contains j) := by
        funext j; by_cases h : j=a <;> simp_all [join,atom]
      rw [eq,either,ih,List.any_cons]
  have full : (fun j : Fin k => (List.finRange k).contains j) = (fun _ => true) := by
    funext j; simp
  have allBits := expand (List.finRange k)
  rw [full,top] at allBits
  obtain ⟨i,_,bit⟩ := List.any_eq_true.mp allBits.symm
  refine ⟨i, fun u => ?_⟩
  have eval := both u (atom i)
  rw [bit,Bool.and_true] at eval
  cases value : u i with
  | false =>
    have eq : meet u (atom i) = (fun _ => false) := by
      funext j; by_cases same : j=i <;> simp [meet,atom,same,value]
    rw [eq] at eval
    exact eval.symm.trans bottom
  | true =>
    have eq : meet u (atom i) = atom i := by
      funext j; by_cases same : j=i <;> simp [meet,atom,same,value]
    rw [eq] at eval
    exact eval.symm.trans bit

def Mix (op : Nat → Column k → Bool) (xs : Fin k → Assignment) : Assignment :=
  fun v => op v (fun i => xs i v)

def Preserves (f : Formula) (op : Nat → Column k → Bool) : Prop :=
  ∀ xs, (∀ i, Model f (xs i)) → Model f (Mix op xs)

def PairFull (f : Formula) (a b : Nat) : Prop :=
  ∀ s t : Bool, ∃ x, Model f x ∧ x a = s ∧ x b = t

structure GatePair (f : Formula) (a b : Nat) where
  andWire : Nat
  orWire : Nat
  full : PairFull f a b
  graph : ∀ x, Model f x →
    x andWire = (x a && x b) ∧ x orWire = (x a || x b)

private theorem pair_laws (op : Nat → Column k → Bool)
    (idem : ∀ v c, op v (fun _ => c) = c) (closed : Preserves f op)
    (pair : GatePair f a b) :
    op b = op a ∧ (∀ u v, op a (meet u v) = (op a u && op a v)) ∧
                   (∀ u v, op a (join u v) = (op a u || op a v)) := by
  have laws (u v : Column k) :
      op pair.andWire (meet u v) = (op a u && op b v) ∧
      op pair.orWire (join u v) = (op a u || op b v) := by
    let xs (i : Fin k) := Classical.choose (pair.full (u i) (v i))
    have spec i : Model f (xs i) ∧ xs i a = u i ∧ xs i b = v i :=
      Classical.choose_spec (pair.full (u i) (v i))
    have sand : (fun i => xs i pair.andWire) = meet u v := by
      funext i; rw [(pair.graph _ (spec i).1).1,(spec i).2.1,(spec i).2.2]; rfl
    have sor : (fun i => xs i pair.orWire) = join u v := by
      funext i; rw [(pair.graph _ (spec i).1).2,(spec i).2.1,(spec i).2.2]; rfl
    have eqs := pair.graph _ (closed xs fun i => (spec i).1)
    simpa only [Mix,sand,sor,funext (fun i => (spec i).2.1),funext (fun i => (spec i).2.2)] using eqs
  have aeq : op pair.andWire = op a := by
    funext u
    have e : meet u (fun _ => true) = u := by funext i; simp [meet]
    simpa only [e,idem,Bool.and_true] using (laws u (fun _ => true)).1
  have beq : op pair.andWire = op b := by
    funext v
    have e : meet (fun _ => true) v = v := by funext i; simp [meet]
    simpa only [e,idem,Bool.true_and] using (laws (fun _ => true) v).1
  have oeq : op pair.orWire = op a := by
    funext u
    have e : join u (fun _ => false) = u := by funext i; simp [join]
    simpa only [e,idem,Bool.or_false] using (laws u (fun _ => false)).2
  have ba := beq.symm.trans aeq
  exact ⟨ba,fun u v => by simpa only [aeq,ba] using (laws u v).1,
    fun u v => by simpa only [oeq,ba] using (laws u v).2⟩

/-- Even instance-dependent and wire-dependent unanimous operations of any finite
arity must select the same input on every port of the connected star. -/
theorem star_projection (op : Nat → Column k → Bool) (idem : ∀ v c, op v (fun _ => c) = c)
    (closed : Preserves f op) (ports : List Nat) (nonempty : ports ≠ [])
    (pairs : ∀ b ∈ ports, GatePair f a b) :
    ∃ i, ∀ v ∈ a :: ports, ∀ u, op v u = u i := by
  cases ports with
  | nil => exact False.elim (nonempty rfl)
  | cons b bs =>
    have laws := pair_laws op idem closed (pairs b (by simp))
    obtain ⟨i,hi⟩ := selects_input (op a) (idem a false) (idem a true) laws.2.1 laws.2.2
    refine ⟨i, fun v hv u => ?_⟩
    rcases List.mem_cons.mp hv with rfl | rest
    · exact hi u
    · rw [(pair_laws op idem closed (pairs v rest)).1]; exact hi u

inductive Kind where | conj | disj
  deriving DecidableEq, Repr

structure Gate where
  kind : Kind
  left : Nat
  right : Nat
  out : Nat
  deriving DecidableEq, Repr

def Gate.value (g : Gate) (x : Assignment) : Bool :=
  match g.kind with
  | .conj => x g.left && x g.right
  | .disj => x g.left || x g.right

def Gate.rows (g : Gate) : Formula :=
  match g.kind with
  | .conj => [[(g.out,false),(g.left,true)],[(g.out,false),(g.right,true)],
               [(g.out,true),(g.left,false),(g.right,false)]]
  | .disj => [[(g.out,true),(g.left,false)],[(g.out,true),(g.right,false)],
               [(g.out,false),(g.left,true),(g.right,true)]]

theorem gate_graph (g : Gate) (x : Assignment) : Model g.rows x ↔ x g.out = g.value x := by
  obtain ⟨kind,a,b,o⟩ := g
  cases kind <;> cases ha : x a <;> cases hb : x b <;> cases ho : x o <;>
    simp [Model,Gate.rows,evalClause,Gate.value,ha,hb,ho]

def Gate.write (g : Gate) (x : Assignment) : Assignment :=
  fun v => if v = g.out then g.value x else x v

def Fresh (g : Gate) (f : Formula) (p : List Literal) : Prop :=
  g.out ∉ variables f ∧ g.out ∉ p.map Prod.fst ∧ g.out ≠ g.left ∧ g.out ≠ g.right

theorem extend_model (g : Gate) (x : Assignment) (fresh : Fresh g f p)
    (hx : Model f x) (hp : Signature.Fits x p) :
    Model (f ++ g.rows) (g.write x) ∧ Signature.Fits (g.write x) p := by
  have old (c) (hc : c ∈ f) (l : Literal) (hl : l ∈ c) : g.write x l.1 = x l.1 := by
    have member : l.1 ∈ variables f := by
      simp only [variables,List.mem_eraseDups,List.mem_flatMap,List.mem_map]
      exact ⟨c,hc,l,hl,rfl⟩
    have ne : l.1 ≠ g.out := fun eq => fresh.1 (eq ▸ member)
    simp [Gate.write,ne]
  simp only [Model,List.all_append,Bool.and_eq_true]
  refine ⟨⟨List.all_eq_true.mpr ?_,(gate_graph _ _).mpr ?_⟩,?_⟩
  · intro c hc
    obtain ⟨l,hl,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp hx c hc)
    exact List.any_eq_true.mpr ⟨l,hl,by change (g.write x l.1 == l.2) = true; rw [old c hc l hl]; exact hit⟩
  · cases kind : g.kind <;> simp [Gate.write,Gate.value,kind,Ne.symm fresh.2.2.1,Ne.symm fresh.2.2.2]
  · intro l hl
    have mem : l.1 ∈ p.map Prod.fst := List.mem_map.mpr ⟨l,hl,rfl⟩
    have ne : l.1 ≠ g.out := fun eq => fresh.2.1 (eq ▸ mem)
    simpa only [Gate.write,ne,ite_false] using hp l hl

theorem gate_readback (g : Gate) (fresh : Fresh g f p) :
    Signature.Extends (f ++ g.rows) p ↔ Signature.Extends f p := by
  constructor
  · rintro ⟨x,h,hp⟩
    simp only [List.all_append,Bool.and_eq_true] at h
    exact ⟨x,h.1,hp⟩
  · rintro ⟨x,h,hp⟩
    exact ⟨g.write x,extend_model g x fresh h hp⟩


structure Rule where
  body : List Nat
  head : Option Nat
  deriving DecidableEq, Repr

def Rule.holds (r : Rule) (y : Assignment) : Bool := !(r.body.all y) || r.head.any y

def compileRow (base : Assignment) : Clause → Option Rule
  | [] => some ⟨[],none⟩
  | (v,s) :: cs => do
    let r ← compileRow base cs
    if base v == s then return { r with body := v :: r.body }
    else if r.head.isNone then return { r with head := some v } else none

theorem compile_row_readback (base y : Assignment) (c : Clause) (r : Rule)
    (h : compileRow base c = some r) :
    evalClause (fun v => base v ^^ y v) c = r.holds y := by
  induction c generalizing r with
  | nil =>
    obtain rfl : (⟨[],none⟩ : Rule) = r := Option.some.inj h
    rfl
  | cons l cs ih =>
    obtain ⟨v,s⟩ := l
    cases part : compileRow base cs with
    | none => simp [compileRow,part] at h
    | some t =>
      have tail := ih t part
      simp only [evalClause,List.any_cons] at tail ⊢
      rw [tail]
      by_cases sign : base v = s
      · simp [compileRow,part,sign] at h
        subst r
        simp only [Rule.holds,List.all_cons,sign]
        cases s <;> cases y v <;> cases t.body.all y <;> cases t.head.any y <;> rfl
      · cases hd : t.head with
        | some u => simp [compileRow,part,sign,hd] at h
        | none =>
          simp [compileRow,part,sign,hd] at h
          subst r
          cases v0 : base v <;> cases s <;> cases v1 : y v <;> cases val : t.body.all y <;>
            simp_all [Rule.holds]

theorem compile_readback (base y : Assignment) (f : Formula) (rs : List Rule)
    (h : f.mapM (compileRow base) = some rs) :
    Model f (fun v => base v ^^ y v) ↔ ∀ r ∈ rs, r.holds y = true := by
  induction f generalizing rs with
  | nil =>
    obtain rfl : [] = rs := Option.some.inj h
    simp [Model]
  | cons c cs ih =>
    cases row : compileRow base c with
    | none => simp [List.mapM_cons,row] at h
    | some r =>
      cases tail : cs.mapM (compileRow base) with
      | none => simp [List.mapM_cons,row,tail] at h
      | some rest =>
        simp [List.mapM_cons,row,tail] at h
        subst rs
        simpa only [Model,List.all_cons,Bool.and_eq_true,List.forall_mem_cons,
          compile_row_readback base y c r row] using
          and_congr_right (a := r.holds y = true) (fun _ => ih rest tail)

def Above (s : List Nat) (y : Assignment) : Prop := ∀ v ∈ s, y v = true

private def broken (s : List Nat) (r : Rule) : Bool := !(r.holds s.contains)

private theorem erase_shorter (r : Rule) (rs : List Rule) (h : r ∈ rs) :
    (rs.erase r).length < rs.length := by
  rw [List.length_erase_of_mem h]
  have := List.length_pos_of_mem h
  omega

/-- Fire a forced rule once. A violated rule with no consequent certifies inconsistency. -/
def saturate (s : List Nat) (rs : List Rule) : Option (List Nat) :=
  match _picked : rs.find? (broken s) with
  | none => some s
  | some r =>
    match r.head with
    | none => none
    | some v => saturate (v :: s) (rs.erase r)
termination_by rs.length
decreasing_by exact erase_shorter _ _ (List.mem_of_find?_eq_some _picked)

def ModelsRules (y : Assignment) (rs : List Rule) : Prop := ∀ r ∈ rs, r.holds y = true

private theorem must_fire (r : Rule) (s : List Nat) (y : Assignment)
    (bad : broken s r = true) (above : Above s y) (ok : r.holds y = true) :
    r.head.any y = true := by
  have started : r.body.all s.contains = true := by
    cases b : r.body.all s.contains <;> simp_all [broken,Rule.holds]
  have complete : r.body.all y = true := List.all_eq_true.mpr fun i hi =>
    above i (by simpa using List.all_eq_true.mp started i hi)
  simpa [Rule.holds,complete] using ok

/-- Both outcomes are exact. A successful run supplies the least model extending s. -/
theorem saturate_spec (s : List Nat) (rs : List Rule) :
    match saturate s rs with
    | none => ¬∃ y, Above s y ∧ ModelsRules y rs
    | some t => Above s t.contains ∧ ModelsRules t.contains rs ∧
        ∀ y, Above s y → ModelsRules y rs → Above t y := by
  rw [saturate]
  cases hit : rs.find? (broken s) with
  | none =>
    change Above s s.contains ∧ ModelsRules s.contains rs ∧ _
    refine ⟨fun _ hv => by simpa using hv,?_,fun _ h _ => h⟩
    intro r hr
    have := List.find?_eq_none.mp hit r hr
    simpa [broken] using this
  | some r =>
    have member : r ∈ rs := List.mem_of_find?_eq_some hit
    have bad := List.find?_some (p := broken s) hit
    cases hd : r.head with
    | none =>
      simp only [hd]
      rintro ⟨y,h,ok⟩
      have forced := must_fire _ _ y bad h (ok r member)
      simp [hd] at forced
    | some v =>
      have forced (y) (h : Above s y) (ok : ModelsRules y rs) : y v = true := by
        simpa [hd] using must_fire _ _ y bad h (ok r member)
      have extend (y) (h : Above s y) (ok : ModelsRules y rs) :
          Above (v::s) y ∧ ModelsRules y (rs.erase r) :=
        ⟨List.forall_mem_cons.mpr ⟨forced y h ok,h⟩,fun q hq => ok q (List.mem_of_mem_erase hq)⟩
      have next := saturate_spec (v::s) (rs.erase r)
      cases out : saturate (v::s) (rs.erase r) with
      | none =>
        rw [out] at next
        simp only [hd,out]
        rintro ⟨y,h,ok⟩
        exact next ⟨y,extend y h ok⟩
      | some t =>
        rw [out] at next
        simp only [hd,out]
        obtain ⟨above,models,least⟩ := next
        refine ⟨fun i hi => above i (by simp [hi]),?_,fun y h ok => ?_⟩
        · intro q hq
          by_cases eq : q=r
          · subst q
            have mem : v ∈ t := by simpa using above v (by simp)
            simp [Rule.holds,hd,mem]
          · exact models q ((List.mem_erase_of_ne eq).mpr hq)
        · exact least _ (extend y h ok).1 (extend y h ok).2
termination_by rs.length
decreasing_by exact erase_shorter _ _ member


inductive Answer where
  | yes (ones : List Nat)
  | no
  | unknown
  deriving DecidableEq, Repr

def Valid (f : Formula) : Answer → Prop
  | .yes xs => Model f xs.contains
  | .no => ¬∃ x, Model f x
  | .unknown => True

private def orientations : Clause → Formula
  | [] => []
  | a :: as => as.map (fun b => [a,b]) ++ orientations as

private def anchor? (vs : List Nat) (f : Formula) : Option (List Nat) :=
  if (f.mapM (compileRow (fun _ => false))).isSome then some []
  else if (f.mapM (compileRow vs.contains)).isSome then some vs
  else if f.any (fun c => c.length == 3 && f.any (fun d =>
    d.length == 3 && c.all (fun (v,s) => d.contains (v,!s)))) then none
  else
    let req := f.flatMap orientations
    if !Signature.hasOrientation vs req then none else
      let choose := fun (acc : Formula × List Nat) v =>
        if Signature.hasOrientation vs ([(v,false)] :: acc.1) then ([(v,false)] :: acc.1,acc.2)
        else ([(v,true)] :: acc.1,v :: acc.2)
      some ((vs.foldl choose (req,[])).2)

private def checked (f : Formula) (xs : List Nat) : Answer :=
  if f.all (evalClause xs.contains) then .yes xs else .unknown

private theorem checked_valid (f : Formula) (xs : List Nat) : Valid f (checked f xs) := by
  unfold checked; split <;> simp_all [Valid,Model]

def horn (f : Formula) : Answer :=
  let ns := variables f
  match anchor? ns f with
  | none => .unknown
  | some anchor =>
    match f.mapM (compileRow anchor.contains) with
    | none => .unknown
    | some rs =>
      match saturate [] rs with
      | none => .no
      | some raised => checked f (ns.filter fun v => anchor.contains v ^^ raised.contains v)

theorem horn_valid (f : Formula) : Valid f (horn f) := by
  dsimp only [horn]
  split
  · trivial
  · next anchor _ =>
    split
    · trivial
    · next rs parsed =>
      split
      · next empty =>
        rintro ⟨x,hx⟩
        let y := fun v => anchor.contains v ^^ x v
        have eq : (fun v => anchor.contains v ^^ y v) = x := by funext v; simp [y]
        have good := (compile_readback anchor.contains y f rs parsed).mp (eq ▸ hx)
        have stop := saturate_spec [] rs
        rw [empty] at stop
        exact stop ⟨y,by simp [Above],good⟩
      · exact checked_valid _ _

private def patterns : List Nat → List (List Nat)
  | [] => [[]]
  | a :: as => let p := patterns as; p ++ p.map (a :: ·)

private theorem pattern_complete (ns : List Nat) (x : Assignment) :
    ns.filter x ∈ patterns ns := by
  induction ns with
  | nil => simp [patterns]
  | cons a as ih => cases h : x a <;> simp [patterns,h,ih]

private def writeBit (x : Assignment) (v : Nat) (b : Bool) : Assignment :=
  fun i => if i=v then b else x i

private theorem depends_on_vars (f : Formula) (x y : Assignment)
    (eq : ∀ v ∈ variables f, x v = y v) : f.all (evalClause x) = f.all (evalClause y) := by
  apply Bool.eq_iff_iff.mpr
  have move (a b : Assignment) (same : ∀ v ∈ variables f, a v = b v) (h : Model f a) : Model f b := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨l,hl,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp h c hc)
    have mem : l.1 ∈ variables f := by
      simp only [variables,List.mem_eraseDups,List.mem_flatMap,List.mem_map]
      exact ⟨c,hc,l,hl,rfl⟩
    exact List.any_eq_true.mpr ⟨l,hl,by change (b l.1 == l.2) = true; rw [← same _ mem]; exact hit⟩
  exact ⟨move _ _ eq,move _ _ (fun v hv => (eq v hv).symm)⟩

structure Wire where
  out : Nat
  rows : Formula
  deriving Repr

def Wire.value (w : Wire) (x : Assignment) : Bool :=
  w.rows.all (evalClause (writeBit x w.out true))

def singleValued (w : Wire) : Bool :=
  let ns := (variables w.rows).filter (· != w.out)
  if ns.length > 2 then false else (patterns ns).all fun ones =>
    w.rows.all (evalClause (writeBit ones.contains w.out false)) != w.value ones.contains

/-- The bounded raw truth table certifies the unique Boolean output for every input. -/
theorem wire_graph (w : Wire) (ok : singleValued w = true) (x : Assignment) :
    Model w.rows x ↔ x w.out = w.value x := by
  let ns := (variables w.rows).filter (· != w.out)
  let pins := ns.filter x
  have tests := ok
  dsimp only [singleValued] at tests
  split at tests
  · contradiction
  rename_i small
  have unique := List.all_eq_true.mp tests pins (pattern_complete ns x)
  have eq (b : Bool) : w.rows.all (evalClause (writeBit pins.contains w.out b)) =
      w.rows.all (evalClause (writeBit x w.out b)) := by
    apply depends_on_vars
    intro v hv
    by_cases isOut : v=w.out
    · simp [writeBit,isOut]
    · have inside : v ∈ ns := by simp [ns,hv,isOut]
      cases hx : x v <;> simp [writeBit,isOut,pins,inside,hx]
  change (w.rows.all (evalClause (writeBit pins.contains w.out false)) !=
    w.rows.all (evalClause (writeBit pins.contains w.out true))) = true at unique
  rw [eq false,eq true] at unique
  have back : writeBit x w.out (x w.out) = x := by
    funext i; by_cases h : i=w.out <;> simp [writeBit,h]
  unfold Model Wire.value
  cases bit : x w.out with
  | false =>
    rw [bit] at back
    rw [back] at unique
    cases a : w.rows.all (evalClause x) <;> cases b : w.rows.all (evalClause (writeBit x w.out true)) <;> simp_all
  | true => rw [bit] at back; rw [back]; exact eq_comm

private def mentions (v : Nat) (c : Clause) : Bool := (c.map Prod.fst).contains v

def bucket (f : Formula) (v : Nat) : Wire := ⟨v,f.filter (mentions v)⟩
def rest (f : Formula) (v : Nat) : Formula := f.filter (fun c => !(mentions v c))

private theorem split_model (f : Formula) (v : Nat) (x : Assignment) :
    Model f x ↔ Model (bucket f v).rows x ∧ Model (rest f v) x := by
  simp only [Model,bucket,rest,List.all_eq_true,List.forall_mem_filter]
  constructor
  · intro h; exact ⟨fun c hc _ => h c hc,fun c hc _ => h c hc⟩
  · rintro ⟨h,k⟩ c hc
    cases hit : mentions v c with
    | true => exact h c hc hit
    | false => exact k c hc (by simp [hit])

private theorem rest_unchanged (f : Formula) (v : Nat) (x : Assignment) (b : Bool) :
    (rest f v).all (evalClause (writeBit x v b)) = (rest f v).all (evalClause x) := by
  apply depends_on_vars
  intro u hu
  simp only [variables,List.mem_eraseDups,List.mem_flatMap,List.mem_map] at hu
  obtain ⟨c,hc,l,hl,rfl⟩ := hu
  have absent := (List.mem_filter.mp hc).2
  have ne : l.1 ≠ v := by
    rintro rfl
    have seen : l.1 ∈ c.map Prod.fst := List.mem_map.mpr ⟨l,hl,rfl⟩
    simp [mentions,seen] at absent
  simp [writeBit,ne]

/-- Contract the wire without changing any requested original pin. -/
theorem contract_readback (f : Formula) (v : Nat) (p : List Literal)
    (free : v ∉ p.map Prod.fst) (ok : singleValued (bucket f v) = true) :
    Signature.Extends f p ↔ Signature.Extends (rest f v) p := by
  constructor
  · rintro ⟨x,h,hp⟩
    exact ⟨x,((split_model _ _ _).mp h).2,hp⟩
  · rintro ⟨x,h,hp⟩
    let w := bucket f v
    let z := writeBit x v (w.value x)
    have eq : writeBit z v true = writeBit x v true := by
      funext i; by_cases hi : i=v <;> simp [writeBit,z,hi]
    have determined : Model w.rows z := (wire_graph w ok z).mpr (by
      change (if v=v then w.value x else x v) = w.rows.all (evalClause (writeBit z v true))
      rw [eq]; simp [Wire.value,w,bucket])
    refine ⟨z,(split_model _ _ _).mpr ⟨determined,?_⟩,?_⟩
    · change (rest f v).all (evalClause (writeBit x v _)) = true
      rw [rest_unchanged]; exact h
    · intro l hl
      have ne : l.1 ≠ v := fun eq => free (eq ▸ List.mem_map.mpr ⟨l,hl,rfl⟩)
      simpa only [z,writeBit,ne,ite_false] using hp l hl


private def restore (w : Wire) (ones : List Nat) : List Nat :=
  if w.value ones.contains then w.out :: ones else ones.filter (· != w.out)

private def contractSolve : List Nat → Formula → Answer
  | [], f => horn f
  | v::vs, f =>
    let w := bucket f v
    if !w.rows.isEmpty && singleValued w then
      match contractSolve vs (rest f v) with
      | .yes xs => checked f (restore w xs)
      | .no => .no
      | .unknown => .unknown
    else contractSolve vs f

private theorem contract_valid (ns : List Nat) (f : Formula) : Valid f (contractSolve ns f) := by
  induction ns generalizing f with
  | nil => exact horn_valid f
  | cons v vs ih =>
    simp only [contractSolve]
    split
    · cases h : contractSolve vs (rest f v) with
      | unknown => trivial
      | yes xs => exact checked_valid _ _
      | no =>
        have bad := ih (rest f v)
        rw [h] at bad
        rintro ⟨x,hx⟩
        exact bad ⟨x,((split_model _ _ _).mp hx).2⟩
    · exact ih f

/-- Costs use raw names only through comparisons. High-numbered output wires are
contracted first; each positive answer is a model on the original wire names. -/
def solve (f : Formula) : Answer :=
  if f.any (fun c => decide (3 < c.length)) then .unknown else
    match contractSolve ((variables f).mergeSort (· ≥ ·)) (normalize f) with
    | .yes xs => checked f xs
    | .no => .no
    | .unknown => .unknown

theorem solve_valid (f : Formula) : Valid f (solve f) := by
  unfold solve
  split
  · trivial
  · split
    · exact checked_valid _ _
    · next stopped =>
      have bad := contract_valid ((variables f).mergeSort (· ≥ ·)) (normalize f)
      rw [stopped] at bad
      rintro ⟨x,hx⟩
      exact bad ⟨x,(normalize_models f x).trans hx⟩
    · trivial

private def bit : Answer → Option Bool
  | .yes _ => some true
  | .no => some false
  | .unknown => none

private theorem bit_readback (f : Formula) (h : bit (solve f) = some b) :
    b = true ↔ ∃ x, Model f x := by
  have good := solve_valid f
  cases ans : solve f with
  | unknown => simp [ans,bit] at h
  | yes xs =>
    simp [ans,bit] at h
    subst b
    rw [ans] at good
    exact ⟨fun _ => ⟨xs.contains,good⟩,fun _ => rfl⟩
  | no =>
    simp [ans,bit] at h
    subst b
    rw [ans] at good
    exact ⟨Bool.noConfusion,fun ex => False.elim (good ex)⟩

private def onCell (h : Formula) (ns : List Nat) : Option Bool :=
    match Guard.decodeCell? h with
    | some g => bit (solve g)
    | none =>
      match ns with
      | [] => bit (solve (Signature.pinFormula h Guard.cell))
      | v::vs =>
        if !(Guard.cell.map Prod.fst).contains v && !(bucket h v).rows.isEmpty && singleValued (bucket h v) then
          onCell (rest h v) vs
        else onCell h vs
termination_by structural ns

private theorem pinned_sat (f : Formula) (p : List Literal) :
    (∃ x, Model (Signature.pinFormula f p) x) ↔ Signature.Extends f p := by
  constructor
  · rintro ⟨x,h⟩
    simp only [Model,Signature.pinFormula,List.all_append,Bool.and_eq_true] at h
    refine ⟨x,h.1,fun l hl => ?_⟩
    have val := List.all_eq_true.mp h.2 [l] (List.mem_map.mpr ⟨l,hl,rfl⟩)
    simpa [evalClause] using val
  · rintro ⟨x,h,hp⟩
    refine ⟨x,?_⟩
    simp only [Model,Signature.pinFormula,List.all_append,Bool.and_eq_true]
    refine ⟨h,List.all_eq_true.mpr ?_⟩
    intro c hc
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hc
    simp [evalClause,hp l hl]

private theorem cell_go_valid (vs : List Nat) (f : Formula) (got : onCell f vs = some b) :
    b = true ↔ Signature.Extends f Guard.cell := by
  induction vs generalizing f with
  | nil =>
    rw [onCell] at got
    cases dec : Guard.decodeCell? f with
    | some g => exact (bit_readback g (by simpa only [dec] using got)).trans (Guard.decode_cell_readback dec).symm
    | none => exact (bit_readback _ (by simpa only [dec] using got)).trans (pinned_sat _ _)
  | cons v vs ih =>
    rw [onCell] at got
    cases dec : Guard.decodeCell? f with
    | some g => exact (bit_readback g (by simpa only [dec] using got)).trans (Guard.decode_cell_readback dec).symm
    | none =>
      simp only [dec] at got
      split at got
      · next ok =>
        have free : v ∉ Guard.cell.map Prod.fst := by
          simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
        have checkedWire := (Bool.and_eq_true_iff.mp ok).2
        exact (ih _ got).trans (contract_readback _ _ _ free checkedWire).symm
      · exact ih _ got

def cell? (h : Formula) : Option Bool := onCell h ((variables h).mergeSort (· ≥ ·))

theorem cell_readback (h : Formula) (got : cell? h = some b) :
    b = true ↔ Signature.Extends h Guard.cell := cell_go_valid _ _ got

/-- Try verified wire contraction and Horn inference before the previous separator algorithm. -/
def solveCell (cap : Option Nat) (h : Formula) : Option Bool :=
  (cell? h).orElse fun _ => AffineJoin.solveCell cap h

def clockCell (e : Nat) (h : Formula) : Option Bool :=
  solveCell (some ((encodedLength h + 2)^e)) h


private def switch (a b c d : Bool) : Nat → Bool
  | 0 => a | 1 => b | 2 => c | _ => d

private def openState (a b c d : Bool) (v : Nat) : Bool :=
  match v % 4 with
  | 0 => false
  | 1 => switch a b c d (v/4)
  | 2 => true
  | _ => match (v/4)%5 with
         | 0 => !a | 1 => !(a || b) | 2 => !(a || b || c) | _ => false

/-- Every nonzero switch word has an explicit raw parent model for every source. -/
theorem open_parent (rs : List Guard.SourceRow) (r : Nat) (a b c d : Bool)
    (live : (a || b || c || d) = true) :
    Model (Guard.parent rs r) (openState a b c d) ∧
      ∀ j, openState a b c d (Guard.flag j) = switch a b c d j := by
  have fl (j) : openState a b c d (Guard.flag j) = switch a b c d j := by
    have div : (4*j+1)/4=j := by omega
    simp [openState,Guard.flag,Nat.mul_add_mod_self_left,div]
  have pd (j) : openState a b c d (Guard.pad j) = true := by
    simp [openState,Guard.pad,Nat.mul_add_mod_self_left]
  have tmp (i j : Nat) (hj : j<5) : openState a b c d (Guard.helper i j) =
      (match j with | 0 => !a | 1 => !(a || b) | 2 => !(a || b || c) | _ => false) := by
    have r4 : (4*(5*i+j)+3)%4=3 := by omega
    have q4 : (4*(5*i+j)+3)/4=5*i+j := by omega
    have r5 : (5*i+j)%5=j := by omega
    simp only [openState,Guard.helper,r4,q4,r5]
    cases j with | zero => rfl | succ j =>
      cases j with | zero => rfl | succ j => cases j <;> rfl
  refine ⟨?_,fl⟩
  simp only [Model,Guard.parent,List.all_append,Bool.and_eq_true]
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp [List.all_map,evalClause,pd]
  · apply List.all_eq_true.mpr
    intro cl mem
    obtain ⟨⟨row,i⟩,_,block⟩ := List.mem_flatMap.mp mem
    have whole : Model (Guard.block i row) (openState a b c d) := by
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp_all [Model,Guard.block,evalClause,switch,
          tmp i 0 (by decide),tmp i 1 (by decide),tmp i 2 (by decide),tmp i 3 (by decide),tmp i 4 (by decide)]
    exact List.all_eq_true.mp whole cl block
  · simp [List.all_map,evalClause,pd]

theorem parent_pairs (rs : List Guard.SourceRow) (r j : Nat) (port : j ∈ [1,2,3]) :
    PairFull (Guard.parent rs r) (Guard.flag 0) (Guard.flag j) := by
  intro u v
  simp only [List.mem_cons,List.not_mem_nil,or_false] at port
  rcases port with rfl | rfl | rfl
  · obtain ⟨model,fl⟩ := open_parent rs r u v true true (by simp)
    exact ⟨_,model,fl 0,fl 1⟩
  · obtain ⟨model,fl⟩ := open_parent rs r u true v true (by simp)
    exact ⟨_,model,fl 0,fl 2⟩
  · obtain ⟨model,fl⟩ := open_parent rs r u true true v (by simp)
    exact ⟨_,model,fl 0,fl 3⟩

private def implication (x y pad : Nat) : Formula :=
  [[(x,false),(y,true),(pad,false)],[(x,false),(y,true),(pad,true)]]

private def wireCopy (x y p q : Nat) : Formula := implication x y p ++ implication y x q

private theorem copy_readback (x y p q : Nat) (z : Assignment) :
    Model (wireCopy x y p q) z ↔ z x = z y := by
  cases hx : z x <;> cases hy : z y <;> cases hp : z p <;> cases hq : z q <;>
    simp [Model,wireCopy,implication,evalClause,hx,hy,hp,hq]

private def slot (r : Guard.SourceRow) : Nat → Literal
  | 0 => r.a | 1 => r.b | _ => r.c

private def copyVar (i j : Nat) := 4*(3*i+j)+1

private def separate (r : Guard.SourceRow) (i : Nat) : Formula :=
  let js := [0,1,2]
  [(js.map fun j => (copyVar i j,(slot r j).2))] ++ js.flatMap (fun j =>
    wireCopy (4*(slot r j).1) (copyVar i j) (4*(3*i+j)+2) (4*(3*i+j)+3))

/-- Every original occurrence gets a separate variable. The two directions of a
copy equality use different padding bits and hence different ternary scopes. -/
def shield (f : Formula) : Formula :=
  (Guard.rowsOf f).zipIdx.flatMap fun (r,i) => separate r i

private theorem row_restrict (r : Guard.SourceRow) (i : Nat) (z : Assignment)
    (ok : Model (separate r i) z) : evalClause (fun v => z (4*v)) (Guard.clause r) = true := by
  simp only [Model,separate,List.all_append,Bool.and_eq_true,List.all_cons,
    List.all_nil,Bool.and_true,List.all_flatMap] at ok
  have eqs (j : Nat) (hj : j ∈ [0,1,2]) : z (4*(slot r j).1) = z (copyVar i j) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact (copy_readback _ _ _ _ _).mp ok.2.1
    · exact (copy_readback _ _ _ _ _).mp ok.2.2.1
    · exact (copy_readback _ _ _ _ _).mp ok.2.2.2
  have a := eqs 0 (by decide)
  have b := eqs 1 (by decide)
  have c := eqs 2 (by decide)
  simp only [slot] at a b c
  simpa [evalClause,Guard.clause,slot,a,b,c] using ok.1

private def extendCopies (rs : List Guard.SourceRow) (x : Assignment) (v : Nat) : Bool :=
  match v%4 with
  | 0 => x (v/4)
  | 1 => match rs[(v/4)/3]? with
         | some r => x (slot r ((v/4)%3)).1
         | none => false
  | _ => false

private theorem row_extend (rs : List Guard.SourceRow) (r : Guard.SourceRow) (i : Nat)
    (atRow : rs[i]? = some r) (x : Assignment) (ok : evalClause x (Guard.clause r) = true) :
    Model (separate r i) (extendCopies rs x) := by
  have cp (j : Nat) (hj : j<3) : extendCopies rs x (copyVar i j) = x (slot r j).1 := by
    have div : (4*(3*i+j)+1)/4=3*i+j := by omega
    have rem : (4*(3*i+j)+1)%4=1 := by omega
    have div3 : (3*i+j)/3=i := by omega
    have rem3 : (3*i+j)%3=j := by omega
    simp only [extendCopies,copyVar,rem,div,rem3,div3,atRow]
  have orig (v) : extendCopies rs x (4*v) = x v := by simp [extendCopies]
  simp only [Model,separate,List.all_append,Bool.and_eq_true,List.all_cons,
    List.all_nil,Bool.and_true,List.all_flatMap]
  constructor
  · simpa [evalClause,slot,cp 0 (by decide),cp 1 (by decide),cp 2 (by decide),Guard.clause] using ok
  · exact ⟨(copy_readback _ _ _ _ _).mpr ((orig _).trans (cp 0 (by decide)).symm),
      (copy_readback _ _ _ _ _).mpr ((orig _).trans (cp 1 (by decide)).symm),
      (copy_readback _ _ _ _ _).mpr ((orig _).trans (cp 2 (by decide)).symm)⟩

theorem shield_readback (f : Formula) (arity : ∀ c ∈ f, c.length ≤ 3) :
    (∃ z, Model (shield f) z) ↔ ∃ x, Model f x := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨fun v => z (4*v),?_⟩
    unfold Model
    rw [← Guard.rows_readback f arity]
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    have seen : r ∈ (Guard.rowsOf f).zipIdx.map Prod.fst := by simpa using hr
    obtain ⟨⟨r',i⟩,hi,e⟩ := List.mem_map.mp seen
    change r'=r at e
    subst r'
    exact row_restrict _ i _ (List.all_eq_true.mpr fun cl hcl =>
      List.all_eq_true.mp h cl (List.mem_flatMap.mpr ⟨_,hi,hcl⟩))
  · rintro ⟨x,hx⟩
    refine ⟨extendCopies (Guard.rowsOf f) x,List.all_eq_true.mpr ?_⟩
    intro c hc
    obtain ⟨⟨r,i⟩,hi,hcl⟩ := List.mem_flatMap.mp hc
    have idx := List.mem_zipIdx' hi
    have atRow : (Guard.rowsOf f)[i]? = some r := by rw [List.getElem?_eq_getElem idx.1, ← idx.2]
    have rr : r ∈ Guard.rowsOf f := List.mem_of_getElem? atRow
    have ok := List.all_eq_true.mp ((Guard.rows_readback f arity x).trans hx)
      (Guard.clause r) (List.mem_map.mpr ⟨r,rr,rfl⟩)
    exact List.all_eq_true.mp (row_extend _ _ _ atRow x ok) c hcl


def decorate (f : Formula) (gs : List Gate) := f ++ gs.flatMap Gate.rows

def FreshCircuit (p : List Literal) (f : Formula) : List Gate → Prop
  | [] => True
  | g::gs => Fresh g f p ∧ FreshCircuit p (f ++ g.rows) gs

theorem circuit_readback (gs : List Gate) (p : List Literal) (f : Formula)
    (ok : FreshCircuit p f gs) : Signature.Extends (decorate f gs) p ↔ Signature.Extends f p := by
  induction gs generalizing f with
  | nil => simp [decorate]
  | cons g gs ih =>
    have same : decorate f (g::gs) = decorate (f ++ g.rows) gs := by simp [decorate,List.append_assoc]
    exact same ▸ (ih _ ok.2).trans (gate_readback _ ok.1)

/-- A polynomial-size family whose explicit separator table was large at every order. -/
def denseTriples (t : Nat) : Formula :=
  (List.range t).flatMap fun i => (List.range t).flatMap fun j => (List.range t).map fun k =>
    let neg := (i+j+k)%3
    [(i,neg != 0),(t+j,neg != 1),(2*t+k,neg != 2)]

private def reindex (m : Nat → Nat) (f : Formula) : Formula :=
  f.map fun row => row.map fun (v,b) => (m v,b)

private theorem reindex_eval (m : Nat → Nat) (f : Formula) (z : Assignment) :
    (reindex m f).all (evalClause z) = f.all (evalClause (fun v => z (m v))) := by
  simp [reindex,List.all_map,evalClause,List.any_map,Function.comp_def]
  rfl

private def mixedBlock : Formula :=
  [[(1,true),(4,true),(7,true)],[(1,false),(4,false),(7,false)]]

/-- The three components use separate residue classes. Source scopes have no
nontrivial local affine law, and the mixed triple admits no Horn orientation. -/
def residualSource (t : Nat) (f : Formula) : Formula :=
  reindex (fun v => 3*v) (denseTriples t) ++ mixedBlock ++ reindex (fun v => 3*v+2) (shield f)

theorem residual_source_readback (f : Formula) (arity : ∀ c ∈ f, c.length ≤ 3) (t : Nat) :
    (∃ z, Model (residualSource t f) z) ↔ ∃ x, Model f x := by
  rw [← shield_readback f arity]
  constructor
  · rintro ⟨z,h⟩
    simp only [Model,residualSource,List.all_append,Bool.and_eq_true,reindex_eval] at h
    exact ⟨_,h.2⟩
  · rintro ⟨x,hx⟩
    let z : Assignment := fun v => if v%3=0 then true else if v%3=2 then x (v/3) else v == 1
    have left : (fun v => z (3*v)) = fun _ => true := by funext v; simp [z]
    have right : (fun v => z (3*v+2)) = x := by
      funext v
      have q : (3*v+2)/3=v := by omega
      have r : (3*v+2)%3=2 := by omega
      simp [z,r,q]
    refine ⟨z,?_⟩
    simp only [Model,residualSource,List.all_append,Bool.and_eq_true,reindex_eval,left,right]
    refine ⟨⟨?_,by rfl⟩,hx⟩
    apply List.all_eq_true.mpr
    intro c hc
    simp only [denseTriples,List.mem_flatMap,List.mem_map] at hc
    obtain ⟨i,_,j,_,k,_,rfl⟩ := hc
    simp [evalClause]
    omega

end GAlgebra.SatReadback.GateRepair
