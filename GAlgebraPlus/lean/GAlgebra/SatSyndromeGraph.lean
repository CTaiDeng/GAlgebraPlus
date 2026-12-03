import GAlgebra.SatSyndromeRepair
import GAlgebra.SatCubicLift

namespace GAlgebra.SatReadback.Syndrome

open AffineJoin

structure Graph where
  size : Nat
  edges : List (Nat × Nat)

def Proper (g : Graph) (c : Nat → Digit) := ∀ e ∈ g.edges, c e.1 ≠ c e.2


/-- Mycielski's graph, with the clones in the second range and the apex last. -/
def raiseGraph (g : Graph) : Graph :=
  let n := g.size
  ⟨2*n+1, g.edges ++ g.edges.map (fun (a,b) => (n+a,b)) ++
    g.edges.map (fun (a,b) => (a,n+b)) ++ (List.range n).map (fun v => (2*n,n+v))⟩

private def Uses (g : Graph) (k : Nat) := ∀ c, Proper g c →
  ∃ colors : List Digit, colors.length=k ∧ colors.Nodup ∧ ∀ a ∈ colors, ∃ v<g.size, c v=a

private theorem raises (g : Graph) (k : Nat) (prev : Uses g k) : Uses (raiseGraph g) (k+1) := by
  intro c good
  let n := g.size
  let top := c (2*n)
  let color := fun v => if c v = top then c (n+v) else c v
  have old (a b : Nat) (e : (a,b) ∈ g.edges) : c a ≠ c b := good (a,b) (by simp [raiseGraph,e])
  have first (a b : Nat) (e : (a,b) ∈ g.edges) : c (n+a) ≠ c b := by
    apply good (n+a,b)
    simp only [raiseGraph,List.mem_append,List.mem_map,List.mem_range]
    exact Or.inl (Or.inl (Or.inr ⟨(a,b),e,rfl⟩))
  have second (a b : Nat) (e : (a,b) ∈ g.edges) : c a ≠ c (n+b) := by
    apply good (a,n+b)
    simp only [raiseGraph,List.mem_append,List.mem_map,List.mem_range]
    exact Or.inl (Or.inr ⟨(a,b),e,rfl⟩)
  have apex (v : Nat) (h : v<n) : top ≠ c (n+v) := by
    apply good (2*n,n+v)
    simp only [raiseGraph,List.mem_append,List.mem_map,List.mem_range]
    exact Or.inr ⟨v,h,rfl⟩
  have proper : Proper g color := by
    rintro ⟨a,b⟩ e
    change color a ≠ color b
    by_cases ha : c a=top <;> by_cases hb : c b=top
    · exact False.elim (old a b e (ha.trans hb.symm))
    · simpa [color,ha,hb] using first a b e
    · simpa [color,ha,hb] using second a b e
    · simpa [color,ha,hb] using old a b e
  obtain ⟨cs,length,distinct,seen⟩ := prev color proper
  have avoid : top ∉ cs := by
    intro member
    obtain ⟨v,h,e⟩ := seen top member
    by_cases same : c v=top
    · exact apex v h (by simpa [color,same] using e.symm)
    · simp [color,same] at e
  refine ⟨top::cs,by simp [length], List.nodup_cons.mpr ⟨avoid,distinct⟩,?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨2*n,by change 2*n < 2*n+1; omega,rfl⟩
  · obtain ⟨v,hv,e⟩ := seen a ha
    by_cases eq : c v=top
    · exact ⟨n+v,by change n+v<2*n+1; change v<n at hv; omega,by simpa [color,eq] using e⟩
    · exact ⟨v,by change v<2*n+1; change v<n at hv; omega,by simpa [color,eq] using e⟩

private def k2 : Graph := ⟨2,[(0,1)]⟩

private theorem uses_two : Uses k2 2 := by
  intro c ok
  refine ⟨[c 0,c 1],rfl,?_,?_⟩
  · have ne := ok (0,1) (by decide)
    simpa using ne
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,(List.mem_singleton.mp h).symm⟩


def graph23 : Graph := raiseGraph (raiseGraph (raiseGraph k2))

theorem graph23_refuted (c : Nat → Digit) : ¬Proper graph23 c := by
  intro proper
  have a := raises k2 2 uses_two
  have b := raises (raiseGraph k2) 3 a
  have d := raises (raiseGraph (raiseGraph k2)) 4 b
  obtain ⟨cs,h,nd,_⟩ := d c proper
  let colors : List Digit := [(false,false),(false,true),(true,false),(true,true)]
  have sub : cs ⊆ colors := by
    rintro ⟨u,v⟩ _
    cases u <;> cases v <;> decide
  have cap := nd.length_le_of_subset sub
  change cs.length ≤ 4 at cap
  omega

structure Port where
  graph : Graph
  s : Nat
  t : Nat
  coloring : Nat → Digit
  accepts : Proper graph coloring
  equal : ∀ c, Proper graph c → c s = c t

def port23 : Port where
  graph := ⟨graph23.size,graph23.edges.filter (· != (0,1))⟩
  s := 0
  t := 1
  coloring v := ((3111948 : Nat).testBit v,(2070547 : Nat).testBit v)
  accepts := by
    have verified : (graph23.edges.filter (· != (0,1))).all (fun e =>
        ((3111948 : Nat).testBit e.1,(2070547 : Nat).testBit e.1) !=
        ((3111948 : Nat).testBit e.2,(2070547 : Nat).testBit e.2)) = true := by decide
    intro e he
    simpa using List.all_eq_true.mp verified e he
  equal := by
    intro c ok
    apply Classical.byContradiction
    intro ne
    apply graph23_refuted c
    intro e he
    by_cases eq : e=(0,1)
    · simpa [eq] using ne
    · exact ok e (List.mem_filter.mpr ⟨he,by simp [eq]⟩)

def Fits (g : Port) (p : Digit) (c : Nat → Digit) :=
  Proper g.graph c ∧ nonzero (addDigit p (addDigit (c g.s) (c g.t)))=true

theorem port_readback (g : Port) (p : Digit) :
    (∃ c, Fits g p c) ↔ nonzero p=true := by
  have read (c : Nat → Digit) (good : Proper g.graph c) :
      nonzero (addDigit p (addDigit (c g.s) (c g.t)))=nonzero p := by
    rw [g.equal c good]
    simp [addDigit,nonzero]
  exact ⟨fun ⟨c,h,z⟩ => (read c h).symm.trans z,
    fun ok => ⟨g.coloring,g.accepts,(read _ g.accepts).trans ok⟩⟩

/-- Every original pair has three independent copies of the same shifted-edge test. -/
theorem graph_product (g : Port) {n : Nat} (x : Bits n) (ps : List PairForm) :
    (∃ cc : Fin ps.length → Fin 3 → Nat → Digit, ∀ j i, Fits g (readPair x ps[j]) (cc j i)) ↔
      ps.all (liveForm x)=true := by
  constructor
  · rintro ⟨cc,h⟩
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
    exact (port_readback g _).mp ⟨_,h ⟨i,hi⟩ 0⟩
  · intro h
    refine ⟨fun _ _ => g.coloring,fun j _ => ⟨g.accepts,?_⟩⟩
    change nonzero (addDigit (readPair x ps[j]) (addDigit (g.coloring g.s) (g.coloring g.t)))=true
    rw [g.equal g.coloring g.accepts]
    simpa [addDigit,nonzero,readPair,liveForm] using List.all_eq_true.mp h ps[j] (List.getElem_mem ..)

/-- Two new coordinates per vertex, densely indexed after the source coordinates. -/
private def vertex (base v : Nat) : PairForm :=
  ((2^(base+2*v),false),(2^(base+2*v+1),false))

private def edgeForms (base : Nat) (e : Nat × Nat) : PairForm :=
  pairPlus (vertex base e.1) (vertex base e.2)

def graphForms (g : Port) (base : Nat) (p : PairForm) : List PairForm :=
  g.graph.edges.map (edgeForms base) ++ [pairPlus p (edgeForms base (g.s,g.t))]

theorem graph_forms_read {n : Nat} (x : Bits n) (g : Port) (base : Nat) (p : PairForm) :
    (graphForms g base p).all (liveForm x)=true ↔
      Fits g (readPair x p) (fun v => readPair x (vertex base v)) := by
  have nz (a b : Digit) : nonzero (addDigit a b)=true ↔ a≠b := by
    obtain ⟨a₁,a₂⟩ := a; obtain ⟨b₁,b₂⟩ := b
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide
  have edge (e : Nat × Nat) : liveForm x (edgeForms base e)=true ↔
      readPair x (vertex base e.1)≠readPair x (vertex base e.2) := by
    change nonzero (readPair x (pairPlus _ _))=true ↔ _
    rw [add_read,nz]
  have marked : liveForm x (pairPlus p (edgeForms base (g.s,g.t))) =
      nonzero (addDigit (readPair x p) (addDigit (readPair x (vertex base g.s)) (readPair x (vertex base g.t)))) := by
    change nonzero (readPair x (pairPlus _ (pairPlus _ _)))=_
    rw [add_read,add_read]
  simp only [graphForms,List.all_append,Bool.and_eq_true,List.all_map,List.all_cons,List.all_nil,
    Bool.and_true,List.all_eq_true,Function.comp_apply,edge,marked,Fits,Proper]

def hide (g : Port) (n : Nat) (ps : List PairForm) : List PairForm :=
  ps.zipIdx.flatMap fun (p,i) => (List.range 3).flatMap fun j =>
    graphForms g (n+2*g.graph.size*(3*i+j)) p

/-- Give every occurring source name and each new auxiliary name three distinct raw occurrences. -/
def occurrenceBlock (v : Nat) : Formula :=
  let a : Literal := (4*v,true)
  let b : Literal := (4*v+1,true)
  let c : Literal := (4*v+2,true)
  let d : Literal := (4*v+3,true)
  [[a,b,c],[a,b,d],[a,c,d],[b,c,d]]

def boost (f : Formula) := f.map (List.map (fun (v,b) => (4*v,b))) ++
  (variables f).flatMap occurrenceBlock

theorem boost_readback (f : Formula) :
    (∃ y, ModelCode.Model (boost f) y) ↔ ∃ x, ModelCode.Model f x := by
  have raw (c : Clause) (y : Eikonal.Assignment) :
      evalClause y (c.map (fun (v,b) => (4*v,b))) = evalClause (fun v => y (4*v)) c := by
    simp [evalClause,Function.comp_def]
  constructor
  · rintro ⟨y,ok⟩
    refine ⟨fun v => y (4*v),List.all_eq_true.mpr ?_⟩
    intro c hc
    rw [← raw c y]
    exact List.all_eq_true.mp ok _ (List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
  · rintro ⟨x,ok⟩
    let y := fun i => if i%4=0 then x (i/4) else true
    have bit (v : Nat) : y (4*v)=x v := by simp [y]
    refine ⟨y,List.all_eq_true.mpr ?_⟩
    intro row hr
    rcases List.mem_append.mp hr with left | right
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp left
      rw [raw,show (fun v => y (4*v))=x from funext bit]
      exact List.all_eq_true.mp ok c hc
    · obtain ⟨v,_,member⟩ := List.mem_flatMap.mp right
      have all : (occurrenceBlock v).all (evalClause y) = true := by
        simp [occurrenceBlock,evalClause,y,Nat.add_mod]
      exact List.all_eq_true.mp all row member

theorem raw_image (f : Formula) (legal : Direction.Width3 f) :
    (∃ y, ModelCode.Model (boost (CubicLift.image f 0)) y) ↔ ∃ x, ModelCode.Model f x :=
  (boost_readback _).trans (CubicLift.original_readback f 0 legal)

end GAlgebra.SatReadback.Syndrome
