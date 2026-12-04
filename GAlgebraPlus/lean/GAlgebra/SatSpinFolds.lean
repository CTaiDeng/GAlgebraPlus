import GAlgebra.SatBalancedCuts

namespace GAlgebra.SatReadback.SpinFolds

abbrev Point := Int × Int

def absv (a : Int) := if a < 0 then -a else a
def least (j a b : Int) := j - absv (a+b)
abbrev good (j : Int) (p : Point) := least j p.1 p.2 ≤ least (-j) p.1 (-p.2)

def step (c : Point) (ps : List Point) : List Point :=
  (ps.map fun p => (p.1+c.1,p.2+c.2)) ++ (ps.map fun p => (p.1-c.1,p.2-c.2))

def fields : List Point → List Point
  | [] => [(0,0)]
  | c::cs => step c (fields cs)

def insert (p : Point) (ps : List Point) :=
  if ps.any (fun q => decide (q.1=p.1 ∧ q.2≤p.2)) then ps
  else p::ps.filter (fun q => decide (q.1≠p.1))

def compress (ps : List Point) := ps.foldr insert []

def envelope : List Point → List Point
  | [] => [(0,0)]
  | c::cs => compress (step c (envelope cs))

structure Lower (small full : List Point) : Prop where
  fromFull : ∀ p ∈ small, p ∈ full
  below : ∀ p ∈ full, ∃ q ∈ small, q.1=p.1 ∧ q.2≤p.2

private theorem insertion (p : Point) (ps : List Point) : Lower (insert p ps) (p::ps) := by
  unfold insert
  split
  next h =>
    obtain ⟨r,mem,eq,le⟩ : ∃ r ∈ ps, r.1=p.1 ∧ r.2≤p.2 := by simpa using h
    refine ⟨fun _ ha => List.mem_cons_of_mem _ ha, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | old
    · exact ⟨r,mem,eq,le⟩
    · exact ⟨q,old,rfl,Int.le_refl _⟩
  next h =>
    have absent : ∀ r ∈ ps, r.1=p.1 → ¬r.2≤p.2 := by simpa using h
    constructor
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | tail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_filter.mp tail).1
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | old
      · exact ⟨q,List.mem_cons_self,rfl,Int.le_refl _⟩
      · by_cases k : q.1=p.1
        · have lt := absent q old k
          exact ⟨p,List.mem_cons_self,k.symm,by omega⟩
        · exact ⟨q,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨old,by simpa using k⟩),rfl,Int.le_refl _⟩

private theorem compose {a b c : List Point} (h : Lower a b) (g : Lower b c) : Lower a c := by
  refine ⟨fun p hp => g.fromFull _ (h.fromFull _ hp),?_⟩
  intro x hx
  obtain ⟨y,hy,e,l⟩ := g.below _ hx
  obtain ⟨z,hz,e',l'⟩ := h.below _ hy
  exact ⟨z,hz,e'.trans e,Int.le_trans l' l⟩

private theorem canonical (ps : List Point) : Lower (compress ps) ps := by
  induction ps with
  | nil => exact ⟨by simp [compress],by simp⟩
  | cons p ps ih =>
    apply compose (insertion p (compress ps))
    constructor
    · intro q h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih.fromFull _ h)
    · intro q h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨q,List.mem_cons_self,rfl,Int.le_refl _⟩
      · obtain ⟨r,hr,e,l⟩ := ih.below _ h
        exact ⟨r,List.mem_cons_of_mem _ hr,e,l⟩

private theorem advance (c : Point) {a b : List Point} (h : Lower a b) : Lower (step c a) (step c b) := by
  constructor
  · intro x hx
    simp only [step,List.mem_append,List.mem_map] at hx ⊢
    rcases hx with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
    · exact Or.inl ⟨p,h.fromFull _ hp,rfl⟩
    · exact Or.inr ⟨p,h.fromFull _ hp,rfl⟩
  · intro x hx
    simp only [step,List.mem_append,List.mem_map] at hx ⊢
    rcases hx with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
    · obtain ⟨q,hq,e,l⟩ := h.below _ hp
      exact ⟨_,Or.inl ⟨q,hq,rfl⟩,by simp [e],by dsimp; omega⟩
    · obtain ⟨q,hq,e,l⟩ := h.below _ hp
      exact ⟨_,Or.inr ⟨q,hq,rfl⟩,by simp [e],by dsimp; omega⟩

theorem envelope_read (cs : List Point) : Lower (envelope cs) (fields cs) := by
  induction cs with
  | nil => exact ⟨fun _ h => h,fun p hp => ⟨p,hp,rfl,Int.le_refl _⟩⟩
  | cons c cs ih => exact compose (canonical _) (advance c ih)

private theorem symmetric (cs : List Point) (p : Point) (hp : p∈fields cs) :
    (-p.1,-p.2)∈fields cs := by
  induction cs generalizing p with
  | nil => simp [fields] at hp; simp [hp,fields]
  | cons c cs ih =>
    simp only [fields,step,List.mem_append,List.mem_map] at hp ⊢
    rcases hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · exact Or.inr ⟨_,ih _ hq,by apply Prod.ext <;> dsimp <;> omega⟩
    · exact Or.inl ⟨_,ih _ hq,by apply Prod.ext <;> dsimp <;> omega⟩

private theorem monotone (j a b c : Int) (ha : 0≤a) (hb : b≤c) (h : good j (a,b)) :
    good j (a,c) := by
  simp only [good,least,absv] at h ⊢
  split at h <;> split at h <;> split <;> split <;> omega

private theorem reverseSigns (j : Int) (p : Point) (h : good j (-p.1,-p.2)) : good j p := by
  simp only [good,least,absv] at h ⊢
  split at h <;> split at h <;> split <;> split <;> omega

def accepts (j : Int) (cs : List Point) :=
  (envelope cs).all fun p => decide (p.1<0 ∨ good j p)

theorem accepts_iff (j : Int) (cs : List Point) :
    accepts j cs=true ↔ ∀ p∈fields cs, good j p := by
  have lower := envelope_read cs
  constructor
  · intro h
    have tested : ∀ p∈envelope cs, p.1<0 ∨ good j p := by simpa [accepts] using h
    have side (p : Point) (hp : p∈fields cs) (nonneg : 0≤p.1) : good j p := by
      obtain ⟨q,hq,e,l⟩ := lower.below _ hp
      rcases tested q hq with no | yes
      · omega
      · have h' : good j (p.1,q.2) := by simpa only [←e] using yes
        exact monotone _ _ _ _ nonneg l h'
    intro p hp
    by_cases k : 0≤p.1
    · exact side _ hp k
    · exact reverseSigns _ _ (side _ (symmetric _ _ hp) (by dsimp; omega))
  · intro h
    exact List.all_eq_true.mpr fun p hp => decide_eq_true (Or.inr (h _ (lower.fromFull _ hp)))

def bitCost (j a b : Int) (u v : Bool) : Int :=
  (if u==v then j else -j) + (if u then a else -a) + (if v then b else -b)

theorem fibre_read (j a b : Int) : good j (a,b) ↔
    ∀ u v : Bool, ∃ z : Bool, bitCost j a b z z ≤ bitCost j a b u v := by
  simp only [good,least,absv,Bool.forall_bool,Bool.exists_bool,bitCost]
  simp <;> split <;> split <;> omega

theorem target_read (j a b t : Int) (h : good j (a,b)) :
    (∃ u v, bitCost j a b u v ≤ t) ↔ ∃ z, bitCost j a b z z ≤ t := by
  constructor
  · rintro ⟨u,v,ok⟩
    obtain ⟨z,hz⟩ := (fibre_read _ _ _).mp h u v
    exact ⟨z,Int.le_trans hz ok⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,z,hz⟩

theorem private_votes (k own other : Nat) (moved : 0<k) (yes : 10*k≤own) (no : other≤8*k) :
    0 < 2*((own:Int)-(other:Int)) := by omega

theorem indispensable {X : Type} (energy : X → Int) (keep : X → Prop) (s : X)
    (needed : ∀ x, x≠s → energy s < energy x)
    (repair : ∀ x, ∃ y, keep y ∧ energy y ≤ energy x) : keep s := by
  obtain ⟨y,h,le⟩ := repair s
  by_cases eq : y=s
  · exact eq ▸ h
  · have high := needed _ eq; omega

end GAlgebra.SatReadback.SpinFolds
