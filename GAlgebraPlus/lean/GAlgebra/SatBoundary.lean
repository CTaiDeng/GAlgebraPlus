import GAlgebra.SatCutObstruction

namespace GAlgebra.SatReadback.Boundary

open Eikonal

abbrev HasModel := CutEnergy.HasModel

def word (x : Assignment) (vs : List Nat) : List Literal := vs.map fun v => (v,x v)

def words : List Nat → List (List Literal)
  | [] => [[]]
  | v::vs =>
    let rest := words vs
    rest.map ((v,false)::·) ++ rest.map ((v,true)::·)

def forbid (ls : List Literal) : Clause := ls.map fun (v,b) => (v,!b)

def pinned (f : Formula) (ls : List Literal) : Formula := f ++ ls.map (fun l => [l])

def table (vs : List Nat) (read : List Literal → Bool) : Formula :=
  ((words vs).filter (fun w => !read w)).map forbid

private theorem word_mem (x : Assignment) (vs : List Nat) : word x vs ∈ words vs := by
  induction vs with
  | nil => simp [word,words]
  | cons v vs ih =>
    cases h : x v <;> simp [word,words,h,word] at * <;> simp_all

private theorem word_names (vs : List Nat) (w : List Literal) (hw : w ∈ words vs) :
    w.map Prod.fst=vs := by
  induction vs generalizing w with
  | nil => simpa [words] using congrArg (List.map Prod.fst) (by simpa [words] using hw : w=[])
  | cons v vs ih =>
    simp only [words,List.mem_append,List.mem_map] at hw
    rcases hw with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩ <;> simp [ih _ hu]

private theorem word_eq (x : Assignment) (w : List Literal) (h : ∀ l∈w, x l.1=l.2) :
    word x (w.map Prod.fst)=w := by
  induction w with
  | nil => rfl
  | cons l ls ih =>
    have head := h l (by simp)
    have tail := ih (fun a ha => h a (by simp [ha]))
    change (l.1,x l.1) :: word x (ls.map Prod.fst) = l :: ls
    rw [tail,head]

private theorem false_forbid (x : Assignment) (w : List Literal) :
    evalClause x (forbid w)=false ↔ ∀ l∈w, x l.1=l.2 := by
  simp only [evalClause,forbid,List.any_map,Function.comp_def,List.any_eq_false]
  constructor
  · intro h l hl
    have e := h l hl
    cases s : x l.1 <;> cases t : l.2 <;> simp_all
  · intro h l hl
    simp [h l hl]

theorem table_readback (vs : List Nat) (read : List Literal → Bool) (x : Assignment) :
    ModelCode.Model (table vs read) x ↔ read (word x vs)=true := by
  change (table vs read).all (evalClause x)=true ↔ _
  constructor
  · intro h
    cases e : read (word x vs) with
    | true => rfl
    | false =>
      have bad := List.all_eq_true.mp h _ (List.mem_map.mpr ⟨word x vs,
        List.mem_filter.mpr ⟨word_mem x vs,by simp [e]⟩,rfl⟩)
      have no := (false_forbid x (word x vs)).mpr (by
        intro l hl
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
        rfl)
      simp_all
  · intro pass
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
    obtain ⟨valid,fail⟩ := List.mem_filter.mp hw
    cases value : evalClause x (forbid w) with
    | true => rfl
    | false =>
      have eq := word_eq x w ((false_forbid ..).mp value)
      rw [word_names vs w valid] at eq
      rw [← eq,pass] at fail
      contradiction

theorem pinned_readback (f : Formula) (ls : List Literal) :
    HasModel (pinned f ls) ↔ ∃ x, ModelCode.Model f x ∧ ∀ l∈ls, x l.1=l.2 := by
  constructor
  · rintro ⟨x,h⟩
    change (f++ls.map (fun l => [l])).all (evalClause x)=true at h
    rw [List.all_append,Bool.and_eq_true] at h
    obtain ⟨left,right⟩ := h
    refine ⟨x,left,fun l hl => ?_⟩
    have val := List.all_eq_true.mp right [l] (List.mem_map.mpr ⟨l,hl,rfl⟩)
    simpa [evalClause] using val
  · rintro ⟨x,h,values⟩
    refine ⟨x,?_⟩
    change (f++_).all _=true
    rw [List.all_append,Bool.and_eq_true]
    refine ⟨h,List.all_eq_true.mpr ?_⟩
    intro c hc
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hc
    simp [evalClause,values l hl]

private def touches (u : List Nat) (c : Clause) := c.any fun l => u.contains l.1

def inside (f : Formula) (u : List Nat) := f.filter (touches u)
def outside (f : Formula) (u : List Nat) := f.filter fun c => !touches u c
def frontier (f : Formula) (u : List Nat) := (variables (inside f u)).filter fun v => !u.contains v

private theorem variable_mem {f : Formula} {c : Clause} {l : Literal} (hc : c∈f) (hl : l∈c) :
    l.1 ∈ variables f := List.mem_eraseDups.mpr
      (List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩)

private theorem model_congr (f : Formula) (x y : Assignment)
    (eq : ∀ c∈f, ∀ l∈c, x l.1 = y l.1) :
    ModelCode.Model f x → ModelCode.Model f y := by
  intro h
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨l,hl,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp h c hc)
  exact List.any_eq_true.mpr ⟨l,hl,by simpa only [←eq c hc l hl] using hit⟩

private theorem outside_agree (f : Formula) (u : List Nat) {c : Clause}
    (hc : c ∈ outside f u) {l : Literal} (hl : l∈c) : l.1 ∉ u := by
  have no : touches u c=false := by simpa using (List.mem_filter.mp hc).2
  exact fun mem => (List.any_eq_false.mp no l hl) (List.contains_iff_mem.mpr mem)

/-- A complete boundary table plus the untouched parent is precisely the
projection of the original formula onto all non-private names. -/
theorem parent_readback (f : Formula) (u : List Nat) (read : List Literal → Bool)
    (localRead : ∀ w∈words (frontier f u), read w=true ↔ HasModel (pinned (inside f u) w))
    (x : Assignment) :
    ModelCode.Model (table (frontier f u) read ++ outside f u) x ↔
      ∃ y, ModelCode.Model f y ∧ ∀ v, v∉u → y v=x v := by
  let b := frontier f u
  have localIff : ModelCode.Model (table b read) x ↔
      ∃ y, ModelCode.Model (inside f u) y ∧ ∀ v∈b, y v=x v := by
    rw [table_readback, localRead _ (word_mem x b),pinned_readback]
    constructor
    · rintro ⟨y,h,agree⟩
      exact ⟨y,h,fun v hv => agree (v,x v) (List.mem_map.mpr ⟨v,hv,rfl⟩)⟩
    · rintro ⟨y,h,agree⟩
      refine ⟨y,h,fun l hl => ?_⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
      exact agree v hv
  change (table b read++outside f u).all _=true ↔ _
  rw [List.all_append,Bool.and_eq_true]
  constructor
  · rintro ⟨left,rest⟩
    obtain ⟨y,localOk,agree⟩ := localIff.mp left
    let z : Assignment := fun v => if u.contains v then y v else x v
    have zi : ModelCode.Model (inside f u) z := by
      apply model_congr _ y z _ localOk
      intro c hc l hl
      by_cases mem : l.1∈u
      · simp [z,mem]
      · have hb : l.1∈b := List.mem_filter.mpr ⟨variable_mem hc hl,by simp [mem]⟩
        simpa [z,mem] using agree l.1 hb
    have zo : ModelCode.Model (outside f u) z := by
      apply model_congr _ x z _ rest
      intro c hc l hl
      simp [z,outside_agree f u hc hl]
    refine ⟨z,List.all_eq_true.mpr ?_,fun v absent => by simp [z,absent]⟩
    intro c hc
    cases h : touches u c with
    | true => exact List.all_eq_true.mp zi _ (List.mem_filter.mpr ⟨hc,h⟩)
    | false => exact List.all_eq_true.mp zo _ (List.mem_filter.mpr ⟨hc,by simp [h]⟩)
  · rintro ⟨y,full,agree⟩
    have restrictModel (g : Formula) (subset : ∀ c∈g, c∈f) : ModelCode.Model g y :=
      List.all_eq_true.mpr fun c hc => List.all_eq_true.mp full c (subset c hc)
    have zi := restrictModel (inside f u) (fun _ h => (List.mem_filter.mp h).1)
    have zo := restrictModel (outside f u) (fun _ h => (List.mem_filter.mp h).1)
    refine ⟨localIff.mpr ⟨y,zi,fun v hv => agree v (by simpa using (List.mem_filter.mp hv).2)⟩,?_⟩
    exact model_congr _ y x (fun _ hc _ hl => agree _ (outside_agree f u hc hl)) zo

end GAlgebra.SatReadback.Boundary
