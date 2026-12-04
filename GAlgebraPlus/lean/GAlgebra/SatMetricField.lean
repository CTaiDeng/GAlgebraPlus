import GAlgebra.SatIntervalField

namespace GAlgebra.SatReadback.MetricField

open IntervalField

abbrev lineDist (a b : Int) := max (a-b) (b-a)

theorem projected_upper (sv sa sb tv ta tb va vb ab err : Int)
    (angle : ab+sv ≤ max (va+sb) (vb+sa)+err)
    (taBound : ta ≤ tv+va) (tbBound : tb ≤ tv+vb) :
    sv-tv ≤ max (sa-ta) (sb-tb) + (va+vb-ab) + err := by omega

theorem line_excess (v a b : Int) :
    lineDist a v + lineDist v b - lineDist a b =
      2*max 0 (max (v-max a b) (min a b-v)) := by
  unfold lineDist
  omega

theorem line_four (a b v k : Int) :
    lineDist a b + lineDist k v ≤
       max (lineDist a v + lineDist k b) (lineDist b v + lineDist k a) := by
  unfold lineDist
  omega

theorem near_pair (v p : Bool) : Between v false p ∧ Between v true p ↔ v=p := by
  cases v <;> cases p <;> decide

theorem far_pair (a b : Bool) : Between false a b ∧ Between true a b ↔ a≠b := by
  cases a <;> cases b <;> decide

theorem far_bands (a b k r : Nat) :
    (min a b ≤ r ∧ k ≤ max a b+r) ↔
      ((a ≤ r ∧ k ≤ b+r) ∨ (b ≤ r ∧ k ≤ a+r)) := by omega

theorem opposite_cost (lo hi a b d k : Int) (low : lo ≤ a) (high : k-b ≤ hi)
    (step : hi ≤ lo+d) : k ≤ a+b+d := by omega

theorem cone_step (low a b : Int) (path : a ≤ b+1) :
    max 0 (low-b) ≤ max 0 (low-a)+1 := by omega

theorem hull_lift (lower upper dist : Int) (compat : lower ≤ upper+dist) (nonneg : 0 ≤ upper) :
    max 0 (lower-dist) ≤ upper := by omega

theorem port_clip (a b v l h : Int) (range : l ≤ h) :
    let clip := fun x : Int => min h (max l x)
    max 0 (max (clip v-max (clip a) (clip b)) (min (clip a) (clip b)-clip v)) ≤
      max 0 (max (v-max a b) (min a b-v)) := by
  dsimp
  omega

theorem two_port_relation (law : Bool → Bool → Prop) (same : ∀ b, law b b)
    (flip : ∀ a b, law a b → law (!a) (!b)) (a b : Bool) :
    law a b ↔ a=b ∨ law false true := by
  have h := flip true false
  have k := flip false true
  cases a <;> cases b <;> simp_all <;> grind

theorem guard_copy (left right h p : Bool) (different : left≠right)
    (a : Between h left p) (b : Between h right p) : h=p := by
  revert different a b
  cases left <;> cases right <;> cases h <;> cases p <;> decide

theorem shared_parents (a b x y : Bool) (different : a≠b)
    (h : Between a x y) (k : Between b x y) : x≠y := by
  revert different h k
  cases a <;> cases b <;> cases x <;> cases y <;> decide

theorem parity_writeback {X : Type} (valid : X → Prop) (l r : X → Bool)
    (contrary : ∀ x, valid x → l x≠r x → False) (x : X) :
    valid x ↔ valid x ∧ l x=r x := by
  constructor
  · exact fun h => ⟨h,Classical.byContradiction (contrary x h)⟩
  · exact And.left

def Link (a b u v c w d : Bool) : Prop :=
  (Between u a c ∧ Between u b c) ∧ (Between u a d ∧ Between u b d) ∧
  (Between v a c ∧ Between v b c) ∧ (Between w a d ∧ Between w b d) ∧
  Between a v w ∧ Between b v w

theorem link_read (a b u v c w d : Bool) (h : Link a b u v c w d) : a=b := by
  obtain ⟨hc,hd,hv,hw,ha,hb⟩ := h
  apply Classical.byContradiction
  intro neq
  have eq1 := guard_copy a b _ _ neq hc.1 hc.2
  have eq2 := guard_copy a b _ _ neq hd.1 hd.2
  have eq3 := guard_copy a b _ _ neq hv.1 hv.2
  have eq4 := guard_copy a b _ _ neq hw.1 hw.2
  exact shared_parents a b v w neq ha hb (by grind)

theorem link_constant (a : Bool) : Link a a a a a a a := by simp [Link, Between]

theorem link_gap (u v c w d k r : Int)
    (hc : lineDist u c ≤ r) (hd : lineDist u d ≤ r)
    (vc : lineDist v c ≤ r) (wd : lineDist w d ≤ r)
    (low : min v w ≤ r) (high : k ≤ max v w+r) : k ≤ 6*r := by
  unfold lineDist at *
  omega

theorem link_attains :
    lineDist 3 2=1 ∧ lineDist 3 4=1 ∧ lineDist 1 2=1 ∧ lineDist 5 4=1 ∧
    min (1:Int) 5=1 ∧ max (1:Int) 5=5 := by decide

theorem square_parity (v : Int) : (v*v)%2=v%2 := by
  have cases' : v%2=0 ∨ v%2=1 := by omega
  rw [Int.mul_emod]
  rcases cases' with h|h <;> simp [h]

theorem odd_shell (q j : Int) (odd : q=2*j+1) (bound : 2*q≤1) : q ≤ -1 := by omega

theorem cauchy_seven (a b c d e f g : Int) :
    (a+b+c+d+e+f+g)^2 ≤ 7*(a^2+b^2+c^2+d^2+e^2+f^2+g^2) := by
  let s := a+b+c+d+e+f+g
  have nonneg (x : Int) : 0 ≤ (7*x-s)*(7*x-s) := by
    simpa only [Lean.Grind.Semiring.pow_two] using Lean.Grind.OrderedRing.sq_nonneg (a := 7*x-s)
  have ha := nonneg a
  have hb := nonneg b
  have hc := nonneg c
  have hd := nonneg d
  have he := nonneg e
  have hf := nonneg f
  have hg := nonneg g
  dsimp [s] at ha hb hc hd he hf hg
  grind

theorem lorentz_bound (d m q k : Int) (degree : k=3*d-m) (variance : m^2≤7*q) :
    2*(d^2-q) ≤ k^2 := by
  have sq := Lean.Grind.OrderedRing.sq_nonneg (a := 7*d-3*m)
  subst k
  grind

theorem even_energy (m q w : Int) (shift : q=w+2*m*m) (bound : w≤0) :
    (2*m)^2+q ≤ 6*m*m := by grind

theorem odd_energy (m q w : Int) (shift : q=w+2*m*m+2*m) (bound : w≤ -1) :
    (2*m+1)^2+q ≤ 6*m*(m+1) := by grind

private abbrev P := Int × List Int
private def indices := List.range 7
private def divis : P := (3,List.replicate 7 1)
private def exc (i : Nat) : P := (0,indices.map (fun j => if j=i then -1 else 0))
private def line (i j : Nat) : P := (1,indices.map (fun k => if k=i ∨ k=j then 1 else 0))
private def comp (p : P) : P := (divis.1-p.1,List.zipWith (· - ·) divis.2 p.2)
private def dot (p q : P) : Int := p.1*q.1-(List.zipWith (· * ·) p.2 q.2).sum
private def dst (p q : P) := 1+dot p q
private def refl (p : P) (a b c : Nat) : P :=
  let r : P := (1,indices.map (fun i => if i=a ∨ i=b ∨ i=c then 1 else 0))
  let k := dot p r
  (p.1+k,List.zipWith (fun x y => x+k*y) p.2 r.2)
private def middle (p : P) : P :=
  refl (p.1,[p.2[3]!,p.2[0]!,p.2[2]!,p.2[1]!,p.2[4]!,p.2[5]!,p.2[6]!]) 0 2 3
private def last (p : P) : P := comp (refl (refl p 1 3 4) 1 5 6)
private def base : List P := [exc 0,exc 1,exc 3,exc 5,line 0 1,line 2 5,comp (line 3 6)]
private def sites := (base++base.map middle++base.map last).eraseDups
private def rows (v : List P) : List (P × P × P) :=
  let a:=v[0]!; let b:=v[1]!; let u:=v[2]!; let k:=v[3]!; let c:=v[4]!; let w:=v[5]!; let d:=v[6]!
  [(u,a,c),(u,b,c),(u,a,d),(u,b,d),(k,a,c),(k,b,c),(w,a,d),(w,b,d),(a,k,w),(b,k,w)]
private def allRows := rows base++rows (base.map middle)++rows (base.map last)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem antipodal_template :
    sites.length=17 ∧ (allRows.map (fun (p,a,b) =>
      decide (dst a p+dst p b=dst a b))).all id=true ∧
    sites.all (fun p => dot divis p==1 && dot p p== -1 &&
      dst (exc 0) p + dst p (comp (exc 0))==3) = true ∧
    dst (exc 0) (comp (exc 0))=3 ∧ middle (exc 0)=exc 1 ∧
    middle (exc 1)=last (exc 1) ∧ last (exc 0)=comp (exc 0) := by decide

theorem row_projections (x y : Bool) :
    (∃ h, Between h x y) ∧ (∃ a, Between x a y) ∧ (∃ b, Between x y b) :=
  ⟨⟨x,Or.inl rfl⟩,⟨x,Or.inl rfl⟩,⟨x,Or.inr rfl⟩⟩

theorem private_lift {V : Type} (x : V → Bool) (h a b c u v : V)
    (hc : x c=x h) (ua : x u=x a) (vb : x v=x b) :
    Between (x c) (x u) (x v) ↔ Between (x h) (x a) (x b) := by rw [hc,ua,vb]

end GAlgebra.SatReadback.MetricField
