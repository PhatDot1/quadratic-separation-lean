module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
open Finset
noncomputable section
namespace Separation

def den (R f : ℝ) := R - 99/100 - f/100

def gap (R f : ℝ) := 7/25 - R/(4-f) + f/(100*den R f)

def center (R : ℝ) := (306/1000 - 27/100*R)/(9/625)

def height (R : ℝ) := (28/25-R)*(R-99/100) + 9/1250*(center R)^2

def band (R : ℝ) := 1122/1000 ≤ R ∧ R ≤ 1123/1000

def obj (R T U m q : ℝ) :=
  7/25 + m/5 + 99/100*q + m^2/100 - R*((1-T+m)^2/3 + U)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def avg (a x : ι → ℝ) := ∑ i, a i*x i

def sq (a x : ι → ℝ) := ∑ i, a i*(x i)^2

def payoff (R : ℝ) (a t d : ι → ℝ) := obj R (avg a t) (sq a t) (avg a d) (sq a d)

def weights (items : ι → ℕ) (B : ℕ) (R : ℝ) : ι ⊕ Bool → ℝ
  | .inl i => (items i:ℝ)/(10*B)
  | .inr true => center R-1/20
  | .inr false => 19/20-center R

def clipD (x : ι → ℝ) (i : ι) := min (x i) 1

def correction (R r V x : ℝ) :=
  ((r+x)^2-R*(V+x)^2) - ((r+min x 1)^2-R*(V+min x 1)^2)

def fullTrial (R : ℝ) (a t x : ι → ℝ) :=
  payoff R a t (clipD x) + ∑ i, a i*correction R
    (1/10+(avg a (clipD x)-clipD x i)/100) (t i-clipD x i) (x i)



theorem window (R f : ℝ) (hr : band R) (_hf : 0 ≤ f) (hu : f ≤ 1) :
    0 < gap R f ↔ 9/1250*(f-center R)^2 < height R := by
  obtain ⟨hl,hh⟩ := hr
  have a : 0 < 4-f := by linarith
  have b : 0 < den R f := by unfold den; linarith
  have eq : gap R f * ((4-f)*den R f) =
      height R - 9/1250*(f-center R)^2 := by
    unfold gap
    field_simp
    unfold den height center
    ring
  have e := mul_pos_iff_of_pos_right (a := gap R f) (mul_pos a b)
  exact ⟨fun h => sub_pos.mp (eq ▸ (mul_pos h (mul_pos a b) : 0 < gap R f * ((4-f)*den R f))), fun h => e.mp (by rw [eq]; exact sub_pos.mpr h)⟩

-- Uniform height search bounds, with no numerical root used.
theorem slope (x y : ℝ) (hx : band x) (hy : band y) (le : x ≤ y) :
    18/100*(y-x) ≤ height x-height y ∧ height x-height y ≤ 20/100*(y-x) := by
  obtain ⟨a,b⟩ := hx
  obtain ⟨c,d⟩ := hy
  unfold height center
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr le)
      (show 0 ≤ 2*1123/1000-(x+y) by linarith),le]
  · linarith only [mul_nonneg (sub_nonneg.mpr le)
      (show 0 ≤ x+y-2*1122/1000 by linarith),le]

def shockGap (R f z : ℝ) :=
  7/25 - R/(4-f) + f*(z/5-den R f*z^2)

theorem peak (R f : ℝ) (hr : band R) (hf : 0 ≤ f) (hu : f ≤ 1) :
    (∀ z, shockGap R f z ≤ gap R f) ∧
    ∃ z, 1/(4-f) < z ∧ z < 1 ∧ shockGap R f z = gap R f := by
  obtain ⟨hl,hh⟩ := hr
  have h : 0 < den R f := by unfold den; linarith
  have eq (z : ℝ) : gap R f - shockGap R f z =
      f*(1-10*den R f*z)^2/(100*den R f) := by
    unfold gap shockGap
    rw [add_sub_add_left_eq_sub]
    field_simp
    ring
  constructor
  · intro z
    apply sub_nonneg.mp
    rw [eq]
    exact div_nonneg (mul_nonneg hf (sq_nonneg _)) (by linarith)
  · refine ⟨1/(10*den R f),?_,?_,?_⟩
    · rw [div_lt_div_iff₀ (by linarith : 0 < 4-f) (by linarith : 0 < 10*den R f)]
      unfold den
      linarith
    · rw [div_lt_iff₀ (by linarith : 0 < 10*den R f)]
      unfold den
      linarith
    · have a := eq (1/(10*den R f))
      rw [mul_one_div_cancel (by linarith : 10*den R f ≠ 0)] at a
      rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div] at a
      exact (sub_eq_zero.mp a).symm

-- Distinct integer sums cannot enter the same narrow window.
theorem isolate (R : ℝ) (B m : ℕ) (bp : 0 < B)
    (tiny : height R < 9/1250*(1/(20*(B:ℝ)))^2)
    (hit : 9/1250*((center R - 1/20 + (m:ℝ)/(10*B))-center R)^2 < height R) :
    2*m = B := by
  have b : 0 < (B:ℝ) := by exact_mod_cast bp
  have e : center R - 1/20 + (m:ℝ)/(10*B)-center R =
      (2*m-B : ℝ)/(20*B) := by field_simp; ring
  rw [e] at hit
  have h : ((2*m-B : ℝ)/(20*B))^2 < (1/(20*(B:ℝ)))^2 := by linarith
  rw [div_pow,div_pow,div_lt_div_iff_of_pos_right (sq_pos_of_pos (by linarith) : 0 < (20*(B:ℝ))^2)] at h
  rcases lt_trichotomy (2*m) B with l|l|l
  · have u : (2:ℝ)*m+1 ≤ B := by exact_mod_cast l
    nlinarith
  · exact l
  · have u : (B:ℝ)+1 ≤ 2*m := by exact_mod_cast l
    nlinarith

def mass (R : ℝ) (B m : ℕ) (anchor blocker : Bool) :=
    (if anchor then center R - 1/20 else 0) +
    (if blocker then 19/20-center R else 0) + (m:ℝ)/(10*B)

theorem encoding (R : ℝ) (B m : ℕ) (bp : 0 < B) (mb : m ≤ B)
    (hr : band R) (pos : 0 < height R)
    (tiny : height R < 9/1250*(1/(20*(B:ℝ)))^2) :
    (∃ i j, 0 < gap R (mass R B m i j)) ↔ 2*m = B := by
  have b : 1 ≤ (B:ℝ) := by exact_mod_cast bp
  have mm : (m:ℝ) ≤ B := by exact_mod_cast mb
  have lo : 19/100 < center R := by unfold center; linarith [hr.2]
  have hi : center R < 22/100 := by unfold center; linarith [hr.1]
  have l : 0 ≤ (m:ℝ)/(10*B) := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have h : (m:ℝ)/(10*B) ≤ 1/10 := by
    rw [div_le_iff₀ (by linarith : 0 < 10*(B:ℝ))]
    linarith
  have bound : 1/(20*(B:ℝ)) ≤ 1/20 := by
    rw [div_le_iff₀ (by linarith : 0 < 20*(B:ℝ))]
    linarith
  have bound' : 0 ≤ 1/(20*(B:ℝ)) := div_nonneg (by norm_num) (by linarith)
  have inside (f : ℝ) (fl : 0 ≤ f) (fu : f ≤ 1) (g : 0 < gap R f) :
      center R-1/20 < f ∧ f < center R+1/20 := by
    have H := (window R f hr fl fu).mp g
    have q : (f-center R)^2 < (1/20:ℝ)^2 := by
      nlinarith [sq_le_sq' (show -(1/20:ℝ) ≤ 1/(20*(B:ℝ)) by linarith) bound]
    constructor <;> nlinarith
  constructor
  · rintro ⟨i,j,g⟩
    have X := inside (mass R B m i j) (by cases i <;> cases j <;> simp [mass] <;> linarith)
      (by cases i <;> cases j <;> simp [mass] <;> linarith) g
    have ai : i = true := by
      cases i <;> cases j <;> simp [mass] at X ⊢ <;> linarith
    have bj : j = false := by
      subst i
      cases j <;> simp [mass] at X ⊢; linarith
    subst i
    subst j
    simp only [mass, ite_true, Bool.false_eq_true, ite_false, add_zero] at g
    exact isolate R B m bp tiny ((window _ _ hr (by linarith) (by linarith)).mp g)
  · intro hm
    have e : (2:ℝ)*m = B := by exact_mod_cast hm
    have a : (m:ℝ)/(10*B) = 1/20 := by
      rw [div_eq_iff (by linarith : 10*(B:ℝ) ≠ 0)]
      linarith
    refine ⟨true,false,?_⟩
    rw [show mass R B m true false = center R by simp [mass,a]]
    apply (window _ _ hr (by linarith) (by linarith)).mpr
    simpa using pos

theorem reduction {ι : Type} (items : ι → ℕ) (B : ℕ) (R : ℝ)
    (bp : 0 < B) (bound : ∀ S : Finset ι, ∑ i ∈ S, items i ≤ B)
    (hr : band R) (pos : 0 < height R)
    (tiny : height R < 9/1250*(1/(20*(B:ℝ)))^2) :
    (∃ (S : Finset ι) (i j : Bool) (z : ℝ),
      let f := mass R B (∑ l ∈ S, items l) i j
      1/(4-f) < z ∧ z < 1 ∧ 0 < shockGap R f z) ↔
    ∃ S : Finset ι, 2*(∑ l ∈ S, items l) = B := by
  have range (S : Finset ι) (i j : Bool) :
      0 ≤ mass R B (∑ l ∈ S, items l) i j ∧ mass R B (∑ l ∈ S, items l) i j ≤ 1 := by
    let m := ∑ l ∈ S, items l
    have b : 0 < (B:ℝ) := by exact_mod_cast bp
    have u : (m:ℝ) ≤ B := by exact_mod_cast (show m ≤ B from bound S)
    have h : (m:ℝ)/(10*B) ≤ 1/10 := by
      rw [div_le_iff₀ (by linarith : 0 < 10*(B:ℝ))]; linarith
    have l : 0 ≤ (m:ℝ)/(10*B) := div_nonneg (Nat.cast_nonneg _) (by linarith)
    change 0 ≤ mass R B m i j ∧ mass R B m i j ≤ 1
    cases i <;> cases j <;> unfold mass center <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      constructor <;> linarith [hr.1,hr.2]
  constructor
  · rintro ⟨S,i,j,z,_,_,g⟩
    exact ⟨S,(encoding _ _ _ bp (bound S) hr pos tiny).mp
      ⟨i,j,g.trans_le ((peak _ _ hr (range S i j).1 (range S i j).2).1 z)⟩⟩
  · rintro ⟨S,e⟩
    obtain ⟨i,j,h⟩ := (encoding _ _ _ bp (bound S) hr pos tiny).mpr e
    obtain ⟨z,l,u,g⟩ := (peak _ _ hr (range S i j).1 (range S i j).2).2
    exact ⟨S,i,j,z,l,u,by rw [g]; exact h⟩

-- d is normalized demand, t is demand plus comparator late allocation.

theorem endpoint (R T U m q a x y : ℝ) (hr : band R)
    (ha : 0 ≤ a) (hu : a ≤ 1) (hx : 0 ≤ x) (hy : x ≤ y) :
    obj R T U m q ≤ obj R T U (m-a*x) (q-a*x^2) ∨
    obj R T U m q ≤ obj R T U (m+a*(y-x)) (q+a*(y^2-x^2)) := by
  by_contra h
  have P := lt_of_not_ge (fun e => h (Or.inl e))
  have N := lt_of_not_ge (fun e => h (Or.inr e))
  have px : 0 < x := by
    rcases hx.eq_or_lt with e|e
    · rw [← e] at P; simp at P
    exact e
  have k : 0 ≤ 99/100+a/100-R*a/3 := by
    nlinarith [hr.2]
  have z := mul_nonneg (mul_nonneg (mul_nonneg ha hx) (sub_nonneg.mpr hy)) k
  unfold obj at P N
  linarith only [mul_lt_mul_of_pos_left N px,
    mul_le_mul_of_nonneg_left P.le (sub_nonneg.mpr hy),mul_nonneg z (le_trans hx hy)]


theorem setOne (a d : ι → ℝ) (i : ι) (x : ℝ) :
    avg a (Function.update d i x) = avg a d + a i*(x-d i) ∧
    sq a (Function.update d i x) = sq a d + a i*(x^2-(d i)^2) := by
  have fact (g : ℝ → ℝ) : ∀ j, a j*g (Function.update d i x j) =
      a j*g (d j) + if i=j then a i*(g x-g (d i)) else 0 := by
    intro j
    by_cases h : j=i
    · subst j; simp; ring
    simp [Function.update_of_ne h,Ne.symm h]
  constructor
  · unfold avg
    have e := fact (fun t => t)
    simp only [e,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  · unfold sq
    have e := fact (fun t => t^2)
    simp only [e,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]

theorem roundAll (R : ℝ) (a t d : ι → ℝ) (hr : band R)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ t i)
    (S : Finset ι) :
    ∃ e, payoff R a t d ≤ payoff R a t e ∧ (∀ i, 0 ≤ e i ∧ e i ≤ t i) ∧
      ∀ i ∈ S, e i=0 ∨ e i=t i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨d, le_rfl,hd,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨e,im,B,P⟩ := ih
    obtain ⟨lo,up⟩ := B i
    have choose : ∃ x, (x=0 ∨ x=t i) ∧ payoff R a t e ≤ payoff R a t (Function.update e i x) := by
      rcases endpoint R (avg a t) (sq a t) (avg a e) (sq a e) (a i) (e i) (t i)
        hr (ha i).1 (ha i).2 lo up with h|h
      · refine ⟨0,Or.inl rfl,?_⟩
        unfold payoff
        rw [(setOne a e i 0).1,(setOne a e i 0).2]
        simpa [sub_eq_add_neg] using h
      · refine ⟨t i,Or.inr rfl,?_⟩
        unfold payoff
        rw [(setOne a e i (t i)).1,(setOne a e i (t i)).2]
        exact h
    obtain ⟨x,hx,L⟩ := choose
    refine ⟨_,im.trans L,?_,?_⟩
    · intro j
      by_cases h : j=i
      · subst j; rw [Function.update_self]; rcases hx with rfl|rfl <;> constructor <;> linarith
      rw [Function.update_of_ne h]; exact B j
    · intro j hj
      rcases mem_insert.mp hj with h|h
      · subst j; rw [Function.update_self]; exact hx
      rw [Function.update_of_ne (show j ≠ i by intro eq; exact hi (eq ▸ h))]
      exact P j h

theorem envelope (R f z p T U m q : ℝ) (hr : band R)
    (hz : 10*den R f*z=1) (hp : (4-f)*p=1)
    (v : (m-f*z)^2 ≤ q-2*z*m+f*z^2)
    (u : 2*p*(T-m)-(1-f)*p^2 ≤ U-q) :
    obj R T U m q ≤ shockGap R f z := by
  have B : 1/(4-f)=p := by
    have ne : 4-f ≠ 0 := by intro e; rw [e,zero_mul] at hp; norm_num at hp
    rw [div_eq_iff ne]; linarith
  have off : p+q ≤ (1-T+m)^2/3 + U := by
    linarith only [sq_nonneg (1-T+m-3*p),u,congrArg (fun x => x*p) hp]
  have C : 0 ≤ R-1 := by linarith [hr.1]
  have V := mul_nonneg C (show 0 ≤ q-2*z*m+f*z^2 by linarith [sq_nonneg (m-f*z)])
  unfold obj shockGap
  rw [show R/(4-f)=R*p by rw [← B]; ring]
  unfold den at hz ⊢
  linarith only [V,v,mul_le_mul_of_nonneg_left off (show 0 ≤ R by linarith),
    congrArg (fun x => x*(m-f*z)) hz]

theorem moments (a t d : ι → ℝ) (S : Finset ι) (ha : ∀ i, 0 ≤ a i)
    (total : ∑ i, a i = 1) (support : ∀ i, d i = if i ∈ S then t i else 0)
    (z p : ℝ) :
    let f := ∑ i ∈ S, a i
    (avg a d-f*z)^2 ≤ sq a d-2*z*avg a d+f*z^2 ∧
    2*p*(avg a t-avg a d)-(1-f)*p^2 ≤ sq a t-sq a d := by
  let f := ∑ i ∈ S, a i
  let h := avg a d-f*z
  have E : (∑ i, if i ∈ S then a i else 0) = f := by simp [f]
  have v : ∀ i, 0 ≤ a i*(d i)^2 - 2*z*(a i*d i)+(z^2+2*h*z)*(if i ∈ S then a i else 0)
      -2*h*(a i*d i)+h^2*a i := by
    intro i
    rw [support]
    by_cases b : i ∈ S
    · simp only [b,ite_true]
      linarith only [mul_nonneg (ha i) (sq_nonneg (t i-z-h))]
    simp only [b,ite_false]
    linarith only [mul_nonneg (ha i) (sq_nonneg h)]
  have u : ∀ i, 0 ≤ a i*(t i)^2 - a i*(d i)^2 - 2*p*(a i*t i-a i*d i)
      +p^2*(a i-(if i ∈ S then a i else 0)) := by
    intro i
    rw [support]
    by_cases b : i ∈ S
    · simp [b]
    simp only [b,ite_false]
    linarith only [mul_nonneg (ha i) (sq_nonneg (t i-p))]
  have V := sum_nonneg (s:=univ) (fun i _ => v i)
  have U := sum_nonneg (s:=univ) (fun i _ => u i)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,E,total] at V U
  dsimp only [h,f,avg] at V U
  dsimp only [avg,sq]
  constructor <;> linarith only [V,U]

theorem continuousBound (R : ℝ) (a t d : ι → ℝ) (hr : band R)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (total : ∑ i, a i = 1)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ t i) :
    ∃ S : Finset ι, payoff R a t d ≤ gap R (∑ i ∈ S, a i) := by
  obtain ⟨e,g,_,P⟩ := roundAll R a t d hr ha hd univ
  classical
  let S := univ.filter (fun i => e i = t i)
  have supp : ∀ i, e i = if i ∈ S then t i else 0 := by
    intro i
    rcases P i (mem_univ i) with h|h
    · simp [S,h]
    simp [S,h]
  let f := ∑ i ∈ S, a i
  have hl : 0 ≤ f := sum_nonneg (fun i _ => (ha i).1)
  have hu : f ≤ 1 := by
    rw [← total]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (by intro i _ _; exact (ha i).1)
  have he : 0 < den R f := by unfold den; linarith [hr.1]
  let z := 1/(10*den R f)
  let p := 1/(4-f)
  obtain ⟨v,u⟩ := moments a t e S (fun i => (ha i).1) total supp z p
  have hz : 10*den R f*z=1 := mul_one_div_cancel (by linarith)
  have hp : (4-f)*p=1 := mul_one_div_cancel (by linarith)
  exact ⟨S, g.trans ((envelope R f z p _ _ _ _ hr hz hp v u).trans ((peak R f hr hl hu).1 z))⟩

theorem cap (R r V x : ℝ) (hr : band R) (h : r ≤ 1/10) (hv : 0 ≤ V)
    (hx : 1 ≤ x) : (r+x)^2 - R*(V+x)^2 ≤ (r+1)^2 - R*(V+1)^2 := by
  have g : 0 ≤ (R-1)*(x+1)+2*R*V-2*r := by
    nlinarith [hr.1,mul_nonneg (show 0 ≤ R by linarith [hr.1]) hv]
  linarith only [mul_nonneg (sub_nonneg.mpr hx) g]

theorem realize (R : ℝ) (a : ι → ℝ) (S : Finset ι) (hr : band R)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (total : ∑ i, a i = 1) :
    ∃ t d, (∀ i, 0 ≤ d i ∧ d i ≤ t i ∧ t i ≤ 1) ∧
      avg a t-avg a d ≤ 1 ∧ payoff R a t d = gap R (∑ i ∈ S, a i) := by
  let f := ∑ i ∈ S, a i
  have hl : 0 ≤ f := sum_nonneg (fun i _ => (ha i).1)
  have hu : f ≤ 1 := by
    rw [← total]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (by intro i _ _; exact (ha i).1)
  obtain ⟨z,l,u,g⟩ := (peak R f hr hl hu).2
  let p := 1/(4-f)
  have hp : (4-f)*p=1 := mul_one_div_cancel (by linarith)
  have pb : 0 < p := div_pos (by norm_num) (by linarith)
  have pz : p < z := l
  let t := fun i => if i ∈ S then z else p
  let d := fun i => if i ∈ S then z else (0 : ℝ)
  have E (b : ℝ) (q : ℝ → ℝ) :
      (∑ i, a i*q (if i ∈ S then z else b))=f*q z+(1-f)*q b := by
    have eq (i : ι) : a i*q (if i ∈ S then z else b) =
        (if i ∈ S then a i else 0)*(q z-q b) + a i*q b := by
      by_cases h : i ∈ S <;> simp [h]; ring
    simp_rw [eq]
    rw [sum_add_distrib,← sum_mul,← sum_mul,total,show (∑ i, if i ∈ S then a i else 0)=f by simp [f]]
    ring
  have V : avg a t-avg a d=(1-f)*p := by
    unfold avg t d
    linarith only [E p (fun x => x),E 0 (fun x => x)]
  refine ⟨t,d,?_,?_,?_⟩
  · intro i
    unfold t d
    split <;> constructor <;> first | linarith | constructor <;> linarith
  · rw [V]; linarith
  · change payoff R a t d = gap R f
    rw [← g]
    have m : avg a d=f*z := by unfold avg d; linarith only [E 0 (fun x => x)]
    have q : sq a d=f*z^2 := by unfold sq d; linarith only [E 0 (fun x => x^2)]
    have T : avg a t=f*z+(1-f)*p := E p (fun x => x)
    have U : sq a t=f*z^2+(1-f)*p^2 := E p (fun x => x^2)
    unfold payoff obj shockGap den
    rw [T,U,m,q,show R/(4-f)=R*p by unfold p; ring,
      show 1-(f*z+(1-f)*p)+f*z=3*p by linarith]
    linarith only [congrArg (fun x => R*p*x) hp]

theorem exactSeparation (R : ℝ) (a : ι → ℝ) (hr : band R)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (total : ∑ i, a i = 1) :
    (∃ t d, (∀ i, 0 ≤ d i ∧ d i ≤ t i ∧ d i ≤ 1) ∧
      avg a t-avg a d ≤ 1 ∧ 0 < payoff R a t d) ↔
    ∃ S : Finset ι, 0 < gap R (∑ i ∈ S, a i) := by
  constructor
  · rintro ⟨t,d,H,_,P⟩
    obtain ⟨S,G⟩ := continuousBound R a t d hr ha total (fun i => ⟨(H i).1,(H i).2.1⟩)
    exact ⟨S,P.trans_le G⟩
  · rintro ⟨S,H⟩
    obtain ⟨t,d,B,V,P⟩ := realize R a S hr ha total
    exact ⟨t,d,fun i => ⟨(B i).1,(B i).2.1,(B i).2.1.trans (B i).2.2⟩,V,P.symm ▸ H⟩


theorem packed (items : ι → ℕ) (B : ℕ) (R : ℝ) (S : Finset (ι ⊕ Bool)) :
    ∑ i ∈ S, weights items B R i =
      mass R B (∑ i ∈ univ.filter (fun i => Sum.inl i ∈ S), items i)
      (decide (Sum.inr true ∈ S)) (decide (Sum.inr false ∈ S)) := by
  rw [← show (∑ i, if i ∈ S then weights items B R i else 0) = ∑ i ∈ S, weights items B R i by simp]
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [weights, mass,decide_eq_true_eq,Nat.cast_sum, ← sum_filter]
  simp only [div_eq_mul_inv,← sum_mul]
  ring

theorem partitionIff (items : ι → ℕ) (B : ℕ) (R : ℝ)
    (bp : 0 < B) (total : ∑ i, items i = B) (hr : band R)
    (pos : 0 < height R) (tiny : height R < 9/1250*(1/(20*(B:ℝ)))^2) :
    (∃ t d, (∀ i, 0 ≤ d i ∧ d i ≤ t i ∧ d i ≤ 1) ∧
      avg (weights items B R) t-avg (weights items B R) d ≤ 1 ∧
      0 < payoff R (weights items B R) t d) ↔
    ∃ S : Finset ι, 2*(∑ i ∈ S, items i)=B := by
  have b : 0 < (B:ℝ) := by exact_mod_cast bp
  have bound (S : Finset ι) : ∑ i ∈ S, items i ≤ B := by
    rw [← total]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (by intros; omega)
  have probs : ∑ i, weights items B R i = 1 := by
    rw [Fintype.sum_sum_type,Fintype.sum_bool]
    simp only [weights,div_eq_mul_inv,← sum_mul,← Nat.cast_sum,total]
    field_simp
    ring
  have good (j : ι ⊕ Bool) : 0 ≤ weights items B R j ∧ weights items B R j ≤ 1 := by
    cases j with
    | inl i =>
      have l : items i ≤ B := by simpa using bound {i}
      have u : (items i:ℝ) ≤ B := by exact_mod_cast l
      unfold weights
      exact ⟨div_nonneg (Nat.cast_nonneg _) (by linarith),
        (div_le_iff₀ (by linarith : 0 < 10*(B:ℝ))).mpr (by linarith)⟩
    | inr j => cases j <;> simp only [weights,center] <;> constructor <;> linarith [hr.1,hr.2]
  rw [exactSeparation R _ hr good probs]
  constructor
  · rintro ⟨S,h⟩
    rw [packed] at h
    exact ⟨_,(encoding _ _ _ bp (bound _) hr pos tiny).mp ⟨_,_,h⟩⟩
  · rintro ⟨S,h⟩
    obtain ⟨i,j,g⟩ := (encoding _ _ _ bp (bound S) hr pos tiny).mpr h
    classical
    let T : Finset (ι ⊕ Bool) := univ.filter (fun x => Sum.elim (fun l => l ∈ S)
      (fun z : Bool => if z then i=true else j=true) x)
    refine ⟨T,?_⟩
    rw [packed]
    have A : univ.filter (fun l => Sum.inl l ∈ T) = S := by
      ext l
      simp only [T,mem_filter,mem_univ,true_and]
      exact Iff.rfl
    have I : Sum.inr true ∈ T ↔ i=true := by
      simp only [T,mem_filter,mem_univ,true_and]
      exact Iff.rfl
    have J : Sum.inr false ∈ T ↔ j=true := by
      simp only [T,mem_filter,mem_univ,true_and]
      exact Iff.rfl
    rw [A,show decide (Sum.inr true ∈ T) = i by simp [I],
          show decide (Sum.inr false ∈ T) = j by simp [J]]
    exact g

-- A feasible trial response chosen at the clipped vector. At inputs already
-- in the cube this is the optimal response. t = clipped demand + offline late.

theorem liftedPartition (items : ι → ℕ) (B : ℕ) (R : ℝ)
    (positive : ∀ i, 0 < items i) (bp : 0 < B) (total : ∑ i, items i=B)
    (hr : band R) (pos : 0 < height R)
    (tiny : height R < 9/1250*(1/(20*(B:ℝ)))^2) :
    let a := weights items B R
    (∀ i, 0 < a i ∧ a i ≤ 1) ∧
    ((∃ t x, (∀ i, 0 ≤ x i ∧ a i*x i ≤ 1 ∧ clipD x i ≤ t i) ∧
      avg a t-avg a (clipD x) ≤ 1 ∧ 0 < fullTrial R a t x) ↔
       ∃ S : Finset ι, 2*(∑ i ∈ S, items i)=B) := by
  let a := weights items B R
  have b : 0 < (B:ℝ) := by exact_mod_cast bp
  have probs : ∑ i, a i = 1 := by
    unfold a
    rw [Fintype.sum_sum_type,Fintype.sum_bool]
    simp only [weights,div_eq_mul_inv,← sum_mul,← Nat.cast_sum,total]
    field_simp
    ring
  have hp (i) : 0 < a i := by
    cases i with
    | inl i => exact div_pos (by exact_mod_cast positive i) (by linarith : 0 < 10*(B:ℝ))
    | inr i => cases i <;> unfold a weights center <;> linarith [hr.1,hr.2]
  have hu (i) : a i ≤ 1 := by
    rw [← probs]
    exact single_le_sum (f:=a) (fun j _ => (hp j).le) (mem_univ i)
  dsimp only
  refine ⟨fun i => ⟨hp i,hu i⟩,?_⟩
  rw [← partitionIff items B R bp total hr pos tiny]
  constructor
  · rintro ⟨t,x,X,T,H⟩
    have m : avg a (clipD x) ≤ 1 := by
      rw [← probs]
      apply sum_le_sum
      intro i _
      exact mul_le_of_le_one_right (hp i).le (min_le_right _ _)
    have h : fullTrial R a t x ≤ payoff R a t (clipD x) := by
      unfold fullTrial
      apply add_le_of_nonpos_right
      apply sum_nonpos
      intro i _
      apply mul_nonpos_of_nonneg_of_nonpos (hp i).le
      unfold correction
      rcases le_total (x i) 1 with q|q
      · rw [min_eq_left q]; exact sub_nonpos.mpr le_rfl
      rw [min_eq_right q]
      apply sub_nonpos.mpr
      apply cap _ _ _ _ hr _ (sub_nonneg.mpr (X i).2.2) q
      rw [show clipD x i=1 from min_eq_right q]
      linarith
    exact ⟨t,clipD x,fun i => ⟨le_min (X i).1 (by norm_num),(X i).2.2,min_le_right _ _⟩,T,H.trans_le h⟩
  · rintro ⟨t,x,X,T,H⟩
    have e : clipD x=x := funext (fun i => min_eq_left (X i).2.2)
    refine ⟨t,x,fun i => ⟨(X i).1, (mul_le_of_le_one_right (hp i).le (X i).2.2).trans (hu i),
      by rw [e]; exact (X i).2.1⟩,by rw [e]; exact T,?_⟩
    unfold fullTrial
    rw [e]
    have zero (i) (r v : ℝ) : correction R r v (x i) = 0 := by
      unfold correction
      rw [min_eq_left (X i).2.2,sub_self]
    simp only [zero,mul_zero,sum_const_zero,add_zero]
    exact H


theorem rationalBand (B : ℕ) (bp : 0 < B) :
    ∃ r : ℚ, band r ∧ 0 < height r ∧ height r < 9/1250*(1/(20*(B:ℝ)))^2 := by
  have step (n : ℕ) : ∃ l u : ℚ, band l ∧ band u ∧ (l:ℝ) ≤ u ∧
      0 < height l ∧ height u ≤ 0 ∧ ((n:ℝ)+1)*(u-(l:ℝ)) ≤ 1/1000 := by
    induction n with
    | zero =>
      refine ⟨1122/1000,1123/1000,?_⟩
      norm_num [band,height,center]
    | succ n ih =>
      obtain ⟨l,u,hl,hu,le,p,q,w⟩ := ih
      let m := (l+u)/2
      have e : (m:ℝ) = ((l:ℝ)+u)/2 := by simp [m]
      have h : band m := ⟨by linarith [hl.1],by linarith [hu.2]⟩
      have nn : 0 ≤ (n:ℝ) := by positivity
      have nw := mul_nonneg nn (sub_nonneg.mpr le)
      by_cases pos : 0 < height m
      · refine ⟨m,u,h,hu,by linarith,pos,q,?_⟩
        rw [Nat.cast_succ,e]
        linarith
      · refine ⟨l,m,hl,h,by linarith,p,le_of_not_gt pos,?_⟩
        rw [Nat.cast_succ,e]
        linarith
  obtain ⟨l,u,hl,hu,le,p,q,w⟩ := step (100*B^2)
  refine ⟨l,hl,p,?_⟩
  push_cast at w
  have h := (slope l u hl hu le).2
  have b : 0 < (B:ℝ) := by exact_mod_cast bp
  have z := mul_le_mul_of_nonneg_left (show height l ≤ 20/100*((u:ℝ)-l) by linarith)
    (sq_nonneg (B:ℝ))
  field_simp
  linarith

def response (a x : ι → ℝ) (i : ι) :=
  1/10+(avg a (clipD x)-clipD x i)/100

def primal (R : ℝ) (a v x : ι → ℝ) :=
  (9/10:ℝ)^2/3 - R*(1-avg a v)^2/3 +
    ∑ i, a i*((response a x i+x i)^2 + 99*(response a x i-1/10)^2 - R*(v i+x i)^2)

omit [DecidableEq ι] in
theorem primalBridge (R : ℝ) (a t x : ι → ℝ) (total : ∑ i, a i = 1)
    (ha : ∀ i, 0 ≤ a i) (hx : ∀ i, 0 ≤ x i) :
    (∀ i, 0 ≤ response a x i) ∧ avg a (response a x) = 1/10 ∧
    primal R a (fun i => t i-clipD x i) x = fullTrial R a t x := by
  have nn : 0 ≤ avg a (clipD x) :=
    sum_nonneg fun i _ => mul_nonneg (ha i) (le_min (hx i) (by norm_num))
  refine ⟨fun i => ?_,?_,?_⟩
  · unfold response
    linarith [show clipD x i ≤ 1 from min_le_right _ _]
  · have e (i : ι) : a i * response a x i =
        a i*(1/10+avg a (clipD x)/100) - a i*clipD x i/100 := by unfold response; ring
    change (∑ i, a i * response a x i) = _
    simp only [e,sum_sub_distrib,div_eq_mul_inv,← sum_mul,total]
    unfold avg
    ring
  · have e (i : ι) : a i*((response a x i+x i)^2 + 99*(response a x i-1/10)^2 -
          R*(t i-clipD x i+x i)^2) =
        a i*(1/100+avg a (clipD x)/500+(avg a (clipD x))^2/100) + a i*clipD x i*(99/500) +
        a i*(clipD x i)^2*(99/100) - a i*(t i)^2*R +
        a i*correction R (response a x i) (t i-clipD x i) (x i) := by
      unfold correction
      change _ = _ + a i * (((response a x i+x i)^2-R*(t i-clipD x i+x i)^2) -
        ((response a x i+clipD x i)^2-R*(t i-clipD x i+clipD x i)^2))
      unfold response
      ring
    unfold primal fullTrial payoff obj
    simp only [e,sum_add_distrib,sum_sub_distrib,← sum_mul,total]
    unfold response avg sq
    simp only [mul_sub,sum_sub_distrib]
    ring

def actualGap (R : ℝ) (a v x r : ι → ℝ) :=
  (9/10:ℝ)^2/3 - R*(1-avg a v)^2/3 +
    ∑ i, a i*((r i+x i)^2 + 99*(r i-1/10)^2 - R*(v i+x i)^2)

theorem primalPartition (items : ι → ℕ) (B : ℕ)
    (positive : ∀ i, 0 < items i) (bp : 0 < B) (total : ∑ i, items i=B) :
    ∃ q : ℚ, band q ∧
    let a := weights items B q
    (∑ i, a i = 1) ∧ (∀ i, 0 < a i ∧ a i ≤ 1) ∧
    ((∃ v x, (∀ i, 0 ≤ x i ∧ a i*x i ≤ 1 ∧ 0 ≤ v i) ∧ avg a v ≤ 1 ∧
      ∀ r, (∀ i, 0 ≤ r i) → avg a r = 1/10 → 0 < actualGap q a v x r) ↔
       ∃ S : Finset ι, 2*(∑ i ∈ S, items i)=B) := by
  obtain ⟨q,hr,pos,tiny⟩ := rationalBand B bp
  let a := weights items B q
  have b : 0 < (B:ℝ) := by exact_mod_cast bp
  have probs : ∑ i, a i = 1 := by
    unfold a
    rw [Fintype.sum_sum_type,Fintype.sum_bool]
    simp only [weights,div_eq_mul_inv,← sum_mul,← Nat.cast_sum,total]
    field_simp
    ring
  obtain ⟨bounds,iff⟩ := liftedPartition items B q positive bp total hr pos tiny
  have ha (i) : 0 ≤ a i := (bounds i).1.le
  refine ⟨q,hr,probs,bounds,?_,?_⟩
  · rintro ⟨v,x,X,V,H⟩
    let t := fun i => v i + clipD x i
    obtain ⟨nn,m,e⟩ := primalBridge q a t x probs ha (fun i => (X i).1)
    have eq : (fun i => t i - clipD x i) = v := by funext i; simp [t]
    rw [eq] at e
    apply iff.mp
    refine ⟨t,x,fun i => ⟨(X i).1,(X i).2.1,le_add_of_nonneg_left (X i).2.2⟩,?_,?_⟩
    · change avg a t - avg a (clipD x) ≤ 1
      unfold avg t
      simp only [mul_add,sum_add_distrib,add_sub_cancel_right]
      exact V
    · rw [← e]
      exact H _ nn m
  · intro part
    obtain ⟨t,x,X,T,H⟩ := (partitionIff items B q bp total hr pos tiny).mpr part
    have clip : clipD x = x := funext (fun i => min_eq_left (X i).2.2)
    let v := fun i => t i - x i
    refine ⟨v,x,fun i => ⟨(X i).1,(mul_le_of_le_one_right (ha i) (X i).2.2).trans
      (bounds i).2,sub_nonneg.mpr (X i).2.1⟩,?_,?_⟩
    · unfold avg v
      simp only [mul_sub,sum_sub_distrib]
      exact T
    intro r _ mr
    obtain ⟨_,m,e⟩ := primalBridge q a t x probs ha (fun i => (X i).1)
    have zero (i) (s u : ℝ) : correction q s u (x i) = 0 := by
      unfold correction
      rw [min_eq_left (X i).2.2,sub_self]
    unfold fullTrial at e
    rw [clip] at e
    simp only [zero,mul_zero,sum_const_zero,add_zero] at e
    have good : 0 < primal q a v x := e.symm ▸ H
    apply good.trans_le
    unfold primal actualGap
    apply add_le_add_right
    let c := 1/5 + 2*avg a x
    have z : ∑ i, (a i*r i*c - a i*response a x i*c) = 0 := by
      rw [sum_sub_distrib,← sum_mul,← sum_mul]
      change avg a r*c - avg a (response a x)*c = _
      rw [mr,m,sub_self]
    conv_lhs => rw [← add_zero (∑ i, _), ← z, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have nonneg := mul_nonneg (ha i) (sq_nonneg (r i-response a x i))
    unfold response at *
    rw [clip] at nonneg ⊢
    unfold c
    linarith only [nonneg]

end Separation
end
end
