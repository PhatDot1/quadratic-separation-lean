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

/-- A positive continuous gap exists exactly when some subset mass gives a positive scalar gap. -/
theorem exactSeparation (R : ℝ) (a : ι → ℝ) (hr : band R)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (total : ∑ i, a i = 1) :
    (∃ t d, (∀ i, 0 ≤ d i ∧ d i ≤ t i ∧ d i ≤ 1) ∧
      avg a t-avg a d ≤ 1 ∧ 0 < payoff R a t d) ↔
    ∃ S : Finset ι, 0 < gap R (∑ i ∈ S, a i) := by
  sorry

/-- On the specified two-extra-coordinate family, strict positivity of the clipped trial is equivalent to an equal partition of positive integral items. -/
theorem liftedPartition (items : ι → ℕ) (B : ℕ) (R : ℝ)
    (positive : ∀ i, 0 < items i) (bp : 0 < B) (total : ∑ i, items i=B)
    (hr : band R) (pos : 0 < height R)
    (tiny : height R < 9/1250*(1/(20*(B:ℝ)))^2) :
    let a := weights items B R
    (∀ i, 0 < a i ∧ a i ≤ 1) ∧
    ((∃ t x, (∀ i, 0 ≤ x i ∧ a i*x i ≤ 1 ∧ clipD x i ≤ t i) ∧
      avg a t-avg a (clipD x) ≤ 1 ∧ 0 < fullTrial R a t x) ↔
       ∃ S : Finset ι, 2*(∑ i ∈ S, items i)=B) := by
  sorry


theorem rationalBand (B : ℕ) (bp : 0 < B) :
    ∃ r : ℚ, band r ∧ 0 < height r ∧ height r < 9/1250*(1/(20*(B:ℝ)))^2 := by
  sorry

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
  sorry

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
  sorry

end Separation
end
end
