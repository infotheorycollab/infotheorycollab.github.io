import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RationalSimplex

/-! Simultaneous approximation of an auxiliary weight vector and each
of its conditional input distributions, with no increase in average cost. -/

open Finset
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I J : Type} [Fintype I] [Fintype J]

def tableMix {K : Type} [Semiring K] (w : J → K) (p : J → I → K) (i : I) : K :=
  ∑ j, w j * p j i

theorem tableMix_total {K : Type} [Semiring K] {w : J → K} {p : J → I → K}
    (hw : ∑ j, w j = 1) (hp : ∀ j, ∑ i, p j i = 1) : ∑ i, tableMix w p i = 1 := by
  unfold tableMix
  rw [sum_comm]
  simp_rw [← mul_sum,hp,mul_one,hw]

theorem tableMix_cost {w : J → ℝ} {p : J → I → ℝ} (c : I → ℝ) :
    ∑ i, tableMix w p i * c i = ∑ j, w j * ∑ i, p j i * c i := by
  unfold tableMix
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [mul_sum]

private theorem weighted_abs_change {a b : J → ℝ} (ha : ∀ j, 0 ≤ a j)
    (x y : J → ℝ) :
    |∑ j, a j * x j - ∑ j, b j * y j| ≤
      (∑ j, a j * |x j - y j|) + ∑ j, |a j-b j| *|y j| := by
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [show a j * x j - b j * y j =
    a j * (x j-y j) + (a j-b j)*y j by ring]
  refine (abs_add_le _ _).trans_eq ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (ha j)]

theorem average_abs_change {a b : J → ℝ} (ha : ∀ j, 0 ≤ a j) (ha' : ∑ j, a j = 1)
    {x y : J → ℝ} {δ B : ℝ} (hx : ∀ j, |x j-y j| ≤ δ) (hy : ∀ j, |y j| ≤ B) :
    |∑ j, a j * x j - ∑ j, b j * y j| ≤ δ + (∑ j, |a j-b j|)*B := by
  refine (weighted_abs_change ha x y).trans (add_le_add ?_ ?_)
  · simpa only [← sum_mul,ha',one_mul] using sum_le_sum (s := univ)
      (fun j _ => mul_le_mul_of_nonneg_left (hx j) (ha j))
  · rw [sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)

theorem tableMix_abs_change {a b : J → ℝ} (ha : ∀ j, 0 ≤ a j) (ha' : ∑ j, a j = 1)
    {p q : J → I → ℝ} (hq : ∀ j i, 0 ≤ q j i) (hq' : ∀ j, ∑ i, q j i = 1)
    {δ : ℝ} (hp : ∀ j, ∑ i, |p j i-q j i| ≤ δ) :
    ∑ i, |tableMix a p i - tableMix b q i| ≤ δ + ∑ j, |a j-b j| := by
  refine (sum_le_sum (s := univ) fun i _ =>
    weighted_abs_change (b := b) ha (fun j => p j i) (fun j => q j i)).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ (le_of_eq ?_)
  · rw [sum_comm]
    simp_rw [← mul_sum]
    simpa only [← sum_mul,ha',one_mul] using sum_le_sum (s := univ)
      (fun j _ => mul_le_mul_of_nonneg_left (hp j) (ha j))
  · rw [sum_comm]
    simp_rw [fun j i => abs_of_nonneg (hq j i),← mul_sum,hq',mul_one]

open Lean in
run_cmd do
  for decl in [``tableMix,``tableMix_total,``tableMix_cost,``average_abs_change,``tableMix_abs_change] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
