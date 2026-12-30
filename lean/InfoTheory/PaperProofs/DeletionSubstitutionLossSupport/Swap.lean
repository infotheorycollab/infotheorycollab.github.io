import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Exact exchangeable-pair identities for conditional count fluctuations.
A uniform permutation of any fixed binary vector is a mask with fixed weight.
The transposition argument avoids a multidimensional local limit expansion. -/
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Equiv
variable {n : ℕ}

noncomputable def score (a x : Fin n → ℝ) := ∑ i, a i * x i
noncomputable def step (a x : Fin n → ℝ) (i j : Fin n) := (a i - a j)*(x j - x i)

theorem score_swap (a x : Fin n → ℝ) (i j : Fin n) :
    score a (x ∘ swap i j) = score a x + step a x i j := by
  unfold score step
  by_cases hij : i = j
  · subst j
    simp
  have h (z : Fin n) :
      a z*(x ∘ swap i j) z - a z*x z =
      (if z = i then a i*(x j-x i) else 0) +
      (if z = j then a j*(x i-x j) else 0) := by
    by_cases hi : z = i
    · subst z; simp [hij]; ring
    by_cases hj : z = j
    · subst z; simp [hi]; ring
    simp [swap_apply_of_ne_of_ne hi hj,hi,hj]
  have hh := Finset.sum_congr (show (Finset.univ : Finset (Fin n)) = Finset.univ from rfl) (fun z _ => h z)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hh
  linarith

theorem drift {a : Fin n → ℝ} (ha : ∑ i, a i = 0) (x : Fin n → ℝ) :
    ∑ i, ∑ j, step a x i j = -2*n*score a x := by
  have he (i j : Fin n) : step a x i j =
      a i*x j - a i*x i - a j*x j + a j*x i := by unfold step; ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,ha,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    score,zero_mul, mul_zero]
  ring_nf
  rw [show (∑ i, a i * (n:ℝ) * x i) = (n:ℝ)*∑ i, a i*x i by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring]
  ring

noncomputable def energy (a : Fin n → ℝ) := ∑ i, (a i)^2

theorem spread {a x : Fin n → ℝ} (ha : ∑ i, a i = 0) (hx : ∀ i, (x i)^2 = x i)
    {k : ℝ} (hk : ∑ i, x i = k) :
    ∑ i, ∑ j, (step a x i j)^2 =
      2*k*energy a + 2*(n-2*k)*score (fun i => a i^2) x + 4*score a x ^ 2 := by
  have he (i j : Fin n) : (step a x i j)^2 =
      a i^2*x i + a i^2*x j + a j^2*x i + a j^2*x j -
      2*(a i^2*x i)*x j - 2*x i*(a j^2*x j) - 2*(a i*x i)*a j -
      2*a i*(a j*x j) + 4*(a i*x i)*(a j*x j) := by
    unfold step
    rw [mul_pow,sub_sq (x j),hx,hx]
    ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,ha,hk,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    score,energy,zero_mul,mul_zero]
  ring_nf
  rw [show (∑ i, a i^2 * (n:ℝ) * x i) = (n:ℝ)*∑ i, a i^2*x i by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring]
  ring

run_cmd do
  for result in #[``score_swap, ``drift, ``spread] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
