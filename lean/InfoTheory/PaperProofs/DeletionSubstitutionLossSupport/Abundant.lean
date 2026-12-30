import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Triple
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Singles

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
variable {n : ℕ} {q : ℝ}

/-- Explicit one-sided concentration, valid once the expected number of
    singly surviving pairs is at least eight. -/
theorem abundant (hq : q ∈ Interior) {a : ℝ}
    (ha : 2*a ≤ (n:ℝ)*(2*q*(1-q))) (hm : 8 ≤ (n:ℝ)*(2*q*(1-q))) :
    1/2 ≤ ∑ p : Pair n, pairWeight hq p * (if a ≤ ((singles p).card:ℝ) then 1 else 0) := by
  rw [single_law hq (fun k => if a ≤ (k:ℝ) then 1 else 0)]
  let μ := (n:ℝ)*(2*q*(1-q))
  let P := masks (pair_rate hq) n
  let g (u : Word n) : ℝ := if a ≤ (count u:ℝ) then 1 else 0
  have hp (u : Word n) : μ^2 ≤ μ^2 * g u + 4*((count u:ℝ)-μ)^2 := by
    unfold g
    split
    · nlinarith [sq_nonneg ((count u:ℝ)-μ)]
    · rename_i h
      have h1 : 2*(count u:ℝ) ≤ μ := by unfold μ; linarith
      have h2 : 0 ≤ μ := by unfold μ; linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) h2,sq_nonneg (μ-2*(count u:ℝ))]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun u _ =>
    mul_le_mul_of_nonneg_left (hp u) (P.nonneg u))

  have hv : ∑ u, P.pmf u * ((count u:ℝ)-μ)^2 = μ * (1-2*q*(1-q)) :=
    Bridge.count_variance (pair_rate hq) n
  simp only [mul_add,mul_left_comm (P.pmf _) (μ^2),mul_left_comm (P.pmf _) 4,
    Finset.sum_add_distrib, ← Finset.mul_sum] at he
  rw [← Finset.sum_mul,P.sum_one,hv] at he
  have hm' : 8 ≤ μ := hm
  have hμ : 0 < μ := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < μ^2 by positivity)
  change μ^2*(1/2) ≤ μ^2 * ∑ u, P.pmf u * g u
  nlinarith [mul_pos hμ (pair_rate hq).1]

theorem bad_middle {ρ : ℝ} (hr : ρ ∈ Interior) (hq : q ∈ Interior)
    {m : ℕ} (l r : Word n) (w : Word m)
    (s : ∀ t, ProbDist (Word t)) (hs : ∀ t y, 0 < (s t).pmf y)
    {j : ℕ} (hj : 2*(2*(j:ℝ))^2 ≤ (n:ℝ)*(2*q*(1-q)))
    (hm : 8 ≤ (n:ℝ)*(2*q*(1-q))) (hw : 1 ≤ (mismatch w j:ℝ)*ρ^2) :
    (1-exp (-1/2))/8 ≤ ∑ p, pairWeight hq p * term hr l r w s p := by
  rw [paired_expectation]
  have hd : 0 ≤ (1-exp (-1/2))/4 :=
    div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num))) (by norm_num)
  apply le_trans (b := 1/2*((1-exp (-1/2))/4)) (by linarith)
  apply le_trans (mul_le_mul_of_nonneg_right (abundant hq hj hm) hd)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ((masks hq n).nonneg _) ((masks hq n).nonneg _))
  split
  · rename_i hh
    rw [one_mul]
    apply conditional_cost hr l r w s hs p _ hw
    exact Real.le_sqrt_of_sq_le (by linarith)
  rw [zero_mul]
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro U _
  exact le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_cost _ _ (row_pos hr _) (hs _))

run_cmd do
  for result in #[``abundant, ``bad_middle] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
