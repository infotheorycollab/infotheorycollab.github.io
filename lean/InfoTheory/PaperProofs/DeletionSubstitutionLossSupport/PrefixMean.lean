import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RankOffset
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {n j k : ℕ} {q w R : ℝ}
noncomputable section

theorem prefix_abs (hq : q ∈ Interior) {a : Fin n → ℝ} (ha : ∀ i, |a i| ≤ 1)
    (hj : j ≤ n) (hk : k ≤ n) (hR : 0 < R) (hv : |(j:ℝ)-k| *(q*(1-q)) ≤ R^2) :
    ∑ u, (masks hq n).pmf u * |prefixNoise q a j u - prefixNoise q a k u| ≤ R := by
  let P := masks hq n
  let f u := prefixNoise q a j u - prefixNoise q a k u
  have hi (u : Word n) : 2*R * |f u| ≤ (f u)^2 + R^2 := by
    nlinarith [sq_nonneg (|f u|-R),sq_abs (f u)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun u _ => mul_le_mul_of_nonneg_left
    (hi u) (P.nonneg u)
  simp only [mul_left_comm (P.pmf _) (2*R),mul_add,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,P.sum_one,one_mul] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*R)
  unfold P f at h
  linarith only [h,prefix_second hq ha hj hk,hv]

theorem rank_second (hq : q ∈ Interior) (hj : j ≤ n) (y : ℕ) (he : |j*q-(y:ℝ)| ≤ 1) :
    ∑ u, (masks hq n).pmf u * ((rank u j:ℝ)-y)^2 ≤ 2*((n:ℝ)*q*(1-q)+1) := by
  have hv := prefix_second hq (a := fun _ => 1) (by simp) hj (Nat.zero_le n)
  have hz (u : Word n) : prefixNoise q (fun _ => 1) 0 u = 0 := by simp [prefixNoise,initial]
  simp only [hz,sub_zero,Nat.cast_zero,abs_of_nonneg (Nat.cast_nonneg j : 0 ≤ (j:ℝ))] at hv
  have h (u : Word n) : ((rank u j:ℝ)-y)^2 ≤
      2*((prefixNoise q (fun _ => 1) j u)^2+1) := by
    rw [prefix_ones u q hj]
    have ht := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs,one_pow] at ht
    nlinarith [ht,
      sq_nonneg ((rank u j:ℝ)-j*q-(j*q-y))]
  have hl := Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    mul_le_mul_of_nonneg_left (h u) ((masks hq n).nonneg u)
  simp only [mul_left_comm ((masks hq n).pmf _) 2,mul_add,mul_one,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,ProbDist.sum_one] at hl
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj
  linarith [mul_le_mul_of_nonneg_right hj' (mul_nonneg hq.1.le (sub_nonneg.mpr hq.2.le))]

theorem residual_avg (hq : q ∈ Interior) {D : ℕ} (hD : 0 < D)
    (x : Word n) (hj : j ≤ n) (y : ℕ) (he : |j*q-(y:ℝ)| ≤ 1) (b : Bool) :
    ∑ u, (masks hq n).pmf u * |residual (extract u x) (rank u j) y b| ≤
      (∑ u, (masks hq n).pmf u * twoSided (extract u x) D y b) +
      2*((n:ℝ)*q*(1-q)+1)/D := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun u _ => mul_le_mul_of_nonneg_left
    (residual_estimate (extract u x) (rank u j) y D b hD) ((masks hq n).nonneg u)
  simp only [mul_add,← mul_div_assoc,Finset.sum_add_distrib,← Finset.sum_div] at h
  exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (rank_second hq hj y he) (by positivity)))

end

run_cmd do
  for result in #[``prefix_abs, ``rank_second, ``residual_avg] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
