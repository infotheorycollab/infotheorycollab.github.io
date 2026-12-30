import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Comparison

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real Filter Topology

/-- Normalized half-ball bound. -/
def half (n : ℕ) (t : ℝ) := (√(1 - t^2))^n / 2

def costs (n : ℕ) (d a : ℝ) (K : ℝ → ℝ) : Set ℝ :=
  (fun t => d * radius a t / ((1 - (2*d)^n * K t) ^ (n⁻¹ : ℝ))) ''
    {t | 0 ≤ t ∧ t < 1 ∧ (2*d)^n * K t < 1}

variable {n : ℕ} {d a : ℝ} {K : ℝ → ℝ}

theorem cutoff_range (hd : 1/2 ≤ d) : 0 ≤ cutoff d ∧ cutoff d < 1 := by
  have h : 0 < d := by linarith
  unfold cutoff
  refine ⟨sqrt_nonneg _, ?_⟩
  rw [sqrt_lt' (by norm_num : (0:ℝ) < 1)]
  have hh : 0 < 1/(2*d)^2 := by positivity
  linarith

theorem absorption (hd : 1/2 ≤ d) : (2*d)^n * half n (cutoff d) = 1/2 := by
  have h : 0 < d := by linarith
  have he : 0 ≤ 1 - 1 / (2*d)^2 := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  unfold half cutoff
  rw [sq_sqrt he, sub_sub_cancel, sqrt_div (by norm_num : (0:ℝ) ≤ 1), sqrt_one,
    sqrt_sq (by positivity), ← mul_div_assoc, ← mul_pow, mul_one_div_cancel (by positivity), one_pow]

theorem admissible (hd : 1/2 ≤ d)
    (hK : ∀ t, 0 ≤ t → t < 1 → K t ≤ half n t) :
    (2*d)^n * K (cutoff d) ≤ 1/2 := by
  have hp : 0 < d := by linarith
  have hh := cutoff_range hd
  exact (mul_le_mul_of_nonneg_left (hK _ hh.1 hh.2) (by positivity : 0 ≤ (2*d)^n)).trans_eq
    (absorption hd)

theorem cost_chain (hn : n ≠ 0) (hd : 1/2 ≤ d)
    (hK : ∀ t, 0 ≤ t → t < 1 → K t ≤ half n t) {b : ℝ}
    (h : ∀ t, 0 ≤ t → t < 1 → (2*d)^n * K t < 1 →
      (1 - (2*d)^n * K t) * b^n ≤ (d * radius a t)^n) :
    b ≤ sInf (costs n d a K) ∧ sInf (costs n d a K) ≤ (2:ℝ)^(n⁻¹:ℝ) * F d a := by
  have hp : 0 < d := by linarith
  have hc := admissible hd hK
  obtain ⟨ht, ht'⟩ := cutoff_range hd
  have hm : F d a / ((1 - (2*d)^n * K (cutoff d))^(n⁻¹:ℝ)) ∈ costs n d a K :=
    ⟨cutoff d, ⟨ht, ht', by linarith⟩, rfl⟩
  have hl : b ∈ lowerBounds (costs n d a K) := by
    rintro _ ⟨t, ⟨hl, hu, hk⟩, rfl⟩
    have hr : 0 < 1 - (2*d)^n * K t := by linarith
    rw [le_div_iff₀ (by positivity)]
    apply le_of_pow_le_pow_left₀ hn (by unfold radius; positivity)
    rw [mul_pow, rpow_inv_natCast_pow hr.le hn, mul_comm]
    exact h t hl hu hk
  refine ⟨le_csInf ⟨_, hm⟩ hl, (csInf_le ⟨b, hl⟩ hm).trans ?_⟩
  have hr : 0 < 1 - (2*d)^n * K (cutoff d) := by linarith
  rw [div_le_iff₀ (by positivity), mul_right_comm]
  conv_lhs => rw [← one_mul (F d a)]
  apply mul_le_mul_of_nonneg_right _ (by unfold F radius; positivity)
  rw [← mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
  exact one_le_rpow (by linarith) (by positivity)

open Lean in
run_cmd do
  for result in [``cutoff_range, ``absorption, ``admissible, ``cost_chain] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
