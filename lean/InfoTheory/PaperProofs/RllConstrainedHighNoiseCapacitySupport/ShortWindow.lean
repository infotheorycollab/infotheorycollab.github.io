import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortProfile
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.StabilityBudget

/-! Deterministic finite-window comparison at scale x=t^(1/3).
The upper bound C for the normalized loss is arbitrary. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset Set
noncomputable section

variable {F : ℝ → ℝ} {J : ℝ}

lemma ShortProfile.modulus (hF : ShortProfile F J) {δ : ℝ} (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ z r : ℝ, z ∈ Set.Icc 0 1 → r ≤ 1 → z-η ≤ r →
      F z ≤ F r+δ := by
  have hc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hF.cont.continuousOn : ContinuousOn F (Set.Icc (-1:ℝ) 1))
  obtain ⟨ρ,hρ,h⟩ := Metric.uniformContinuousOn_iff.mp hc δ hd
  refine ⟨min 1 (ρ/2),by positivity,?_⟩
  intro z r hz hr hs
  obtain ⟨hz0,hz1⟩ := hz
  rcases le_total z r with he|he
  · exact (hF.mono ⟨hz0,hz1⟩ ⟨hz0.trans he,hr⟩ he).trans
      (le_add_of_nonneg_right hd.le)
  have hu : -1 ≤ r := by linarith [min_le_left (1:ℝ) (ρ/2)]
  have h1 := h z ⟨by linarith,hz1⟩ r ⟨hu,hr⟩
    (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr he)]; linarith [min_le_right (1:ℝ) (ρ/2)])
  rw [Real.dist_eq] at h1
  linarith [(abs_lt.mp h1).2]

lemma ShortProfile.compare_sum (hF : ShortProfile F J) {c B x δ : ℝ}
    (hc : 0 < c) (hb : 0 < B) (hx : 0 < x) (hs : c*x < 1) {K : ℕ} (hk : B ≤ K*x)
    (r : ℕ → ℝ) (he : ∀ i ∈ range K, F ((1-c*x)^(i+1)) ≤ F (r (i+1))+δ) :
    J ≤ 1/(B*c)+c*(x+x*∑ i ∈ range K, F (r (i+1)) + K*x*δ) := by
  let a := 1-c*x
  have h1 := hF.geometric (show 0 < a by unfold a; linarith) (by unfold a; nlinarith) K
  have h2 := geometric_tail hc hb hx hs hk
  have h3 := sum_le_sum he
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h3
  have h4 : ∑ i ∈ range K, F (a^i) ≤
      1+∑ i ∈ range K, F (r (i+1))+K*δ := by
    have h5 := sum_range_succ' (fun i => F (a^i)) K
    rw [sum_range_succ,pow_zero] at h5
    change (∑ i ∈ range K, F (a^(i+1))) ≤ _ at h3
    linarith only [hF.one,hF.nonneg (a^K),h5,h3]
  rw [show 1-a = c*x by unfold a; ring] at h1
  change a^K ≤ _ at h2
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h4 (show 0 ≤ c*x by positivity)]

lemma short_pair_bound {S : StationaryInput} {x C Δ B : ℝ} {K : ℕ}
    (hx : 0 < x) (hc : 0 ≤ C) (hk : 1 ≤ K) (hB : K*x ≤ B) (hb : B*x^2 ≤ 1/2)
    (hp : PairWitness S F (x^3) Δ) (hd : Δ ≤ C*x^5) :
    x*∑ i ∈ range K, F (S.r (i+1)) ≤
      C - (x⁻¹*S.bias)^2/2 + (2*B*C+B^2)*x^2 := by
  have ht : (K:ℝ)*x^3 ≤ 1/2 := by
    linarith only [mul_le_mul_of_nonneg_right hB (sq_nonneg x),hb]
  have he : (x⁻¹*S.bias)^2/2*x^5 = x^3*S.bias^2/2 := by field_simp
  have h1 := mul_le_mul_of_nonneg_left (hp.bias.trans hd)
    (show 0 ≤ 2*K*x^3 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < x^5 by positivity)
  linarith only [(hp.pair K hk ht).trans hd,he,h1,
    mul_le_mul_of_nonneg_right hB (show 0 ≤ 2*C*x^7 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hB 2)
      (show 0 ≤ x^7 by positivity)]

end
run_cmd do
  for result in #[``ShortProfile.modulus, ``ShortProfile.compare_sum, ``short_pair_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
