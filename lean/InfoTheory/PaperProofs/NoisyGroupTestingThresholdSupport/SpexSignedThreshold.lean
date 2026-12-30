import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexDuality

/-!
# A rational signed-count threshold for symmetric-noise cleanup

For Y untainted tests among Δ and Z displayed positives among those Y,
the signed score (2Z−Y)/Δ equals y(2z−1), where y=Y/Δ and z=Z/Y.
No division by Y is needed. The two error exponents differ by a positive
multiple of this score. A single rational threshold therefore works on the
whole closed type square, including Y=0. This replaces the comparison in
Algorithm 3, Step 5 of Coja-Oghlan et al., CPC 34 (2025), p. 230.
-/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

open Set

/-- A positive slack in the weighted KL inequality separates both error
types even after a perturbation of the log-likelihood difference. -/
private theorem signed_score_penalty {A B θ s δ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hδ : 0 < δ) (hw : θ+s*(1-θ)+δ ≤ (1-s)*A+s*B) :
    (B-A ≤ (1-θ)+δ/2 → θ+δ/2 ≤ A) ∧
    ((1-θ)-δ/2 ≤ B-A → 1+δ/2 ≤ B) := by
  constructor
  · intro h
    linarith only [hw, mul_le_mul_of_nonneg_left h hs.le,
      mul_nonneg (sub_nonneg.mpr hs'.le) hδ.le]
  · intro h
    linarith only [hw, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs'.le),
      mul_nonneg hs.le hδ.le]

/-- With a fixed test-count slack, one rational cutoff admits a uniform
safety margin in signed score and a uniform positive excess exponent for
each error. In particular this covers healthy items just outside any
interval used to screen untainted fractions. -/
theorem spex_signed_threshold {θ p x β : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ Ioo (0:ℝ) (1/2)) (hx : 0 < x) (hβ : 0 < β)
    (hlocal : spexLocalStrict θ p x β) :
    ∃ c : ℚ, 0 < c ∧ ∃ η > (0:ℝ), ∃ γ > (0:ℝ),
      ∀ y ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1,
        (y*(2*z-1) ≤ (c:ℝ)+η → θ+γ ≤ spexA p x β y z) ∧
        ((c:ℝ)-η ≤ y*(2*z-1) → 1+γ ≤ spexB p x β y z) := by
  have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨hp.1, by linarith only [hp.2]⟩
  have hF := (spex_local_threshold_iff hθ.1 hθ.2 hp.1 hp.2 hx hβ).mp hlocal
  obtain ⟨s,hs,_,hδ,_⟩ := spex_local_threshold_above hθ.1 hθ.2 hp.1 hp.2 hx hF
  let δ := β*x*logMoment p s (Real.exp (-x)) - (θ+s*(1-θ))
  change 0 < δ at hδ
  let D := β*x*logLikelihoodStep p
  have hL : 0 < logLikelihoodStep p :=
    Real.log_pos ((one_lt_div hp.1).mpr (by linarith only [hp.2]))
  have hD : 0 < D := mul_pos (mul_pos hβ hx) hL
  let η := δ/4/D
  have hη : 0 < η := div_pos (by positivity) hD
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn (lt_add_of_pos_right ((1-θ)/D) hη)
  have hc₀ : 0 < c := by
    have hq : (0:ℝ) < c := (div_pos (sub_pos.mpr hθ.2) hD).trans hc
    exact_mod_cast hq
  have hl := (div_lt_iff₀ hD).mp hc
  have hu := mul_lt_mul_of_pos_right hc' hD
  have hd : η*D = δ/4 := div_mul_cancel₀ _ hD.ne'
  rw [add_mul, div_mul_cancel₀ _ hD.ne', hd] at hu
  refine ⟨c,hc₀,η,hη,δ/2,by positivity,?_⟩
  intro y hy z hz
  have hw := spex_weighted_bound (s := s) hp' hx hβ.le hy hz
  have hpen := signed_score_penalty (θ := θ) (A := spexA p x β y z)
    (B := spexB p x β y z) hs.1 (by linarith only [hs.2]) hδ
    (by unfold δ; linarith only [hw])
  have he : spexB p x β y z - spexA p x β y z = y*(2*z-1)*D := by
    rw [spex_difference hp']
    unfold D
    ring
  constructor
  · intro h
    apply hpen.1
    rw [he]
    linarith only [hu,hd,mul_le_mul_of_nonneg_right h hD.le]
  · intro h
    apply hpen.2
    rw [he]
    linarith only [hl,hd,hδ,mul_le_mul_of_nonneg_right h hD.le]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold in
run_cmd do
  let axs ← collectAxioms ``spex_signed_threshold
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
