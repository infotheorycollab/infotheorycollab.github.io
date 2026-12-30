import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.LogDet
import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.Absorption
import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.CitedInputs
import InfoTheory.PaperProofs.QubitUniformHorizonSharp

/-!
# Assembly of the uniform short-block converse (Theorem 1)

Lemma 2 (environment form, from concavity of conditional entropy), Lemma 3 and the
absorption argument give, for every input `ρ` of `k` uses of `Z_p ∘ X_q`,
`ln 2 · I_c(ρ) ≤ E z² + z (2 + 1/u) m (1 + ln(1 + 1/m))`, `z = 4γkq = k(1-2p)²`, `m = kq`.
At `γ = 8`, `u = 2^{-24}` this is the tuned short-block bound.
-/

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

open QubitRepetition QubitUniformHorizonSharp QubitShortBlock QubitEdgePenalty Bridge

variable {k : ℕ}

/-- A pointwise bound in nats passes to the optimized `k`-letter quantity. -/
theorem optimized_le_of_pointwise {N : QuantumChannel 2 2} (hk : 0 < k) {B : ℝ}
    (hpoint : ∀ ρ, Real.log 2 * coherentInfoN N k ρ ≤ B) :
    Real.log 2 * (k : ℝ) * coherentInfoRegN N k ≤ B := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoef : 0 < Real.log 2 * (k : ℝ) := mul_pos hln hkR
  rw [mul_comm, ← le_div_iff₀ hcoef, coherentInfoRegN]
  apply csSup_le
  · exact ⟨_, maxMixedState (2 ^ k) (by positivity), rfl⟩
  · rintro _ ⟨ρ, rfl⟩
    apply (le_div_iff₀ hcoef).2
    convert hpoint ρ using 1
    field_simp [hkR.ne']

section Pointwise

variable {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 < q) (hq₁ : q < 1)

include hp₀ hp₁ hq₀ hq₁ in
/-- Lemmas 2 and 3 combined (`quad-minus-L`), in nats. -/
theorem info_le_quad_minus_L (hcite : ConditionalEntropyConcave) (hk : 0 < k)
    (hs0 : 0 ≤ 1 - 2 * p) (hz : (k : ℝ) * (1 - 2 * p) ^ 2 ≤ 1 / 2) (ρ : DensityMatrix (2 ^ k)) :
    Real.log 2 * coherentInfoN (biasedPauli p q hp₀ hp₁ hq₀.le hq₁.le) k ρ ≤
      logdetConst * ((k : ℝ) * (1 - 2 * p) ^ 2) ^ 2 - ∑ x, loss (inputEnsemble hq₀ hq₁ ρ) x +
        (1 - 2 * p) ^ 2 / 2 * adjacentDeficit q ρ := by
  have h2 := kernelState_add_le_env hp₀ hp₁ hq₀.le hq₁.le ρ (rootFactor ρ) hcite
    (rootFactor_spec ρ) (flipMass_pos ρ hq₀ hq₁)
  have h3 := logdet_quadratic_reduction hp₀ hp₁ hq₀ hq₁ ρ hk hs0 hz
  have hL : ∑ x, loss (inputEnsemble hq₀ hq₁ ρ) x = Real.log 2 * ∑ x, flipMass q ρ.mat x *
      matEntropy ((envFactor q (flipMass q ρ.mat) (rootFactor ρ) x)ᴴ *
        envFactor q (flipMass q ρ.mat) (rootFactor ρ) x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    change flipMass q ρ.mat x * (Real.log 2 * vonNeumannEntropy (tauState hq₀ hq₁ ρ x)) = _
    rw [← matEntropy_eq_vonNeumannEntropy, tauState_mat]
    ring
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold coherentInfoN
  rw [hL]
  have h2' := mul_le_mul_of_nonneg_left h2 hln.le
  nlinarith [h2', h3]

end Pointwise

/-! ### Theorem 1 for general `(γ, u)` -/

/-- **Theorem 1** (uniform short-block converse), given concavity of conditional entropy:
for `𝒩_{δ,γ} = Z_{1/2-δ} ∘ X_{δ²/γ}`, `z = 4kδ² ≤ 1/2`, `m = kq = z/(4γ)` and a credit
`2γ ≤ ln(1/u)(1-u)` with `u ∈ (0, 1/4]`,
`ln 2 · Q^{(k)} ≤ E z² + z (2 + 1/u) m (1 + ln(1 + 1/m))`. -/
theorem converse_general (hcite : ConditionalEntropyConcave) {δ γ u : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (hγ : 0 < γ) (hq1 : δ ^ 2 / γ < 1) (hu : 0 < u) (hu4 : u ≤ 1 / 4)
    (hcredit : 2 * γ ≤ Real.log (1 / u) * (1 - u)) {k : ℕ} (hk : 0 < k)
    (hz : 4 * (k : ℝ) * δ ^ 2 ≤ 1 / 2)
    (hp₀ : 0 ≤ 1 / 2 - δ) (hp₁ : 1 / 2 - δ ≤ 1) (hq₀ : 0 ≤ δ ^ 2 / γ) (hq₁ : δ ^ 2 / γ ≤ 1) :
    Real.log 2 * (k : ℝ) * coherentInfoRegN (biasedPauli (1 / 2 - δ) (δ ^ 2 / γ) hp₀ hp₁ hq₀ hq₁) k ≤
      logdetConst * (4 * (k : ℝ) * δ ^ 2) ^ 2 + 4 * (k : ℝ) * δ ^ 2 * (2 + 1 / u) *
        ((k : ℝ) * (δ ^ 2 / γ)) * (1 + Real.log (1 + 1 / ((k : ℝ) * (δ ^ 2 / γ)))) := by
  have hqpos : 0 < δ ^ 2 / γ := by positivity
  have hs : 1 - 2 * (1 / 2 - δ) = 2 * δ := by ring
  have hZ : (k : ℝ) * (1 - 2 * (1 / 2 - δ)) ^ 2 = 4 * (k : ℝ) * δ ^ 2 := by rw [hs]; ring
  apply optimized_le_of_pointwise hk
  intro ρ
  have h1 := info_le_quad_minus_L hp₀ hp₁ hqpos hq1 hcite hk (by rw [hs]; positivity)
    (by rw [hZ]; linarith) ρ
  rw [hZ] at h1
  set E := inputEnsemble hqpos hq1 ρ
  have hadj : (1 - 2 * (1 / 2 - δ)) ^ 2 / 2 * adjacentDeficit (δ ^ 2 / γ) ρ =
      2 * γ * (δ ^ 2 / γ) * ∑ x, ∑ y ∈ Finset.univ.filter (fun y => hammingDist x y = 1),
        edgeWeight (E.d x) (E.d y) * (1 - ‖overlap E x y‖ ^ 2) := by
    rw [hs]
    unfold adjacentDeficit
    have : ∀ x, (∑ y ∈ Finset.univ.filter (fun y => hammingDist x y = 1),
        edgeWeight (E.d x) (E.d y) * (1 - ‖overlap E x y‖ ^ 2)) =
        ∑ y, if hammingDist x y = 1 then edgeWeight (flipMass (δ ^ 2 / γ) ρ.mat x)
          (flipMass (δ ^ 2 / γ) ρ.mat y) * (1 - ‖overlapC (δ ^ 2 / γ) ρ x y‖ ^ 2) else 0 := by
      intro x
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [overlap_inputEnsemble]
      rfl
    simp only [this]
    field_simp
  rw [hadj] at h1
  have hmain := ensemble_converse_gen E hk hqpos hq1.le hu hu4 hγ.le hcredit h1
  have h4 : 4 * γ * (k : ℝ) * (δ ^ 2 / γ) = 4 * (k : ℝ) * δ ^ 2 := by field_simp
  rw [h4] at hmain
  exact hmain

/-! ### The tuned operating point `γ = 8`, `u = 2^{-24}` -/

theorem credit_tuned :
    2 * (8 : ℝ) ≤ Real.log (1 / (2 ^ 24 : ℝ)⁻¹) * (1 - (2 ^ 24 : ℝ)⁻¹) := by
  have hl := Real.log_two_gt_d9
  rw [one_div, inv_inv, show ((2 : ℝ) ^ 24) = (2 : ℝ) ^ (24 : ℕ) by norm_num, Real.log_pow]
  norm_num
  nlinarith

/-- **Theorem 1** at the tuned operating point, given concavity of conditional entropy. -/
theorem tunedShortBlockBounds_of_concavity (hcite : ConditionalEntropyConcave) :
    TunedShortBlockBounds := by
  intro δ hδ hδ' k hk hz
  have hδq : δ ≤ 1 / 1024 := by
    have : (2 ^ 10 : ℝ)⁻¹ = 1 / 1024 := by norm_num
    linarith
  have hp₀ : 0 ≤ 1 / 2 - δ := by linarith
  have hp₁ : 1 / 2 - δ ≤ 1 := by linarith
  have hq₀ : 0 < δ ^ 2 / 8 := by positivity
  have hq₁ : δ ^ 2 / 8 < 1 := by nlinarith
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hs : 1 - 2 * (1 / 2 - δ) = 2 * δ := by ring
  have hZ : (k : ℝ) * (1 - 2 * (1 / 2 - δ)) ^ 2 = 4 * (k : ℝ) * δ ^ 2 := by rw [hs]; ring
  set Z := 4 * (k : ℝ) * δ ^ 2 with hZ_def
  have hZpos : 0 < Z := by positivity
  have hz0 : z₀ ≤ 1 / 2 := by unfold z₀; norm_num
  change Real.log 2 * (k : ℝ) * coherentInfoRegN
    (biasedPauli (1 / 2 - δ) (δ ^ 2 / 8) hp₀ hp₁ hq₀.le hq₁.le) k ≤ converseBound Z
  have hmain := converse_general hcite hδ (by linarith) (by norm_num : (0 : ℝ) < 8) hq₁
    (u := (2 ^ 24 : ℝ)⁻¹) (by positivity) (by norm_num) credit_tuned hk
    (by rw [← hZ_def]; linarith) hp₀ hp₁ hq₀.le hq₁.le
  have hkq : (k : ℝ) * (δ ^ 2 / 8) = Z / 32 := by rw [hZ_def]; ring
  rw [← hZ_def, hkq, show 1 / (Z / 32) = 32 / Z by field_simp, show 1 / (2 ^ 24 : ℝ)⁻¹ = 2 ^ 24 by
    norm_num] at hmain
  refine hmain.trans ?_
  unfold converseBound
  have hc := logdetConst_le
  nlinarith [sq_nonneg Z]

/-- The negation of the frozen statement, given concavity of conditional entropy. -/
theorem not_statement_of_concavity (hcite : ConditionalEntropyConcave) :
    ¬ InfoTheory.Problems.QuantumCapacitySingleLetter.Statement :=
  not_statement (familyBounds_of_tunedShortBlockBounds (tunedShortBlockBounds_of_concavity hcite))

end InfoTheory.PaperProofs.QubitUnboundedHorizon
