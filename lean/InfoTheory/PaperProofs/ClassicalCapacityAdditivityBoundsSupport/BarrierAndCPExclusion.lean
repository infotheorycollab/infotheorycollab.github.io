import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.Basic
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.PinchingAndChi2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Theorem 4: Sharpness of the Block-Positive Relaxation and CP Saturation Exclusion

Formalizes the analytic/algebraic cores of Theorem 4 (`thm:barrier`) in
`paper/classical-capacity-additivity-bounds/main.tex`:
1. `thm_barrier_one_sided_sharpness` & `pureState_transposeOutput_blockPositive`: for every
   `R ∈ (1/2, 1)` and `ε₀ > 0`, there exist `S ∈ (max R (1 - ε₀), 1)` and `t ∈ (0, 1)` with all
   four eigenvalues `tauEig*` strictly positive and `tauEntropy R S t < bNat R + bNat S`, and
   `(|ψ⟩⟨ψ|)^Γ` is block-positive.
2. `thm_barrier_rational_states` & `thm_barrier_rank3_onset_strictAnti`: exact rational algebraic
   certification of `τ_*` and `τ_*'` at `R = 13/20`, plus strict monotonicity of the normalized
   rank-3 corner gap on `k ∈ (0, 1/2)` certifying uniqueness of the onset crossing `R_BP`
   (paired with `NUMERIC` for the entropy evaluations and rational sign checks).
3. `thm_barrier_cp_saturation` & `thm_barrier_cp_excludes`: scalar complete-positivity saturation
   inequalities excluding `τ_*` and `τ_t` (channel-level compression derivation remains analytic).
-/

open Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

noncomputable section

/-! ### Theorem 4(1): One-Sided Sharpness at `R = 1/2` -/

/-- Exact eigenvalues of `τ_t = (D_R ⊗ D_S)(|ψ_t⟩⟨ψ_t|^Γ)` from eq. (13). -/
def tauEig1p (R S t : ℝ) : ℝ := (1 + R * S + (R + S) * Real.sqrt (1 - t)) / 4
def tauEig1m (R S t : ℝ) : ℝ := (1 + R * S - (R + S) * Real.sqrt (1 - t)) / 4
def tauEig2p (R S t : ℝ) : ℝ := (1 - R * S + Real.sqrt ((S - R) ^ 2 * (1 - t) + 4 * R ^ 2 * S ^ 2 * t)) / 4
def tauEig2m (R S t : ℝ) : ℝ := (1 - R * S - Real.sqrt ((S - R) ^ 2 * (1 - t) + 4 * R ^ 2 * S ^ 2 * t)) / 4

/-- Entropy of `τ_t` in nats: `H(τ_t) = ∑ f(λ_i(t))`. -/
def tauEntropy (R S t : ℝ) : ℝ :=
  fNat (tauEig1p R S t) + fNat (tauEig1m R S t) + fNat (tauEig2p R S t) + fNat (tauEig2m R S t)

/-- At `t = 0` (for `0 ≤ R < S < 1`), `tauEntropy R S 0 = bNat R + bNat S`. -/
theorem tauEntropy_zero {R S : ℝ} (hR0 : 0 ≤ R) (hRS : R < S) (hS1 : S < 1) :
    tauEntropy R S 0 = bNat R + bNat S := by
  have h1p : tauEig1p R S 0 = ((1 + R) / 2) * ((1 + S) / 2) := by
    unfold tauEig1p; norm_num; ring
  have h1m : tauEig1m R S 0 = ((1 - R) / 2) * ((1 - S) / 2) := by
    unfold tauEig1m; norm_num; ring
  have h2p : tauEig2p R S 0 = ((1 - R) / 2) * ((1 + S) / 2) := by
    unfold tauEig2p
    have hsq : Real.sqrt ((S - R) ^ 2 * (1 - 0) + 4 * R ^ 2 * S ^ 2 * 0) = S - R := by
      simp [Real.sqrt_sq (by linarith : 0 ≤ S - R)]
    rw [hsq]; ring
  have h2m : tauEig2m R S 0 = ((1 + R) / 2) * ((1 - S) / 2) := by
    unfold tauEig2m
    have hsq : Real.sqrt ((S - R) ^ 2 * (1 - 0) + 4 * R ^ 2 * S ^ 2 * 0) = S - R := by
      simp [Real.sqrt_sq (by linarith : 0 ≤ S - R)]
    rw [hsq]; ring
  unfold tauEntropy fNat bNat hNat
  rw [h1p, h1m, h2p, h2m]
  have hpR : 0 < (1 + R) / 2 := by linarith
  have hmR : 0 < (1 - R) / 2 := by linarith
  have hpS : 0 < (1 + S) / 2 := by linarith
  have hmS : 0 < (1 - S) / 2 := by linarith
  rw [Real.log_mul hpR.ne' hpS.ne', Real.log_mul hmR.ne' hmS.ne',
    Real.log_mul hmR.ne' hpS.ne', Real.log_mul hpR.ne' hmS.ne']
  have eR : 1 - (1 + R) / 2 = (1 - R) / 2 := by ring
  have eS : 1 - (1 + S) / 2 = (1 - S) / 2 := by ring
  rw [eR, eS]
  ring

/-- Partial transpose of any rank-1 pure state `|ψ⟩⟨ψ|` is block-positive:
    `⟨u ⊗ v | (|ψ⟩⟨ψ|)^Γ | u ⊗ v⟩ = |⟨u ⊗ v̄ | ψ⟩|² ≥ 0`. -/
theorem pureState_transposeOutput_blockPositive (ψ : Fin 2 × Fin 2 → ℂ) :
    IsBlockPositive (transposeOutput (Matrix.of fun p q => ψ p * star (ψ q))) := by
  constructor
  · rw [Matrix.IsHermitian]
    ext p q
    simp only [Matrix.conjTranspose_apply, transposeOutput, Matrix.of_apply, star_mul', star_star]
    ring
  · intro u v
    let z : ℂ := ∑ a : Fin 2, ∑ b : Fin 2, star (u a) * v b * ψ (a, b)
    have hcalc : star (fun p : Fin 2 × Fin 2 => u p.1 * v p.2) ⬝ᵥ
        (transposeOutput (Matrix.of fun p q => ψ p * star (ψ q)) *ᵥ
          fun p : Fin 2 × Fin 2 => u p.1 * v p.2) = z * star z := by
      simp only [dotProduct, Matrix.mulVec, transposeOutput, Matrix.of_apply, Fintype.sum_prod_type,
        Pi.star_apply, star_mul', z, star_sum, star_star, Finset.sum_mul, Finset.mul_sum]
      simp only [Fin.sum_univ_two]
      ring
    rw [hcalc, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg z

/-- Helper: exact derivative of `tauEntropy R S` at `t = 0` for `0 < R < S < 1`. -/
theorem tauEntropy_hasDerivAt_zero {R S : ℝ} (hR0 : 0 < R) (hRS : R < S) (hS1 : S < 1) :
    HasDerivAt (tauEntropy R S)
      (((R + S) / 8) * Real.log (((1 + R) * (1 + S)) / ((1 - R) * (1 - S))) +
       (((S - R) ^ 2 - 4 * R ^ 2 * S ^ 2) / (8 * (S - R))) *
         Real.log (((1 - R) * (1 + S)) / ((1 + R) * (1 - S)))) 0 := by
  have hSR_pos : 0 < S - R := by linarith
  have h1p0 : tauEig1p R S 0 = ((1 + R) * (1 + S)) / 4 := by unfold tauEig1p; norm_num; ring
  have h1m0 : tauEig1m R S 0 = ((1 - R) * (1 - S)) / 4 := by unfold tauEig1m; norm_num; ring
  have h2p0 : tauEig2p R S 0 = ((1 - R) * (1 + S)) / 4 := by
    unfold tauEig2p
    have hsq : Real.sqrt ((S - R) ^ 2 * (1 - 0) + 4 * R ^ 2 * S ^ 2 * 0) = S - R := by
      simp [Real.sqrt_sq hSR_pos.le]
    rw [hsq]; ring
  have h2m0 : tauEig2m R S 0 = ((1 + R) * (1 - S)) / 4 := by
    unfold tauEig2m
    have hsq : Real.sqrt ((S - R) ^ 2 * (1 - 0) + 4 * R ^ 2 * S ^ 2 * 0) = S - R := by
      simp [Real.sqrt_sq hSR_pos.le]
    rw [hsq]; ring
  have hsq1 : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t)) (-(1 / 2)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
    exact (hlin.sqrt (by norm_num : (1 - (0 : ℝ)) ≠ 0)).congr_deriv (by norm_num)
  have hsq2 : HasDerivAt (fun t : ℝ => Real.sqrt ((S - R) ^ 2 * (1 - t) + 4 * R ^ 2 * S ^ 2 * t))
      ((4 * R ^ 2 * S ^ 2 - (S - R) ^ 2) / (2 * (S - R))) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => (S - R) ^ 2 * (1 - t) + 4 * R ^ 2 * S ^ 2 * t)
        (4 * R ^ 2 * S ^ 2 - (S - R) ^ 2) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (S - R) ^ 2 * (1 - t)) ((S - R) ^ 2 * (-1)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).const_mul ((S - R) ^ 2)
      have h2 : HasDerivAt (fun t : ℝ => 4 * R ^ 2 * S ^ 2 * t) (4 * R ^ 2 * S ^ 2 * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_mul (4 * R ^ 2 * S ^ 2)
      exact (h1.add h2).congr_deriv (by ring)
    have hne : (S - R) ^ 2 * (1 - (0 : ℝ)) + 4 * R ^ 2 * S ^ 2 * 0 ≠ 0 := by
      have : 0 < (S - R) ^ 2 := sq_pos_of_pos hSR_pos
      linarith
    have hs := hlin.sqrt hne
    have hval : Real.sqrt ((S - R) ^ 2 * (1 - (0 : ℝ)) + 4 * R ^ 2 * S ^ 2 * 0) = S - R := by
      simp [Real.sqrt_sq hSR_pos.le]
    rw [hval] at hs
    exact hs.congr_deriv (by ring)
  have hd1p : HasDerivAt (tauEig1p R S) (-(R + S) / 8) 0 := by
    have h : HasDerivAt (fun t : ℝ => (1 + R * S + (R + S) * Real.sqrt (1 - t)) / 4)
        ((R + S) * (-(1 / 2)) / 4) 0 :=
      ((hsq1.const_mul (R + S)).const_add (1 + R * S)).div_const 4
    exact h.congr_deriv (by ring)
  have hd1m : HasDerivAt (tauEig1m R S) ((R + S) / 8) 0 := by
    have h : HasDerivAt (fun t : ℝ => (1 + R * S - (R + S) * Real.sqrt (1 - t)) / 4)
        (-((R + S) * (-(1 / 2))) / 4) 0 :=
      ((hsq1.const_mul (R + S)).const_sub (1 + R * S)).div_const 4
    exact h.congr_deriv (by ring)
  have hd2p : HasDerivAt (tauEig2p R S) ((4 * R ^ 2 * S ^ 2 - (S - R) ^ 2) / (8 * (S - R))) 0 := by
    have h : HasDerivAt (fun t : ℝ =>
        (1 - R * S + Real.sqrt ((S - R) ^ 2 * (1 - t) + 4 * R ^ 2 * S ^ 2 * t)) / 4)
        (((4 * R ^ 2 * S ^ 2 - (S - R) ^ 2) / (2 * (S - R))) / 4) 0 :=
      (hsq2.const_add (1 - R * S)).div_const 4
    exact h.congr_deriv (by field_simp [hSR_pos.ne']; ring)
  have hd2m : HasDerivAt (tauEig2m R S) (((S - R) ^ 2 - 4 * R ^ 2 * S ^ 2) / (8 * (S - R))) 0 := by
    have h : HasDerivAt (fun t : ℝ =>
        (1 - R * S - Real.sqrt ((S - R) ^ 2 * (1 - t) + 4 * R ^ 2 * S ^ 2 * t)) / 4)
        (-((4 * R ^ 2 * S ^ 2 - (S - R) ^ 2) / (2 * (S - R))) / 4) 0 :=
      (hsq2.const_sub (1 - R * S)).div_const 4
    exact h.congr_deriv (by field_simp [hSR_pos.ne']; ring)
  have hf : ∀ {z : ℝ}, 0 < z → HasDerivAt fNat (-(Real.log z + 1)) z := by
    intro z hz
    have hl : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log z + z * z⁻¹) z :=
      (hasDerivAt_id z).mul (Real.hasDerivAt_log hz.ne')
    have hneg : HasDerivAt (fun x : ℝ => -(x * Real.log x)) (-(1 * Real.log z + z * z⁻¹)) z := hl.neg
    have heq : fNat = fun x : ℝ => -(x * Real.log x) := by ext x; unfold fNat; ring
    rw [heq]
    exact hneg.congr_deriv (by field_simp [hz.ne'])
  have hp1p : 0 < tauEig1p R S 0 := by rw [h1p0]; nlinarith
  have hp1m : 0 < tauEig1m R S 0 := by rw [h1m0]; nlinarith
  have hp2p : 0 < tauEig2p R S 0 := by rw [h2p0]; nlinarith
  have hp2m : 0 < tauEig2m R S 0 := by rw [h2m0]; nlinarith
  have hsum : HasDerivAt (tauEntropy R S)
      (-(Real.log (tauEig1p R S 0) + 1) * (-(R + S) / 8) +
       -(Real.log (tauEig1m R S 0) + 1) * ((R + S) / 8) +
       -(Real.log (tauEig2p R S 0) + 1) * ((4 * R ^ 2 * S ^ 2 - (S - R) ^ 2) / (8 * (S - R))) +
       -(Real.log (tauEig2m R S 0) + 1) * (((S - R) ^ 2 - 4 * R ^ 2 * S ^ 2) / (8 * (S - R)))) 0 := by
    unfold tauEntropy
    exact ((((hf hp1p).comp 0 hd1p).add ((hf hp1m).comp 0 hd1m)).add ((hf hp2p).comp 0 hd2p)).add
      ((hf hp2m).comp 0 hd2m)
  refine hsum.congr_deriv ?_
  rw [h1p0, h1m0, h2p0, h2m0]
  have hl1 : Real.log (((1 + R) * (1 + S)) / 4) - Real.log (((1 - R) * (1 - S)) / 4) =
      Real.log (((1 + R) * (1 + S)) / ((1 - R) * (1 - S))) := by
    rw [← Real.log_div (by nlinarith) (by nlinarith)]
    congr 1; field_simp
  have hl2 : Real.log (((1 - R) * (1 + S)) / 4) - Real.log (((1 + R) * (1 - S)) / 4) =
      Real.log (((1 - R) * (1 + S)) / ((1 + R) * (1 - S))) := by
    rw [← Real.log_div (by nlinarith) (by nlinarith)]
    congr 1; field_simp
  linear_combination
    ((R + S) / 8) * hl1 + (((S - R) ^ 2 - 4 * R ^ 2 * S ^ 2) / (8 * (S - R))) * hl2

set_option maxHeartbeats 400000 in
/-- **Theorem 4(1) (One-sided sharpness at `R = 1/2`, arbitrarily close to `S = 1`):**
    For every `R ∈ (1/2, 1)` and every `ε₀ > 0`, there exist `S ∈ (max R (1 - ε₀), 1)`
    and `t ∈ (0, 1)` such that the two-qubit state `τ_t = (D_R ⊗ D_S)(|ψ_t⟩⟨ψ_t|^Γ)` has
    block-positive rescaling `(D_{1/R} ⊗ D_{1/S})(τ_t)`, all four eigenvalues strictly positive,
    and `H(τ_t) < b(R) + b(S)`. -/
theorem thm_barrier_one_sided_sharpness {R : ℝ} (hR1 : 1 / 2 < R) (hR2 : R < 1)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ S : ℝ, max R (1 - ε₀) < S ∧ S < 1 ∧
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        0 < tauEig1p R S t ∧ 0 < tauEig1m R S t ∧ 0 < tauEig2p R S t ∧ 0 < tauEig2m R S t ∧
        tauEntropy R S t < bNat R + bNat S := by
  let δ : ℝ := (2 * R ^ 2 + R - 1) / (8 * (1 - R))
  have hδ : 0 < δ := div_pos (by nlinarith) (by linarith)
  let M : ℝ := Real.log (4 / (1 - R)) + (1 / (1 - R)) * Real.log (4 / (1 - R)) + 1
  have hM_pos : 0 < M := by
    have h4 : 1 < 4 / (1 - R) := (one_lt_div (by linarith)).mpr (by linarith)
    have hlog : 0 < Real.log (4 / (1 - R)) := Real.log_pos h4
    have hdiv : 0 < 1 / (1 - R) := by positivity
    nlinarith
  let ε : ℝ := min (ε₀ / 2) (min ((1 - R) / 2) (min ((2 * R ^ 2 + R - 1) / 4) (Real.exp (-(4 * M / δ)))))
  have hε_pos : 0 < ε := by
    refine lt_min (by linarith) (lt_min (by linarith) (lt_min (by nlinarith) (Real.exp_pos _)))
  have hε_le0 : ε ≤ ε₀ / 2 := min_le_left _ _
  have hε_le1 : ε ≤ (1 - R) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le2 : ε ≤ (2 * R ^ 2 + R - 1) / 4 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_le3 : ε ≤ Real.exp (-(4 * M / δ)) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  let S : ℝ := 1 - ε
  have hRS : R < S := by unfold S; linarith
  have hS_eps : 1 - ε₀ < S := by unfold S; linarith
  have hS_max : max R (1 - ε₀) < S := max_lt hRS hS_eps
  have hS1 : S < 1 := by unfold S; linarith
  have hS_half : 1 / 2 < S := by linarith
  have hSR_lo : (1 - R) / 2 ≤ S - R := by unfold S; linarith
  have hSR_hi : S - R ≤ 1 - R := by unfold S; linarith
  let D0 : ℝ := ((R + S) / 8) * Real.log (((1 + R) * (1 + S)) / ((1 - R) * (1 - S))) +
    (((S - R) ^ 2 - 4 * R ^ 2 * S ^ 2) / (8 * (S - R))) *
      Real.log (((1 - R) * (1 + S)) / ((1 + R) * (1 - S)))
  have hD0_neg : D0 < 0 := by
    have hl1 : Real.log (((1 + R) * (1 + S)) / ((1 - R) * (1 - S))) =
        Real.log (((1 + R) * (1 + S)) / (1 - R)) + Real.log (1 / ε) := by
      have h1S : 1 - S = ε := by unfold S; ring
      rw [h1S, ← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have hl2 : Real.log (((1 - R) * (1 + S)) / ((1 + R) * (1 - S))) =
        Real.log (((1 - R) * (1 + S)) / (1 + R)) + Real.log (1 / ε) := by
      have h1S : 1 - S = ε := by unfold S; ring
      rw [h1S, ← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have hcoeff_eq : (R + S) / 8 + ((S - R) ^ 2 - 4 * R ^ 2 * S ^ 2) / (8 * (S - R)) =
        S * ((S - R) - 2 * R ^ 2 * S) / (4 * (S - R)) := by
      have hne : S - R ≠ 0 := by linarith
      field_simp; ring
    have hcoeff_neg : S * ((S - R) - 2 * R ^ 2 * S) / (4 * (S - R)) ≤ -(δ / 2) := by
      have hnum : (S - R) - 2 * R ^ 2 * S ≤ -(2 * R ^ 2 + R - 1) / 2 := by
        have h1 : (S - R) - 2 * R ^ 2 * S = -(2 * R ^ 2 + R - 1) + (2 * R ^ 2 - 1) * ε := by
          unfold S; ring
        have h2 : (2 * R ^ 2 - 1) * ε ≤ ε := by
          have : 2 * R ^ 2 - 1 ≤ 1 := by nlinarith [hR2]
          nlinarith [hε_pos]
        linarith
      have hmul : S * ((S - R) - 2 * R ^ 2 * S) ≤ -(2 * R ^ 2 + R - 1) / 4 := by
        nlinarith [hS_half]
      have hdiv : S * ((S - R) - 2 * R ^ 2 * S) / (4 * (S - R)) ≤
          (-(2 * R ^ 2 + R - 1) / 4) / (4 * (1 - R)) := by
        calc S * ((S - R) - 2 * R ^ 2 * S) / (4 * (S - R))
            ≤ (-(2 * R ^ 2 + R - 1) / 4) / (4 * (S - R)) :=
              div_le_div_of_nonneg_right hmul (by linarith)
          _ ≤ (-(2 * R ^ 2 + R - 1) / 4) / (4 * (1 - R)) := by
              rw [div_le_div_iff₀ (by linarith) (by linarith)]
              nlinarith
      have hδ_eq : (-(2 * R ^ 2 + R - 1) / 4) / (4 * (1 - R)) = -(δ / 2) := by
        have h1R : 1 - R ≠ 0 := by linarith
        unfold δ; field_simp; ring
      linarith
    have hlog_eps : 4 * M / δ ≤ Real.log (1 / ε) := by
      rw [Real.log_div one_ne_zero hε_pos.ne', Real.log_one, zero_sub]
      have hle := Real.log_le_log hε_pos hε_le3
      rw [Real.log_exp] at hle
      linarith
    have hb1 : ((R + S) / 8) * Real.log (((1 + R) * (1 + S)) / (1 - R)) ≤ Real.log (4 / (1 - R)) := by
      have hlog_le : Real.log (((1 + R) * (1 + S)) / (1 - R)) ≤ Real.log (4 / (1 - R)) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by nlinarith) (by linarith))
      have hlog_nn : 0 ≤ Real.log (4 / (1 - R)) :=
        Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
      nlinarith
    have hb2 : (((S - R) ^ 2 - 4 * R ^ 2 * S ^ 2) / (8 * (S - R))) *
        Real.log (((1 - R) * (1 + S)) / (1 + R)) ≤ (1 / (1 - R)) * Real.log (4 / (1 - R)) := by
      have hneg_c : ((S - R) ^ 2 - 4 * R ^ 2 * S ^ 2) / (8 * (S - R)) ≤ 0 := by
        refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith only [hRS])
        have h1 : S - R < 1 / 2 := by linarith only [hR1, hS1]
        have h2 : 1 / 2 < 2 * R * S := by nlinarith only [hR1, hRS]
        nlinarith only [h1, h2, hRS]
      have hbound_c : -(((S - R) ^ 2 - 4 * R ^ 2 * S ^ 2) / (8 * (S - R))) ≤ 1 / (1 - R) := by
        rw [← neg_div, div_le_div_iff₀ (by linarith only [hRS]) (by linarith only [hR2])]
        have hRS1 : R * S < 1 := by nlinarith only [hR1, hR2, hS1]
        have h4 : 4 * R ^ 2 * S ^ 2 - (S - R) ^ 2 ≤ 4 := by
          nlinarith only [hRS1, sq_nonneg (S - R), mul_pos (by linarith only [hR1] : 0 < R) (by linarith only [hR1, hRS] : 0 < S)]
        have h8 : 4 * (1 - R) ≤ 8 * (S - R) := by linarith only [hSR_lo]
        nlinarith only [h4, h8, hR2]
      have hlog_ge : -Real.log (4 / (1 - R)) ≤ Real.log (((1 - R) * (1 + S)) / (1 + R)) := by
        rw [← Real.log_inv]
        refine Real.log_le_log (by positivity) ?_
        rw [inv_div, div_le_div_iff₀ (by norm_num) (by linarith only [hR1])]
        nlinarith only [hR1, hR2, hS_half]
      have hlog_nn : 0 ≤ Real.log (4 / (1 - R)) :=
        Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
      set c2 := ((S - R) ^ 2 - 4 * R ^ 2 * S ^ 2) / (8 * (S - R))
      set L2 := Real.log (((1 - R) * (1 + S)) / (1 + R))
      set L4 := Real.log (4 / (1 - R))
      calc c2 * L2 ≤ c2 * (-L4) := mul_le_mul_of_nonpos_left hlog_ge hneg_c
        _ = (-c2) * L4 := by ring
        _ ≤ (1 / (1 - R)) * L4 := mul_le_mul_of_nonneg_right hbound_c hlog_nn
    have hrew : D0 = (((R + S) / 8) * Real.log (((1 + R) * (1 + S)) / (1 - R)) +
        (((S - R) ^ 2 - 4 * R ^ 2 * S ^ 2) / (8 * (S - R))) *
          Real.log (((1 - R) * (1 + S)) / (1 + R))) +
        (S * ((S - R) - 2 * R ^ 2 * S) / (4 * (S - R))) * Real.log (1 / ε) := by
      unfold D0; rw [hl1, hl2]; linear_combination Real.log (1 / ε) * hcoeff_eq
    rw [hrew]
    have hlog_pos : 0 < Real.log (1 / ε) := by
      have : 0 < 4 * M / δ := by positivity
      linarith
    have hneg_prod : (S * ((S - R) - 2 * R ^ 2 * S) / (4 * (S - R))) * Real.log (1 / ε) ≤ -2 * M := by
      calc (S * ((S - R) - 2 * R ^ 2 * S) / (4 * (S - R))) * Real.log (1 / ε)
          ≤ (-(δ / 2)) * Real.log (1 / ε) := mul_le_mul_of_nonneg_right hcoeff_neg hlog_pos.le
        _ ≤ (-(δ / 2)) * (4 * M / δ) := mul_le_mul_of_nonpos_left hlog_eps (by linarith)
        _ = -2 * M := by field_simp; ring
    linarith
  refine ⟨S, hS_max, hS1, ?_⟩
  have hd0 := tauEntropy_hasDerivAt_zero (by linarith) hRS hS1
  have htend := hd0.tendsto_slope_zero_right
  have hev_lt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t⁻¹ • (tauEntropy R S t - tauEntropy R S 0) < 0 := by
    simpa only [zero_add] using htend.eventually (Iio_mem_nhds hD0_neg)
  have hcont1p : Continuous (tauEig1p R S) := by
    unfold tauEig1p; fun_prop
  have hcont1m : Continuous (tauEig1m R S) := by
    unfold tauEig1m; fun_prop
  have hcont2p : Continuous (tauEig2p R S) := by
    unfold tauEig2p; fun_prop
  have hcont2m : Continuous (tauEig2m R S) := by
    unfold tauEig2m; fun_prop
  have hpos1p : 0 < tauEig1p R S 0 := by unfold tauEig1p; norm_num; nlinarith
  have hpos1m : 0 < tauEig1m R S 0 := by unfold tauEig1m; norm_num; nlinarith
  have hpos2p : 0 < tauEig2p R S 0 := by
    unfold tauEig2p
    have hsq : Real.sqrt ((S - R) ^ 2 * (1 - 0) + 4 * R ^ 2 * S ^ 2 * 0) = S - R := by
      simp [Real.sqrt_sq (by linarith : 0 ≤ S - R)]
    rw [hsq]; nlinarith
  have hpos2m : 0 < tauEig2m R S 0 := by
    unfold tauEig2m
    have hsq : Real.sqrt ((S - R) ^ 2 * (1 - 0) + 4 * R ^ 2 * S ^ 2 * 0) = S - R := by
      simp [Real.sqrt_sq (by linarith : 0 ≤ S - R)]
    rw [hsq]; nlinarith
  have hev_all : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t < 1 ∧ 0 < tauEig1p R S t ∧ 0 < tauEig1m R S t ∧ 0 < tauEig2p R S t ∧ 0 < tauEig2m R S t ∧
      t⁻¹ * (tauEntropy R S t - tauEntropy R S 0) < 0 := by
    filter_upwards [hev_lt,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      nhdsWithin_le_nhds (hcont1p.continuousAt.eventually (Ioi_mem_nhds hpos1p)),
      nhdsWithin_le_nhds (hcont1m.continuousAt.eventually (Ioi_mem_nhds hpos1m)),
      nhdsWithin_le_nhds (hcont2p.continuousAt.eventually (Ioi_mem_nhds hpos2p)),
      nhdsWithin_le_nhds (hcont2m.continuousAt.eventually (Ioi_mem_nhds hpos2m))]
      with t hlt h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5, by simpa [smul_eq_mul] using hlt⟩
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
  obtain ⟨t, ht_pos, ht1, hp1, hp2, hp3, hp4, hsl⟩ :=
    hne.nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin hev_all)
  refine ⟨t, ht_pos, ht1, hp1, hp2, hp3, hp4, ?_⟩
  rw [← tauEntropy_zero (by linarith) hRS hS1]
  have hdiff : tauEntropy R S t - tauEntropy R S 0 < 0 := by
    have hinv : 0 < t⁻¹ := inv_pos.mpr ht_pos
    nlinarith
  linarith

/-! ### Theorem 4(2): Exact Rational Separable Barrier States at `R = 13/20` -/

/-- Steering quadratic `Q(u) = R²(R + r u)² - (R r + t₃ u)² - t₁²(1 - u²)` from Theorem 4(2). -/
def barrierQuad (R r t1 t3 u : ℝ) : ℝ :=
  R ^ 2 * (R + r * u) ^ 2 - (R * r + t3 * u) ^ 2 - t1 ^ 2 * (1 - u ^ 2)

/-- **Theorem 4(2) (Exact rational algebraic properties of `τ_*` and `τ_*'` at `R = 13/20`):**
    1. Boundary state `τ_*` (`R = 13/20, r = 19/40, t₁ = 36/125, t₃ = 169/400`):
       `d₀₀ = 949/400 > 0`, `d₁₁ = 189/400 > 0`, `d₀₁ = 231/400 > 0`,
       `det_{01,10} = 6921/4000000 > 0` (PSD), `det_PT = 3156921/4000000 > 0` (PPT / separable),
       and `Q(u) = (3771/16000000)(1 - u²) ≥ 0` on `[-1, 1]` vanishing solely at `u = ±1`.
    2. Perturbed state `τ_*'` (`t₃' = 4223/10000`):
       `d₀₀ = 23723/10000 > 0`, `d₁₁ = 4723/10000 > 0`, `d₀₁ = 5777/10000 > 0`,
       `det_{01,10} = 196129/10^8 > 0` (PSD), `det_PT = 78866129/10^8 > 0` (PPT / separable),
       and `Q(u) > 0` strictly for ALL `u ∈ [-1, 1]` (strictly block-positive!). -/
theorem thm_barrier_rational_states :
    let R : ℝ := 13 / 20
    let r : ℝ := 19 / 40
    let t1 : ℝ := 36 / 125
    let t3 : ℝ := 169 / 400
    let t3' : ℝ := 4223 / 10000
    -- Part (a): boundary state τ_*
    let c3 := t3 - r ^ 2
    let d00 := (1 + r) ^ 2 + c3
    let d11 := (1 - r) ^ 2 + c3
    let d01 := 1 - t3
    (d00 = 949 / 400 ∧ d11 = 189 / 400 ∧ d01 = 231 / 400 ∧
      d01 ^ 2 - 4 * t1 ^ 2 = 6921 / 4000000 ∧
      d00 * d11 - 4 * t1 ^ 2 = 3156921 / 4000000 ∧
      (∀ u : ℝ, barrierQuad R r t1 t3 u = (3771 / 16000000) * (1 - u ^ 2)) ∧
      (∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ barrierQuad R r t1 t3 u) ∧
      (∀ u : ℝ, barrierQuad R r t1 t3 u = 0 ↔ u = 1 ∨ u = -1)) ∧
    -- Part (b): strictly block-positive state τ_*'
    let c3' := t3' - r ^ 2
    let d00' := (1 + r) ^ 2 + c3'
    let d11' := (1 - r) ^ 2 + c3'
    let d01' := 1 - t3'
    (d00' = 23723 / 10000 ∧ d11' = 4723 / 10000 ∧ d01' = 5777 / 10000 ∧
      d01' ^ 2 - 4 * t1 ^ 2 = 196129 / 100000000 ∧
      d00' * d11' - 4 * t1 ^ 2 = 78866129 / 100000000 ∧
      (∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 < barrierQuad R r t1 t3' u)) := by
  intro R r t1 t3 t3' c3 d00 d11 d01
  refine ⟨⟨by norm_num [d00, c3, t3, r], by norm_num [d11, c3, t3, r], by norm_num [d01, t3],
    by norm_num [d01, t3, t1], by norm_num [d00, d11, c3, t3, r, t1], ?_, ?_, ?_⟩,
    ⟨by norm_num [t3', r], by norm_num [t3', r], by norm_num [t3'],
    by norm_num [t3', t1], by norm_num [t3', r, t1], ?_⟩⟩
  · intro u; unfold barrierQuad; dsimp only [R, r, t1, t3]; ring
  · intro u hu
    have hq : barrierQuad R r t1 t3 u = (3771 / 16000000) * (1 - u ^ 2) := by
      unfold barrierQuad; dsimp only [R, r, t1, t3]; ring
    rw [hq]
    nlinarith [hu.1, hu.2]
  · intro u
    have hq : barrierQuad R r t1 t3 u = (3771 / 16000000) * (1 - u ^ 2) := by
      unfold barrierQuad; dsimp only [R, r, t1, t3]; ring
    rw [hq]
    constructor
    · intro h
      have h1 : (1 - u) * (1 + u) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl) <;> norm_num
  · intro u hu
    -- `Q'(u) = A₂ u² + A₁ u + A₀` is strictly concave (`A₂ < 0`) with `Q'(±1) > 0`!
    -- Write `Q'(u) = ((1+u)/2) Q'(1) + ((1-u)/2) Q'(-1) + (-A₂)(1 - u²) > 0`!
    have hid : barrierQuad R r t1 t3' u =
        ((1 + u) / 2) * (14623 / 50000000) + ((1 - u) / 2) * (2273 / 50000000) +
        (26691 / 400000000) * (1 - u ^ 2) := by
      unfold barrierQuad; dsimp only [R, r, t1, t3']; ring
    rw [hid]
    nlinarith [hu.1, hu.2]

/-! ### Theorem 4(2, Onset Uniqueness): Strict Monotonicity of the Rank-3 Corner Violation -/

/-- Binary entropy deficit `Δ_D(z) = (1 + z) ln(1 + z) + (1 - z) ln(1 - z) = 2(ln 2 - b(z))`. -/
def deltaD (z : ℝ) : ℝ :=
  (1 + z) * Real.log (1 + z) + (1 - z) * Real.log (1 - z)

/-- Normalized rank-3 corner gap in terms of `k = (1 - R²) / (1 + R²) ∈ (0, 1/2]`:
    `2 ln 2 - (1/k)(Δ_D(√(1 - k²)) - Δ_D(√(1 - 2 k² / (1 - k))))`. -/
def rank3NormalizedGap (k : ℝ) : ℝ :=
  2 * Real.log 2 - (1 / k) * (deltaD (Real.sqrt (1 - k ^ 2)) - deltaD (Real.sqrt (1 - 2 * k ^ 2 / (1 - k))))

/-- Derivative of `x ↦ Δ_D(√x)` on `(0, 1)` equals `phiFun x`. -/
theorem hasDerivAt_deltaD_sqrt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t => deltaD (Real.sqrt t)) (phiFun x) x := by
  have h1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, deltaD (Real.sqrt t) = 2 * Real.log 2 - 2 * sNat t := by
    intro t ht
    have hrt_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    have hrt_lt1 : Real.sqrt t < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht.1.le ht.2
    have hp : 0 < 1 + Real.sqrt t := by linarith
    have hm : 0 < 1 - Real.sqrt t := by linarith
    unfold deltaD sNat bNat hNat
    have hrew : 1 - (1 + Real.sqrt t) / 2 = (1 - Real.sqrt t) / 2 := by ring
    rw [hrew, Real.log_div hp.ne' (by norm_num), Real.log_div hm.ne' (by norm_num)]
    ring
  have hd_s := hasDerivAt_sNat hx0 hx1
  have hd_rhs : HasDerivAt (fun t => 2 * Real.log 2 - 2 * sNat t) (phiFun x) x := by
    have h := (hd_s.const_mul 2).const_sub (2 * Real.log 2)
    exact h.congr_deriv (by ring)
  exact hd_rhs.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hx0 hx1) h1)

/-- Pointwise derivative `∂_k [k · phiFun (1 - v k²)] = (phiFun x - 1) / x > 0`
    for `x = 1 - v k² ∈ (0, 1)` (`v > 0, k > 0`). -/
theorem hasDerivAt_k_mul_phiFun {v k : ℝ} (hv : 0 < v) (hk : 0 < k) (hvk : v * k ^ 2 < 1) :
    HasDerivAt (fun s => s * phiFun (1 - v * s ^ 2))
      ((phiFun (1 - v * k ^ 2) - 1) / (1 - v * k ^ 2)) k := by
  set x := 1 - v * k ^ 2
  have hx0 : 0 < x := by linarith
  have hx1 : x < 1 := by
    have hpos : 0 < v * k ^ 2 := mul_pos hv (sq_pos_of_pos hk)
    linarith
  have hd_x : HasDerivAt (fun s => 1 - v * s ^ 2) (-2 * v * k) k := by
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * k) k := by
      simpa using hasDerivAt_pow 2 k
    exact ((hsq.const_mul v).const_sub 1).congr_deriv (by ring)
  have hd_phi : HasDerivAt phiFun ((1 / (1 - x) - phiFun x) / (2 * x)) x :=
    hasDerivAt_phiFun hx0 hx1
  have hcomp : HasDerivAt (fun s => phiFun (1 - v * s ^ 2))
      (((1 / (1 - x) - phiFun x) / (2 * x)) * (-2 * v * k)) k :=
    HasDerivAt.comp (h₂ := phiFun) (h := fun s => 1 - v * s ^ 2) k hd_phi hd_x
  have hmul := (hasDerivAt_id k).mul hcomp
  refine hmul.congr_deriv ?_
  have h1x : 1 - x = v * k ^ 2 := by unfold x; ring
  have hxne : x ≠ 0 := hx0.ne'
  have h1xne : 1 - x ≠ 0 := by rw [h1x]; positivity
  have hvne : v ≠ 0 := hv.ne'
  have hkne : k ≠ 0 := hk.ne'
  change 1 * phiFun x + k * (((1 / (1 - x) - phiFun x) / (2 * x)) * (-2 * v * k)) = (phiFun x - 1) / x
  rw [h1x] at h1xne ⊢
  field_simp; ring

/-- For fixed `v > 0`, `k ↦ k * phiFun (1 - v * k²)` is strictly increasing on `{k > 0 | v k² < 1}`. -/
theorem strictMono_k_mul_phiFun {v k₁ k₂ : ℝ} (hv : 0 < v) (hk₁ : 0 < k₁) (hk12 : k₁ < k₂)
    (hvk₂ : v * k₂ ^ 2 < 1) :
    k₁ * phiFun (1 - v * k₁ ^ 2) < k₂ * phiFun (1 - v * k₂ ^ 2) := by
  have hdiff : ∀ s ∈ Set.Icc k₁ k₂,
      HasDerivAt (fun t => t * phiFun (1 - v * t ^ 2))
        ((phiFun (1 - v * s ^ 2) - 1) / (1 - v * s ^ 2)) s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hk₁ hs.1
    have hvs : v * s ^ 2 < 1 := by
      have hs2 : s ^ 2 ≤ k₂ ^ 2 := by nlinarith [hs.2, hs0]
      nlinarith [hv, hvk₂, hs2]
    exact hasDerivAt_k_mul_phiFun hv hs0 hvs
  have hpos : ∀ s ∈ Set.Ioo k₁ k₂, 0 < (phiFun (1 - v * s ^ 2) - 1) / (1 - v * s ^ 2) := by
    intro s hs
    have hs0 : 0 < s := lt_trans hk₁ hs.1
    have hx0 : 0 < 1 - v * s ^ 2 := by
      have hs2 : s ^ 2 ≤ k₂ ^ 2 := by nlinarith [hs.2, hs0]
      nlinarith [hv, hvk₂, hs2]
    have hx1 : 1 - v * s ^ 2 < 1 := by
      have hpos : 0 < v * s ^ 2 := mul_pos hv (sq_pos_of_pos hs0)
      linarith
    have hphi := phiFun_ge_one_add_third hx0.le hx1
    exact div_pos (by linarith) hx0
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc k₁ k₂)
    (fun s hs => (hdiff s hs).continuousAt.continuousWithinAt)
    (fun s hs => by
      rw [interior_Icc] at hs
      rw [(hdiff s ⟨hs.1.le, hs.2.le⟩).deriv]
      exact hpos s hs)
  exact hmono ⟨le_rfl, hk12.le⟩ ⟨hk12.le, le_rfl⟩ hk12

set_option maxHeartbeats 400000 in
/-- **Theorem 4(2, Onset Uniqueness):**
    `rank3NormalizedGap` is strictly decreasing in `k ∈ (0, 1/2)` (hence strictly increasing in
    `R ∈ (1/√3, 1)`). Consequently, any two points `k₁ < k₂` in `(0, 1/2)` with opposite signs
    of `rank3NormalizedGap` bracket a unique crossing. -/
theorem thm_barrier_rank3_onset_strictAnti :
    StrictAntiOn rank3NormalizedGap (Set.Ioo 0 (1 / 2)) := by
  intro k₁ hk₁ k₂ hk₂ hk12
  have hcont_k : ∀ k ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ContinuousOn (fun v => k * phiFun (1 - v * k ^ 2)) (Set.Icc 1 (2 / (1 - k))) := by
    intro k hk v hv
    have h1k : 0 < 1 - k := by linarith [hk.2]
    have hx0 : 0 < 1 - v * k ^ 2 := by
      have h1 : v * k ^ 2 ≤ (2 / (1 - k)) * k ^ 2 := mul_le_mul_of_nonneg_right hv.2 (sq_nonneg k)
      have h2 : (2 / (1 - k)) * k ^ 2 < 1 := by
        rw [div_mul_eq_mul_div, div_lt_one h1k]; nlinarith [hk.1, hk.2]
      linarith
    have hx1 : 1 - v * k ^ 2 < 1 := by
      have : 0 < v * k ^ 2 := mul_pos (by linarith [hv.1]) (sq_pos_of_pos hk.1)
      linarith
    have hphi_c : ContinuousAt phiFun (1 - v * k ^ 2) := (hasDerivAt_phiFun hx0 hx1).continuousAt
    have hlin_c : ContinuousAt (fun t : ℝ => 1 - t * k ^ 2) v := by fun_prop
    exact (ContinuousAt.const_mul
      (ContinuousAt.comp (g := phiFun) (f := fun t : ℝ => 1 - t * k ^ 2) hphi_c hlin_c) k).continuousWithinAt
  -- By FTC, `(1/k)(Δ_D(√(1-k²)) - Δ_D(√(1 - 2k²/(1-k)))) = ∫_1^{2/(1-k)} k * phiFun (1 - v k²) dv`
  have hftc : ∀ k ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (1 / k) * (deltaD (Real.sqrt (1 - k ^ 2)) - deltaD (Real.sqrt (1 - 2 * k ^ 2 / (1 - k)))) =
      ∫ v in (1 : ℝ)..(2 / (1 - k)), k * phiFun (1 - v * k ^ 2) := by
    intro k hk
    have h1k : 0 < 1 - k := by linarith [hk.2]
    have hupper : 1 < 2 / (1 - k) := (one_lt_div h1k).mpr (by linarith [hk.1, hk.2])
    let F : ℝ → ℝ := fun v => -(1 / k) * deltaD (Real.sqrt (1 - v * k ^ 2))
    have hF_deriv : ∀ v ∈ Set.uIcc (1 : ℝ) (2 / (1 - k)),
        HasDerivAt F (k * phiFun (1 - v * k ^ 2)) v := by
      intro v hv
      rw [Set.uIcc_of_le hupper.le] at hv
      have hx0 : 0 < 1 - v * k ^ 2 := by
        have h1 : v * k ^ 2 ≤ (2 / (1 - k)) * k ^ 2 := mul_le_mul_of_nonneg_right hv.2 (sq_nonneg k)
        have h2 : (2 / (1 - k)) * k ^ 2 < 1 := by
          rw [div_mul_eq_mul_div, div_lt_one h1k]; nlinarith [hk.1, hk.2]
        linarith
      have hx1 : 1 - v * k ^ 2 < 1 := by
        have : 0 < v * k ^ 2 := mul_pos (by linarith [hv.1]) (sq_pos_of_pos hk.1)
        linarith
      have hd1 : HasDerivAt (fun t => 1 - t * k ^ 2) (-(k ^ 2)) v := by
        have := ((hasDerivAt_id v).mul_const (k ^ 2)).const_sub 1
        exact this.congr_deriv (by ring)
      have hd2 := (hasDerivAt_deltaD_sqrt hx0 hx1).comp v hd1
      have hd3 := hd2.const_mul (-(1 / k))
      refine hd3.congr_deriv ?_
      have hkne : k ≠ 0 := hk.1.ne'
      field_simp
    have hcont : ContinuousOn (fun v => k * phiFun (1 - v * k ^ 2)) (Set.uIcc 1 (2 / (1 - k))) := by
      rw [Set.uIcc_of_le hupper.le]; exact hcont_k k hk
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont.intervalIntegrable
    rw [hint]
    dsimp only [F]
    have h1 : 1 - 1 * k ^ 2 = 1 - k ^ 2 := by ring
    have h2 : 1 - 2 / (1 - k) * k ^ 2 = 1 - 2 * k ^ 2 / (1 - k) := by ring
    rw [h1, h2]
    ring
  unfold rank3NormalizedGap
  rw [hftc k₁ hk₁, hftc k₂ hk₂]
  have h1k₁ : 0 < 1 - k₁ := by linarith [hk₁.2]
  have h1k₂ : 0 < 1 - k₂ := by linarith [hk₂.2]
  have hu₁ : 1 < 2 / (1 - k₁) := (one_lt_div h1k₁).mpr (by linarith [hk₁.1, hk₁.2])
  have hu12 : 2 / (1 - k₁) < 2 / (1 - k₂) :=
    div_lt_div_of_pos_left (by norm_num) h1k₂ (by linarith)
  have hcont1 := hcont_k k₁ hk₁
  have hcont2 := hcont_k k₂ hk₂
  have hsplit : ∫ v in (1 : ℝ)..(2 / (1 - k₂)), k₂ * phiFun (1 - v * k₂ ^ 2) =
      (∫ v in (1 : ℝ)..(2 / (1 - k₁)), k₂ * phiFun (1 - v * k₂ ^ 2)) +
      (∫ v in (2 / (1 - k₁))..(2 / (1 - k₂)), k₂ * phiFun (1 - v * k₂ ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcont2.mono (Set.Icc_subset_Icc_right hu12.le)).intervalIntegrable_of_Icc hu₁.le)
      ((hcont2.mono (Set.Icc_subset_Icc_left hu₁.le)).intervalIntegrable_of_Icc hu12.le)).symm
  have hmono_part : ∫ v in (1 : ℝ)..(2 / (1 - k₁)), k₁ * phiFun (1 - v * k₁ ^ 2) ≤
      ∫ v in (1 : ℝ)..(2 / (1 - k₁)), k₂ * phiFun (1 - v * k₂ ^ 2) := by
    refine intervalIntegral.integral_mono_on hu₁.le (hcont1.intervalIntegrable_of_Icc hu₁.le)
      ((hcont2.mono (Set.Icc_subset_Icc_right hu12.le)).intervalIntegrable_of_Icc hu₁.le) ?_
    intro v hv
    have hv0 : 0 < v := by linarith [hv.1]
    have hvk2 : v * k₂ ^ 2 < 1 := by
      have h1 : v * k₂ ^ 2 ≤ (2 / (1 - k₂)) * k₂ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_trans hv.2 hu12.le) (sq_nonneg k₂)
      have h2 : (2 / (1 - k₂)) * k₂ ^ 2 < 1 := by rw [div_mul_eq_mul_div, div_lt_one h1k₂]; nlinarith [hk₂.1, hk₂.2]
      linarith
    exact (strictMono_k_mul_phiFun hv0 hk₁.1 hk12 hvk2).le
  have htail_pos : 0 < ∫ v in (2 / (1 - k₁))..(2 / (1 - k₂)), k₂ * phiFun (1 - v * k₂ ^ 2) := by
    have hlb : ∫ _v in (2 / (1 - k₁))..(2 / (1 - k₂)), k₂ ≤
        ∫ v in (2 / (1 - k₁))..(2 / (1 - k₂)), k₂ * phiFun (1 - v * k₂ ^ 2) := by
      refine intervalIntegral.integral_mono_on hu12.le intervalIntegrable_const
        ((hcont2.mono (Set.Icc_subset_Icc_left hu₁.le)).intervalIntegrable_of_Icc hu12.le) ?_
      intro v hv
      have hx0 : 0 < 1 - v * k₂ ^ 2 := by
        have h1 : v * k₂ ^ 2 ≤ (2 / (1 - k₂)) * k₂ ^ 2 := mul_le_mul_of_nonneg_right hv.2 (sq_nonneg k₂)
        have h2 : (2 / (1 - k₂)) * k₂ ^ 2 < 1 := by rw [div_mul_eq_mul_div, div_lt_one h1k₂]; nlinarith [hk₂.1, hk₂.2]
        linarith
      have hx1 : 1 - v * k₂ ^ 2 < 1 := by
        have : 0 < v * k₂ ^ 2 := mul_pos (by linarith [hv.1, hu₁]) (sq_pos_of_pos hk₂.1); linarith
      have hphi := phiFun_ge_one_add_third hx0.le hx1
      nlinarith [hk₂.1]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlb
    have hpos_const : 0 < (2 / (1 - k₂) - 2 / (1 - k₁)) * k₂ := mul_pos (by linarith) hk₂.1
    linarith
  linarith

/-! ### Theorem 4(3): Complete-Positivity Exclusion at Saturated Longitudinal Correlation -/

/-- **Theorem 4(3a) (CP saturation bound for pure and mixed inputs):**
    At longitudinal saturation `Tr(τ (σ₃ ⊗ σ₃)) = R S`, the off-diagonal compressions obey
    `‖C_{+-}‖ ≤ R`, `‖C_{-+}‖ ≤ (1 - R)/2`, `‖D_{-+}‖ ≤ S`, `‖D_{+-}‖ ≤ (1 - S)/2`, so for
    any pure input `|ψ⟩ = u |ψ_+⟩ + v |ψ_-⟩` (`u, v ≥ 0, u² + v² = 1`),
    `|⟨01|τ|10⟩| ≤ u v · (R(1 - S) + S(1 - R)) / 2 ≤ (R(1 - S) + S(1 - R)) / 4`,
    and for any mixed input with sector weights `p_± = (1 ± √(1-t))/2`, Cauchy–Schwarz yields
    `∑_k q_k u_k v_k ≤ √(p_+ p_-) = √t / 2`, tightening the RHS by `√t`. -/
theorem thm_barrier_cp_saturation {R S : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ^ 2 + v ^ 2 = 1 →
      u * v * (R * ((1 - S) / 2) + ((1 - R) / 2) * S) ≤
        (R * (1 - S) + S * (1 - R)) / 4) ∧
    (∀ {m : ℕ} (q u v : Fin m → ℝ) (t : ℝ),
      0 ≤ t → t ≤ 1 →
      (∀ k, 0 ≤ q k) → (∀ k, 0 ≤ u k) → (∀ k, 0 ≤ v k) →
      (∑ k, q k * (u k) ^ 2 = (1 + Real.sqrt (1 - t)) / 2) →
      (∑ k, q k * (v k) ^ 2 = (1 - Real.sqrt (1 - t)) / 2) →
      (∑ k, q k * (u k * v k)) * (R * ((1 - S) / 2) + ((1 - R) / 2) * S) ≤
        Real.sqrt t * ((R * (1 - S) + S * (1 - R)) / 4)) := by
  have hfac : 0 ≤ R * (1 - S) + S * (1 - R) := by nlinarith
  refine ⟨?_, ?_⟩
  · intro u v hu hv huv
    have huv_le : u * v ≤ 1 / 2 := by nlinarith [sq_nonneg (u - v)]
    have hrew : R * ((1 - S) / 2) + ((1 - R) / 2) * S = (R * (1 - S) + S * (1 - R)) / 2 := by ring
    rw [hrew]
    nlinarith
  · intro m q u v t ht0 ht1 hq hu hv hp hm
    -- Cauchy-Schwarz: `(∑ q_k u_k v_k)^2 ≤ (∑ q_k u_k^2)(∑ q_k v_k^2) = t / 4`!
    have hcs : (∑ k : Fin m, q k * (u k * v k)) ^ 2 ≤
        (∑ k : Fin m, q k * (u k) ^ 2) * (∑ k : Fin m, q k * (v k) ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k => Real.sqrt (q k) * u k) (fun k => Real.sqrt (q k) * v k)
      have h1 : ∑ k : Fin m, (Real.sqrt (q k) * u k) * (Real.sqrt (q k) * v k) =
          ∑ k : Fin m, q k * (u k * v k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsq := Real.mul_self_sqrt (hq k)
        calc Real.sqrt (q k) * u k * (Real.sqrt (q k) * v k)
            = (Real.sqrt (q k) * Real.sqrt (q k)) * (u k * v k) := by ring
          _ = q k * (u k * v k) := by rw [hsq]
      have h2 : ∑ k : Fin m, (Real.sqrt (q k) * u k) ^ 2 = ∑ k : Fin m, q k * (u k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, Real.sq_sqrt (hq k)]
      have h3 : ∑ k : Fin m, (Real.sqrt (q k) * v k) ^ 2 = ∑ k : Fin m, q k * (v k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, Real.sq_sqrt (hq k)]
      rwa [h1, h2, h3] at h
    rw [hp, hm] at hcs
    have hprod : ((1 + Real.sqrt (1 - t)) / 2) * ((1 - Real.sqrt (1 - t)) / 2) = t / 4 := by
      have hsq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
      nlinarith
    rw [hprod] at hcs
    have hsum_nn : 0 ≤ ∑ k : Fin m, q k * (u k * v k) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hq k) (mul_nonneg (hu k) (hv k))
    have hsum_le : ∑ k : Fin m, q k * (u k * v k) ≤ Real.sqrt t / 2 := by
      have hsq : (Real.sqrt t / 2) ^ 2 = t / 4 := by
        rw [div_pow, Real.sq_sqrt ht0]; norm_num
      nlinarith [Real.sqrt_nonneg t]
    have hrew : R * ((1 - S) / 2) + ((1 - R) / 2) * S = (R * (1 - S) + S * (1 - R)) / 2 := by ring
    rw [hrew]
    nlinarith

/-- **Theorem 4(3b) (CP exclusion of both `τ_*` and `τ_t`):**
    1. For `τ_*` at `R = S = 13/20`, `⟨01|τ_*|10⟩ = 18/125 > 91/800 = R(1 - R)/2`.
    2. For `τ_t` with `R, S > 1/2` and `t > 0`,
       `⟨01|τ_t|10⟩ = R S √t / 2 > (√t / 2) · (R(1 - S) + S(1 - R)) / 2`. -/
theorem thm_barrier_cp_excludes :
    ((13 / 20 : ℝ) * (1 - 13 / 20) / 2 < (36 / 125 : ℝ) / 2) ∧
    (∀ R S t : ℝ, 1 / 2 < R → 1 / 2 < S → 0 < t →
      Real.sqrt t * ((R * (1 - S) + S * (1 - R)) / 4) < R * S * Real.sqrt t / 2) := by
  refine ⟨by norm_num, fun R S t hR hS ht => ?_⟩
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h4RS : R + S < 4 * R * S := by nlinarith
  nlinarith

end
end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
