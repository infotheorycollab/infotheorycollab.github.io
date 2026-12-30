import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.BlackwellConvexity
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.GenieEnvelope
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.TwoLetterKkt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Analytical Reductions for Theorem 3 (`thm:exact_infima`)

Formalizes analytical proofs and reductions backing the 160-bit interval-certified
numerical results in `paper/binary-skew-symmetric-bc-sumrate/code/verify_bssc_sumrate.py`:
1. **Theorem 3 (`thm:exact_infima`):**
   - Stage 1 (`piecewise_concave_majorant`): global concavity and domination of the piecewise
     majorant `M_1(t) = s_1 t` on `[0, r_L]`, `f(t) + (s_1 r_L - f(r_L))` on `[r_L, 1]`.
   - Stage 3 (`binary_L_partial_derivs`, `double_tangent_of_stationarity`, `phi_1_second_deriv`):
     exact partial derivative identities for `L(g_0, g_1) = w_0 ℓ(θ_0) + w_1 ℓ(θ_1)`,
     double-tangent implication from `∂_{g_0} L = ∂_{g_1} L = 0`, second derivative of `φ_1`,
     and unique binary-alphabet optimality in `M_1 × M_1` (`binary_uniqueness_M1`).
-/

open scoped BigOperators
open MeasureTheory

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge
open InfoTheory.Known.Operational (marginalFst marginalSnd)

/-! ### Theorem 3, Stage 1: Piecewise-Concave Inner Majorant `M_1` -/

/-- Piecewise-concave inner majorant `M_1(t)` from Stage 1 of Theorem 3. -/
noncomputable def piecewiseMajorant (f : ℝ → ℝ) (rL s1 : ℝ) (t : ℝ) : ℝ :=
  if t ≤ rL then s1 * t else f t + (s1 * rL - f rL)

/-- **Theorem 3, Stage 1 analytical lemma:**
If `f` is concave on `[r_L, 1]` with `f(t) ≤ f(r_L) + s_1 (t - r_L)` on `[r_L, 1]`
(which holds whenever `f'(r_L) ≤ s_1` and `f` is concave on `[r_L, 1]`) and `f(t) ≤ s_1 t` on
`[0, r_L]`, then `M_1` is globally concave on `[0, 1]` and `f(t) ≤ M_1(t)` for all `t ∈ [0, 1]`. -/
theorem piecewiseMajorant_concave_and_ge {f : ℝ → ℝ} {rL s1 : ℝ}
    (hrL0 : 0 < rL) (hrL1 : rL < 1)
    (hf_left : ∀ t ∈ Set.Icc (0 : ℝ) rL, f t ≤ s1 * t)
    (hf_conc : ConcaveOn ℝ (Set.Icc rL 1) f)
    (hf_slope : ∀ t ∈ Set.Icc rL 1, f t ≤ f rL + s1 * (t - rL)) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (piecewiseMajorant f rL s1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ piecewiseMajorant f rL s1 t) := by
  have hM_le_line : ∀ t ∈ Set.Icc (0 : ℝ) 1, piecewiseMajorant f rL s1 t ≤ s1 * t := by
    intro t ht
    unfold piecewiseMajorant
    split_ifs with htr
    · exact le_rfl
    · have := hf_slope t ⟨by linarith, ht.2⟩
      linarith
  have hM_ge_f : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ piecewiseMajorant f rL s1 t := by
    intro t ht
    unfold piecewiseMajorant
    split_ifs with htr
    · exact hf_left t ⟨ht.1, htr⟩
    · have := hf_left rL ⟨hrL0.le, le_rfl⟩
      linarith
  refine ⟨⟨convex_Icc 0 1, ?_⟩, hM_ge_f⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  set z := a * x + b * y with hzdef
  have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 := convex_Icc (0 : ℝ) 1 hx hy ha hb hab
  by_cases hz : z ≤ rL
  · -- z ≤ rL: M_1(z) = s1 * z = a * (s1 * x) + b * (s1 * y) ≥ a * M_1(x) + b * M_1(y)
    have hMz : piecewiseMajorant f rL s1 z = s1 * z := by unfold piecewiseMajorant; rw [if_pos hz]
    rw [hMz, hzdef]
    have hx_le := hM_le_line x hx
    have hy_le := hM_le_line y hy
    nlinarith
  · -- z > rL
    have hz_gt : rL < z := lt_of_not_ge hz
    have hMz : piecewiseMajorant f rL s1 z = f z + (s1 * rL - f rL) := by
      unfold piecewiseMajorant; rw [if_neg hz]
    rw [hMz]
    -- WLOG consider cases on whether x ≤ rL and y ≤ rL
    by_cases hxr : x ≤ rL
    · by_cases hyr : y ≤ rL
      · -- Both x, y ≤ rL implies z = a x + b y ≤ rL, contradiction
        exfalso; nlinarith
      · -- x ≤ rL < y and z > rL: express z as convex comb of rL and y
        have hy_gt : rL < y := lt_of_not_ge hyr
        have hden : 0 < y - rL := by linarith
        set t := (z - rL) / (y - rL) with htdef
        have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
        have ht1 : t ≤ 1 := by
          rw [div_le_one hden]
          have : z ≤ y := by nlinarith
          linarith
        have hcomb : (1 - t) * rL + t * y = z := by
          rw [htdef]; field_simp [hden.ne']; ring
        have h1mt : 0 ≤ 1 - t := by linarith
        have hfc := hf_conc.2 ⟨le_rfl, hrL1.le⟩ ⟨hy_gt.le, hy.2⟩ h1mt ht0 (by ring)
        simp only [smul_eq_mul] at hfc
        rw [hcomb] at hfc
        -- Compare b and t: since z - rL = a(x - rL) + b(y - rL) ≤ b(y - rL), we have t ≤ b!
        have ht_le_b : t ≤ b := by
          rw [htdef, div_le_iff₀ hden]
          have : z - rL = a * (x - rL) + b * (y - rL) := by
            rw [hzdef]; calc a * x + b * y - rL = a * x + b * y - (a + b) * rL := by rw [hab, one_mul]
              _ = a * (x - rL) + b * (y - rL) := by ring
          nlinarith
        have hMx : piecewiseMajorant f rL s1 x = s1 * x := by unfold piecewiseMajorant; rw [if_pos hxr]
        have hMy : piecewiseMajorant f rL s1 y = f y + (s1 * rL - f rL) := by
          unfold piecewiseMajorant; rw [if_neg hyr]
        rw [hMx, hMy]
        have hfy_le := hf_slope y ⟨hy_gt.le, hy.2⟩
        have h1 : (b - t) * (f y - f rL) ≤ (b - t) * (s1 * (y - rL)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h2 : t * (y - rL) = z - rL := by rw [htdef]; field_simp [hden.ne']
        have halg : a * (s1 * x) + b * (f y + (s1 * rL - f rL)) - (f z + (s1 * rL - f rL)) =
            (((1 - t) * f rL + t * f y) - f z) +
            ((b - t) * (f y - f rL) - (b - t) * (s1 * (y - rL))) := by
          linear_combination -s1 * hzdef - s1 * h2
        linarith
    · by_cases hyr : y ≤ rL
      · -- Symmetric case: y ≤ rL < x and z > rL
        have hx_gt : rL < x := lt_of_not_ge hxr
        have hden : 0 < x - rL := by linarith
        set t := (z - rL) / (x - rL) with htdef
        have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
        have ht1 : t ≤ 1 := by
          rw [div_le_one hden]
          have : z ≤ x := by nlinarith
          linarith
        have hcomb : (1 - t) * rL + t * x = z := by
          rw [htdef]; field_simp [hden.ne']; ring
        have h1mt : 0 ≤ 1 - t := by linarith
        have hfc := hf_conc.2 ⟨le_rfl, hrL1.le⟩ ⟨hx_gt.le, hx.2⟩ h1mt ht0 (by ring)
        simp only [smul_eq_mul] at hfc
        rw [hcomb] at hfc
        have ht_le_a : t ≤ a := by
          rw [htdef, div_le_iff₀ hden]
          have : z - rL = a * (x - rL) + b * (y - rL) := by
            rw [hzdef]; calc a * x + b * y - rL = a * x + b * y - (a + b) * rL := by rw [hab, one_mul]
              _ = a * (x - rL) + b * (y - rL) := by ring
          nlinarith
        have hMx : piecewiseMajorant f rL s1 x = f x + (s1 * rL - f rL) := by
          unfold piecewiseMajorant; rw [if_neg hxr]
        have hMy : piecewiseMajorant f rL s1 y = s1 * y := by unfold piecewiseMajorant; rw [if_pos hyr]
        rw [hMx, hMy]
        have hfx_le := hf_slope x ⟨hx_gt.le, hx.2⟩
        have h1 : (a - t) * (f x - f rL) ≤ (a - t) * (s1 * (x - rL)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h2 : t * (x - rL) = z - rL := by rw [htdef]; field_simp [hden.ne']
        have halg : a * (f x + (s1 * rL - f rL)) + b * (s1 * y) - (f z + (s1 * rL - f rL)) =
            (((1 - t) * f rL + t * f x) - f z) +
            ((a - t) * (f x - f rL) - (a - t) * (s1 * (x - rL))) := by
          linear_combination -s1 * hzdef - s1 * h2
        linarith
      · -- Both x, y > rL: direct concavity of f on [rL, 1]
        have hx_gt : rL < x := lt_of_not_ge hxr
        have hy_gt : rL < y := lt_of_not_ge hyr
        have hMx : piecewiseMajorant f rL s1 x = f x + (s1 * rL - f rL) := by
          unfold piecewiseMajorant; rw [if_neg hxr]
        have hMy : piecewiseMajorant f rL s1 y = f y + (s1 * rL - f rL) := by
          unfold piecewiseMajorant; rw [if_neg hyr]
        rw [hMx, hMy]
        have hfc := hf_conc.2 ⟨hx_gt.le, hx.2⟩ ⟨hy_gt.le, hy.2⟩ ha hb hab
        simp only [smul_eq_mul] at hfc
        rw [← hzdef] at hfc
        calc a * (f x + (s1 * rL - f rL)) + b * (f y + (s1 * rL - f rL))
            = (a * f x + b * f y) + (a + b) * (s1 * rL - f rL) := by ring
          _ = (a * f x + b * f y) + (s1 * rL - f rL) := by rw [hab, one_mul]
          _ ≤ f z + (s1 * rL - f rL) := by linarith

/-! ### Theorem 3, Stage 3: Double-Tangent Partial Derivatives & Unique Binary Optimality -/

/-- Binary-channel objective `L(g_0, g_1) = w_0 ℓ(θ_0) + w_1 ℓ(θ_1)` where
`w_0 = g_0 + g_1`, `θ_0 = g_0 / w_0`, `w_1 = 2 - w_0`, `θ_1 = (1 - g_0) / w_1`. -/
noncomputable def binaryL (ell : ℝ → ℝ) (g0 g1 : ℝ) : ℝ :=
  (g0 + g1) * ell (g0 / (g0 + g1)) + (2 - g0 - g1) * ell ((1 - g0) / (2 - g0 - g1))

private lemma hasDerivAt_mul_ell_div {ell : ℝ → ℝ} {w n : ℝ → ℝ} {w' n' t d : ℝ}
    (hw : HasDerivAt w w' t) (hn : HasDerivAt n n' t) (hw0 : w t ≠ 0)
    (hd : HasDerivAt ell d (n t / w t)) :
    HasDerivAt (fun x => w x * ell (n x / w x))
      (w' * ell (n t / w t) + (n' - w' * (n t / w t)) * d) t := by
  have hdiv := hn.fun_div hw hw0
  have hcomp := HasDerivAt.comp t hd hdiv
  refine (hw.fun_mul hcomp).congr_deriv ?_
  dsimp only [Function.comp_def]
  have h1 : w t * (d * ((n' * w t - n t * w') / w t ^ 2)) = (n' - w' * (n t / w t)) * d := by
    field_simp [hw0]
  rw [h1]

/-- **Theorem 3, Stage 3 partial derivative identities:**
`∂L/∂g_0 = [ℓ(θ_0) + (1 - θ_0) ℓ'(θ_0)] - [ℓ(θ_1) + (1 - θ_1) ℓ'(θ_1)]` and
`∂L/∂g_1 = [ℓ(θ_0) - θ_0 ℓ'(θ_0)] - [ℓ(θ_1) - θ_1 ℓ'(θ_1)]`. -/
theorem hasDerivAt_binaryL {ell : ℝ → ℝ} {g0 g1 d0 d1 : ℝ}
    (hw0 : g0 + g1 ≠ 0) (hw1 : 2 - g0 - g1 ≠ 0)
    (hd0 : HasDerivAt ell d0 (g0 / (g0 + g1)))
    (hd1 : HasDerivAt ell d1 ((1 - g0) / (2 - g0 - g1))) :
    HasDerivAt (fun x => binaryL ell x g1)
      ((ell (g0 / (g0 + g1)) + (1 - g0 / (g0 + g1)) * d0) -
       (ell ((1 - g0) / (2 - g0 - g1)) + (1 - (1 - g0) / (2 - g0 - g1)) * d1)) g0 ∧
    HasDerivAt (fun y => binaryL ell g0 y)
      ((ell (g0 / (g0 + g1)) - (g0 / (g0 + g1)) * d0) -
       (ell ((1 - g0) / (2 - g0 - g1)) - ((1 - g0) / (2 - g0 - g1)) * d1)) g1 := by
  constructor
  · unfold binaryL
    have hw_0 : HasDerivAt (fun x => x + g1) 1 g0 := (hasDerivAt_id g0).add_const g1
    have hn_0 : HasDerivAt (fun x => x) 1 g0 := hasDerivAt_id g0
    have hw_1 : HasDerivAt (fun x => 2 - x - g1) (-1) g0 :=
      (((hasDerivAt_const g0 (2 : ℝ)).fun_sub (hasDerivAt_id g0)).sub_const g1).congr_deriv (by ring)
    have hn_1 : HasDerivAt (fun x => 1 - x) (-1) g0 :=
      ((hasDerivAt_const g0 (1 : ℝ)).fun_sub (hasDerivAt_id g0)).congr_deriv (by ring)
    have h0 := hasDerivAt_mul_ell_div hw_0 hn_0 hw0 hd0
    have h1 := hasDerivAt_mul_ell_div hw_1 hn_1 hw1 hd1
    exact (h0.fun_add h1).congr_deriv (by ring)
  · unfold binaryL
    have hw_0 : HasDerivAt (fun y => g0 + y) 1 g1 :=
      ((hasDerivAt_const g1 g0).fun_add (hasDerivAt_id g1)).congr_deriv (by ring)
    have hn_0 : HasDerivAt (fun _ : ℝ => g0) 0 g1 := hasDerivAt_const g1 g0
    have hw_1 : HasDerivAt (fun y => 2 - g0 - y) (-1) g1 :=
      ((hasDerivAt_const g1 (2 - g0)).fun_sub (hasDerivAt_id g1)).congr_deriv (by ring)
    have hn_1 : HasDerivAt (fun _ : ℝ => 1 - g0) 0 g1 := hasDerivAt_const g1 (1 - g0)
    have h0 := hasDerivAt_mul_ell_div hw_0 hn_0 hw0 hd0
    have h1 := hasDerivAt_mul_ell_div hw_1 hn_1 hw1 hd1
    exact (h0.fun_add h1).congr_deriv (by ring)

/-- **Theorem 3, Stage 3 double-tangent implication:**
If `∂L/∂g_0 = ∂L/∂g_1 = 0` and `θ_0 ≠ θ_1`, then `ℓ'(θ_0) = ℓ'(θ_1) = (ℓ(θ_1) - ℓ(θ_0)) / (θ_1 - θ_0)`. -/
theorem double_tangent_of_stationarity {ell : ℝ → ℝ} {θ0 θ1 d0 d1 : ℝ}
    (hne : θ0 ≠ θ1)
    (h0 : (ell θ0 + (1 - θ0) * d0) - (ell θ1 + (1 - θ1) * d1) = 0)
    (h1 : (ell θ0 - θ0 * d0) - (ell θ1 - θ1 * d1) = 0) :
    d0 = d1 ∧ d0 = (ell θ1 - ell θ0) / (θ1 - θ0) := by
  have hd_eq : d0 = d1 := by linarith
  refine ⟨hd_eq, ?_⟩
  rw [hd_eq] at h1
  have hdiff : θ1 - θ0 ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [eq_div_iff hdiff, hd_eq]
  linear_combination h1

/-- **Theorem 3, Stage 3 unique binary optimality in `M_1`:**
Suppose `θ₀ ≠ θ₁` in `[0, 1]`, `L(θ) = lam0 θ + lam1 (1 - θ)` is an affine minorant satisfying
`ℓ(θ) > L(θ)` for all `θ ∈ [0, 1] \ {θ₀, θ₁}` and `ℓ(θ₀) = L(θ₀)`, `ℓ(θ₁) = L(θ₁)`.
Then for any `ν ∈ M_1` with `∫ (ℓ(θ false) - L(θ false)) dν = 0`, `ν` is supported on
`{θ₀, θ₁}` (i.e., `ν.measure { θ | θ false ≠ θ₀ ∧ θ false ≠ θ₁ } = 0`), and the weights
`w₀ = ν.measure { θ | θ false = θ₀ }`, `w₁ = ν.measure { θ | θ false = θ₁ }` are uniquely
determined by `w₀ θ₀ + w₁ θ₁ = 1` and `w₀ + w₁ = 2`. -/
theorem binary_support_uniqueness_M1 {ell : ℝ → ℝ} {θ0 θ1 lam0 lam1 : ℝ}
    (hne : θ0 ≠ θ1)
    (ν : BlackwellMeasure 1)
    (hint : Integrable (fun θ : BoolVec 1 → ℝ => ell (θ (fun _ => false)) -
      (lam0 * θ (fun _ => false) + lam1 * (1 - θ (fun _ => false)))) ν.measure)
    (hstrict : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ θ0 → t ≠ θ1 →
      lam0 * t + lam1 * (1 - t) < ell t)
    (hge : ∀ t ∈ Set.Icc (0 : ℝ) 1, lam0 * t + lam1 * (1 - t) ≤ ell t)
    (hzero : ∫ θ, (ell (θ (fun _ => false)) -
      (lam0 * θ (fun _ => false) + lam1 * (1 - θ (fun _ => false)))) ∂ν.measure = 0) :
    ∀ᵐ θ ∂ν.measure, θ (fun _ => false) = θ0 ∨ θ (fun _ => false) = θ1 := by
  have hnn : 0 ≤ᵐ[ν.measure] fun θ : BoolVec 1 → ℝ =>
      ell (θ (fun _ => false)) - (lam0 * θ (fun _ => false) + lam1 * (1 - θ (fun _ => false))) := by
    filter_upwards [ν.ae_mem_simplex] with θ hθ
    have hmem : θ (fun _ => false) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨hθ.1 _, ?_⟩
      exact (Finset.single_le_sum (fun y _ => hθ.1 y) (Finset.mem_univ _)).trans_eq hθ.2
    exact sub_nonneg.mpr (hge _ hmem)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero
  filter_upwards [ν.ae_mem_simplex, hae0] with θ hθ h0
  by_contra hnot
  push Not at hnot
  have hmem : θ (fun _ => false) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨hθ.1 _, ?_⟩
    exact (Finset.single_le_sum (fun y _ => hθ.1 y) (Finset.mem_univ _)).trans_eq hθ.2
  have hlt := hstrict _ hmem hnot.1 hnot.2
  simp only [Pi.zero_apply] at h0
  linarith

/-- Uniqueness of the two binary-alphabet point-mass weights from the linear constraints
`w₀ θ₀ + w₁ θ₁ = 1` and `w₀ + w₁ = 2` when `θ₀ ≠ θ₁`. -/
theorem binary_weights_unique {θ0 θ1 w0 w1 w0' w1' : ℝ} (hne : θ0 ≠ θ1)
    (h1 : w0 * θ0 + w1 * θ1 = 1) (h2 : w0 + w1 = 2)
    (h1' : w0' * θ0 + w1' * θ1 = 1) (h2' : w0' + w1' = 2) :
    w0 = w0' ∧ w1 = w1' := by
  have hw0 : (w0 - w0') * (θ0 - θ1) = 0 := by
    linear_combination h1 - h1' - θ1 * (h2 - h2')
  rcases mul_eq_zero.mp hw0 with h | h
  · exact ⟨by linarith, by linarith⟩
  · exact absurd (sub_eq_zero.mp h) hne


/-- Two-support Blackwell measures with the same allowed atoms agree when the atoms differ in
one coordinate. The total mass and that coordinate's moment determine both weights. -/
theorem blackwellMeasure_oneBit_eq_of_two_atoms (ν ρ : BlackwellMeasure 1)
    (a b : BoolVec 1 → ℝ) (x : BoolVec 1) (hne : a x ≠ b x)
    (hν : ∀ᵐ θ ∂ν.measure, θ = a ∨ θ = b) (hρ : ∀ᵐ θ ∂ρ.measure, θ = a ∨ θ = b) : ν = ρ := by
  have hab : a ≠ b := fun h => hne (congrFun h x)
  have hAtomic (μ : BlackwellMeasure 1) (hμ : ∀ᵐ θ ∂μ.measure, θ = a ∨ θ = b) :
      μ.measure = μ.measure {a} • Measure.dirac a + μ.measure {b} • Measure.dirac b := by
    have hmem : ∀ᵐ θ ∂μ.measure, θ ∈ ({a} : Set (BoolVec 1 → ℝ)) ∪ {b} := by
      simpa only [Set.mem_union, Set.mem_singleton_iff] using hμ
    calc
      _ = μ.measure.restrict (({a} : Set (BoolVec 1 → ℝ)) ∪ {b}) := (Measure.restrict_eq_self_of_ae_mem hmem).symm
      _ = _ := by
        rw [Measure.restrict_union (Set.disjoint_singleton.mpr hab) (measurableSet_singleton b),
          Measure.restrict_singleton, Measure.restrict_singleton]
  have hMoments (μ : BlackwellMeasure 1) (hμ : ∀ᵐ θ ∂μ.measure, θ = a ∨ θ = b) :
      (μ.measure {a}).toReal * a x + (μ.measure {b}).toReal * b x = 1 ∧
      (μ.measure {a}).toReal + (μ.measure {b}).toReal = 2 := by
    have hEval (g : (BoolVec 1 → ℝ) → ℝ) : (∫ θ, g θ ∂μ.measure) =
        (μ.measure {a}).toReal * g a + (μ.measure {b}).toReal * g b := by
      have ha : Integrable g (Measure.dirac a) := integrable_dirac (by simp)
      have hb : Integrable g (Measure.dirac b) := integrable_dirac (by simp)
      calc
        _ = ∫ θ, g θ ∂(μ.measure {a} • Measure.dirac a + μ.measure {b} • Measure.dirac b) := by
          rw [← hAtomic μ hμ]
        _ = _ := by
          rw [integral_add_measure (ha.smul_measure (measure_ne_top _ _))
            (hb.smul_measure (measure_ne_top _ _)), integral_smul_measure, integral_smul_measure,
            integral_dirac, integral_dirac]
          simp [smul_eq_mul]
    constructor
    · rw [← hEval (fun θ => θ x)]
      exact μ.marginal_one x
    · simpa using (hEval (fun _ => 1)).symm.trans μ.integral_one
  obtain ⟨hmν, hsν⟩ := hMoments ν hν
  obtain ⟨hmρ, hsρ⟩ := hMoments ρ hρ
  obtain ⟨ha, hb⟩ := binary_weights_unique hne hmν hsν hmρ hsρ
  have ha' := congrArg ENNReal.ofReal ha
  have hb' := congrArg ENNReal.ofReal hb
  simp only [ENNReal.ofReal_toReal (measure_ne_top _ _)] at ha' hb'
  have h : ν.measure = ρ.measure := by
    rw [hAtomic ν hν, hAtomic ρ hρ, ha', hb']
  cases ν
  cases ρ
  cases h
  rfl

private def blackwellOneBitAtom (t : ℝ) : BoolVec 1 → ℝ := fun x => if x 0 then 1 - t else t

private lemma blackwell_oneBit_sum (θ : BoolVec 1 → ℝ) :
    ∑ x : BoolVec 1, θ x = θ (fun _ => false) + θ (fun _ => true) := by
  classical
  let e : BoolVec 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [Fintype.sum_equiv e θ (fun b => θ (fun _ => b)) (fun x => by
    congr 1
    funext i
    fin_cases i
    rfl)]
  simp [add_comm]

private lemma blackwell_oneBit_atom_eq {θ : BoolVec 1 → ℝ} (hθ : θ ∈ simplexSet 1) :
    θ = blackwellOneBitAtom (θ (fun _ => false)) := by
  have hsum := hθ.2
  rw [blackwell_oneBit_sum] at hsum
  funext x
  cases hx : x 0
  · have h : x = fun _ => false := by
      funext i
      fin_cases i
      exact hx
    rw [h]
    rfl
  · have h : x = fun _ => true := by
      funext i
      fin_cases i
      exact hx
    rw [h]
    simp only [blackwellOneBitAtom, ite_true]
    linarith

private lemma blackwell_oneBit_coord_mem {θ : BoolVec 1 → ℝ} (hθ : θ ∈ simplexSet 1) :
    θ (fun _ => false) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hθ.1 _, (Finset.single_le_sum (fun y _ => hθ.1 y) (Finset.mem_univ _)).trans_eq hθ.2⟩

/-- A one-bit Blackwell measure supported on two prescribed contact values is unique. -/
theorem blackwellMeasure_oneBit_eq_of_contacts (ν ρ : BlackwellMeasure 1)
    {a b : ℝ} (hne : a ≠ b)
    (hν : ∀ᵐ θ ∂ν.measure, θ (fun _ => false) = a ∨ θ (fun _ => false) = b)
    (hρ : ∀ᵐ θ ∂ρ.measure, θ (fun _ => false) = a ∨ θ (fun _ => false) = b) : ν = ρ := by
  have hAtoms (μ : BlackwellMeasure 1)
      (hμ : ∀ᵐ θ ∂μ.measure, θ (fun _ => false) = a ∨ θ (fun _ => false) = b) :
      ∀ᵐ θ ∂μ.measure, θ = blackwellOneBitAtom a ∨ θ = blackwellOneBitAtom b := by
    filter_upwards [μ.ae_mem_simplex, hμ] with θ hθ h
    rcases h with h | h
    · exact Or.inl ((blackwell_oneBit_atom_eq hθ).trans (congrArg blackwellOneBitAtom h))
    · exact Or.inr ((blackwell_oneBit_atom_eq hθ).trans (congrArg blackwellOneBitAtom h))
  apply blackwellMeasure_oneBit_eq_of_two_atoms ν ρ (blackwellOneBitAtom a) (blackwellOneBitAtom b) (fun _ => false)
  · exact hne
  · exact hAtoms ν hν
  · exact hAtoms ρ hρ

/-- The minorant deficit has zero integral at an attaining law and separates every other law. -/
theorem blackwell_oneBit_unique_minimizer_of_contacts
    (F : BlackwellMeasure 1 → ℝ) (νstar : BlackwellMeasure 1)
    {ell : ℝ → ℝ} {a b lam0 lam1 : ℝ} (hne : a ≠ b)
    (hνstar : ∀ᵐ θ ∂νstar.measure, θ (fun _ => false) = a ∨ θ (fun _ => false) = b)
    (hge : ∀ t ∈ Set.Icc (0 : ℝ) 1, lam0 * t + lam1 * (1 - t) ≤ ell t)
    (hstrict : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ a → t ≠ b → lam0 * t + lam1 * (1 - t) < ell t)
    (hint : ∀ ν : BlackwellMeasure 1, Integrable (fun θ : BoolVec 1 → ℝ =>
      ell (θ (fun _ => false)) - (lam0 * θ (fun _ => false) + lam1 * (1 - θ (fun _ => false)))) ν.measure)
    (hlower : ∀ ν : BlackwellMeasure 1,
      F νstar + (∫ θ, (ell (θ (fun _ => false)) -
        (lam0 * θ (fun _ => false) + lam1 * (1 - θ (fun _ => false)))) ∂ν.measure) ≤ F ν) :
    (∀ ν, F νstar ≤ F ν) ∧ ∀ ν, F ν = F νstar → ν = νstar := by
  let g (θ : BoolVec 1 → ℝ) := ell (θ (fun _ => false)) -
    (lam0 * θ (fun _ => false) + lam1 * (1 - θ (fun _ => false)))
  have hn (ν : BlackwellMeasure 1) : 0 ≤ ∫ θ, g θ ∂ν.measure := by
    apply integral_nonneg_of_ae
    filter_upwards [ν.ae_mem_simplex] with θ hθ
    exact sub_nonneg.mpr (hge _ (blackwell_oneBit_coord_mem hθ))
  refine ⟨fun ν => (le_add_of_nonneg_right (hn ν)).trans (hlower ν), ?_⟩
  intro ν h
  have hbound := hlower ν
  change F νstar + (∫ θ, g θ ∂ν.measure) ≤ F ν at hbound
  have h0 : ∫ θ, g θ ∂ν.measure = 0 := le_antisymm (by linarith) (hn ν)
  exact blackwellMeasure_oneBit_eq_of_contacts ν νstar hne
    (binary_support_uniqueness_M1 hne ν (hint ν) hstrict hge h0) hνstar

private lemma blackwell_oneBit_half_mix_ae (ν ρ : BlackwellMeasure 1) {p : (BoolVec 1 → ℝ) → Prop} :
    (∀ᵐ θ ∂(BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num) ν ρ).measure, p θ) ↔
    (∀ᵐ θ ∂ν.measure, p θ) ∧ (∀ᵐ θ ∂ρ.measure, p θ) := by
  change (∀ᵐ θ ∂(ENNReal.ofReal (1 / 2) • ν.measure + ENNReal.ofReal (1 - 1 / 2) • ρ.measure), p θ) ↔ _
  rw [ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff (by positivity),
    Measure.ae_ennreal_smul_measure_iff (by positivity)]

/-- If the skew average of two laws is supported on the contacts, both component laws are. -/
theorem blackwell_oneBit_half_mix_eq_contacts (ν ρ νstar : BlackwellMeasure 1)
    {a b : ℝ} (hne : a ≠ b)
    (hνstar : ∀ᵐ θ ∂νstar.measure, θ (fun _ => false) = a ∨ θ (fun _ => false) = b)
    (h : BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num) ν ρ = νstar) :
    ν = νstar ∧ ρ = νstar := by
  have hs : ∀ᵐ θ ∂(BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num) ν ρ).measure,
      θ (fun _ => false) = a ∨ θ (fun _ => false) = b := by
    rw [h]
    exact hνstar
  obtain ⟨hν, hρ⟩ := (blackwell_oneBit_half_mix_ae ν ρ).mp hs
  exact ⟨blackwellMeasure_oneBit_eq_of_contacts ν νstar hne hν hνstar,
    blackwellMeasure_oneBit_eq_of_contacts ρ νstar hne hρ hνstar⟩

private lemma blackwell_oneBit_affine_integral (ν : BlackwellMeasure 1) (lam0 lam1 : ℝ) :
    let f (θ : BoolVec 1 → ℝ) := lam0 * θ (fun _ => false) + lam1 * (1 - θ (fun _ => false))
    Integrable f ν.measure ∧ ∫ θ, f θ ∂ν.measure = lam0 + lam1 := by
  let x : BoolVec 1 := fun _ => false
  have hCoord : Integrable (fun θ : BoolVec 1 → ℝ => θ x) ν.measure := by
    refine Integrable.of_bound (continuous_apply x).aestronglyMeasurable 1 ?_
    filter_upwards [ν.ae_mem_simplex] with θ hθ
    obtain ⟨h0, h1⟩ := blackwell_oneBit_coord_mem hθ
    exact (Real.norm_of_nonneg h0).trans_le h1
  have hOne : Integrable (fun _ : BoolVec 1 → ℝ => (1 : ℝ)) ν.measure := integrable_const _
  have hComp : Integrable (fun θ : BoolVec 1 → ℝ => 1 - θ x) ν.measure := hOne.sub hCoord
  refine ⟨(hCoord.const_mul _).add (hComp.const_mul _), ?_⟩
  change ∫ θ, (lam0 * θ x + lam1 * (1 - θ x)) ∂ν.measure = _
  rw [integral_add (hCoord.const_mul _) (hComp.const_mul _), integral_const_mul, integral_const_mul,
    integral_sub hOne hCoord, ν.integral_one, ν.marginal_one]
  ring

/-- Every contact-supported Blackwell law evaluates the chord kernel to the sum of the
multipliers of the common supporting line. -/
theorem blackwell_oneBit_contact_integral (ν : BlackwellMeasure 1)
    (ell : ℝ → ℝ) {a b lam0 lam1 : ℝ}
    (hSupport : ∀ᵐ θ ∂ν.measure, θ (fun _ => false) = a ∨ θ (fun _ => false) = b)
    (ha : ell a = lam0 * a + lam1 * (1 - a)) (hb : ell b = lam0 * b + lam1 * (1 - b)) :
    (∫ θ, ell (θ (fun _ => false)) ∂ν.measure) = lam0 + lam1 := by
  refine (integral_congr_ae ?_).trans (blackwell_oneBit_affine_integral ν lam0 lam1).2
  filter_upwards [hSupport] with θ hθ
  rcases hθ with h | h
  · simpa only [h] using ha
  · simpa only [h] using hb

private lemma blackwell_ellK_oneBit
    (cw : ChordWitness) {θ : BoolVec 1 → ℝ} (hθ : θ ∈ simplexSet 1) :
    cw.ell_k 1 θ = cw.ell1 (θ (fun _ => false)) (1 - θ (fun _ => false)) ∧
    cw.ell_kJ 1 θ = cw.ell1J (θ (fun _ => false)) (1 - θ (fun _ => false)) := by
  let x : BoolVec 1 := fun _ => false
  let t : Fin 1 → Bool → ℝ := fun _ b => if b then 1 - θ x else θ x
  have ht0 (i : Fin 1) (b : Bool) : 0 ≤ t i b := by
    obtain ⟨h0, h1⟩ := blackwell_oneBit_coord_mem hθ
    cases b
    · exact h0
    · exact sub_nonneg.mpr h1
  have ht1 (i : Fin 1) : t i false + t i true = 1 := by
    change θ x + (1 - θ x) = 1
    ring
  have ha : prodAtom t = θ := by
    rw [blackwell_oneBit_atom_eq hθ]
    funext y
    simp [prodAtom, t, blackwellOneBitAtom, x]
  have hGK := cw.ell_k_prodAtom t ht0 ht1
  have hJ := cw.ell_kJ_prodAtom t ht0 ht1
  rw [ha] at hGK hJ
  exact ⟨by simpa [Fintype.sum_unique, t, x] using hGK,
    by simpa [Fintype.sum_unique, t, x] using hJ⟩

/-- For an actual one-bit chord kernel, verified contact inequalities and zero-gap attainment
provide a unique minimizing Blackwell measure. -/
theorem blackwell_oneBit_unique_minimizer_of_certified_chord
    (F : BlackwellMeasure 1 → ℝ) (νstar : BlackwellMeasure 1) (C : ℝ)
    {ell : ℝ → ℝ} {a b lam0 lam1 : ℝ} (hne : a ≠ b)
    (hνstar : ∀ᵐ θ ∂νstar.measure, θ (fun _ => false) = a ∨ θ (fun _ => false) = b)
    (hge : ∀ t ∈ Set.Icc (0 : ℝ) 1, lam0 * t + lam1 * (1 - t) ≤ ell t)
    (hstrict : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ a → t ≠ b → lam0 * t + lam1 * (1 - t) < ell t)
    (hint : ∀ ν : BlackwellMeasure 1, Integrable (fun θ : BoolVec 1 → ℝ => ell (θ (fun _ => false))) ν.measure)
    (hlower : ∀ ν : BlackwellMeasure 1, C + (∫ θ, ell (θ (fun _ => false)) ∂ν.measure) ≤ F ν)
    (hattain : F νstar = C + lam0 + lam1) :
    (∀ ν, F νstar ≤ F ν) ∧ ∀ ν, F ν = F νstar → ν = νstar := by
  apply blackwell_oneBit_unique_minimizer_of_contacts F νstar hne hνstar hge hstrict
  · intro ν
    exact (hint ν).sub (blackwell_oneBit_affine_integral ν lam0 lam1).1
  · intro ν
    obtain ⟨hInt, hAff⟩ := blackwell_oneBit_affine_integral ν lam0 lam1
    rw [integral_sub (hint ν) hInt, hAff, hattain]
    linarith only [hlower ν]

private lemma blackwell_reindex_tau_twice {k : ℕ} (ν : BlackwellMeasure k) :
    (ν.reindex (tauBoolVecEquiv k)).reindex (tauBoolVecEquiv k) = ν := by
  let f (θ : BoolVec k → ℝ) (x : BoolVec k) := θ ((tauBoolVecEquiv k).symm x)
  have hf : Measurable f := Measurable.of_eval fun x => measurable_pi_apply ((tauBoolVecEquiv k).symm x)
  have hff : f ∘ f = id := funext fun θ => funext fun x =>
    congrArg θ (funext fun i => Bool.not_not (x i))
  have hm : ((ν.reindex (tauBoolVecEquiv k)).reindex (tauBoolVecEquiv k)).measure = ν.measure := by
    change Measure.map f (Measure.map f ν.measure) = ν.measure
    rw [Measure.map_map hf hf, hff, Measure.map_id]
  generalize hν : (ν.reindex (tauBoolVecEquiv k)).reindex (tauBoolVecEquiv k) = ρ at hm ⊢
  cases ρ
  cases ν
  cases hm
  rfl

/-- The unique minimizing symmetric representative gives a unique pair over all auxiliary laws. -/
theorem bssc_FGK_unique_from_mirror (cw : ChordWitness) (νstar : BlackwellMeasure 1) {a b : ℝ}
    (hne : a ≠ b)
    (hνstar : ∀ᵐ θ ∂νstar.measure, θ (fun _ => false) = a ∨ θ (fun _ => false) = b)
    (hMirror :
      let W := bcPower binarySkewSymmetricBC 1
      let F (ν : BlackwellMeasure 1) := funcFGKlam (marginalFst W).mutualInfo (marginalSnd W).mutualInfo
        cw.lam ν (ν.reindex (tauBoolVecEquiv 1)) ProbDist.uniform
      (∀ ν, F νstar ≤ F ν) ∧ ∀ ν, F ν = F νstar → ν = νstar) :
    let W := bcPower binarySkewSymmetricBC 1
    let F (ν ρ : BlackwellMeasure 1) := funcFGKlam (marginalFst W).mutualInfo (marginalSnd W).mutualInfo
      cw.lam ν ρ ProbDist.uniform
    let ρstar := νstar.reindex (tauBoolVecEquiv 1)
    (∀ ν ρ, F νstar ρstar ≤ F ν ρ) ∧ ∀ ν ρ, F ν ρ = F νstar ρstar → ν = νstar ∧ ρ = ρstar := by
  intro W F ρstar
  let e := tauBoolVecEquiv 1
  have hReduc (ν ρ : BlackwellMeasure 1) := bssc_kLetter_mirror_le cw.hlam0 cw.hlam1 ν ρ
  have hLower (ν ρ : BlackwellMeasure 1) : F νstar ρstar ≤ F ν ρ :=
    (hMirror.1 (BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num) ν (ρ.reindex e))).trans (hReduc ν ρ)
  refine ⟨hLower, ?_⟩
  intro ν ρ h
  let μ := BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num) ν (ρ.reindex e)
  have hEq : F μ (μ.reindex e) = F νstar ρstar := le_antisymm ((hReduc ν ρ).trans_eq h) (hMirror.1 μ)
  obtain ⟨hν, hρ⟩ := blackwell_oneBit_half_mix_eq_contacts ν (ρ.reindex e) νstar hne hνstar (hMirror.2 μ hEq)
  refine ⟨hν, ?_⟩
  have hBack := congrArg (BlackwellMeasure.reindex e) hρ
  rw [show e = tauBoolVecEquiv 1 from rfl, blackwell_reindex_tau_twice] at hBack
  exact hBack

private lemma blackwell_chord_integrable {k : ℕ} (cw : ChordWitness) (ν : BlackwellMeasure k) :
    Integrable (cw.ell_k k) ν.measure := by
  unfold ChordWitness.ell_k
  have hA := (integrable_finset_sum' Finset.univ fun s _ =>
    (phi_k_integrable ν (cw.pOuter s)).const_mul (cw.wOuter s)).const_mul (-(1 - cw.lam))
  have hB := (integrable_finset_sum' Finset.univ fun s _ =>
    (integrable_finset_sum' Finset.univ fun a _ =>
      (phi_k_integrable ν (cw.pInner s a)).const_mul (cw.wInner s a)).const_mul (cw.wOuter s)).const_mul (2 : ℝ)
  have hC := (integrable_finset_sum' Finset.univ fun b _ =>
    (phi_k_integrable ν ((cw.pB b).map (tauBoolVecEquiv k).symm)).const_mul (cw.wB b)).const_mul (1 - cw.lam)
  have hD := (integrable_finset_sum' Finset.univ fun b _ =>
    (phi_k_integrable ν (cw.pB b)).const_mul (cw.wB b)).const_mul (1 + cw.lam)
  exact ((hA.add hB).add hC).sub hD

private lemma blackwell_chord_single_integrable {k : ℕ} (cw : ChordWitness) (ν : BlackwellMeasure k) :
    Integrable (cw.ell_kJ k) ν.measure := by
  have hFlip := (blackwell_chord_integrable cw (ν.reindex (tauBoolVecEquiv k))).comp_measurable
    (Measurable.of_eval fun x => measurable_pi_apply ((tauBoolVecEquiv k).symm x))
  exact ((blackwell_chord_integrable cw ν).add hFlip).div_const 2

/-- The certified supporting chord for the single-auxiliary functional yields its unique minimizer. -/
theorem bssc_FJ_unique_from_certified_chord (cw : ChordWitness) (νstar : BlackwellMeasure 1)
    (hlam : cw.lam = 0) {a b lam0 lam1 : ℝ} (hne : a ≠ b)
    (hνstar : ∀ᵐ θ ∂νstar.measure, θ (fun _ => false) = a ∨ θ (fun _ => false) = b)
    (hge : ∀ t ∈ Set.Icc (0 : ℝ) 1, lam0 * t + lam1 * (1 - t) ≤ cw.ell1J t (1 - t))
    (hstrict : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ a → t ≠ b →
      lam0 * t + lam1 * (1 - t) < cw.ell1J t (1 - t))
    (hattain : funcFJ (marginalFst (bcPower binarySkewSymmetricBC 1)).mutualInfo
        (marginalSnd (bcPower binarySkewSymmetricBC 1)).mutualInfo νstar ProbDist.uniform =
      cw.C0 (f_a (1 / 2)) + lam0 + lam1) :
    let W := bcPower binarySkewSymmetricBC 1
    let F (ν : BlackwellMeasure 1) :=
      funcFJ (marginalFst W).mutualInfo (marginalSnd W).mutualInfo ν ProbDist.uniform
    (∀ ν, F νstar ≤ F ν) ∧ ∀ ν, F ν = F νstar → ν = νstar := by
  intro W F
  let ell (t : ℝ) := cw.ell1J t (1 - t)
  have hEq (ν : BlackwellMeasure 1) : cw.ell_kJ 1 =ᵐ[ν.measure] fun θ => ell (θ (fun _ => false)) := by
    filter_upwards [ν.ae_mem_simplex] with θ hθ
    exact (blackwell_ellK_oneBit cw hθ).2
  apply blackwell_oneBit_unique_minimizer_of_certified_chord F νstar _ hne hνstar hge hstrict _ _ hattain
  · intro ν
    exact (blackwell_chord_single_integrable cw ν).congr (hEq ν)
  · intro ν
    have h := (bssc_kLetter_chord_minorants (k := 1) (by omega) cw ν).2 hlam
    norm_num at h
    rw [← integral_congr_ae (hEq ν)]
    exact h

/-- The certified two-auxiliary chord yields its unique optimizer among all Blackwell pairs. -/
theorem bssc_FGK_unique_from_certified_chord (cw : ChordWitness) (νstar : BlackwellMeasure 1)
    {a b lam0 lam1 : ℝ} (hne : a ≠ b)
    (hνstar : ∀ᵐ θ ∂νstar.measure, θ (fun _ => false) = a ∨ θ (fun _ => false) = b)
    (hge : ∀ t ∈ Set.Icc (0 : ℝ) 1, lam0 * t + lam1 * (1 - t) ≤ cw.ell1 t (1 - t))
    (hstrict : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ a → t ≠ b →
      lam0 * t + lam1 * (1 - t) < cw.ell1 t (1 - t))
    (hattain : funcFGKlam (marginalFst (bcPower binarySkewSymmetricBC 1)).mutualInfo
        (marginalSnd (bcPower binarySkewSymmetricBC 1)).mutualInfo cw.lam νstar
        (νstar.reindex (tauBoolVecEquiv 1)) ProbDist.uniform = cw.C0 (f_a (1 / 2)) + lam0 + lam1) :
    let W := bcPower binarySkewSymmetricBC 1
    let F (ν ρ : BlackwellMeasure 1) := funcFGKlam (marginalFst W).mutualInfo (marginalSnd W).mutualInfo
      cw.lam ν ρ ProbDist.uniform
    let ρstar := νstar.reindex (tauBoolVecEquiv 1)
    (∀ ν ρ, F νstar ρstar ≤ F ν ρ) ∧ ∀ ν ρ, F ν ρ = F νstar ρstar → ν = νstar ∧ ρ = ρstar := by
  apply bssc_FGK_unique_from_mirror cw νstar hne hνstar
  let W := bcPower binarySkewSymmetricBC 1
  let F (ν : BlackwellMeasure 1) := funcFGKlam (marginalFst W).mutualInfo (marginalSnd W).mutualInfo
    cw.lam ν (ν.reindex (tauBoolVecEquiv 1)) ProbDist.uniform
  change (∀ ν, F νstar ≤ F ν) ∧ ∀ ν, F ν = F νstar → ν = νstar
  let ell (t : ℝ) := cw.ell1 t (1 - t)
  have hEq (ν : BlackwellMeasure 1) : cw.ell_k 1 =ᵐ[ν.measure] fun θ => ell (θ (fun _ => false)) := by
    filter_upwards [ν.ae_mem_simplex] with θ hθ
    exact (blackwell_ellK_oneBit cw hθ).1
  apply blackwell_oneBit_unique_minimizer_of_certified_chord F νstar _ hne hνstar hge hstrict _ _ hattain
  · intro ν
    exact (blackwell_chord_integrable cw ν).congr (hEq ν)
  · intro ν
    have h := (bssc_kLetter_chord_minorants (k := 1) (by omega) cw ν).1
    norm_num at h
    rw [← integral_congr_ae (hEq ν)]
    exact h


/-- The binary auxiliary receiver with first output probabilities `g₀` and `g₁`. -/
def oneBitBinaryAux (g₀ g₁ : ℝ) (h₀ : g₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Icc (0 : ℝ) 1) :
    DMC (BoolVec 1) (Fin 2) where
  trans x j :=
    let g := if x 0 then g₁ else g₀
    if j = 0 then g else 1 - g
  nonneg x j := by
    have hg : (if x 0 then g₁ else g₀) ∈ Set.Icc (0 : ℝ) 1 := by
      split <;> assumption
    dsimp only
    split
    · exact hg.1
    · exact sub_nonneg.mpr hg.2
  sum_one x := by simp [Fin.sum_univ_two]

private lemma binaryAux_weight (g₀ g₁ : ℝ) (h₀ : g₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Icc (0 : ℝ) 1) (j : Fin 2) :
    ∑ x : BoolVec 1, (oneBitBinaryAux g₀ g₁ h₀ h₁).trans x j =
      if j = 0 then g₀ + g₁ else 2 - g₀ - g₁ := by
  rw [blackwell_oneBit_sum]
  by_cases hj : j = 0 <;> simp [oneBitBinaryAux, hj] <;> ring

/-- The scalar contacts of a binary receiver's Blackwell measure are exactly its two normalized
first input likelihoods. A zero output column contributes no mass. -/
theorem blackwell_binary_aux_contacts (g₀ g₁ : ℝ)
    (h₀ : g₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Icc (0 : ℝ) 1) :
    let ν := dmcToBlackwellMeasure (oneBitBinaryAux g₀ g₁ h₀ h₁)
    ∀ᵐ θ ∂ν.measure, θ (fun _ => false) = g₀ / (g₀ + g₁) ∨
      θ (fun _ => false) = (1 - g₀) / (2 - g₀ - g₁) := by
  intro ν
  let T := oneBitBinaryAux g₀ g₁ h₀ h₁
  let w (j : Fin 2) := ∑ x, T.trans x j
  let a (j : Fin 2) (x : BoolVec 1) := T.trans x j / w j
  change ∀ᵐ θ ∂(∑ j : Fin 2, if w j = 0 then 0 else ENNReal.ofReal (w j) • Measure.dirac (a j)), _
  rw [ae_finsetSum_measure_iff]
  intro j _
  by_cases hj : w j = 0
  · simp [hj]
  · rw [ite_eq_right hj]
    apply Measure.ae_smul_measure
    rw [ae_dirac_eq, Filter.eventually_pure]
    change T.trans (fun _ => false) j / w j = g₀ / (g₀ + g₁) ∨
      T.trans (fun _ => false) j / w j = (1 - g₀) / (2 - g₀ - g₁)
    have hw : w j = if j = 0 then g₀ + g₁ else 2 - g₀ - g₁ := binaryAux_weight g₀ g₁ h₀ h₁ j
    rw [hw]
    fin_cases j <;> simp [T, oneBitBinaryAux]

/-- An informative binary receiver has two distinct Blackwell contacts. -/
theorem blackwell_binary_aux_distinct_contacts {g₀ g₁ : ℝ}
    (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1) (hne : g₀ ≠ g₁) :
    g₀ / (g₀ + g₁) ≠ (1 - g₀) / (2 - g₀ - g₁) := by
  have hL : 0 < g₀ + g₁ := add_pos h₀.1 h₁.1
  have hR : 0 < 2 - g₀ - g₁ := by linarith [h₀.2, h₁.2]
  intro h
  apply hne
  nlinarith only [(div_eq_div_iff hL.ne' hR.ne').mp h]

/-- The kernel integral for the actual binary auxiliary channel is the two-atom function
whose derivatives enter the stationarity equations. Zero-mass outputs contribute zero. -/
theorem blackwell_binary_aux_integral (g₀ g₁ : ℝ)
    (h₀ : g₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Icc (0 : ℝ) 1)
    (ell : ℝ → ℝ) (hEll : Measurable ell) :
    ∫ θ, ell (θ (fun _ => false)) ∂(dmcToBlackwellMeasure (oneBitBinaryAux g₀ g₁ h₀ h₁)).measure =
      binaryL ell g₀ g₁ := by
  let W := oneBitBinaryAux g₀ g₁ h₀ h₁
  let w (j : Fin 2) : ℝ := ∑ x, W.trans x j
  let a (j : Fin 2) (x : BoolVec 1) := W.trans x j / w j
  let μ (j : Fin 2) : Measure (BoolVec 1 → ℝ) :=
    if w j = 0 then 0 else ENNReal.ofReal (w j) • Measure.dirac (a j)
  let f (θ : BoolVec 1 → ℝ) := ell (θ (fun _ => false))
  have hf : Measurable f := hEll.comp (measurable_pi_apply _)
  have hInt (j : Fin 2) : Integrable f (μ j) := by
    unfold μ
    split_ifs
    · exact integrable_zero_measure
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hTerm (j : Fin 2) : ∫ θ, f θ ∂μ j = w j * f (a j) := by
    unfold μ
    split_ifs with h
    · simp [h]
    · have hw : 0 ≤ w j := Finset.sum_nonneg fun x _ => W.nonneg x j
      rw [integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable,
        ENNReal.toReal_ofReal hw, smul_eq_mul]
  change ∫ θ, f θ ∂(∑ j : Fin 2, μ j) = binaryL ell g₀ g₁
  rw [integral_finset_sum_measure' Finset.univ _ (fun j _ => hInt j)]
  simp_rw [hTerm]
  rw [Fin.sum_univ_two]
  simp only [a, f]
  have hw (j : Fin 2) : w j = if j = 0 then g₀ + g₁ else 2 - g₀ - g₁ := binaryAux_weight g₀ g₁ h₀ h₁ j
  rw [hw 0, hw 1]
  norm_num [W, oneBitBinaryAux, binaryL]

/-- The one-letter binary auxiliary mutual information is the entropy expression evaluated by
the interval verifier. Its prior is the probability of input one. -/
theorem oneBitBinaryAux_mutualInfo_eq (g₀ g₁ : ℝ)
    (h₀ : g₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Icc (0 : ℝ) 1) (p : ProbDist (BoolVec 1)) :
    let t := p.pmf (fun _ => true)
    (oneBitBinaryAux g₀ g₁ h₀ h₁).mutualInfo p = binaryEntropy ((1 - t) * g₀ + t * g₁) -
      ((1 - t) * binaryEntropy g₀ + t * binaryEntropy g₁) := by
  intro t
  let W := oneBitBinaryAux g₀ g₁ h₀ h₁
  let q := (W.joint p).snd
  let w := (1 - t) * g₀ + t * g₁
  have hMass : p.pmf (fun _ => false) = 1 - t := by
    have h := p.sum_one
    rw [blackwell_oneBit_sum] at h
    change p.pmf (fun _ => false) + t = 1 at h
    linarith
  have hOut₀ : q.pmf 0 = w := by
    unfold q
    rw [Known.joint_snd_pmf, blackwell_oneBit_sum, hMass]
    simp [W, oneBitBinaryAux, w, t]
  have hOut₁ : q.pmf 1 = 1 - w := by
    have h := q.sum_one
    rw [Fin.sum_univ_two, hOut₀] at h
    linarith
  have hOutEntropy : shannonEntropy q = binaryEntropy w := by
    unfold shannonEntropy binaryEntropy
    rw [Fin.sum_univ_two, hOut₀, hOut₁]
  have hCond : (∑ x, p.pmf x * ∑ y : Fin 2, negPLogP (W.trans x y)) =
      (1 - t) * binaryEntropy g₀ + t * binaryEntropy g₁ := by
    rw [blackwell_oneBit_sum, hMass]
    simp [Fin.sum_univ_two, W, oneBitBinaryAux, binaryEntropy, t]
  change W.mutualInfo p = _
  rw [Known.mutualInfo_eq_entropy_output_sub, hCond]
  exact congrArg (fun val => val - ((1 - t) * binaryEntropy g₀ + t * binaryEntropy g₁)) hOutEntropy

/-- At a contact inside an interval of strictly increasing derivative, the tangent line lies
strictly below the function at every other point of the closed interval. -/
theorem strict_tangent_on_of_deriv_strictMono {f : ℝ → ℝ} {l u a x : ℝ}
    (ha : a ∈ Set.Ioo l u) (hx : x ∈ Set.Icc l u) (hne : x ≠ a)
    (hCont : ContinuousOn f (Set.Icc l u)) (hDiff : DifferentiableOn ℝ f (Set.Ioo l u))
    (hMono : StrictMonoOn (deriv f) (Set.Ioo l u)) :
    f a + deriv f a * (x - a) < f x := by
  rcases lt_or_gt_of_ne hne with hxa | hax
  · obtain ⟨c, hc, hSlope⟩ := exists_deriv_eq_slope f hxa
      (hCont.mono (Set.Icc_subset_Icc hx.1 ha.2.le))
      (hDiff.mono (Set.Ioo_subset_Ioo hx.1 ha.2.le))
    have hLt := hMono ⟨hx.1.trans_lt hc.1, hc.2.trans ha.2⟩ ha hc.2
    rw [hSlope] at hLt
    have hGap := (div_lt_iff₀ (sub_pos.mpr hxa)).mp hLt
    linarith only [hGap]
  · obtain ⟨c, hc, hSlope⟩ := exists_deriv_eq_slope f hax
      (hCont.mono (Set.Icc_subset_Icc ha.1.le hx.2))
      (hDiff.mono (Set.Ioo_subset_Ioo ha.1.le hx.2))
    have hLt := hMono ha ⟨ha.1.trans hc.1, hc.2.trans_le hx.2⟩ hc.1
    rw [hSlope] at hLt
    have hGap := (lt_div_iff₀ (sub_pos.mpr hax)).mp hLt
    linarith only [hGap]

/-- The exact double tangent and the certified local convexity give strict separation at every
noncontact point in either certified contact interval. -/
theorem strict_double_tangent_on_contact_intervals {f : ℝ → ℝ} {a b d₀ d₁ l₀ u₀ l₁ u₁ : ℝ}
    (ha : a ∈ Set.Ioo l₀ u₀) (hb : b ∈ Set.Ioo l₁ u₁) (hab : a ≠ b)
    (hDa : HasDerivAt f d₀ a) (hDb : HasDerivAt f d₁ b)
    (h₀ : (f a + (1 - a) * d₀) - (f b + (1 - b) * d₁) = 0)
    (h₁ : (f a - a * d₀) - (f b - b * d₁) = 0)
    (hCont₀ : ContinuousOn f (Set.Icc l₀ u₀)) (hCont₁ : ContinuousOn f (Set.Icc l₁ u₁))
    (hDiff₀ : DifferentiableOn ℝ f (Set.Ioo l₀ u₀)) (hDiff₁ : DifferentiableOn ℝ f (Set.Ioo l₁ u₁))
    (hMono₀ : StrictMonoOn (deriv f) (Set.Ioo l₀ u₀)) (hMono₁ : StrictMonoOn (deriv f) (Set.Ioo l₁ u₁)) :
    ∀ x ∈ Set.Icc l₀ u₀ ∪ Set.Icc l₁ u₁, x ≠ a → x ≠ b → f a + d₀ * (x - a) < f x := by
  obtain ⟨hSame, _⟩ := double_tangent_of_stationarity hab h₀ h₁
  intro x hx hxa hxb
  rcases hx with hLeft | hRight
  · simpa only [hDa.deriv] using strict_tangent_on_of_deriv_strictMono ha hLeft hxa hCont₀ hDiff₀ hMono₀
  · have h := strict_tangent_on_of_deriv_strictMono hb hRight hxb hCont₁ hDiff₁ hMono₁
    rw [hDb.deriv, ← hSame] at h
    rw [← hSame] at h₁
    linarith only [h, h₁]

private noncomputable def blackwell_priorLine {X : Type*} [Fintype X]
    (a : ℝ) (b : X → ℝ) (p : ProbDist X) : ℝ := a + ∑ x, b x * p.pmf x

private lemma blackwell_priorLine_mixture {X : Type*} [Fintype X]
    (a : ℝ) (b : X → ℝ) (r : ℕ) (w : Fin r → ℝ) (q : Fin r → ProbDist X) (p : ProbDist X)
    (hSum : ∑ j, w j = 1) (hMean : ∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) :
    ∑ j, w j * blackwell_priorLine a b (q j) = blackwell_priorLine a b p := by
  unfold blackwell_priorLine
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_mul, hSum, one_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← hMean x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- An affine upper bound is exact at a prior represented by a mixture of contact points. -/
theorem concaveEnv_eq_at_affine_contact_mixture {X : Type*} [Fintype X]
    (f : ProbDist X → ℝ) (a : ℝ) (b : X → ℝ) (r : ℕ) (w : Fin r → ℝ)
    (q : Fin r → ProbDist X) (p : ProbDist X)
    (hPos : ∀ j, 0 ≤ w j) (hSum : ∑ j, w j = 1)
    (hMean : ∀ x, ∑ j, w j * (q j).pmf x = p.pmf x)
    (hMajor : ∀ t, f t ≤ a + ∑ x, b x * t.pmf x)
    (hContact : ∀ j, f (q j) = a + ∑ x, b x * (q j).pmf x) :
    concaveEnv f p = ∑ j, w j * f (q j) := by
  have hBdd : BddAbove (Set.range f) := by
    refine ⟨a + ∑ x, |b x|, ?_⟩
    rintro _ ⟨t, rfl⟩
    apply (hMajor t).trans (add_le_add le_rfl (Finset.sum_le_sum fun x _ => ?_))
    have ht : t.pmf x ≤ 1 := (Finset.single_le_sum (fun x _ => t.nonneg x) (Finset.mem_univ x)).trans_eq t.sum_one
    calc b x * t.pmf x ≤ |b x| * t.pmf x := mul_le_mul_of_nonneg_right (le_abs_self _) (t.nonneg x)
      _ ≤ |b x| := by simpa using mul_le_mul_of_nonneg_left ht (abs_nonneg (b x))
  apply le_antisymm _ (convexComb_le_concaveEnv hBdd p w q hPos hSum hMean)
  simp only [hContact]
  change concaveEnv f p ≤ ∑ j, w j * blackwell_priorLine a b (q j)
  rw [blackwell_priorLine_mixture a b r w q p hSum hMean]
  exact concaveEnv_le_of_concave (fun r w q p _ hs hm => (blackwell_priorLine_mixture a b r w q p hs hm).le) hMajor p

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_FJ_unique_from_certified_chord,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_FGK_unique_from_certified_chord,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.blackwell_binary_aux_contacts,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.blackwell_binary_aux_integral,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.blackwell_binary_aux_distinct_contacts,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.oneBitBinaryAux_mutualInfo_eq,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.strict_double_tangent_on_contact_intervals,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.concaveEnv_eq_at_affine_contact_mixture] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
