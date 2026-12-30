import InfoTheory.Bridge.MrsGerber
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Binary Symmetric Source Convexity (Proposition 1(a))

Kernel-verified proof of **Proposition 1(a)** (`prop:bss`):
For `F(x, y) := h₂⁻¹(x) * h₂⁻¹(y)` on `[0, 1]²` (where `a * b = a(1 - b) + (1 - a)b`):
1. `ψ(p) := (1 - 2p) / (p(1 - p) ln((1 - p)/p)) > 2` for all `p ∈ (0, 1/2)`.
2. `h₂⁻¹` has positive first and second derivatives on `(0, 1)`.
3. The Hessian `∇² F` is strictly positive definite on `(0, 1)²` (equivalently, every 1D slice
   `t ↦ F(x₀ + t v₁, y₀ + t v₂)` with `(v₁, v₂) ≠ 0` has strictly positive second derivative on
   the open interval where it stays inside `(0, 1)²`).
4. `F` is strictly jointly convex on `[0, 1)²` and jointly convex on `[0, 1]²`.
5. `F(x, 1) = F(1, y) = 1/2` on the upper and right edges, and `F` is monotone increasing in each
   coordinate on `[0, 1]²`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge Set Filter

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness

/-- The BSS joint distortion function `F(x, y) = h₂⁻¹(x) ★ h₂⁻¹(y)`. -/
noncomputable def bssF (x y : ℝ) : ℝ :=
  binaryConv (invBinaryEntropy x) (invBinaryEntropy y)

/-- Auxiliary function `ψ(p) = (1 - 2p) / (p(1 - p) ln((1 - p)/p))`. -/
noncomputable def bssPsi (p : ℝ) : ℝ :=
  (1 - 2 * p) / (p * (1 - p) * Real.log ((1 - p) / p))

private lemma log_two_pos_bss : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- Core inequality in Appendix B.2: `ψ(p) > 2` for every `p ∈ (0, 1/2)`. -/
theorem bss_psi_gt_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : 2 < bssPsi p := by
  have h1mp : 0 < 1 - p := by linarith
  have ht_gt : 1 < (1 - p) / p := by
    rw [one_lt_div hp0]; linarith
  have hlog_pos : 0 < Real.log ((1 - p) / p) := Real.log_pos ht_gt
  have hdenom_pos : 0 < p * (1 - p) * Real.log ((1 - p) / p) := by positivity
  unfold bssPsi
  rw [lt_div_iff₀ hdenom_pos]
  -- Reduce to `(t - t⁻¹) / 2 - ln t > 0` for `t = (1 - p) / p > 1`
  set t := (1 - p) / p
  let φ : ℝ → ℝ := fun s => (s - s⁻¹) / 2 - Real.log s
  have hφ_strict : StrictMonoOn φ (Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
    · intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le one_pos hs
      have hne : s ≠ 0 := ne_of_gt hs_pos
      exact (((continuousAt_id.sub (continuousAt_inv₀ hne)).div_const 2).sub
        (Real.continuousAt_log hne)).continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs_pos : 0 < s := one_pos.trans hs
      have hne : s ≠ 0 := ne_of_gt hs_pos
      have hd : HasDerivAt φ ((s - 1) ^ 2 / (2 * s ^ 2)) s := by
        have hsub : HasDerivAt (fun u : ℝ => u - u⁻¹) (1 - -(s ^ 2)⁻¹) s :=
          (hasDerivAt_id s).sub (hasDerivAt_inv hne)
        have h1 : HasDerivAt (fun u : ℝ => (u - u⁻¹) / 2 - Real.log u)
            ((1 - -(s ^ 2)⁻¹) / 2 - s⁻¹) s :=
          (hsub.div_const 2).sub (Real.hasDerivAt_log hne)
        convert h1 using 1
        field_simp; ring
      rw [hd.deriv]
      exact div_pos (sq_pos_of_pos (sub_pos.mpr hs)) (by positivity)
  have hφ_pos : 0 < φ t := by
    have h1 : φ 1 = 0 := by simp [φ]
    rw [← h1]
    exact hφ_strict (Set.mem_Ici.mpr (le_refl (1 : ℝ))) (le_of_lt ht_gt) ht_gt
  have hident : (1 - 2 * p) - 2 * (p * (1 - p) * Real.log t) = 2 * p * (1 - p) * φ t := by
    dsimp only [φ, t]
    field_simp
    ring
  have : 0 < 2 * p * (1 - p) * φ t := by positivity
  linarith

/-- First derivative of `binaryEntropy` on `(0, 1)`: `h'(p) = ln((1 - p)/p) / ln 2`. -/
lemma hasDerivAt_binaryEntropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt binaryEntropy (Real.log ((1 - p) / p) / Real.log 2) p := by
  have heq : binaryEntropy =ᶠ[nhds p] fun q => Real.binEntropy q / Real.log 2 := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds hp0 hp1) fun q hq => ?_
    unfold binaryEntropy negPLogP log2 Real.binEntropy
    have hq0 : ¬ q ≤ 0 := not_le.mpr hq.1
    have hq1 : ¬ 1 - q ≤ 0 := not_le.mpr (by linarith [hq.2])
    simp only [hq0, hq1, ↓reduceIte, Real.log_inv]
    ring
  have hd : HasDerivAt (fun q => Real.binEntropy q / Real.log 2)
      (Real.log ((1 - p) / p) / Real.log 2) p := by
    have h1 := (Real.hasDerivAt_binEntropy (ne_of_gt hp0) (ne_of_lt hp1)).div_const (Real.log 2)
    refine h1.congr_deriv ?_
    rw [Real.log_div (ne_of_gt (by linarith)) (ne_of_gt hp0)]
  exact hd.congr_of_eventuallyEq heq

/-- Value of `invBinaryEntropy` at `0` and `1`. -/
lemma invBinaryEntropy_zero : invBinaryEntropy 0 = 0 := by
  have hmem : invBinaryEntropy 0 ∈ Icc (0 : ℝ) (1 / 2) :=
    invBinaryEntropy_mem_Icc le_rfl (by norm_num)
  have h0 : binaryEntropy 0 = 0 := by simp [binaryEntropy, negPLogP, log2]
  have heq : binaryEntropy (invBinaryEntropy 0) = binaryEntropy 0 := by
    rw [binaryEntropy_invBinaryEntropy le_rfl (by norm_num), h0]
  exact binaryEntropy_strictMonoOn.injOn hmem ⟨le_rfl, by norm_num⟩ heq

lemma invBinaryEntropy_one : invBinaryEntropy 1 = 1 / 2 := by
  have hmem : invBinaryEntropy 1 ∈ Icc (0 : ℝ) (1 / 2) :=
    invBinaryEntropy_mem_Icc (by norm_num) le_rfl
  have hhalf : binaryEntropy (1 / 2) = 1 := by
    unfold binaryEntropy negPLogP log2
    have h1 : ¬ ((1 : ℝ) / 2 ≤ 0) := by norm_num
    have h2 : ¬ ((1 : ℝ) - 1 / 2 ≤ 0) := by norm_num
    simp only [h1, h2, ↓reduceIte]
    have hln : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hln]
    have hne : Real.log 2 ≠ 0 := ne_of_gt log_two_pos_bss
    field_simp; ring
  have heq : binaryEntropy (invBinaryEntropy 1) = binaryEntropy (1 / 2) := by
    rw [binaryEntropy_invBinaryEntropy (by norm_num) le_rfl, hhalf]
  exact binaryEntropy_strictMonoOn.injOn hmem ⟨by norm_num, le_rfl⟩ heq

lemma invBinaryEntropy_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < invBinaryEntropy x ∧ invBinaryEntropy x < 1 / 2 := by
  have h1 := invBinaryEntropy_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hx0, le_of_lt hx1⟩ hx0
  have h2 := invBinaryEntropy_strictMonoOn ⟨le_of_lt hx0, le_of_lt hx1⟩ ⟨by norm_num, le_rfl⟩ hx1
  rw [invBinaryEntropy_zero] at h1
  rw [invBinaryEntropy_one] at h2
  exact ⟨h1, h2⟩

/-- First derivative of `h₂⁻¹` on `(0, 1)`: `(h₂⁻¹)'(x) = ln 2 / ln((1 - p)/p) > 0`. -/
lemma hasDerivAt_invBinaryEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let p := invBinaryEntropy x
    HasDerivAt invBinaryEntropy (Real.log 2 / Real.log ((1 - p) / p)) x := by
  dsimp only
  set p := invBinaryEntropy x
  obtain ⟨hp0, hp1⟩ := invBinaryEntropy_mem_Ioo hx0 hx1
  have hhp : HasDerivAt binaryEntropy (Real.log ((1 - p) / p) / Real.log 2) p :=
    hasDerivAt_binaryEntropy hp0 (by linarith)
  have hderiv_ne : Real.log ((1 - p) / p) / Real.log 2 ≠ 0 := by
    apply div_ne_zero
    · exact ne_of_gt (Real.log_pos (by rw [one_lt_div hp0]; linarith))
    · exact ne_of_gt log_two_pos_bss
  have hcont : ContinuousAt invBinaryEntropy x :=
    (invBinaryEntropy_continuousOn.continuousWithinAt ⟨le_of_lt hx0, le_of_lt hx1⟩).continuousAt
      (Icc_mem_nhds hx0 hx1)
  have hinv_eq : ∀ᶠ y in nhds x, binaryEntropy (invBinaryEntropy y) = y :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx0 hx1) fun y hy =>
      binaryEntropy_invBinaryEntropy (le_of_lt hy.1) (le_of_lt hy.2)
  have hd := HasDerivAt.of_local_left_inverse hcont hhp hderiv_ne hinv_eq
  convert hd using 1
  field_simp

/-- Second derivative of `h₂⁻¹` on `(0, 1)`:
`(h₂⁻¹)''(x) = (ln 2)² / (p(1 - p) (ln((1 - p)/p))³) > 0`. -/
lemma hasDerivAt_deriv_invBinaryEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let p := invBinaryEntropy x
    HasDerivAt (deriv invBinaryEntropy)
      ((Real.log 2) ^ 2 / (p * (1 - p) * (Real.log ((1 - p) / p)) ^ 3)) x := by
  dsimp only
  set p := invBinaryEntropy x
  obtain ⟨hp0, hp1⟩ := invBinaryEntropy_mem_Ioo hx0 hx1
  have h1mp : 0 < 1 - p := by linarith
  have hlog_pos : 0 < Real.log ((1 - p) / p) := Real.log_pos (by rw [one_lt_div hp0]; linarith)
  have hp_deriv : HasDerivAt invBinaryEntropy (Real.log 2 / Real.log ((1 - p) / p)) x :=
    hasDerivAt_invBinaryEntropy hx0 hx1
  have hdiv_deriv : HasDerivAt (fun q : ℝ => (1 - q) / q) (-(p ^ 2)⁻¹) p := by
    have h0 : HasDerivAt (fun q : ℝ => (1 - q) / q)
        (((0 - 1) * p - (1 - p) * 1) / p ^ 2) p :=
      ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).div (hasDerivAt_id p) (ne_of_gt hp0)
    exact h0.congr_deriv (by field_simp; ring)
  have hlog_deriv : HasDerivAt (fun q : ℝ => Real.log ((1 - q) / q))
      (-(p * (1 - p))⁻¹) p :=
    (hdiv_deriv.log (ne_of_gt (div_pos h1mp hp0))).congr_deriv (by field_simp)
  have hcomp_deriv : HasDerivAt (fun y : ℝ => Real.log ((1 - invBinaryEntropy y) / invBinaryEntropy y))
      (-(p * (1 - p))⁻¹ * (Real.log 2 / Real.log ((1 - p) / p))) x := by
    let g : ℝ → ℝ := fun q => Real.log ((1 - q) / q)
    have h : HasDerivAt (g ∘ invBinaryEntropy)
        (-(p * (1 - p))⁻¹ * (Real.log 2 / Real.log ((1 - p) / p))) x :=
      HasDerivAt.comp x hlog_deriv hp_deriv
    exact h
  have hquot : HasDerivAt (fun y : ℝ => Real.log 2 / Real.log ((1 - invBinaryEntropy y) / invBinaryEntropy y))
      ((Real.log 2) ^ 2 / (p * (1 - p) * (Real.log ((1 - p) / p)) ^ 3)) x := by
    have h0 := (hasDerivAt_const x (Real.log 2)).div hcomp_deriv (ne_of_gt hlog_pos)
    refine h0.congr_deriv ?_
    change (0 * Real.log ((1 - p) / p) -
      Real.log 2 * (-(p * (1 - p))⁻¹ * (Real.log 2 / Real.log ((1 - p) / p)))) /
      (Real.log ((1 - p) / p)) ^ 2 =
      (Real.log 2) ^ 2 / (p * (1 - p) * (Real.log ((1 - p) / p)) ^ 3)
    field_simp; ring
  have heq : deriv invBinaryEntropy =ᶠ[nhds x]
      fun y : ℝ => Real.log 2 / Real.log ((1 - invBinaryEntropy y) / invBinaryEntropy y) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx0 hx1) fun y hy =>
      (hasDerivAt_invBinaryEntropy hy.1 hy.2).deriv
  exact hquot.congr_of_eventuallyEq heq

/-- Edge constancy: `F(x, 1) = F(1, y) = 1/2`. -/
theorem bss_F_edge_const (x y : ℝ) : bssF x 1 = 1 / 2 ∧ bssF 1 y = 1 / 2 := by
  unfold bssF
  rw [invBinaryEntropy_one, binaryConv_half_right, binaryConv_comm, binaryConv_half_right]
  exact ⟨rfl, rfl⟩

/-- Continuity of `bssF` on `[0, 1] × [0, 1]`. -/
theorem bss_F_continuousOn : ContinuousOn (fun z : ℝ × ℝ => bssF z.1 z.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  unfold bssF binaryConv
  have h1 : ContinuousOn (fun z : ℝ × ℝ => invBinaryEntropy z.1) (Icc 0 1 ×ˢ Icc 0 1) :=
    invBinaryEntropy_continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have h2 : ContinuousOn (fun z : ℝ × ℝ => invBinaryEntropy z.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    invBinaryEntropy_continuousOn.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  exact (h1.mul (continuousOn_const.sub h2)).add ((continuousOn_const.sub h1).mul h2)

/-- Monotonicity of `bssF` in each argument on `[0, 1]²`. -/
theorem bss_F_mono {x₁ x₂ y₁ y₂ : ℝ} (hx1 : x₁ ∈ Icc (0 : ℝ) 1) (hx2 : x₂ ∈ Icc (0 : ℝ) 1)
    (hy1 : y₁ ∈ Icc (0 : ℝ) 1) (hy2 : y₂ ∈ Icc (0 : ℝ) 1) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    bssF x₁ y₁ ≤ bssF x₂ y₂ := by
  have hp1 := invBinaryEntropy_mem_Icc hx1.1 hx1.2
  have hp2 := invBinaryEntropy_mem_Icc hx2.1 hx2.2
  have hq1 := invBinaryEntropy_mem_Icc hy1.1 hy1.2
  have hq2 := invBinaryEntropy_mem_Icc hy2.1 hy2.2
  have hpm : invBinaryEntropy x₁ ≤ invBinaryEntropy x₂ := invBinaryEntropy_mono hx1 hx2 hx
  have hqm : invBinaryEntropy y₁ ≤ invBinaryEntropy y₂ := invBinaryEntropy_mono hy1 hy2 hy
  unfold bssF binaryConv
  nlinarith

set_option maxHeartbeats 800000 in
/-- Second derivative along any nonzero line segment in `(0, 1)²` is strictly positive
(equivalent to `∇² F ≻ 0` on `(0, 1)²`). -/
theorem bss_F_slice_deriv2_pos {x₀ y₀ v₁ v₂ t : ℝ} (hv : v₁ ≠ 0 ∨ v₂ ≠ 0)
    (hx0 : 0 < x₀ + t * v₁) (hx1 : x₀ + t * v₁ < 1)
    (hy0 : 0 < y₀ + t * v₂) (hy1 : y₀ + t * v₂ < 1) :
    let φ : ℝ → ℝ := fun s => bssF (x₀ + s * v₁) (y₀ + s * v₂)
    0 < deriv (deriv φ) t := by
  dsimp only
  set φ : ℝ → ℝ := fun s => bssF (x₀ + s * v₁) (y₀ + s * v₂)
  set P : ℝ → ℝ := fun s => invBinaryEntropy (x₀ + s * v₁)
  set Q : ℝ → ℝ := fun s => invBinaryEntropy (y₀ + s * v₂)
  have hlin1 : ∀ s, HasDerivAt (fun u : ℝ => x₀ + u * v₁) v₁ s := fun s =>
    (((hasDerivAt_id s).mul_const v₁).const_add x₀).congr_deriv (one_mul v₁)
  have hlin2 : ∀ s, HasDerivAt (fun u : ℝ => y₀ + u * v₂) v₂ s := fun s =>
    (((hasDerivAt_id s).mul_const v₂).const_add y₀).congr_deriv (one_mul v₂)
  have hP1 : ∀ s, 0 < x₀ + s * v₁ → x₀ + s * v₁ < 1 →
      HasDerivAt P (deriv invBinaryEntropy (x₀ + s * v₁) * v₁) s := fun s h0 h1 => by
    have hd := hasDerivAt_invBinaryEntropy h0 h1
    have := hd.comp s (hlin1 s)
    rwa [← hd.deriv] at this
  have hQ1 : ∀ s, 0 < y₀ + s * v₂ → y₀ + s * v₂ < 1 →
      HasDerivAt Q (deriv invBinaryEntropy (y₀ + s * v₂) * v₂) s := fun s h0 h1 => by
    have hd := hasDerivAt_invBinaryEntropy h0 h1
    have := hd.comp s (hlin2 s)
    rwa [← hd.deriv] at this
  have hφ_eq : ∀ s, φ s = P s + Q s - 2 * P s * Q s := fun s => by
    unfold φ bssF binaryConv; ring
  have hφ1 : ∀ s, 0 < x₀ + s * v₁ → x₀ + s * v₁ < 1 → 0 < y₀ + s * v₂ → y₀ + s * v₂ < 1 →
      HasDerivAt φ ((1 - 2 * Q s) * (deriv invBinaryEntropy (x₀ + s * v₁) * v₁) +
        (1 - 2 * P s) * (deriv invBinaryEntropy (y₀ + s * v₂) * v₂)) s := fun s h0 h1 k0 k1 => by
    have hP' := hP1 s h0 h1
    have hQ' := hQ1 s k0 k1
    have heq : φ = fun u => P u + Q u - 2 * P u * Q u := funext hφ_eq
    rw [heq]
    have := (hP'.add hQ').sub ((hP'.const_mul 2).mul hQ')
    convert this using 1; ring
  have hU_mem : ∀ᶠ s in nhds t,
      (0 < x₀ + s * v₁ ∧ x₀ + s * v₁ < 1) ∧ (0 < y₀ + s * v₂ ∧ y₀ + s * v₂ < 1) := by
    have hc1 : Continuous (fun s : ℝ => x₀ + s * v₁) := continuous_const.add (continuous_id.mul continuous_const)
    have hc2 : Continuous (fun s : ℝ => y₀ + s * v₂) := continuous_const.add (continuous_id.mul continuous_const)
    exact ((hc1.continuousAt.eventually (Ioo_mem_nhds hx0 hx1)).and
      (hc2.continuousAt.eventually (Ioo_mem_nhds hy0 hy1)))
  have hd1_ev : deriv φ =ᶠ[nhds t] fun s =>
      (1 - 2 * Q s) * (deriv invBinaryEntropy (x₀ + s * v₁) * v₁) +
      (1 - 2 * P s) * (deriv invBinaryEntropy (y₀ + s * v₂) * v₂) :=
    hU_mem.mono fun s hs => (hφ1 s hs.1.1 hs.1.2 hs.2.1 hs.2.2).deriv
  set p := P t
  set q := Q t
  set p' := deriv invBinaryEntropy (x₀ + t * v₁)
  set q' := deriv invBinaryEntropy (y₀ + t * v₂)
  set p'' := deriv (deriv invBinaryEntropy) (x₀ + t * v₁)
  set q'' := deriv (deriv invBinaryEntropy) (y₀ + t * v₂)
  have hp_d1 := hasDerivAt_invBinaryEntropy hx0 hx1
  have hq_d1 := hasDerivAt_invBinaryEntropy hy0 hy1
  have hp_d2 := hasDerivAt_deriv_invBinaryEntropy hx0 hx1
  have hq_d2 := hasDerivAt_deriv_invBinaryEntropy hy0 hy1
  have hp'_eq : p' = Real.log 2 / Real.log ((1 - p) / p) := hp_d1.deriv
  have hq'_eq : q' = Real.log 2 / Real.log ((1 - q) / q) := hq_d1.deriv
  have hp''_eq : p'' = (Real.log 2) ^ 2 / (p * (1 - p) * (Real.log ((1 - p) / p)) ^ 3) := hp_d2.deriv
  have hq''_eq : q'' = (Real.log 2) ^ 2 / (q * (1 - q) * (Real.log ((1 - q) / q)) ^ 3) := hq_d2.deriv
  have hd2_expr : HasDerivAt (fun s =>
      (1 - 2 * Q s) * (deriv invBinaryEntropy (x₀ + s * v₁) * v₁) +
      (1 - 2 * P s) * (deriv invBinaryEntropy (y₀ + s * v₂) * v₂))
      ((1 - 2 * q) * p'' * v₁ ^ 2 + (1 - 2 * p) * q'' * v₂ ^ 2 - 4 * p' * q' * v₁ * v₂) t := by
    have hP'_t := hP1 t hx0 hx1
    have hQ'_t := hQ1 t hy0 hy1
    have hdp' : HasDerivAt (fun s => deriv invBinaryEntropy (x₀ + s * v₁) * v₁) (p'' * v₁ * v₁) t := by
      have := (hp_d2.comp t (hlin1 t)).mul_const v₁
      rwa [← hp_d2.deriv] at this
    have hdq' : HasDerivAt (fun s => deriv invBinaryEntropy (y₀ + s * v₂) * v₂) (q'' * v₂ * v₂) t := by
      have := (hq_d2.comp t (hlin2 t)).mul_const v₂
      rwa [← hq_d2.deriv] at this
    have h1 := ((hQ'_t.const_mul 2).const_sub 1).mul hdp'
    have h2 := ((hP'_t.const_mul 2).const_sub 1).mul hdq'
    refine (h1.add h2).congr_deriv ?_
    dsimp only [p, q, p', q', p'', q'']; ring
  rw [(hd2_expr.congr_of_eventuallyEq hd1_ev).deriv]
  obtain ⟨hp0, hp1⟩ := invBinaryEntropy_mem_Ioo hx0 hx1
  obtain ⟨hq0, hq1⟩ := invBinaryEntropy_mem_Ioo hy0 hy1
  have hlogp_pos : 0 < Real.log ((1 - p) / p) := Real.log_pos (by rw [one_lt_div hp0]; linarith)
  have hlogq_pos : 0 < Real.log ((1 - q) / q) := Real.log_pos (by rw [one_lt_div hq0]; linarith)
  have hp'_pos : 0 < p' := by rw [hp'_eq]; exact div_pos log_two_pos_bss hlogp_pos
  have hq'_pos : 0 < q' := by rw [hq'_eq]; exact div_pos log_two_pos_bss hlogq_pos
  have hp''_pos : 0 < p'' := by
    rw [hp''_eq]; exact div_pos (sq_pos_of_pos log_two_pos_bss)
      (mul_pos (mul_pos hp0 (by linarith)) (pow_pos hlogp_pos 3))
  have hq''_pos : 0 < q'' := by
    rw [hq''_eq]; exact div_pos (sq_pos_of_pos log_two_pos_bss)
      (mul_pos (mul_pos hq0 (by linarith)) (pow_pos hlogq_pos 3))
  have hpsi_p : 2 < bssPsi p := bss_psi_gt_two hp0 hp1
  have hpsi_q : 2 < bssPsi q := bss_psi_gt_two hq0 hq1
  have hFxx_pos : 0 < (1 - 2 * q) * p'' := mul_pos (by linarith) hp''_pos
  have hFyy_pos : 0 < (1 - 2 * p) * q'' := mul_pos (by linarith) hq''_pos
  -- Determinant = (1 - 2q)(1 - 2p) ψ(p) ψ(q) (p' q')² - 4 (p' q')² — WAIT:
  -- Check the factor `(1 - 2q)(1 - 2p)`!!
  -- `p'' = (ln 2)² / (p(1-p) (ln((1-p)/p))³) = (p')² / (p(1-p) ln((1-p)/p))`!
  -- So `F_xx = (1 - 2q) p'' = (1 - 2q)/(1 - 2p) * ψ(p) * (p')²`!!
  have hFxx_eq' : (1 - 2 * q) * p'' = ((1 - 2 * q) / (1 - 2 * p)) * bssPsi p * p' ^ 2 := by
    rw [hp''_eq, hp'_eq]; unfold bssPsi
    have h12p : 1 - 2 * p ≠ 0 := by linarith
    field_simp
  have hFyy_eq' : (1 - 2 * p) * q'' = ((1 - 2 * p) / (1 - 2 * q)) * bssPsi q * q' ^ 2 := by
    rw [hq''_eq, hq'_eq]; unfold bssPsi
    have h12q : 1 - 2 * q ≠ 0 := by linarith
    field_simp
  have hdet_pos : 0 < ((1 - 2 * q) * p'') * ((1 - 2 * p) * q'') - (2 * p' * q') ^ 2 := by
    rw [hFxx_eq', hFyy_eq']
    have h12p : 1 - 2 * p ≠ 0 := by linarith
    have h12q : 1 - 2 * q ≠ 0 := by linarith
    have hident : (((1 - 2 * q) / (1 - 2 * p)) * bssPsi p * p' ^ 2) *
        (((1 - 2 * p) / (1 - 2 * q)) * bssPsi q * q' ^ 2) - (2 * p' * q') ^ 2 =
        (bssPsi p * bssPsi q - 4) * (p' * q') ^ 2 := by
      field_simp; ring
    rw [hident]
    exact mul_pos (by nlinarith) (sq_pos_of_pos (mul_pos hp'_pos hq'_pos))
  -- Sylvester criterion for 2x2 symmetric matrix: `a > 0, c > 0, ac - b² > 0 ⇒ a v₁² + c v₂² - 2 b v₁ v₂ > 0`
  set a := (1 - 2 * q) * p''
  set c := (1 - 2 * p) * q''
  set b := 2 * p' * q'
  have hquad : a * (a * v₁ ^ 2 + c * v₂ ^ 2 - 2 * b * v₁ * v₂) =
      (a * v₁ - b * v₂) ^ 2 + (a * c - b ^ 2) * v₂ ^ 2 := by ring
  have hrhs_pos : 0 < (a * v₁ - b * v₂) ^ 2 + (a * c - b ^ 2) * v₂ ^ 2 := by
    rcases hv with hv1 | hv2
    · by_cases h2 : v₂ = 0
      · subst h2; simp [mul_ne_zero (ne_of_gt hFxx_pos) hv1, sq_pos_of_ne_zero]
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet_pos (sq_pos_of_ne_zero h2))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet_pos (sq_pos_of_ne_zero hv2))
  nlinarith

/-- Strict convexity of `h₂⁻¹` on `[0, 1)`. -/
theorem bss_invBinaryEntropy_strictConvexOn_Ico :
    StrictConvexOn ℝ (Ico 0 1) invBinaryEntropy := by
  have h_open : StrictConvexOn ℝ (Ioo 0 1) invBinaryEntropy := by
    refine strictConvexOn_of_deriv2_pos (convex_Ioo 0 1) ?_ ?_
    · exact invBinaryEntropy_continuousOn.mono Ioo_subset_Icc_self
    · intro x hx
      rw [interior_Ioo] at hx
      obtain ⟨hp0, hp1⟩ := invBinaryEntropy_mem_Ioo hx.1 hx.2
      have hlog_pos : 0 < Real.log ((1 - invBinaryEntropy x) / invBinaryEntropy x) :=
        Real.log_pos (by rw [one_lt_div hp0]; linarith)
      change 0 < deriv (deriv invBinaryEntropy) x
      rw [(hasDerivAt_deriv_invBinaryEntropy hx.1 hx.2).deriv]
      positivity [log_two_pos_bss, hp0, show 0 < 1 - invBinaryEntropy x by linarith, hlog_pos]
  refine ⟨convex_Ico 0 1, fun x hx y hy hxy s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  -- If both are in `(0, 1)`, use `h_open`; otherwise use continuity from the right at `0`!
  have hmid_in : s * x + t * y ∈ Ioo 0 1 := by
    constructor
    · by_contra hle; push_neg at hle
      have hx0 : x = 0 := by nlinarith [hx.1, hy.1]
      have hy0 : y = 0 := by nlinarith [hx.1, hy.1]
      exact hxy (by linarith)
    · nlinarith [hx.2, hy.2]
  -- By symmetry WLOG `x < y`; pick `x' = x + ε(y-x)` and `y' = y - ε(y-x)`? Even easier:
  -- use `convexOn_iff` via `ContinuousOn` on `[0, 1]` to get non-strict convexity, then split at `1/2`!
  have hconv_Icc : ConvexOn ℝ (Icc 0 1) invBinaryEntropy := by
    refine ⟨convex_Icc 0 1, fun a ha b hb u v hu hv huv => ?_⟩
    simp only [smul_eq_mul]
    have hlim_seq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr fun n => by
        simp [Function.comp_apply]; ring
    have hlim_a : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * a + (1 / ((n : ℝ) + 2)) * (1 / 2))
        atTop (nhds a) := by
      have h := ((hlim_seq.const_sub (1 : ℝ)).mul_const a).add (hlim_seq.mul_const (1 / 2 : ℝ))
      rwa [sub_zero, one_mul, zero_mul, add_zero] at h
    have hlim_b : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * b + (1 / ((n : ℝ) + 2)) * (1 / 2))
        atTop (nhds b) := by
      have h := ((hlim_seq.const_sub (1 : ℝ)).mul_const b).add (hlim_seq.mul_const (1 / 2 : ℝ))
      rwa [sub_zero, one_mul, zero_mul, add_zero] at h
    have hin : ∀ n : ℕ,
        let ε := 1 / ((n : ℝ) + 2)
        (1 - ε) * a + ε * (1 / 2) ∈ Ioo (0 : ℝ) 1 ∧ (1 - ε) * b + ε * (1 / 2) ∈ Ioo (0 : ℝ) 1 := by
      intro n
      have hε0 : 0 < 1 / ((n : ℝ) + 2) := by positivity
      have hε1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      exact ⟨⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩, ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩⟩
    have hineq : ∀ n : ℕ,
        let ε := 1 / ((n : ℝ) + 2)
        invBinaryEntropy (u * ((1 - ε) * a + ε * (1 / 2)) + v * ((1 - ε) * b + ε * (1 / 2))) ≤
        u * invBinaryEntropy ((1 - ε) * a + ε * (1 / 2)) +
          v * invBinaryEntropy ((1 - ε) * b + ε * (1 / 2)) := by
      intro n
      exact h_open.convexOn.2 (hin n).1 (hin n).2 hu hv huv
    have hta := invBinaryEntropy_continuousOn.continuousWithinAt ha |>.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_a
        (Filter.Eventually.of_forall fun n => Ioo_subset_Icc_self (hin n).1))
    have htb := invBinaryEntropy_continuousOn.continuousWithinAt hb |>.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_b
        (Filter.Eventually.of_forall fun n => Ioo_subset_Icc_self (hin n).2))
    have htm := invBinaryEntropy_continuousOn.continuousWithinAt
      (convex_Icc (0 : ℝ) 1 ha hb hu hv huv) |>.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hlim_a.const_mul u).add (hlim_b.const_mul v))
        (Filter.Eventually.of_forall fun n =>
          Ioo_subset_Icc_self (convex_Ioo (0 : ℝ) 1 (hin n).1 (hin n).2 hu hv huv)))
    exact le_of_tendsto_of_tendsto htm ((hta.const_mul u).add (htb.const_mul v))
      (Filter.Eventually.of_forall hineq)
  -- Now upgrade non-strict convexity to strict convexity using two interior points `p1, p2`
  set m := s * x + t * y
  have hp1_mem : (x + m) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1, hmid_in.1], by linarith [hx.2, hmid_in.2]⟩
  have hp2_mem : (m + y) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1, hmid_in.1], by linarith [hy.2, hmid_in.2]⟩
  have hne : (x + m) / 2 ≠ (m + y) / 2 := by intro h; exact hxy (by linarith)
  have hcomb : s * ((x + m) / 2) + t * ((m + y) / 2) = m := by
    have : s * x + t * y = m := rfl
    calc s * ((x + m) / 2) + t * ((m + y) / 2)
        = (s * x + t * y + (s + t) * m) / 2 := by ring
      _ = (m + 1 * m) / 2 := by rw [this, hst]
      _ = m := by ring
  have h1 := h_open.2 hp1_mem hp2_mem hne hs ht hst
  simp only [smul_eq_mul, hcomb] at h1
  have h2 := hconv_Icc.2 ⟨hx.1, le_of_lt hx.2⟩ ⟨le_of_lt hmid_in.1, le_of_lt hmid_in.2⟩
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have h3 := hconv_Icc.2 ⟨le_of_lt hmid_in.1, le_of_lt hmid_in.2⟩ ⟨hy.1, le_of_lt hy.2⟩
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h2 h3
  have heq2 : (1 : ℝ) / 2 * x + 1 / 2 * m = (x + m) / 2 := by ring
  have heq3 : (1 : ℝ) / 2 * m + 1 / 2 * y = (m + y) / 2 := by ring
  rw [heq2] at h2; rw [heq3] at h3
  have h4 : s * invBinaryEntropy ((x + m) / 2) + t * invBinaryEntropy ((m + y) / 2) ≤
      (s * invBinaryEntropy x + t * invBinaryEntropy y + invBinaryEntropy m) / 2 := by
    have := add_le_add (mul_le_mul_of_nonneg_left h2 hs.le) (mul_le_mul_of_nonneg_left h3 ht.le)
    calc s * invBinaryEntropy ((x + m) / 2) + t * invBinaryEntropy ((m + y) / 2)
        ≤ s * (1 / 2 * invBinaryEntropy x + 1 / 2 * invBinaryEntropy m) +
          t * (1 / 2 * invBinaryEntropy m + 1 / 2 * invBinaryEntropy y) := this
      _ = (s * invBinaryEntropy x + t * invBinaryEntropy y + (s + t) * invBinaryEntropy m) / 2 := by ring
      _ = (s * invBinaryEntropy x + t * invBinaryEntropy y + invBinaryEntropy m) / 2 := by rw [hst, one_mul]
  linarith

set_option maxHeartbeats 800000 in
/-- Strict joint convexity of `bssF` on `[0, 1)²` (Proposition 1(a)). -/
theorem bss_F_strictConvexOn_Ico :
    StrictConvexOn ℝ (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) (fun z : ℝ × ℝ => bssF z.1 z.2) := by
  have hS_conv : Convex ℝ (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) :=
    (convex_Ico 0 1).prod (convex_Ico 0 1)
  refine ⟨hS_conv, fun a ha b hb hab s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  change bssF (s * a.1 + t * b.1) (s * a.2 + t * b.2) < s * bssF a.1 a.2 + t * bssF b.1 b.2
  set x₀ := a.1; set y₀ := a.2; set v₁ := b.1 - a.1; set v₂ := b.2 - a.2
  have hv : v₁ ≠ 0 ∨ v₂ ≠ 0 := by
    by_contra h; push Not at h
    apply hab; ext <;> linarith [h.1, h.2]
  have heq_t : s * a.1 + t * b.1 = x₀ + t * v₁ := by
    dsimp only [x₀, v₁]; have hs' : s = 1 - t := by linarith
    rw [hs']; ring
  have heq_t' : s * a.2 + t * b.2 = y₀ + t * v₂ := by
    dsimp only [y₀, v₂]; have hs' : s = 1 - t := by linarith
    rw [hs']; ring
  rw [heq_t, heq_t']
  let φ : ℝ → ℝ := fun u => bssF (x₀ + u * v₁) (y₀ + u * v₂)
  have hφ_cont : ContinuousOn φ (Icc 0 1) := by
    have h1m : MapsTo (fun u : ℝ => x₀ + u * v₁) (Icc 0 1) (Icc 0 1) := fun u hu =>
      ⟨by dsimp only [x₀, v₁]; nlinarith [ha.1.1, hb.1.1, hu.1, hu.2],
       by dsimp only [x₀, v₁]; nlinarith [ha.1.2, hb.1.2, hu.1, hu.2]⟩
    have h2m : MapsTo (fun u : ℝ => y₀ + u * v₂) (Icc 0 1) (Icc 0 1) := fun u hu =>
      ⟨by dsimp only [y₀, v₂]; nlinarith [ha.2.1, hb.2.1, hu.1, hu.2],
       by dsimp only [y₀, v₂]; nlinarith [ha.2.2, hb.2.2, hu.1, hu.2]⟩
    have hc1 : ContinuousOn (fun u : ℝ => invBinaryEntropy (x₀ + u * v₁)) (Icc 0 1) :=
      invBinaryEntropy_continuousOn.comp
        ((continuous_const.add (continuous_id.mul continuous_const)).continuousOn) h1m
    have hc2 : ContinuousOn (fun u : ℝ => invBinaryEntropy (y₀ + u * v₂)) (Icc 0 1) :=
      invBinaryEntropy_continuousOn.comp
        ((continuous_const.add (continuous_id.mul continuous_const)).continuousOn) h2m
    change ContinuousOn (fun u : ℝ =>
      invBinaryEntropy (x₀ + u * v₁) * (1 - invBinaryEntropy (y₀ + u * v₂)) +
      (1 - invBinaryEntropy (x₀ + u * v₁)) * invBinaryEntropy (y₀ + u * v₂)) (Icc 0 1)
    exact (hc1.mul (continuousOn_const.sub hc2)).add ((continuousOn_const.sub hc1).mul hc2)
  -- Case split on whether the open segment stays in `(0, 1)²`, lies on `y = 0`, or lies on `x = 0`
  by_cases hy_zero : a.2 = 0 ∧ b.2 = 0
  · have h1 : ∀ u, φ u = invBinaryEntropy (x₀ + u * v₁) := fun u => by
      simp [φ, y₀, v₂, hy_zero.1, hy_zero.2, bssF, invBinaryEntropy_zero, binaryConv_zero_right]
    have hne_x : a.1 ≠ b.1 := by
      intro h; apply hab; ext <;> [exact h; rw [hy_zero.1, hy_zero.2]]
    have := bss_invBinaryEntropy_strictConvexOn_Ico.2 ha.1 hb.1 hne_x hs ht hst
    simp only [smul_eq_mul] at this
    rw [show bssF (x₀ + t * v₁) (y₀ + t * v₂) = invBinaryEntropy (x₀ + t * v₁) from h1 t,
        show bssF x₀ y₀ = invBinaryEntropy a.1 by simp [x₀, y₀, hy_zero.1, bssF, invBinaryEntropy_zero, binaryConv_zero_right],
        show bssF b.1 b.2 = invBinaryEntropy b.1 by rw [hy_zero.2]; simp [bssF, invBinaryEntropy_zero, binaryConv_zero_right],
        ← heq_t]
    exact this
  · by_cases hx_zero : a.1 = 0 ∧ b.1 = 0
    · have hne_y : a.2 ≠ b.2 := by
        intro h; apply hab; ext <;> [rw [hx_zero.1, hx_zero.2]; exact h]
      have := bss_invBinaryEntropy_strictConvexOn_Ico.2 ha.2 hb.2 hne_y hs ht hst
      simp only [smul_eq_mul] at this
      rw [show bssF (x₀ + t * v₁) (y₀ + t * v₂) = invBinaryEntropy (y₀ + t * v₂) by
            simp [x₀, v₁, hx_zero.1, hx_zero.2, bssF, invBinaryEntropy_zero, binaryConv_comm, binaryConv_zero_right],
          show bssF a.1 a.2 = invBinaryEntropy a.2 by rw [hx_zero.1]; simp [bssF, invBinaryEntropy_zero, binaryConv_comm, binaryConv_zero_right],
          show bssF b.1 b.2 = invBinaryEntropy b.2 by rw [hx_zero.2]; simp [bssF, invBinaryEntropy_zero, binaryConv_comm, binaryConv_zero_right],
          ← heq_t']
      exact this
    · -- Open segment lies entirely in `(0, 1)²`!
      have hopen : ∀ u ∈ Ioo (0 : ℝ) 1,
          0 < x₀ + u * v₁ ∧ x₀ + u * v₁ < 1 ∧ 0 < y₀ + u * v₂ ∧ y₀ + u * v₂ < 1 := by
        intro u hu
        have hx_pos : 0 < x₀ + u * v₁ := by
          by_contra hle; push_neg at hle
          apply hx_zero
          constructor <;> dsimp only [x₀, v₁] at hle ⊢ <;> nlinarith [ha.1.1, hb.1.1, hu.1, hu.2]
        have hy_pos : 0 < y₀ + u * v₂ := by
          by_contra hle; push_neg at hle
          apply hy_zero
          constructor <;> dsimp only [y₀, v₂] at hle ⊢ <;> nlinarith [ha.2.1, hb.2.1, hu.1, hu.2]
        exact ⟨hx_pos, by dsimp only [x₀, v₁]; nlinarith [ha.1.2, hb.1.2, hu.1, hu.2],
               hy_pos, by dsimp only [y₀, v₂]; nlinarith [ha.2.2, hb.2.2, hu.1, hu.2]⟩
      have hφ_sc_open : StrictConvexOn ℝ (Ioo (0 : ℝ) 1) φ := by
        refine strictConvexOn_of_deriv2_pos (convex_Ioo 0 1) (hφ_cont.mono Ioo_subset_Icc_self) ?_
        intro u hu
        rw [interior_Ioo] at hu
        obtain ⟨h1, h2, h3, h4⟩ := hopen u hu
        rw [show (deriv^[2] φ) u = deriv (deriv φ) u from rfl]
        exact bss_F_slice_deriv2_pos hv h1 h2 h3 h4
      -- Extend strict convexity from `(0, 1)` to `[0, 1]` by continuity at endpoints
      have hφ_conv_Icc : ConvexOn ℝ (Icc (0 : ℝ) 1) φ := by
        refine ⟨convex_Icc 0 1, fun p hp q hq u w hu hw huw => ?_⟩
        simp only [smul_eq_mul]
        have hε_in : ∀ n : ℕ,
            let ε := 1 / ((n : ℝ) + 2)
            (1 - ε) * p + ε * (1 / 2) ∈ Ioo (0 : ℝ) 1 ∧ (1 - ε) * q + ε * (1 / 2) ∈ Ioo (0 : ℝ) 1 := by
          intro n
          have hε0 : 0 < 1 / ((n : ℝ) + 2) := by positivity
          have hε1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
          exact ⟨⟨by nlinarith [hp.1], by nlinarith [hp.2]⟩, ⟨by nlinarith [hq.1], by nlinarith [hq.2]⟩⟩
        have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr fun n => by
            simp [Function.comp_apply]; ring
        have hlp : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * p + 1 / ((n : ℝ) + 2) * (1 / 2))
            atTop (nhds p) := by
          have h := ((hlim.const_sub (1 : ℝ)).mul_const p).add (hlim.mul_const (1 / 2 : ℝ))
          rwa [sub_zero, one_mul, zero_mul, add_zero] at h
        have hlq : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * q + 1 / ((n : ℝ) + 2) * (1 / 2))
            atTop (nhds q) := by
          have h := ((hlim.const_sub (1 : ℝ)).mul_const q).add (hlim.mul_const (1 / 2 : ℝ))
          rwa [sub_zero, one_mul, zero_mul, add_zero] at h
        have htp := (hφ_cont.continuousWithinAt hp).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlp
            (Filter.Eventually.of_forall fun n => Ioo_subset_Icc_self (hε_in n).1))
        have htq := (hφ_cont.continuousWithinAt hq).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlq
            (Filter.Eventually.of_forall fun n => Ioo_subset_Icc_self (hε_in n).2))
        have htm := (hφ_cont.continuousWithinAt (convex_Icc (0 : ℝ) 1 hp hq hu hw huw)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((hlp.const_mul u).add (hlq.const_mul w))
            (Filter.Eventually.of_forall fun n =>
              Ioo_subset_Icc_self (convex_Ioo (0 : ℝ) 1 (hε_in n).1 (hε_in n).2 hu hw huw)))
        exact le_of_tendsto_of_tendsto htm ((htp.const_mul u).add (htq.const_mul w))
          (Filter.Eventually.of_forall fun n => hφ_sc_open.convexOn.2 (hε_in n).1 (hε_in n).2 hu hw huw)
      have hp1 : t / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hp2 : (t + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hsc := hφ_sc_open.2 hp1 hp2 (by linarith) hs ht hst
      simp only [smul_eq_mul] at hsc
      have hcomb : s * (t / 2) + t * ((t + 1) / 2) = t := by
        calc s * (t / 2) + t * ((t + 1) / 2) = ((s + t) * t + t) / 2 := by ring
          _ = (1 * t + t) / 2 := by rw [hst]
          _ = t := by ring
      rw [hcomb] at hsc
      have h2 := hφ_conv_Icc.2 ⟨le_rfl, by norm_num⟩ ⟨le_of_lt ht, by linarith⟩
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      have h3 := hφ_conv_Icc.2 ⟨le_of_lt ht, by linarith⟩ ⟨by norm_num, le_rfl⟩
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      simp only [smul_eq_mul] at h2 h3
      rw [show (1 : ℝ) / 2 * 0 + 1 / 2 * t = t / 2 by ring] at h2
      rw [show (1 : ℝ) / 2 * t + 1 / 2 * 1 = (t + 1) / 2 by ring] at h3
      have hφ0 : φ 0 = bssF a.1 a.2 := by simp [φ, x₀, y₀]
      have hφ1 : φ 1 = bssF b.1 b.2 := by simp [φ, x₀, y₀, v₁, v₂]
      change φ t < s * bssF a.1 a.2 + t * bssF b.1 b.2
      rw [← hφ0, ← hφ1]
      have h4 : s * φ (t / 2) + t * φ ((t + 1) / 2) ≤ (s * φ 0 + t * φ 1 + φ t) / 2 := by
        have hsum := add_le_add (mul_le_mul_of_nonneg_left h2 hs.le) (mul_le_mul_of_nonneg_left h3 ht.le)
        calc s * φ (t / 2) + t * φ ((t + 1) / 2)
            ≤ s * (1 / 2 * φ 0 + 1 / 2 * φ t) + t * (1 / 2 * φ t + 1 / 2 * φ 1) := hsum
          _ = (s * φ 0 + t * φ 1 + (s + t) * φ t) / 2 := by ring
          _ = (s * φ 0 + t * φ 1 + φ t) / 2 := by rw [hst, one_mul]
      linarith

set_option maxHeartbeats 800000 in
/-- Joint convexity of `bssF` on the closed square `[0, 1]²` (Proposition 1(a)). -/
theorem bss_F_convexOn_Icc :
    ConvexOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (fun z : ℝ × ℝ => bssF z.1 z.2) := by
  refine ⟨(convex_Icc 0 1).prod (convex_Icc 0 1), fun a ha b hb s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  change bssF (s * a.1 + t * b.1) (s * a.2 + t * b.2) ≤ s * bssF a.1 a.2 + t * bssF b.1 b.2
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr fun n => by
      simp [Function.comp_apply]; ring
  let mkPt (z : ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
    ((1 - 1 / ((n : ℝ) + 2)) * z.1, (1 - 1 / ((n : ℝ) + 2)) * z.2)
  have hmem : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ n : ℕ,
      mkPt z n ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
    intro z hz n
    have hε0 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hε1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    exact ⟨⟨by nlinarith [hz.1.1], by nlinarith [hz.1.2]⟩,
           ⟨by nlinarith [hz.2.1], by nlinarith [hz.2.2]⟩⟩
  have htend : ∀ z : ℝ × ℝ, Tendsto (mkPt z) atTop (nhds z) := fun z => by
    have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * z.1) atTop (nhds z.1) := by
      have h := (hlim.const_sub (1 : ℝ)).mul_const z.1
      rwa [sub_zero, one_mul] at h
    have h2 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * z.2) atTop (nhds z.2) := by
      have h := (hlim.const_sub (1 : ℝ)).mul_const z.2
      rwa [sub_zero, one_mul] at h
    exact h1.prodMk_nhds h2
  have hta := (bss_F_continuousOn.continuousWithinAt ha).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (htend a)
      (Filter.Eventually.of_forall fun n =>
        ⟨Ico_subset_Icc_self (hmem a ha n).1, Ico_subset_Icc_self (hmem a ha n).2⟩))
  have htb := (bss_F_continuousOn.continuousWithinAt hb).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (htend b)
      (Filter.Eventually.of_forall fun n =>
        ⟨Ico_subset_Icc_self (hmem b hb n).1, Ico_subset_Icc_self (hmem b hb n).2⟩))
  have htm_mem : (s * a.1 + t * b.1, s * a.2 + t * b.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1) ha hb hs ht hst
  have htm_seq : ∀ n : ℕ, mkPt (s * a.1 + t * b.1, s * a.2 + t * b.2) n =
      (s * (mkPt a n).1 + t * (mkPt b n).1, s * (mkPt a n).2 + t * (mkPt b n).2) := by
    intro n; dsimp only [mkPt]; ext <;> ring
  have htm := (bss_F_continuousOn.continuousWithinAt htm_mem).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (htend (s * a.1 + t * b.1, s * a.2 + t * b.2))
      (Filter.Eventually.of_forall fun n =>
        ⟨Ico_subset_Icc_self (hmem _ htm_mem n).1, Ico_subset_Icc_self (hmem _ htm_mem n).2⟩))
  refine le_of_tendsto_of_tendsto htm ((hta.const_mul s).add (htb.const_mul t))
    (Filter.Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [htm_seq n]
  exact bss_F_strictConvexOn_Ico.convexOn.2 (hmem a ha n) (hmem b hb n) hs ht hst

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness
