import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AiryResolvent
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries

/-!
# Eigenvector Classification, Completeness, and Smooth Eigenfunction Expansion

This module proves:
1. `airy_ode_unique`: uniqueness for the Airy ODE `y'' = s y` via a Gronwall energy argument.
2. `airyResolvent_eigenvector_classification`: every nonzero eigenvector of `airyResolvent`
   with nonzero eigenvalue is a scalar multiple of `airyEigLp k`.
3. `airyEigLp_complete`: `{airyEigLp k}` is a complete orthonormal system in `L²(0, ∞)`.
4. `airyEig_coeff_rapid_decay` and `airyEig_expansion_smooth`: rapid spectral decay and
   uniform/pointwise eigenfunction expansion `f(t) = ∑' k, ⟨f, ψ_k⟩ ψ_k(t)` for every
   `f ∈ C_c^∞((0, ∞))`.
-/

open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace ContDiff

namespace InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

/-! ### Part 1: ODE uniqueness for `y'' = s y` -/

/-- Uniqueness for `z''(s) = s * z(s)` on `[a, ∞)`: if `z(s₀) = z'(s₀) = 0` at some `s₀ > a`,
then `z ≡ 0` on `[a, ∞)`. -/
lemma airy_ode_unique {z z' : ℝ → ℝ} {a s₀ : ℝ} (hs₀ : a < s₀)
    (hz_c : ContinuousOn z (Ici a))
    (hz_d : ∀ s > a, HasDerivAt z (z' s) s)
    (hz'_d : ∀ s > a, HasDerivAt z' (s * z s) s)
    (h0 : z s₀ = 0) (h0' : z' s₀ = 0) :
    ∀ s ≥ a, z s = 0 := by
  have hzero_gt : ∀ s > a, z s = 0 := by
    intro s hs
    let E : ℝ → ℝ := fun t => z t ^ 2 + z' t ^ 2
    have hE_d : ∀ t > a, HasDerivAt E (2 * (t + 1) * z t * z' t) t := fun t ht => by
      have h1 := (hz_d t ht).pow 2
      have h2 := (hz'_d t ht).pow 2
      exact (h1.add h2).congr_deriv (by ring)
    have hE0 : E s₀ = 0 := by simp [E, h0, h0']
    rcases le_total s₀ s with hle | hle
    · -- Forward Gronwall on `[s₀, s]`
      let K : ℝ := max (|s₀| + 1) (|s| + 1)
      have hK_ge : ∀ t ∈ Icc s₀ s, |t + 1| ≤ K := by
        intro t ht
        have h1 : |t| ≤ max |s₀| |s| := by
          rw [abs_le]
          constructor
          · linarith [neg_abs_le s₀, ht.1, le_max_left |s₀| |s|]
          · linarith [le_abs_self s, ht.2, le_max_right |s₀| |s|]
        have h2 : |t + 1| ≤ |t| + 1 := by
          calc |t + 1| ≤ |t| + |1| := abs_add_le t 1
            _ = |t| + 1 := by norm_num
        have h3 : max |s₀| |s| + 1 ≤ K := by
          unfold K
          cases le_total |s₀| |s| with
          | inl hl => rw [max_eq_right hl]; exact le_max_right _ _
          | inr hr => rw [max_eq_left hr]; exact le_max_left _ _
        linarith
      let F : ℝ → ℝ := fun t => Real.exp (-K * t) * E t
      have hF_d : ∀ t ∈ Icc s₀ s, HasDerivAt F (Real.exp (-K * t) * (2 * (t + 1) * z t * z' t - K * E t)) t := by
        intro t ht
        have ht_a : a < t := lt_of_lt_of_le hs₀ ht.1
        have h1 : HasDerivAt (fun u => Real.exp (-K * u)) (-K * Real.exp (-K * t)) t := by
          have := ((hasDerivAt_id t).const_mul (-K)).exp
          exact this.congr_deriv (by change Real.exp (-K * t) * (-K * 1) = -K * Real.exp (-K * t); ring)
        exact (h1.mul (hE_d t ht_a)).congr_deriv (by ring)
      have hF_anti : AntitoneOn F (Icc s₀ s) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc s₀ s)
        · exact fun t ht => (hF_d t ht).continuousAt.continuousWithinAt
        · exact fun t ht => (hF_d t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(hF_d t ht').deriv]
          refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
          have habs : |2 * (t + 1) * z t * z' t| ≤ K * E t := by
            have h1 : 2 * |z t| * |z' t| ≤ E t := by
              unfold E; nlinarith [sq_nonneg (|z t| - |z' t|), sq_abs (z t), sq_abs (z' t)]
            have h2 : |2 * (t + 1) * z t * z' t| = |t + 1| * (2 * |z t| * |z' t|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two]; ring
            rw [h2]
            exact mul_le_mul (hK_ge t ht') h1 (by positivity) (by linarith [abs_nonneg (t + 1), hK_ge t ht'])
          linarith [(abs_le.mp habs).2]
      have hle_F : F s ≤ F s₀ := hF_anti ⟨le_refl _, hle⟩ ⟨hle, le_refl _⟩ hle
      have hF0 : F s₀ = 0 := by simp [F, hE0]
      have hEs : E s ≤ 0 := by
        have : Real.exp (-K * s) * E s ≤ 0 := by linarith
        exact nonpos_of_mul_nonpos_right this (Real.exp_pos _)
      have : z s ^ 2 = 0 := by unfold E at hEs; nlinarith [sq_nonneg (z s), sq_nonneg (z' s)]
      exact sq_eq_zero_iff.mp this
    · -- Backward Gronwall on `[s, s₀]`
      let K : ℝ := max (|s| + 1) (|s₀| + 1)
      have hK_ge : ∀ t ∈ Icc s s₀, |t + 1| ≤ K := by
        intro t ht
        have h1 : |t| ≤ max |s| |s₀| := by
          rw [abs_le]
          constructor
          · linarith [neg_abs_le s, ht.1, le_max_left |s| |s₀|]
          · linarith [le_abs_self s₀, ht.2, le_max_right |s| |s₀|]
        have h2 : |t + 1| ≤ |t| + 1 := by
          calc |t + 1| ≤ |t| + |1| := abs_add_le t 1
            _ = |t| + 1 := by norm_num
        have h3 : max |s| |s₀| + 1 ≤ K := by
          unfold K
          cases le_total |s| |s₀| with
          | inl hl => rw [max_eq_right hl]; exact le_max_right _ _
          | inr hr => rw [max_eq_left hr]; exact le_max_left _ _
        linarith
      let F : ℝ → ℝ := fun t => Real.exp (K * t) * E t
      have hF_d : ∀ t ∈ Icc s s₀, HasDerivAt F (Real.exp (K * t) * (2 * (t + 1) * z t * z' t + K * E t)) t := by
        intro t ht
        have ht_a : a < t := lt_of_lt_of_le hs ht.1
        have h1 : HasDerivAt (fun u => Real.exp (K * u)) (K * Real.exp (K * t)) t := by
          have := ((hasDerivAt_id t).const_mul K).exp
          exact this.congr_deriv (by change Real.exp (K * t) * (K * 1) = K * Real.exp (K * t); ring)
        exact (h1.mul (hE_d t ht_a)).congr_deriv (by ring)
      have hF_mono : MonotoneOn F (Icc s s₀) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc s s₀)
        · exact fun t ht => (hF_d t ht).continuousAt.continuousWithinAt
        · exact fun t ht => (hF_d t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(hF_d t ht').deriv]
          refine mul_nonneg (Real.exp_pos _).le ?_
          have habs : |2 * (t + 1) * z t * z' t| ≤ K * E t := by
            have h1 : 2 * |z t| * |z' t| ≤ E t := by
              unfold E; nlinarith [sq_nonneg (|z t| - |z' t|), sq_abs (z t), sq_abs (z' t)]
            have h2 : |2 * (t + 1) * z t * z' t| = |t + 1| * (2 * |z t| * |z' t|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two]; ring
            rw [h2]
            exact mul_le_mul (hK_ge t ht') h1 (by positivity) (by linarith [abs_nonneg (t + 1), hK_ge t ht'])
          linarith [(abs_le.mp habs).1]
      have hle_F : F s ≤ F s₀ := hF_mono ⟨le_refl _, hle⟩ ⟨hle, le_refl _⟩ hle
      have hF0 : F s₀ = 0 := by simp [F, hE0]
      have hEs : E s ≤ 0 := by
        have : Real.exp (K * s) * E s ≤ 0 := by linarith
        exact nonpos_of_mul_nonpos_right this (Real.exp_pos _)
      have : z s ^ 2 = 0 := by unfold E at hEs; nlinarith [sq_nonneg (z s), sq_nonneg (z' s)]
      exact sq_eq_zero_iff.mp this
  intro s hs
  rcases eq_or_lt_of_le hs with rfl | hgt
  · have hlim1 : Tendsto z (nhdsWithin a (Ioi a)) (nhds (z a)) :=
      (hz_c a (Set.mem_Ici.mpr (le_refl a))).mono Ioi_subset_Ici_self
    have hlim2 : Tendsto z (nhdsWithin a (Ioi a)) (nhds 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hzero_gt t ht).symm)
    exact tendsto_nhds_unique hlim1 hlim2
  · exact hzero_gt s hgt

/-! ### Part 2: Classification of nonzero eigenvectors of `airyResolvent` -/

set_option maxHeartbeats 800000 in
/-- Every nonzero eigenvector of `airyResolvent` with nonzero eigenvalue is a scalar multiple
of `airyEigLp k` for some `k : ℕ`. -/
theorem airyResolvent_eigenvector_classification {v : L2Half} {μ : ℝ}
    (hv : v ≠ 0) (hμ : μ ≠ 0) (heig : airyResolvent v = μ • v) :
    ∃ (k : ℕ) (c : ℝ), v = c • airyEigLp k := by
  let u : ℝ → ℝ := fun t => μ⁻¹ * airyResolventFun v t
  have hu_cont : ContinuousOn u (Ici 0) := continuousOn_const.mul (continuousOn_airyResolventFun v)
  have hu0 : u 0 = 0 := by
    have hT0 : airyResolventFun v 0 = 0 := by
      unfold airyResolventFun
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      unfold airyGreen
      rw [min_eq_left (Set.mem_Ioi.mp hr).le, airyPhi_zero, zero_mul, zero_mul]
    simp [u, hT0]
  have hu_ae : u =ᵐ[halfLineVol] (v : ℝ → ℝ) := by
    filter_upwards [airyResolvent_ae_eq v, Lp.coeFn_smul μ v] with t hT hsmul
    have h1 : airyResolventFun v t = μ * (v : ℝ → ℝ) t := by
      have : (airyResolvent v : ℝ → ℝ) t = ((μ • v : L2Half) : ℝ → ℝ) t := by rw [heig]
      rw [hT, hsmul, Pi.smul_apply, smul_eq_mul] at this
      exact this
    dsimp only [u]; rw [h1, inv_mul_cancel_left₀ hμ]
  have hu_memLp : MemLp u 2 halfLineVol := (Lp.memLp v).ae_eq hu_ae.symm
  -- Rewrite `u t` using `u` itself inside the integral!
  have hu_eq : ∀ t ≥ (0 : ℝ), u t = μ⁻¹ * (Ai t * (∫ r in (0 : ℝ)..t, airyPhi r * u r) +
      airyPhi t * (∫ r in Ioi t, Ai r * u r)) := by
    intro t ht
    dsimp only [u]
    congr 1
    have hint : IntegrableOn (fun r => airyGreen t r * u r) (Ioi 0) volume := by
      refine (abs_integral_mul_le_L2 (memLp_airyGreen_row ht) v).1.congr ?_
      filter_upwards [hu_ae] with r hr; rw [hr]
    have hcongr : airyResolventFun v t = ∫ r in Ioi (0 : ℝ), airyGreen t r * u r := by
      unfold airyResolventFun
      refine integral_congr_ae ?_
      filter_upwards [hu_ae] with r hr; rw [hr]
    rw [hcongr, show Ioi (0 : ℝ) = Ioc 0 t ∪ Ioi t from (Ioc_union_Ioi_eq_Ioi ht).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ht))]
    congr 1
    · rw [← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le ht] at hr
      unfold airyGreen; rw [min_eq_right hr.2, max_eq_left hr.2]; ring
    · rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      unfold airyGreen; rw [min_eq_left hr.le, max_eq_right hr.le]; ring
  -- Differentiate `u` twice on `(0, ∞)`: `u'' t = (t - μ⁻¹) * u t`!
  let I1 : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, airyPhi r * u r
  let I2 : ℝ → ℝ := fun t => ∫ r in Ioi t, Ai r * u r
  let u' : ℝ → ℝ := fun t => μ⁻¹ * (Ai' t * I1 t + airyPhi' t * I2 t)
  have hI1_d : ∀ t > (0 : ℝ), HasDerivAt I1 (airyPhi t * u t) t := by
    intro t ht
    have hcont : ContinuousOn (fun r => airyPhi r * u r) (Ici 0) := continuousOn_airyPhi.mul hu_cont
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hcont.mono (by rw [uIcc_of_le ht.le]; exact Icc_subset_Ici_self)).intervalIntegrable
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hcont.mono Ioi_subset_Ici_self) t ht
    · exact hcont.continuousAt (Ici_mem_nhds ht)
  have hAi_u_int : IntegrableOn (fun r => Ai r * u r) (Ioi 0) volume := by
    have hAi_L2 : MemLp Ai 2 halfLineVol :=
      (memLp_two_iff_integrable_sq continuous_Ai.aestronglyMeasurable).mpr (integrableOn_Ai_sq_Ioi 0)
    exact hAi_L2.integrable_mul hu_memLp
  have hI2_d : ∀ t > (0 : ℝ), HasDerivAt I2 (-(Ai t * u t)) t := by
    intro t ht
    have hcont : ContinuousOn (fun r => Ai r * u r) (Ici 0) := continuous_Ai.continuousOn.mul hu_cont
    have hrew : ∀ x > (0 : ℝ), I2 x = (∫ r in Ioi (0 : ℝ), Ai r * u r) - ∫ r in (0 : ℝ)..x, Ai r * u r := by
      intro x hx
      unfold I2
      have h1 : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hx.le).symm
      have hadd := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hAi_u_int.mono_set Ioc_subset_Ioi_self) (hAi_u_int.mono_set (Ioi_subset_Ioi hx.le))
      rw [← h1] at hadd
      rw [intervalIntegral.integral_of_le hx.le]
      linarith
    have hprim : HasDerivAt (fun x => (∫ r in Ioi (0 : ℝ), Ai r * u r) - ∫ r in (0 : ℝ)..x, Ai r * u r)
        (-(Ai t * u t)) t := by
      have hd := intervalIntegral.integral_hasDerivAt_right
        ((hcont.mono (by rw [uIcc_of_le ht.le]; exact Icc_subset_Ici_self)).intervalIntegrable)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hcont.mono Ioi_subset_Ici_self) t ht)
        (hcont.continuousAt (Ici_mem_nhds ht))
      exact ((hasDerivAt_const t _).sub hd).congr_deriv (by ring)
    exact hprim.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with x hx; exact hrew x hx)
  have hu_d : ∀ t > (0 : ℝ), HasDerivAt u (u' t) t := by
    intro t ht
    have h1 := ((hasDerivAt_Ai t).mul (hI1_d t ht)).add ((hasDerivAt_airyPhi ht).mul (hI2_d t ht))
    have h2 : HasDerivAt (fun x => μ⁻¹ * (Ai x * I1 x + airyPhi x * I2 x)) (u' t) t :=
      (h1.const_mul μ⁻¹).congr_deriv (by unfold u'; ring)
    exact h2.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with x hx; exact hu_eq x (Set.mem_Ioi.mp hx).le)
  have hu'_d : ∀ t > (0 : ℝ), HasDerivAt u' ((t - μ⁻¹) * u t) t := by
    intro t ht
    have h1 := ((hasDerivAt_Ai' t).mul (hI1_d t ht)).add ((hasDerivAt_airyPhi' ht).mul (hI2_d t ht))
    have h2 := h1.const_mul μ⁻¹
    refine h2.congr_deriv ?_
    have hw := airy_wronskian_phi t ht.le
    have hu_t := hu_eq t ht.le
    change μ⁻¹ * (t * Ai t * I1 t + Ai' t * (airyPhi t * u t) + (t * airyPhi t * I2 t + airyPhi' t * -(Ai t * u t))) =
      (t - μ⁻¹) * u t
    have hstep : μ⁻¹ * (t * Ai t * I1 t + Ai' t * (airyPhi t * u t) + (t * airyPhi t * I2 t + airyPhi' t * -(Ai t * u t))) =
        t * (μ⁻¹ * (Ai t * I1 t + airyPhi t * I2 t)) + μ⁻¹ * u t * (Ai' t * airyPhi t - airyPhi' t * Ai t) := by ring
    rw [hstep, hw]
    dsimp only [I1, I2]
    rw [← hu_t]; ring
  -- Shift to `w(s) = u(s + μ⁻¹)` on `[-μ⁻¹, ∞)`: `w''(s) = s * w(s)`!
  let a : ℝ := -μ⁻¹
  let w : ℝ → ℝ := fun s => u (s + μ⁻¹)
  let w' : ℝ → ℝ := fun s => u' (s + μ⁻¹)
  have hw_cont : ContinuousOn w (Ici a) :=
    hu_cont.comp (continuous_id.add continuous_const).continuousOn fun s hs => by
      change 0 ≤ s + μ⁻¹; linarith [Set.mem_Ici.mp hs]
  have hw_d : ∀ s > a, HasDerivAt w (w' s) s := fun s hs =>
    (hu_d (s + μ⁻¹) (by dsimp only [a] at hs; linarith)).comp_add_const s μ⁻¹
  have hw'_d : ∀ s > a, HasDerivAt w' (s * w s) s := fun s hs => by
    have h1 := (hu'_d (s + μ⁻¹) (by dsimp only [a] at hs; linarith)).comp_add_const s μ⁻¹
    exact h1.congr_deriv (by unfold w; ring)
  -- Wronskian `W(s) = w(s) Ai'(s) - w'(s) Ai(s)` is constant on `(a, ∞)`!
  let W : ℝ → ℝ := fun s => w s * Ai' s - w' s * Ai s
  have hW_d : ∀ s > a, HasDerivAt W 0 s := fun s hs =>
    (((hw_d s hs).mul (hasDerivAt_Ai' s)).sub ((hw'_d s hs).mul (hasDerivAt_Ai s))).congr_deriv (by ring)
  let s₀ : ℝ := max 1 (a + 1)
  have hs₀_gt_a : a < s₀ := lt_of_lt_of_le (by linarith) (le_max_right 1 (a + 1))
  have hs₀_ge_1 : 1 ≤ s₀ := le_max_left 1 (a + 1)
  have hW_const : ∀ s > a, W s = W s₀ := by
    have hmono : MonotoneOn W (Ioi a) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi a)
        (fun t ht => (hW_d t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hW_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hW_d t (interior_subset ht)).deriv])
    have hanti : AntitoneOn W (Ioi a) :=
      antitoneOn_of_deriv_nonpos (convex_Ioi a)
        (fun t ht => (hW_d t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hW_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hW_d t (interior_subset ht)).deriv])
    intro s hs
    rcases le_total s s₀ with hle | hle
    · exact le_antisymm (hmono hs hs₀_gt_a hle) (hanti hs hs₀_gt_a hle)
    · exact le_antisymm (hanti hs₀_gt_a hs hle) (hmono hs₀_gt_a hs hle)
  -- Show `W s₀ = 0`!
  have hW0 : W s₀ = 0 := by
    by_contra hne
    -- WLOG `W s₀ < 0` (let `σ = if W s₀ < 0 then 1 else -1`, `w₁ = σ * w`, `w₁' = σ * w'`).
    let σ : ℝ := if W s₀ < 0 then 1 else -1
    have hσ_sq : σ ^ 2 = 1 := by unfold σ; split_ifs <;> norm_num
    let w₁ : ℝ → ℝ := fun s => σ * w s
    let w₁' : ℝ → ℝ := fun s => σ * w' s
    have hW1_neg : ∀ s > a, w₁ s * Ai' s - w₁' s * Ai s < 0 := by
      intro s hs
      have h1 : w₁ s * Ai' s - w₁' s * Ai s = σ * W s := by unfold w₁ w₁' W; ring
      rw [h1, hW_const s hs]
      unfold σ
      split_ifs with hlt
      · linarith
      · have hgt : 0 < W s₀ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne)
        linarith
    -- On `[s₀, ∞)`, `(w₁ / Ai)'(s) = -(w₁ Ai' - w₁' Ai) / Ai² = |W s₀| / Ai² > 0`!
    let C0 : ℝ := -(σ * W s₀)
    have hC0 : 0 < C0 := by unfold C0; linarith [hW1_neg s₀ hs₀_gt_a]
    have hquot_d : ∀ s ≥ s₀, HasDerivAt (fun t => w₁ t / Ai t) (C0 / Ai s ^ 2) s := by
      intro s hs
      have hs_a : a < s := lt_of_lt_of_le hs₀_gt_a hs
      have hs0 : 0 ≤ s := le_trans (le_trans zero_le_one hs₀_ge_1) hs
      have h1 := ((hw_d s hs_a).const_mul σ).div (hasDerivAt_Ai s) (Ai_pos_of_nonneg hs0).ne'
      refine h1.congr_deriv ?_
      have hW_eq : w₁ s * Ai' s - w₁' s * Ai s = -C0 := by
        unfold C0 w₁ w₁'; rw [← hW_const s hs_a]; unfold W; ring
      have hne_Ai : Ai s ≠ 0 := (Ai_pos_of_nonneg hs0).ne'
      field_simp [hne_Ai]; linarith
    -- Since `Ai(s) ≤ Ai(s₀)` for `s ≥ s₀`, `(w₁ / Ai)(s) ≥ (w₁ / Ai)(s₀) + (C0 / Ai(s₀)^2) * (s - s₀) → +∞`!
    have hquot_ge : ∀ s ≥ s₀, w₁ s₀ / Ai s₀ + (C0 / Ai s₀ ^ 2) * (s - s₀) ≤ w₁ s / Ai s := by
      intro s hs
      let g : ℝ → ℝ := fun t => w₁ t / Ai t - (C0 / Ai s₀ ^ 2) * (t - s₀)
      have hg_mono : MonotoneOn g (Ici s₀) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici s₀)
        · exact fun t ht => ((hquot_d t ht).sub (((hasDerivAt_id t).sub_const s₀).const_mul _)).continuousAt.continuousWithinAt
        · exact fun t ht => ((hquot_d t (interior_subset ht)).sub (((hasDerivAt_id t).sub_const s₀).const_mul _)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : s₀ ≤ t := interior_subset ht
          have hd : HasDerivAt g (C0 / Ai t ^ 2 - C0 / Ai s₀ ^ 2) t :=
            ((hquot_d t ht').sub (((hasDerivAt_id t).sub_const s₀).const_mul (C0 / Ai s₀ ^ 2))).congr_deriv (by ring)
          rw [hd.deriv]
          have hAi_t := Ai_pos_of_nonneg (le_trans (le_trans zero_le_one hs₀_ge_1) ht')
          have hAi_s0 := Ai_pos_of_nonneg (le_trans zero_le_one hs₀_ge_1)
          have hanti := Ai_antitoneOn_Ici (le_trans zero_le_one hs₀_ge_1) (le_trans (le_trans zero_le_one hs₀_ge_1) ht') ht'
          have hsq_le : Ai t ^ 2 ≤ Ai s₀ ^ 2 := pow_le_pow_left₀ hAi_t.le hanti 2
          have hdiv_ge : C0 / Ai s₀ ^ 2 ≤ C0 / Ai t ^ 2 :=
            div_le_div_of_nonneg_left hC0.le (sq_pos_of_pos hAi_t) hsq_le
          linarith
      have h1 := hg_mono (Set.mem_Ici.mpr (le_refl s₀)) (Set.mem_Ici.mpr hs) hs
      dsimp only [g] at h1; linarith
    -- Hence there exists `s₁ ≥ s₀` such that `w₁ s > 0` for all `s ≥ s₁`!
    let s₁ : ℝ := max s₀ (s₀ + (|w₁ s₀ / Ai s₀| + 1) / (C0 / Ai s₀ ^ 2))
    have hs₁_ge : s₀ ≤ s₁ := le_max_left _ _
    have hw1_pos : ∀ s ≥ s₁, 0 < w₁ s := by
      intro s hs
      have hs_s0 : s₀ ≤ s := le_trans hs₁_ge hs
      have hAi_s := Ai_pos_of_nonneg (le_trans (le_trans zero_le_one hs₀_ge_1) hs_s0)
      have hAi_s0 := Ai_pos_of_nonneg (le_trans zero_le_one hs₀_ge_1)
      have hpos_slope : 0 < C0 / Ai s₀ ^ 2 := div_pos hC0 (sq_pos_of_pos hAi_s0)
      have hbig : s₀ + (|w₁ s₀ / Ai s₀| + 1) / (C0 / Ai s₀ ^ 2) ≤ s := le_trans (le_max_right _ _) hs
      have hmul : |w₁ s₀ / Ai s₀| + 1 ≤ (C0 / Ai s₀ ^ 2) * (s - s₀) := by
        have := (div_le_iff₀ hpos_slope).mp (show (|w₁ s₀ / Ai s₀| + 1) / (C0 / Ai s₀ ^ 2) ≤ s - s₀ by linarith)
        linarith
      have hq := hquot_ge s hs_s0
      have hq_pos : 0 < w₁ s / Ai s := by linarith [neg_abs_le (w₁ s₀ / Ai s₀)]
      exact (div_pos_iff_of_pos_right hAi_s).mp hq_pos
    -- On `[s₁, ∞)`, `w₁''(s) = s * w₁(s) > 0`, so `w₁'` is strictly increasing!
    have hw1'_mono : MonotoneOn w₁' (Ici s₁) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici s₁)
      · exact fun t ht => ((hw'_d t (lt_of_lt_of_le hs₀_gt_a (le_trans hs₁_ge ht))).const_mul σ).continuousAt.continuousWithinAt
      · exact fun t ht => ((hw'_d t (lt_of_lt_of_le hs₀_gt_a (le_trans hs₁_ge (interior_subset ht)))).const_mul σ).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : s₁ ≤ t := interior_subset ht
        have hd := (hw'_d t (lt_of_lt_of_le hs₀_gt_a (le_trans hs₁_ge ht'))).const_mul σ
        rw [hd.deriv]
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans hs₀_ge_1 (le_trans hs₁_ge ht'))
        have hrew : σ * (t * w t) = t * w₁ t := by unfold w₁; ring
        rw [hrew]
        exact mul_nonneg ht_pos.le (hw1_pos t ht').le
    -- `w₁ ∈ L²(s₁, ∞)`!
    have hw1_sq_int : IntegrableOn (fun s => w₁ s ^ 2) (Ioi s₁) volume := by
      have hu_sq : IntegrableOn (fun t => u t ^ 2) (Ioi 0) volume :=
        (memLp_two_iff_integrable_sq hu_memLp.aestronglyMeasurable).mp hu_memLp
      have hshift : IntegrableOn (fun s => w s ^ 2) (Ioi s₁) volume := by
        rw [← integrable_indicator_iff measurableSet_Ioi]
        have h1 : Integrable ((Ioi (s₁ + μ⁻¹)).indicator (fun t => u t ^ 2)) volume :=
          (integrable_indicator_iff measurableSet_Ioi).mpr (hu_sq.mono_set (Ioi_subset_Ioi (by
            have : a < s₁ := lt_of_lt_of_le hs₀_gt_a hs₁_ge
            dsimp only [a] at this; linarith)))
        refine (h1.comp_add_right μ⁻¹).congr (Filter.Eventually.of_forall fun s => ?_)
        by_cases hs : s₁ < s
        · simp [w, Set.indicator_of_mem (Set.mem_Ioi.mpr hs), Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : s₁ + μ⁻¹ < s + μ⁻¹))]
        · have hns : ¬ s₁ + μ⁻¹ < s + μ⁻¹ := by linarith
          simp [w, Set.indicator_of_notMem (show s ∉ Ioi s₁ from hs),
            Set.indicator_of_notMem (show s + μ⁻¹ ∉ Ioi (s₁ + μ⁻¹) from hns)]
      have hrew : (fun s => w₁ s ^ 2) = fun s => w s ^ 2 := by ext s; unfold w₁; rw [mul_pow, hσ_sq, one_mul]
      rw [hrew]; exact hshift
    -- Therefore `w₁' s ≤ 0` for ALL `s ≥ s₁`!
    have hw1'_nonpos : ∀ s ≥ s₁, w₁' s ≤ 0 := by
      intro s hs
      by_contra hpos
      push Not at hpos
      have hw1_inc : MonotoneOn w₁ (Ici s) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici s)
        · exact fun t ht => ((hw_d t (lt_of_lt_of_le hs₀_gt_a (le_trans hs₁_ge (le_trans hs ht)))).const_mul σ).continuousAt.continuousWithinAt
        · exact fun t ht => ((hw_d t (lt_of_lt_of_le hs₀_gt_a (le_trans hs₁_ge (le_trans hs (interior_subset ht))))).const_mul σ).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : s ≤ t := interior_subset ht
          rw [((hw_d t (lt_of_lt_of_le hs₀_gt_a (le_trans hs₁_ge (le_trans hs ht')))).const_mul σ).deriv]
          exact le_trans hpos.le (hw1'_mono (Set.mem_Ici.mpr hs) (Set.mem_Ici.mpr (le_trans hs ht')) ht')
      -- Then `w₁ t ≥ w₁ s > 0` for all `t ≥ s`, contradicting `w₁ ∈ L²(s₁, ∞)`!
      have hc_pos : 0 < w₁ s ^ 2 := sq_pos_of_pos (hw1_pos s hs)
      have hnot : ¬ IntegrableOn (fun _ : ℝ => w₁ s ^ 2) (Ioi s) volume := by
        intro hint
        have hvol := (integrableOn_const_iff).mp hint
        rcases hvol with h0 | hfin
        · exact hc_pos.ne' (eNorm_eq_zero.mp h0)
        · simp [Real.volume_Ioi] at hfin
      apply hnot
      refine (hw1_sq_int.mono_set (Ioi_subset_Ioi hs)).mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_pos hc_pos]
      exact pow_le_pow_left₀ (hw1_pos s hs).le (hw1_inc (Set.mem_Ici.mpr (le_refl s)) (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le) (Set.mem_Ioi.mp ht).le) 2
    -- Hence `w₁` is antitone and positive on `[s₁, ∞)`, so `w₁(s) → 0` and `w₁'(s) → 0`!
    have hw1_anti : AntitoneOn w₁ (Ici s₁) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici s₁)
      · exact fun t ht => ((hw_d t (lt_of_lt_of_le hs₀_gt_a (le_trans hs₁_ge ht))).const_mul σ).continuousAt.continuousWithinAt
      · exact fun t ht => ((hw_d t (lt_of_lt_of_le hs₀_gt_a (le_trans hs₁_ge (interior_subset ht)))).const_mul σ).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : s₁ ≤ t := interior_subset ht
        rw [((hw_d t (lt_of_lt_of_le hs₀_gt_a (le_trans hs₁_ge ht'))).const_mul σ).deriv]
        exact hw1'_nonpos t ht'
    have hw1_lim : Tendsto w₁ atTop (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      -- If `w₁ s ≥ ε` for all `s ≥ s₁`, then `w₁^2 ≥ ε^2` on `Ioi s₁`, impossible!
      have hex : ∃ s₂ ≥ s₁, w₁ s₂ < ε := by
        by_contra hall
        push Not at hall
        have hnot : ¬ IntegrableOn (fun _ : ℝ => ε ^ 2) (Ioi s₁) volume := by
          intro hint
          rcases (integrableOn_const_iff).mp hint with h0 | hfin
          · exact (sq_pos_of_pos hε).ne' (eNorm_eq_zero.mp h0)
          · simp [Real.volume_Ioi] at hfin
        apply hnot
        refine hw1_sq_int.mono' aestronglyMeasurable_const ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hε)]
        exact pow_le_pow_left₀ hε.le (hall t (Set.mem_Ioi.mp ht).le) 2
      obtain ⟨s₂, hs₂, hw2⟩ := hex
      filter_upwards [eventually_ge_atTop s₂] with s hs
      rw [Real.dist_eq, sub_zero, abs_of_pos (hw1_pos s (le_trans hs₂ hs))]
      exact lt_of_le_of_lt (hw1_anti (Set.mem_Ici.mpr hs₂) (Set.mem_Ici.mpr (le_trans hs₂ hs)) hs) hw2
    have hw1'_lim : Tendsto w₁' atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun s => w₁ (s - 1)) ?_
        (hw1_lim.comp (tendsto_id.atTop_add tendsto_const_nhds))
      filter_upwards [eventually_ge_atTop (s₁ + 1)] with s hs
      rw [Real.norm_eq_abs, abs_of_nonpos (hw1'_nonpos s (by linarith))]
      obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope w₁ w₁' (by linarith : s - 1 < s)
        (fun t ht => ((hw_d t (lt_of_lt_of_le hs₀_gt_a (le_trans hs₁_ge (by linarith [ht.1])))).const_mul σ).continuousAt.continuousWithinAt)
        (fun t ht => (hw_d t (lt_of_lt_of_le hs₀_gt_a (le_trans hs₁_ge (by linarith [ht.1])))).const_mul σ)
      have hle : w₁' c ≤ w₁' s := hw1'_mono (Set.mem_Ici.mpr (by linarith [hc.1])) (Set.mem_Ici.mpr (by linarith)) hc.2.le
      have hslope : w₁' c = w₁ s - w₁ (s - 1) := by rw [hderiv]; ring
      have hpos_s : 0 < w₁ s := hw1_pos s (by linarith)
      linarith
    -- Therefore `-C0 = w₁ s * Ai' s - w₁' s * Ai s → 0`, contradicting `0 < C0`!
    have hW1_tend : Tendsto (fun s => w₁ s * Ai' s - w₁' s * Ai s) atTop (nhds 0) := by
      simpa using (hw1_lim.mul tendsto_Ai'_atTop).sub (hw1'_lim.mul tendsto_Ai_atTop)
    have hW1_const : Tendsto (fun s => w₁ s * Ai' s - w₁' s * Ai s) atTop (nhds (-C0)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop a] with s hs
        unfold C0 w₁ w₁'
        rw [← hW_const s hs]; unfold W; ring)
    have hC0_zero : -C0 = 0 := tendsto_nhds_unique hW1_const hW1_tend
    linarith
  -- Since `W s = 0` for all `s > a`, `(w / Ai)' = 0` on `(s₀, ∞)`, so `w(s) = c * Ai(s)` on `(s₀, ∞)`!
  let c : ℝ := w s₀ / Ai s₀
  have hw_eq_tail : ∀ s ≥ s₀, w s = c * Ai s := by
    intro s hs
    have hquot_d : ∀ t ∈ Ioi (0 : ℝ), a < t → HasDerivAt (fun x => w x / Ai x) 0 t := by
      intro t ht hta
      have h1 := (hw_d t hta).div (hasDerivAt_Ai t) (Ai_pos_of_nonneg (Set.mem_Ioi.mp ht).le).ne'
      refine h1.congr_deriv ?_
      have hW_t : w t * Ai' t - w' t * Ai t = 0 := by rw [← hW0]; exact hW_const t hta
      have hne_Ai : Ai t ≠ 0 := (Ai_pos_of_nonneg (Set.mem_Ioi.mp ht).le).ne'
      field_simp [hne_Ai]; linarith
    have hmono_q : MonotoneOn (fun x => w x / Ai x) (Ici s₀) :=
      monotoneOn_of_deriv_nonneg (convex_Ici s₀)
        (fun t ht => (hquot_d t (lt_of_lt_of_le zero_lt_one (le_trans hs₀_ge_1 ht))
          (lt_of_lt_of_le hs₀_gt_a ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hquot_d t (lt_of_lt_of_le zero_lt_one (le_trans hs₀_ge_1 (interior_subset ht)))
          (lt_of_lt_of_le hs₀_gt_a (interior_subset ht))).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hquot_d t (lt_of_lt_of_le zero_lt_one (le_trans hs₀_ge_1 (interior_subset ht)))
            (lt_of_lt_of_le hs₀_gt_a (interior_subset ht))).deriv])
    have hanti_q : AntitoneOn (fun x => w x / Ai x) (Ici s₀) :=
      antitoneOn_of_deriv_nonpos (convex_Ici s₀)
        (fun t ht => (hquot_d t (lt_of_lt_of_le zero_lt_one (le_trans hs₀_ge_1 ht))
          (lt_of_lt_of_le hs₀_gt_a ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hquot_d t (lt_of_lt_of_le zero_lt_one (le_trans hs₀_ge_1 (interior_subset ht)))
          (lt_of_lt_of_le hs₀_gt_a (interior_subset ht))).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hquot_d t (lt_of_lt_of_le zero_lt_one (le_trans hs₀_ge_1 (interior_subset ht)))
            (lt_of_lt_of_le hs₀_gt_a (interior_subset ht))).deriv])
    have hconst : w s / Ai s = w s₀ / Ai s₀ :=
      le_antisymm (hanti_q (Set.mem_Ici.mpr (le_refl s₀)) (Set.mem_Ici.mpr hs) hs)
        (hmono_q (Set.mem_Ici.mpr (le_refl s₀)) (Set.mem_Ici.mpr hs) hs)
    have hne_Ai : Ai s ≠ 0 := (Ai_pos_of_nonneg (le_trans (le_trans zero_le_one hs₀_ge_1) hs)).ne'
    dsimp only [c]; rw [← hconst, div_mul_cancel₀ _ hne_Ai]
  -- By `airy_ode_unique`, `w(s) = c * Ai(s)` for ALL `s ≥ a`!
  have hw_eq_all : ∀ s ≥ a, w s = c * Ai s := by
    let z : ℝ → ℝ := fun s => w s - c * Ai s
    let z' : ℝ → ℝ := fun s => w' s - c * Ai' s
    have hz_zero : ∀ s ≥ a, z s = 0 := by
      refine airy_ode_unique (s₀ := s₀ + 1) (by linarith)
        (hw_cont.sub (continuous_const.mul continuous_Ai).continuousOn)
        (fun s hs => (hw_d s hs).sub ((hasDerivAt_Ai s).const_mul c))
        (fun s hs => ((hw'_d s hs).sub ((hasDerivAt_Ai' s).const_mul c)).congr_deriv (by unfold z; ring))
        (by unfold z; rw [hw_eq_tail (s₀ + 1) (by linarith), sub_self]) ?_
      -- `z'(s₀ + 1) = 0` since `z = 0` on `(s₀, ∞)`!
      have hev : z =ᶠ[nhds (s₀ + 1)] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (by linarith : s₀ < s₀ + 1)] with t ht
        unfold z; rw [hw_eq_tail t (Set.mem_Ioi.mp ht).le, sub_self]
      have hd0 : HasDerivAt z 0 (s₀ + 1) := (hasDerivAt_const (s₀ + 1) (0 : ℝ)).congr_of_eventuallyEq hev
      exact ((hw_d (s₀ + 1) (by linarith)).sub ((hasDerivAt_Ai (s₀ + 1)).const_mul c)).unique hd0
    intro s hs
    exact sub_eq_zero.mp (hz_zero s hs)
  -- Evaluate at `s = a`: `0 = u 0 = w a = c * Ai a`, and `c ≠ 0` (else `v = 0`)!
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hv
    apply Lp.ext
    refine hu_ae.symm.trans ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, Lp.coeFn_zero ℝ 2 halfLineVol] with t ht h0
    have h1 : u t = w (t - μ⁻¹) := by unfold w; congr 1; ring
    have h2 : a ≤ t - μ⁻¹ := by dsimp only [a]; linarith [Set.mem_Ioi.mp ht]
    rw [h0, h1, hw_eq_all (t - μ⁻¹) h2, hc0, zero_mul]
    rfl
  have hAi_a : Ai a = 0 := by
    have h1 : w a = 0 := by dsimp only [w, a]; rw [neg_add_cancel]; exact hu0
    have h2 := hw_eq_all a (le_refl a)
    rw [h1] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left hc_ne
  obtain ⟨k, hk⟩ := exists_airyZero_of_Ai_eq_zero hAi_a
  refine ⟨k, c * |Ai' (airyZero k)|, ?_⟩
  apply Lp.ext
  filter_upwards [hu_ae, Lp.coeFn_smul (c * |Ai' (airyZero k)|) (airyEigLp k),
    (memLp_airyEig k).coeFn_toLp, ae_restrict_mem measurableSet_Ioi] with t hut hsmul heig ht
  rw [← hut, hsmul, Pi.smul_apply, smul_eq_mul]
  have heig' : (airyEigLp k : ℝ → ℝ) t = airyEig k t := heig
  rw [heig']
  have h1 : u t = w (t + a) := by dsimp only [w, a]; congr 1; ring
  rw [h1, hw_eq_all (t + a) (by linarith [Set.mem_Ioi.mp ht]), hk]
  unfold airyEig
  have hne_d : |Ai' (airyZero k)| ≠ 0 := abs_ne_zero.mpr (Ai'_airyZero_ne_zero k)
  field_simp [hne_d]

/-! ### Part 3: Completeness of `{airyEigLp k}` in `L²(0, ∞)` -/

/-- Completeness of `{airyEigLp k}`: any `f ∈ L²(0, ∞)` orthogonal to every `airyEigLp k` is `0`. -/
theorem airyEigLp_complete (f : L2Half) (h : ∀ k : ℕ, ⟪f, airyEigLp k⟫_ℝ = 0) : f = 0 := by
  let S_span : Submodule ℝ L2Half := Submodule.span ℝ (Set.range airyEigLp)
  let W : Submodule ℝ L2Half := S_spanᗮ
  have : CompleteSpace W := S_span.isClosed_orthogonal.completeSpace_coe
  have hfW : f ∈ W := by
    rw [Submodule.mem_orthogonal]
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨k, rfl⟩
      rw [real_inner_comm]; exact h k
    · exact inner_zero_left f
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
  -- `airyResolvent` maps `W` into `W`!
  have hTW : ∀ x ∈ W, airyResolvent x ∈ W := by
    intro x hx
    rw [Submodule.mem_orthogonal]
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨k, rfl⟩
      have hsymm := airyResolvent_isSymmetric (airyEigLp k) x
      change ⟪airyResolvent (airyEigLp k), x⟫_ℝ = ⟪airyEigLp k, airyResolvent x⟫_ℝ at hsymm
      rw [← hsymm, airyResolvent_airyEigLp k, inner_smul_left]
      have hx0 : ⟪airyEigLp k, x⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨k, rfl⟩)
      rw [hx0, mul_zero]
    · exact inner_zero_left _
    · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
  by_contra hf_ne
  -- Define the restricted operator `T_W : W →L[ℝ] W`.
  let T_W : W →L[ℝ] W :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨airyResolvent x.1, hTW x.1 x.2⟩
        map_add' := fun x y => Subtype.ext (map_add airyResolvent x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul airyResolvent c x.1) }
      ‖airyResolvent‖
      (fun x => airyResolvent.le_opNorm x.1)
  have hTW_symm : T_W.toLinearMap.IsSymmetric := fun x y => airyResolvent_isSymmetric x.1 y.1
  have hTW_ne : T_W ≠ 0 := by
    intro h0
    have h1 : T_W ⟨f, hfW⟩ = 0 := by rw [h0]; rfl
    have h2 : airyResolvent f = 0 := congrArg Subtype.val h1
    exact hf_ne (airyResolvent_injective (by rw [h2, map_zero]))
  have hnorm_pos : 0 < ‖T_W‖ := by
    by_contra h0
    push Not at h0
    have hnorm0 : ‖T_W‖ = 0 := le_antisymm h0 (norm_nonneg T_W)
    have h1 : ‖T_W ⟨f, hfW⟩‖ ≤ 0 := by
      have := T_W.le_opNorm ⟨f, hfW⟩
      rw [hnorm0, zero_mul] at this; exact this
    have h2 : T_W ⟨f, hfW⟩ = 0 := norm_le_zero_iff.mp h1
    have h3 : airyResolvent f = 0 := congrArg Subtype.val h2
    exact hf_ne (airyResolvent_injective (by rw [h3, map_zero]))
  -- Prove `∀ M ≥ 0, (∀ x : W, ‖x‖ = 1 → |⟪T_W x, x⟫_ℝ| ≤ M) → ‖T_W‖ ≤ M` via polarization!
  have hnorm_le_of_quad : ∀ M ≥ (0 : ℝ), (∀ x : W, ‖x‖ = 1 → |⟪T_W x, x⟫_ℝ| ≤ M) → ‖T_W‖ ≤ M := by
    intro M hM hquad
    have hquad_all : ∀ x : W, |⟪T_W x, x⟫_ℝ| ≤ M * ‖x‖ ^ 2 := by
      intro x
      by_cases hx : x = 0
      · subst hx; simp
      · have hnorm_pos' : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have h1 := hquad (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos'.ne'])
        rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, abs_mul, abs_mul,
          abs_inv, abs_of_pos hnorm_pos'] at h1
        have h2 : ‖x‖⁻¹ * (‖x‖⁻¹ * |⟪T_W x, x⟫_ℝ|) = |⟪T_W x, x⟫_ℝ| / ‖x‖ ^ 2 := by
          field_simp [hnorm_pos'.ne']
        rw [h2, div_le_iff₀ (sq_pos_of_pos hnorm_pos')] at h1
        exact h1
    refine ContinuousLinearMap.opNorm_le_bound T_W hM fun x => ?_
    by_cases hTx : T_W x = 0
    · rw [hTx, norm_zero]; exact mul_nonneg hM (norm_nonneg x)
    · by_cases hx : x = 0
      · subst hx; simp
      · let u : W := ‖x‖⁻¹ • x
        let v : W := ‖T_W x‖⁻¹ • T_W x
        have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
        have hv : ‖v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hTx)]
        have hpol : 4 * ⟪T_W u, v⟫_ℝ = ⟪T_W (u + v), u + v⟫_ℝ - ⟪T_W (u - v), u - v⟫_ℝ := by
          have hsym : ⟪T_W v, u⟫_ℝ = ⟪T_W u, v⟫_ℝ := by
            rw [real_inner_comm]; exact (hTW_symm u v).symm
          simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
          linarith
        have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 4 := by
          have h := parallelogram_law_with_norm ℝ u v
          rw [hu, hv] at h; norm_num at h; exact h
        have hbound : |⟪T_W u, v⟫_ℝ| ≤ M := by
          have h1 : 4 * |⟪T_W u, v⟫_ℝ| ≤ |⟪T_W (u + v), u + v⟫_ℝ| + |⟪T_W (u - v), u - v⟫_ℝ| := by
            calc 4 * |⟪T_W u, v⟫_ℝ| = |4 * ⟪T_W u, v⟫_ℝ| := by
                  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              _ = |⟪T_W (u + v), u + v⟫_ℝ - ⟪T_W (u - v), u - v⟫_ℝ| := by rw [hpol]
              _ ≤ |⟪T_W (u + v), u + v⟫_ℝ| + |⟪T_W (u - v), u - v⟫_ℝ| := abs_sub _ _
          have h2 := hquad_all (u + v)
          have h3 := hquad_all (u - v)
          nlinarith
        have hinner_eq : ⟪T_W u, v⟫_ℝ = ‖T_W x‖ / ‖x‖ := by
          dsimp only [u, v]
          rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
          have h1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
          have h2 : ‖T_W x‖ ≠ 0 := norm_ne_zero_iff.mpr hTx
          field_simp [h1, h2]
        rw [hinner_eq, abs_of_pos (div_pos (norm_pos_iff.mpr hTx) (norm_pos_iff.mpr hx)),
          div_le_iff₀ (norm_pos_iff.mpr hx)] at hbound
        exact hbound
  have hex_seq : ∀ n : ℕ, ∃ x : W, ‖x‖ = 1 ∧ ‖T_W‖ - 1 / ((n : ℝ) + 1) < |⟪T_W x, x⟫_ℝ| := by
    intro n
    by_contra hall
    push Not at hall
    let M : ℝ := max 0 (‖T_W‖ - 1 / ((n : ℝ) + 1))
    have hle := hnorm_le_of_quad M (le_max_left _ _) fun x hx => le_trans (hall x hx) (le_max_right _ _)
    have hlt : M < ‖T_W‖ := max_lt hnorm_pos (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    linarith
  choose x hx_norm hx_gt using hex_seq
  -- Since `x n` is bounded in `L2Half`, `airyResolvent (x n).1` has a convergent subsequence by compactness!
  obtain ⟨φ, y_lim, hφ_mono, hφ_tend⟩ :=
    airyResolvent_compact (fun n => (x n : L2Half)) (fun n => (hx_norm n).le)
  -- Also `⟪T_W (x (φ k)), x (φ k)⟫ ∈ [-‖T_W‖, ‖T_W‖]` has a convergent subsequence!
  have hinner_mem : ∀ k, ⟪T_W (x (φ k)), x (φ k)⟫_ℝ ∈ Icc (-‖T_W‖) ‖T_W‖ := by
    intro k
    have habs : |⟪T_W (x (φ k)), x (φ k)⟫_ℝ| ≤ ‖T_W‖ := by
      calc |⟪T_W (x (φ k)), x (φ k)⟫_ℝ|
          ≤ ‖T_W (x (φ k))‖ * ‖x (φ k)‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖T_W‖ * ‖x (φ k)‖) * ‖x (φ k)‖ :=
            mul_le_mul_of_nonneg_right (T_W.le_opNorm _) (norm_nonneg _)
        _ = ‖T_W‖ := by rw [hx_norm (φ k)]; ring
    exact abs_le.mp habs
  obtain ⟨μ, _, ψ, hψ_mono, hψ_tend⟩ := isCompact_Icc.tendsto_subseq hinner_mem
  let σ : ℕ → ℕ := φ ∘ ψ
  have hσ_mono : StrictMono σ := hφ_mono.comp hψ_mono
  have hTy_tend : Tendsto (fun k => airyResolvent (x (σ k) : L2Half)) atTop (nhds y_lim) :=
    hφ_tend.comp hψ_mono.tendsto_atTop
  have hμ_abs : |μ| = ‖T_W‖ := by
    have habs_tend : Tendsto (fun k => |⟪T_W (x (σ k)), x (σ k)⟫_ℝ|) atTop (nhds |μ|) :=
      continuous_abs.continuousAt.tendsto.comp hψ_tend
    have hlow_tend : Tendsto (fun k => ‖T_W‖ - 1 / ((σ k : ℝ) + 1)) atTop (nhds ‖T_W‖) := by
      have h1 : Tendsto (fun k => 1 / ((σ k : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ_mono.tendsto_atTop
      simpa using tendsto_const_nhds.sub h1
    have hge' : ‖T_W‖ ≤ |μ| :=
      le_of_tendsto_of_tendsto' hlow_tend habs_tend fun k => (hx_gt (σ k)).le
    have hle' : |μ| ≤ ‖T_W‖ :=
      le_of_tendsto' habs_tend fun k => abs_le.mpr (hinner_mem (ψ k))
    exact le_antisymm hle' hge'
  have hμ_ne : μ ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hμ_abs; linarith
  -- `‖T_W (x (σ k)) - μ • x (σ k)‖² = ‖T_W (x (σ k))‖² - 2 μ ⟪T_W (x (σ k)), x (σ k)⟫ + μ² → 0`!
  have hdiff_tend : Tendsto (fun k => airyResolvent (x (σ k) : L2Half) - μ • (x (σ k) : L2Half)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_tend : Tendsto (fun k => ‖airyResolvent (x (σ k) : L2Half) - μ • (x (σ k) : L2Half)‖ ^ 2) atTop (nhds 0) := by
      refine squeeze_zero (fun k => sq_nonneg _) (g := fun k => 2 * μ ^ 2 - 2 * μ * ⟪T_W (x (σ k)), x (σ k)⟫_ℝ) ?_ ?_
      · intro k
        have h1 : ‖airyResolvent (x (σ k) : L2Half) - μ • (x (σ k) : L2Half)‖ ^ 2 =
            ‖T_W (x (σ k)) - μ • x (σ k)‖ ^ 2 := rfl
        rw [h1, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hx_norm (σ k), mul_one, sq_abs,
          inner_smul_right]
        have hle_T : ‖T_W (x (σ k))‖ ^ 2 ≤ μ ^ 2 := by
          have h2 : ‖T_W (x (σ k))‖ ≤ ‖T_W‖ := by
            calc ‖T_W (x (σ k))‖ ≤ ‖T_W‖ * ‖x (σ k)‖ := T_W.le_opNorm _
              _ = ‖T_W‖ := by rw [hx_norm (σ k), mul_one]
          have h3 : ‖T_W (x (σ k))‖ ^ 2 ≤ ‖T_W‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
          rwa [← hμ_abs, sq_abs] at h3
        linarith
      · have hlim : Tendsto (fun k => 2 * μ ^ 2 - 2 * μ * ⟪T_W (x (σ k)), x (σ k)⟫_ℝ) atTop (nhds (2 * μ ^ 2 - 2 * μ * μ)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.mul hψ_tend)
        rw [show 2 * μ ^ 2 - 2 * μ * μ = 0 by ring] at hlim
        exact hlim
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k => ?_
    exact Real.sqrt_sq (norm_nonneg _)
  -- Hence `μ • (x (σ k) : L2Half) → y_lim`, so `(x (σ k) : L2Half) → μ⁻¹ • y_lim`, and `y_lim ∈ W`, `y_lim ≠ 0`, `airyResolvent y_lim = μ • y_lim`!
  have hsmul_tend : Tendsto (fun k => μ • (x (σ k) : L2Half)) atTop (nhds y_lim) := by
    have h := hTy_tend.sub hdiff_tend
    simpa [sub_sub_cancel] using h
  have hx_tend : Tendsto (fun k => (x (σ k) : L2Half)) atTop (nhds (μ⁻¹ • y_lim)) := by
    have h := (continuous_const_smul μ⁻¹).continuousAt.tendsto.comp hsmul_tend
    refine h.congr fun k => ?_
    change μ⁻¹ • (μ • (x (σ k) : L2Half)) = (x (σ k) : L2Half)
    rw [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
  have hy_norm : ‖y_lim‖ = |μ| := by
    have h1 : Tendsto (fun k => ‖μ • (x (σ k) : L2Half)‖) atTop (nhds ‖y_lim‖) :=
      continuous_norm.continuousAt.tendsto.comp hsmul_tend
    have h2 : ∀ k, ‖μ • (x (σ k) : L2Half)‖ = |μ| := fun k => by
      rw [norm_smul, Real.norm_eq_abs]
      change |μ| * ‖x (σ k)‖ = |μ|
      rw [hx_norm (σ k), mul_one]
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr (fun k => (h2 k).symm))
  have hy_ne : y_lim ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hy_norm; exact hμ_ne (abs_eq_zero.mp hy_norm.symm)
  have hy_W : y_lim ∈ W :=
    S_span.isClosed_orthogonal.mem_of_tendsto hTy_tend (Filter.Eventually.of_forall fun k => hTW _ (x (σ k)).2)
  have hy_eig : airyResolvent y_lim = μ • y_lim := by
    have h1 : Tendsto (fun k => airyResolvent (x (σ k) : L2Half)) atTop (nhds (airyResolvent (μ⁻¹ • y_lim))) :=
      airyResolvent.continuous.continuousAt.tendsto.comp hx_tend
    have heq : airyResolvent (μ⁻¹ • y_lim) = y_lim := tendsto_nhds_unique h1 hTy_tend
    rw [map_smul] at heq
    have h2 := congrArg (fun z => μ • z) heq
    simpa [smul_smul, mul_inv_cancel₀ hμ_ne] using h2
  -- Contradiction with `airyResolvent_eigenvector_classification`!
  obtain ⟨k, c, hc⟩ := airyResolvent_eigenvector_classification hy_ne hμ_ne hy_eig
  have hzero_inner : ⟪airyEigLp k, y_lim⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hy_W _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [hc, inner_smul_right, (orthonormal_iff_ite.mp orthonormal_airyEigLp) k k, if_pos rfl, mul_one] at hzero_inner
  rw [hzero_inner, zero_smul] at hc
  exact hy_ne hc

/-! ### Part 4: Uniform bound, rapid spectral decay, and smooth eigenfunction expansion -/

/-- Uniform bound on all normalized Airy eigenfunctions `airyEig k t` for `t ≥ 0`. -/
theorem exists_airyEig_uniform_bound :
    ∃ M > 0, ∀ (k : ℕ) (t : ℝ), 0 ≤ t → |airyEig k t| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_Ai.continuousOn : ContinuousOn Ai (Icc (-1 : ℝ) 0))
  have hAi'0_pos : 0 < |Ai' 0| := abs_pos.mpr (Ai'_neg_of_nonneg (le_refl 0)).ne
  let M : ℝ := max 1 (max (max M₀ 0 / |Ai' 0|) (Ai 0 / |Ai' 0|))
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun k t ht => ?_⟩
  have hAk_ge : |Ai' 0| ≤ |Ai' (airyZero k)| := by
    have hsq := Ai'_airyZero_sq_ge k
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at h1
  have hAk_pos : 0 < |Ai' (airyZero k)| := lt_of_lt_of_le hAi'0_pos hAk_ge
  unfold airyEig
  rw [abs_div, abs_abs]
  let s : ℝ := t + airyZero k
  change |Ai s| / |Ai' (airyZero k)| ≤ M
  by_cases hs1 : s ≤ -1
  · -- For `s ∈ [airyZero k, -1]`, `airyEnergy s ≤ airyEnergy (airyZero k) = Ai'(airyZero k)^2`!
    have hE_le : airyEnergy s ≤ airyEnergy (airyZero k) :=
      airyEnergy_antitone (by dsimp only [s]; linarith)
    have hE_ak : airyEnergy (airyZero k) = Ai' (airyZero k) ^ 2 := by
      unfold airyEnergy; rw [Ai_airyZero k]; ring
    have hsq_le : Ai s ^ 2 ≤ Ai' (airyZero k) ^ 2 := by
      have h1 : (-s) * Ai s ^ 2 ≤ airyEnergy s := by
        unfold airyEnergy; nlinarith [sq_nonneg (Ai' s)]
      have h2 : Ai s ^ 2 ≤ (-s) * Ai s ^ 2 := by
        nlinarith [sq_nonneg (Ai s)]
      linarith
    have habs_le : |Ai s| ≤ |Ai' (airyZero k)| := by
      have := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at this
    exact le_trans ((div_le_one hAk_pos).mpr habs_le) (le_max_left _ _)
  · push Not at hs1
    by_cases hs0 : s ≤ 0
    · have hAi_le : |Ai s| ≤ max M₀ 0 := by
        have h1 := hM₀ s ⟨hs1.le, hs0⟩
        rw [Real.norm_eq_abs] at h1
        exact le_trans h1 (le_max_left _ _)
      have hdiv : |Ai s| / |Ai' (airyZero k)| ≤ max M₀ 0 / |Ai' 0| :=
        div_le_div₀ (le_max_right _ _) hAi_le hAi'0_pos hAk_ge
      exact le_trans hdiv (le_trans (le_max_left _ _) (le_max_right _ _))
    · push Not at hs0
      have hAi_le : |Ai s| ≤ Ai 0 := by
        rw [abs_of_pos (Ai_pos_of_nonneg hs0.le)]
        exact Ai_antitoneOn_Ici (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hs0.le) hs0.le
      have hdiv : |Ai s| / |Ai' (airyZero k)| ≤ Ai 0 / |Ai' 0| :=
        div_le_div₀ (Ai_pos_of_nonneg (le_refl 0)).le hAi_le hAi'0_pos hAk_ge
      exact le_trans hdiv (le_trans (le_max_right _ _) (le_max_right _ _))

/-- The Airy Sturm–Liouville differential operator `(L f)(t) = -f''(t) + t f(t)`. -/
noncomputable def airyDiffOp (f : ℝ → ℝ) : ℝ → ℝ :=
  fun t => -deriv (deriv f) t + t * f t

lemma airyDiffOp_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (airyDiffOp f) := by
  unfold airyDiffOp
  have h1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp h1).2
  exact h2.neg.add (contDiff_id.mul hf)

lemma airyDiffOp_tsupport_subset {f : ℝ → ℝ} : tsupport (airyDiffOp f) ⊆ tsupport f := by
  refine closure_minimal ?_ isClosed_closure
  intro t ht
  by_contra hnot
  have hopen : (tsupport f)ᶜ ∈ nhds t := isClosed_closure.isOpen_compl.mem_nhds hnot
  have hzero : f =ᶠ[nhds t] 0 := by
    filter_upwards [hopen] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  have hd1 : deriv f =ᶠ[nhds t] 0 := by
    filter_upwards [hzero.eventuallyEq_nhds] with x hx
    rw [hx.deriv_eq]; exact deriv_const x (0 : ℝ)
  have hd2 : deriv (deriv f) t = 0 := by
    rw [hd1.deriv_eq]; exact deriv_const t (0 : ℝ)
  have hft : f t = 0 := image_eq_zero_of_notMem_tsupport hnot
  have : airyDiffOp f t = 0 := by unfold airyDiffOp; rw [hd2, hft]; ring
  exact ht this

lemma airyDiffOp_hasCompactSupport {f : ℝ → ℝ} (hsupp : HasCompactSupport f) :
    HasCompactSupport (airyDiffOp f) :=
  hsupp.of_isClosed_subset isClosed_closure airyDiffOp_tsupport_subset

/-- One-step integration by parts for `f ∈ C_c^∞((0, ∞))`:
`∫_0^∞ f(t) ψ_k(t) dt = (-a_k)⁻¹ ∫_0^∞ (L f)(t) ψ_k(t) dt`. -/
lemma integral_mul_airyEig_eq_inv_mul_airyDiffOp {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (hpos : tsupport f ⊆ Ioi 0) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), f t * airyEig k t =
      (-airyZero k)⁻¹ * ∫ t in Ioi (0 : ℝ), airyDiffOp f t * airyEig k t := by
  -- Find `0 < a < b` such that `tsupport f ⊆ Ioo a b`.
  have hts_bdd : ∃ a b : ℝ, 0 < a ∧ a < b ∧ tsupport f ⊆ Ioo a b := by
    by_cases hne : (tsupport f).Nonempty
    · obtain ⟨x_min, hx_min, hmin⟩ := hsupp.exists_isMinOn hne continuousOn_id
      obtain ⟨x_max, hx_max, hmax⟩ := hsupp.exists_isMaxOn hne continuousOn_id
      have hx_min_pos : 0 < x_min := hpos hx_min
      have hmin_le : ∀ x ∈ tsupport f, x_min ≤ x := fun x hx => hmin hx
      have hmax_ge : ∀ x ∈ tsupport f, x ≤ x_max := fun x hx => hmax hx
      refine ⟨x_min / 2, x_max + 1, by linarith, by linarith [hmin_le x_max hx_max], fun x hx => ?_⟩
      exact ⟨by linarith [hmin_le x hx], by linarith [hmax_ge x hx]⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, 2, zero_lt_one, one_lt_two, by rw [hne]; exact empty_subset _⟩
  obtain ⟨a, b, ha, hab, hsub⟩ := hts_bdd
  -- Both integrals over `Ioi 0` equal the interval integrals over `a..b`!
  have heq_Ioi_Ioc : ∀ g : ℝ → ℝ, tsupport g ⊆ Ioo a b →
      ∫ t in Ioi (0 : ℝ), g t * airyEig k t = ∫ t in a..b, g t * airyEig k t := by
    intro g hg
    rw [intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    congr 1; ext t
    by_cases ht : t ∈ Ioo a b
    · simp [Set.mem_Ioi.mpr (lt_trans ha ht.1), Set.mem_Ioc.mpr ⟨ht.1, ht.2.le⟩]
    · have hgt : g t = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => ht (hg hmem))
      by_cases h1 : t ∈ Ioi (0 : ℝ) <;> by_cases h2 : t ∈ Ioc a b <;> simp [h1, h2, hgt]
  rw [heq_Ioi_Ioc f hsub, heq_Ioi_Ioc (airyDiffOp f) (airyDiffOp_tsupport_subset.trans hsub)]
  -- Boundary values of `f` and `deriv f` vanish at `a` and `b`!
  have hf_zero_at : ∀ x, x ∉ Ioo a b → f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hmem => hx (hsub hmem))
  have hdf_zero_at : ∀ x, x ∉ Ioo a b → deriv f x = 0 := by
    intro x hx
    have hnt : x ∉ tsupport f := fun hmem => hx (hsub hmem)
    have hzero : f =ᶠ[nhds x] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnt] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [hzero.deriv_eq]; exact deriv_const x (0 : ℝ)
  have hfa : f a = 0 := hf_zero_at a (by simp)
  have hfb : f b = 0 := hf_zero_at b (by simp)
  have hdfa : deriv f a = 0 := hdf_zero_at a (by simp)
  have hdf_b : deriv f b = 0 := hdf_zero_at b (by simp)
  -- Derivatives of `airyEig k`:
  let c_k : ℝ := |Ai' (airyZero k)|⁻¹
  let ψ' : ℝ → ℝ := fun t => c_k * Ai' (t + airyZero k)
  have hψ_d : ∀ t, HasDerivAt (airyEig k) (ψ' t) t := fun t => by
    have h1 := ((hasDerivAt_Ai (t + airyZero k)).comp_add_const t (airyZero k)).div_const |Ai' (airyZero k)|
    refine h1.congr_deriv ?_
    unfold ψ' c_k; ring
  have hψ'_d : ∀ t, HasDerivAt ψ' ((t + airyZero k) * airyEig k t) t := fun t => by
    have h1 := ((hasDerivAt_Ai' (t + airyZero k)).comp_add_const t (airyZero k)).const_mul c_k
    refine h1.congr_deriv ?_
    unfold airyEig c_k; ring
  have hf1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hf2 : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp hf1).2
  have hψ_cont : Continuous (airyEig k) :=
    (continuous_Ai.comp (continuous_id.add continuous_const)).div_const _
  -- First integration by parts: `∫_a^b (-f'') ψ = ∫_a^b f' ψ'`!
  have hibp1 : ∫ t in a..b, (-deriv (deriv f) t) * airyEig k t = ∫ t in a..b, deriv f t * ψ' t := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
      (u := fun t => -deriv f t) (v := airyEig k)
      (u' := fun t => -deriv (deriv f) t) (v' := ψ')
      (fun t _ => ((hf1.differentiable (by simp) t).hasDerivAt).neg)
      (fun t _ => hψ_d t)
      (hf2.continuous.neg.intervalIntegrable a b)
      ((continuous_const.mul (continuous_Ai'.comp (continuous_id.add continuous_const))).intervalIntegrable a b)
    rw [hdfa, hdf_b] at h
    simp only [neg_zero, zero_mul, sub_zero] at h
    have hneg : ∫ t in a..b, (-deriv f t) * ψ' t = -(∫ t in a..b, deriv f t * ψ' t) := by
      rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun t _ => by ring
    linarith
  -- Second integration by parts: `∫_a^b f' ψ' = -∫_a^b f (t + a_k) ψ`!
  have hibp2 : ∫ t in a..b, deriv f t * ψ' t = -(∫ t in a..b, f t * ((t + airyZero k) * airyEig k t)) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
      (u := f) (v := ψ')
      (u' := deriv f) (v' := fun t => (t + airyZero k) * airyEig k t)
      (fun t _ => (hf.differentiable (by simp) t).hasDerivAt)
      (fun t _ => hψ'_d t)
      (hf1.continuous.intervalIntegrable a b)
      (((continuous_id.add continuous_const).mul hψ_cont).intervalIntegrable a b)
    rw [hfa, hfb] at h
    simp only [zero_mul, sub_zero] at h
    linarith
  -- Combine with `∫_a^b t f ψ`!
  have hcomb : ∫ t in a..b, airyDiffOp f t * airyEig k t = (-airyZero k) * ∫ t in a..b, f t * airyEig k t := by
    have hsplit : ∫ t in a..b, airyDiffOp f t * airyEig k t =
        (∫ t in a..b, (-deriv (deriv f) t) * airyEig k t) + ∫ t in a..b, (t * f t) * airyEig k t := by
      have hi1 : IntervalIntegrable (fun t => (-deriv (deriv f) t) * airyEig k t) volume a b :=
        (hf2.continuous.neg.mul hψ_cont).intervalIntegrable a b
      have hi2 : IntervalIntegrable (fun t => (t * f t) * airyEig k t) volume a b :=
        ((continuous_id.mul hf.continuous).mul hψ_cont).intervalIntegrable a b
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun t _ => by unfold airyDiffOp; ring
    have hi3 : IntervalIntegrable (fun t => -(f t * ((t + airyZero k) * airyEig k t))) volume a b :=
      (hf.continuous.mul ((continuous_id.add continuous_const).mul hψ_cont)).neg.intervalIntegrable a b
    have hi4 : IntervalIntegrable (fun t => (t * f t) * airyEig k t) volume a b :=
      ((continuous_id.mul hf.continuous).mul hψ_cont).intervalIntegrable a b
    rw [hsplit, hibp1, hibp2, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_add hi3 hi4,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hcomb]
  have hne : -airyZero k ≠ 0 := by linarith [airyZero_neg k]
  rw [inv_mul_cancel_left₀ hne]

/-- Rapid spectral decay of Airy eigenfunction coefficients for `f ∈ C_c^∞((0, ∞))`:
for every `m : ℕ`, there exists `C ≥ 0` such that `|⟨f, ψ_k⟩| ≤ C / (-airyZero k)^m` for all `k`. -/
theorem airyEig_coeff_rapid_decay {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (hpos : tsupport f ⊆ Ioi 0) (m : ℕ) :
    ∃ C ≥ 0, ∀ k : ℕ, |∫ t in Ioi (0 : ℝ), f t * airyEig k t| ≤ C / (-airyZero k) ^ m := by
  -- Prove by induction on `m` that `∫ f ψ_k = (-a_k)⁻¹^m ∫ (L^[m] f) ψ_k` and `L^[m] f` stays in `C_c^∞((0, ∞))`.
  have hiter : ∀ n : ℕ, ContDiff ℝ ∞ (airyDiffOp^[n] f) ∧
      HasCompactSupport (airyDiffOp^[n] f) ∧
      tsupport (airyDiffOp^[n] f) ⊆ Ioi 0 ∧
      ∀ k : ℕ, ∫ t in Ioi (0 : ℝ), f t * airyEig k t =
        (-airyZero k)⁻¹ ^ n * ∫ t in Ioi (0 : ℝ), (airyDiffOp^[n] f) t * airyEig k t := by
    intro n
    induction n with
    | zero => exact ⟨hf, hsupp, hpos, fun k => by simp⟩
    | succ n ih =>
      rcases ih with ⟨hfn, hsn, hpn, heqn⟩
      refine ⟨?_, ?_, ?_, fun k => ?_⟩
      · rw [Function.iterate_succ_apply']; exact airyDiffOp_contDiff hfn
      · rw [Function.iterate_succ_apply']; exact airyDiffOp_hasCompactSupport hsn
      · rw [Function.iterate_succ_apply']; exact airyDiffOp_tsupport_subset.trans hpn
      · rw [heqn k, integral_mul_airyEig_eq_inv_mul_airyDiffOp hfn hsn hpn k, Function.iterate_succ_apply']
        ring
  rcases hiter m with ⟨hfm, hsm, _, heqm⟩
  have hmemLp : MemLp (airyDiffOp^[m] f) 2 halfLineVol :=
    (hfm.continuous.memLp_of_hasCompactSupport hsm (μ := volume)).restrict (Ioi 0)
  let gLp : L2Half := hmemLp.toLp (airyDiffOp^[m] f)
  refine ⟨‖gLp‖, norm_nonneg gLp, fun k => ?_⟩
  rw [heqm k, abs_mul, abs_pow, abs_inv, abs_of_pos (by linarith [airyZero_neg k] : 0 < -airyZero k),
    inv_pow, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg (by linarith [airyZero_neg k]) m)
  have hinner : ∫ t in Ioi (0 : ℝ), (airyDiffOp^[m] f) t * airyEig k t = ⟪gLp, airyEigLp k⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmemLp.coeFn_toLp, (memLp_airyEig k).coeFn_toLp] with t ht1 ht2
    change (airyDiffOp^[m] f) t * airyEig k t = (airyEigLp k : ℝ → ℝ) t * (gLp : ℝ → ℝ) t
    have ht2' : (airyEigLp k : ℝ → ℝ) t = airyEig k t := ht2
    rw [ht1, ht2']; ring
  rw [hinner]
  calc |⟪gLp, airyEigLp k⟫_ℝ| ≤ ‖gLp‖ * ‖airyEigLp k‖ := abs_real_inner_le_norm _ _
    _ = ‖gLp‖ * 1 := by rw [orthonormal_airyEigLp.1 k]
    _ = ‖gLp‖ := mul_one _

/-- Uniform and pointwise Airy eigenfunction expansion for every `f ∈ C_c^∞((0, ∞))`:
`HasSum (fun k => (∫ r in Ioi 0, f r * airyEig k r) * airyEig k t) (f t)` for every `t ≥ 0`. -/
theorem airyEig_expansion_smooth {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (hpos : tsupport f ⊆ Ioi 0) :
    ∀ t ≥ (0 : ℝ), HasSum (fun k : ℕ => (∫ r in Ioi (0 : ℝ), f r * airyEig k r) * airyEig k t) (f t) := by
  let c : ℕ → ℝ := fun k => ∫ r in Ioi (0 : ℝ), f r * airyEig k r
  obtain ⟨M, hM_pos, hM⟩ := exists_airyEig_uniform_bound
  obtain ⟨C, hC_nn, hC⟩ := airyEig_coeff_rapid_decay hf hsupp hpos 3
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := airyZero_growth
  -- `|c k| ≤ C' / (k + 1)^2` so `∑ |c k| < ∞`!
  have hc_bound : ∀ k : ℕ, |c k| ≤ (C / c₁ ^ 3) * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hak : c₁ * ((k : ℝ) + 1) ^ ((2 : ℝ) / 3) ≤ -airyZero k := hc₁ k
    have hpow : (c₁ * ((k : ℝ) + 1) ^ ((2 : ℝ) / 3)) ^ 3 ≤ (-airyZero k) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hak 3
    have hpow_eq : (c₁ * ((k : ℝ) + 1) ^ ((2 : ℝ) / 3)) ^ 3 = c₁ ^ 3 * ((k : ℝ) + 1) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) + 1) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hk_pos.le]
      norm_num
    rw [hpow_eq] at hpow
    have h1 := hC k
    have h2 : C / (-airyZero k) ^ 3 ≤ C / (c₁ ^ 3 * ((k : ℝ) + 1) ^ 2) :=
      div_le_div_of_nonneg_left hC_nn (by positivity) hpow
    calc |c k| ≤ C / (-airyZero k) ^ 3 := h1
      _ ≤ C / (c₁ ^ 3 * ((k : ℝ) + 1) ^ 2) := h2
      _ = (C / c₁ ^ 3) * (1 / ((k : ℝ) + 1) ^ 2) := by field_simp
  have hsum_p2 : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
    have hshift := h.comp_injective Nat.succ_injective
    refine hshift.congr fun k => ?_
    simp [Nat.cast_succ]
  have hsum_c_abs : Summable (fun k : ℕ => |c k|) :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg _) hc_bound (hsum_p2.mul_left _)
  -- Define `g(t) := ∑' k, c k * airyEig k t`; by Weierstrass M-test it converges uniformly on `Ici 0`!
  have hterm_le : ∀ k : ℕ, ∀ t ∈ Ici (0 : ℝ), ‖c k * airyEig k t‖ ≤ |c k| * M := by
    intro k t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM k t ht) (abs_nonneg _)
  have hsum_term : ∀ t ≥ (0 : ℝ), Summable (fun k : ℕ => c k * airyEig k t) := fun t ht =>
    Summable.of_norm_bounded (hsum_c_abs.mul_right M) (fun k => hterm_le k t ht)
  let g : ℝ → ℝ := fun t => ∑' k : ℕ, c k * airyEig k t
  have hg_unif : TendstoUniformlyOn (fun N t => ∑ k ∈ Finset.range N, c k * airyEig k t) g atTop (Ici 0) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htail : Tendsto (fun N => ∑' k, |c (k + N)| * M) atTop (nhds 0) := by
      have htend := (hsum_c_abs.mul_right M).hasSum.tendsto_sum_nat
      have hsub : Tendsto (fun N => (∑' k, |c k| * M) - ∑ k ∈ Finset.range N, |c k| * M) atTop
          (nhds ((∑' k, |c k| * M) - ∑' k, |c k| * M)) :=
        tendsto_const_nhds.sub htend
      rw [sub_self] at hsub
      refine hsub.congr fun N => ?_
      have := (hsum_c_abs.mul_right M).sum_add_tsum_nat_add N
      linarith
    filter_upwards [(Metric.tendsto_nhds.mp htail) ε hε] with N hN t ht
    rw [Real.dist_eq]
    have hsum_t := hsum_term t ht
    have hdiff : g t - ∑ k ∈ Finset.range N, c k * airyEig k t = ∑' k, c (k + N) * airyEig (k + N) t := by
      have := hsum_t.sum_add_tsum_nat_add N
      dsimp only [g]; linarith
    rw [hdiff]
    have hsum_shift : Summable (fun k => c (k + N) * airyEig (k + N) t) :=
      hsum_t.comp_injective (add_left_injective N)
    calc |∑' k, c (k + N) * airyEig (k + N) t|
        ≤ ∑' k, |c (k + N) * airyEig (k + N) t| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_shift.norm
      _ ≤ ∑' k, |c (k + N)| * M :=
          Summable.tsum_le_tsum (fun k => hterm_le (k + N) t ht)
            (hsum_t.comp_injective (add_left_injective N)).abs
            ((hsum_c_abs.mul_right M).comp_injective (add_left_injective N))
      _ < ε := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k => by positivity)] at hN
          exact hN
  have hps_cont : ∀ N : ℕ, Continuous (fun t => ∑ k ∈ Finset.range N, c k * airyEig k t) := by
    intro N
    induction N with
    | zero => simpa using continuous_const
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (continuous_const.mul ((continuous_Ai.comp (continuous_id.add continuous_const)).div_const _))
  have hg_cont : ContinuousOn g (Ici 0) :=
    hg_unif.continuousOn (Filter.Frequently.of_forall fun N => (hps_cont N).continuousOn)
  -- Now show `g = f` on `Ici 0` by comparing in `L²(0, ∞)`!
  have hf_memLp : MemLp f 2 halfLineVol :=
    (hf.continuous.memLp_of_hasCompactSupport hsupp (μ := volume)).restrict (Ioi 0)
  let fLp : L2Half := hf_memLp.toLp f
  have hsum_Lp : Summable (fun k : ℕ => c k • airyEigLp k) := by
    refine Summable.of_norm ?_
    refine hsum_c_abs.congr fun k => ?_
    rw [norm_smul, Real.norm_eq_abs, orthonormal_airyEigLp.1 k, mul_one]
  let gLp : L2Half := ∑' k : ℕ, c k • airyEigLp k
  -- Show `fLp = gLp` via `airyEigLp_complete`!
  have hfg_Lp : fLp = gLp := by
    suffices h0 : fLp - gLp = 0 from sub_eq_zero.mp h0
    apply airyEigLp_complete
    intro k
    rw [inner_sub_left]
    have hf_inner : ⟪fLp, airyEigLp k⟫_ℝ = c k := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf_memLp.coeFn_toLp, (memLp_airyEig k).coeFn_toLp] with t ht1 ht2
      change (airyEigLp k : ℝ → ℝ) t * (fLp : ℝ → ℝ) t = f t * airyEig k t
      have ht2' : (airyEigLp k : ℝ → ℝ) t = airyEig k t := ht2
      rw [ht1, ht2']; ring
    have hg_inner : ⟪gLp, airyEigLp k⟫_ℝ = c k := by
      have h1' : HasSum (fun j => ⟪airyEigLp k, c j • airyEigLp j⟫_ℝ) ⟪airyEigLp k, gLp⟫_ℝ :=
        hsum_Lp.hasSum.map (innerSL ℝ (airyEigLp k)) (innerSL ℝ _).continuous
      have h2 : (fun j => ⟪airyEigLp k, c j • airyEigLp j⟫_ℝ) = fun j => if j = k then c k else 0 := by
        ext j
        rw [inner_smul_right, (orthonormal_iff_ite.mp orthonormal_airyEigLp) k j]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hkj : k ≠ j := Ne.symm hjk
          simp [hjk, hkj]
      rw [real_inner_comm, h2] at h1'
      exact h1'.unique (hasSum_ite_eq k (c k))
    linarith
  -- Show `g =ᵐ[halfLineVol] (gLp : ℝ → ℝ)` via subsequence convergence of partial sums in `L²`!
  have hps_Lp : Tendsto (fun N => ∑ k ∈ Finset.range N, c k • airyEigLp k) atTop (nhds gLp) :=
    hsum_Lp.hasSum.tendsto_sum_nat
  have hps_ae : ∀ N, ((∑ k ∈ Finset.range N, c k • airyEigLp k : L2Half) : ℝ → ℝ) =ᵐ[halfLineVol]
      fun t => ∑ k ∈ Finset.range N, c k * airyEig k t := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact Lp.coeFn_zero ℝ 2 halfLineVol
    | succ N ih =>
      rw [Finset.sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range N, c k • airyEigLp k) (c N • airyEigLp N),
        ih, Lp.coeFn_smul (c N) (airyEigLp N), (memLp_airyEig N).coeFn_toLp] with t hadd hih hsmul heig
      have heig' : (airyEigLp N : ℝ → ℝ) t = airyEig N t := heig
      rw [hadd, Pi.add_apply, hih, hsmul, Pi.smul_apply, smul_eq_mul, heig', Finset.sum_range_succ]
  -- For every compact `[a, b] ⊆ (0, ∞)`, `∫_a^b |g - f| = 0`!
  have hgf_eq_Ioi : ∀ t > (0 : ℝ), g t = f t := by
    intro t ht
    by_contra hne
    have hpos_diff : 0 < |g t - f t| := abs_pos.mpr (sub_ne_zero.mpr hne)
    -- By continuity of `g - f` on `Ici 0`, `|g s - f s| ≥ |g t - f t| / 2` on some `[t - δ, t + δ] ⊆ Ioi 0`!
    have hcont_diff : ContinuousAt (fun s => |g s - f s|) t :=
      continuous_abs.continuousAt.comp ((hg_cont.continuousAt (Ici_mem_nhds ht)).sub hf.continuous.continuousAt)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_diff (|g t - f t| / 2) (by positivity)
    let δ' : ℝ := min δ (t / 2)
    have hδ'_pos : 0 < δ' := lt_min hδ_pos (by linarith)
    let I : Set ℝ := Icc (t - δ' / 2) (t + δ' / 2)
    have hI_sub : I ⊆ Ioi 0 := fun s hs => by
      have : t - δ' / 2 ≤ s := hs.1
      have : δ' ≤ t / 2 := min_le_right _ _
      exact Set.mem_Ioi.mpr (by linarith)
    have hdiff_ge : ∀ s ∈ I, |g t - f t| / 2 ≤ |g s - f s| := by
      intro s hs
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_lt]
        have : δ' ≤ δ := min_le_left _ _
        constructor <;> linarith [hs.1, hs.2]
      have h := hδ hdist
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).1]
    -- On `I`, `‖fLp - S_N‖_{L²} → 0` AND `sup_{s ∈ I} |g s - S_N s| → 0`!
    -- Therefore `∫_I |g - f| ≤ ∫_I |g - S_N| + ∫_I |S_N - f| → 0`, contradicting `∫_I |g - f| ≥ δ' * |g t - f t| / 2 > 0`!
    let ε₀ : ℝ := |g t - f t| / 2
    have hε₀_pos : 0 < ε₀ := by positivity
    have hvol_I : (volume I).toReal = δ' := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    -- Pick `N` large enough that `sup_{s ∈ I} |S_N s - g s| < ε₀ / 3` and `‖fLp - S_N‖_{L²} * √δ' < ε₀ * δ' / 3`!
    have hN1 : ∀ᶠ N in atTop, ∀ s ∈ I, |∑ k ∈ Finset.range N, c k * airyEig k s - g s| < ε₀ / 3 := by
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hg_unif) (ε₀ / 3) (by positivity)] with N hN s hs
      have := hN s (Ioi_subset_Ici_self (hI_sub hs))
      rwa [Real.dist_eq, abs_sub_comm] at this
    have hN2 : ∀ᶠ N in atTop, ‖fLp - ∑ k ∈ Finset.range N, c k • airyEigLp k‖ < ε₀ * Real.sqrt δ' / 3 := by
      have h1 : Tendsto (fun N => ‖fLp - ∑ k ∈ Finset.range N, c k • airyEigLp k‖) atTop (nhds 0) := by
        rw [hfg_Lp]
        have h := ((tendsto_const_nhds (x := gLp)).sub hps_Lp).norm
        simpa [sub_self] using h
      filter_upwards [(Metric.tendsto_nhds.mp h1) (ε₀ * Real.sqrt δ' / 3) (by positivity)] with N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hN
      exact hN
    obtain ⟨N, h1N, h2N⟩ := (hN1.and hN2).exists
    let S_N : ℝ → ℝ := fun s => ∑ k ∈ Finset.range N, c k * airyEig k s
    let S_NLp : L2Half := ∑ k ∈ Finset.range N, c k • airyEigLp k
    have hSN_cont : ContinuousOn S_N I := (hps_cont N).continuousOn
    have hvol_fin : volume I ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have htri : ∫ s in I, |g s - f s| ≤ (∫ s in I, |g s - S_N s|) + ∫ s in I, |S_N s - f s| := by
      have hint1 : IntegrableOn (fun s => |g s - S_N s|) I volume :=
        ((hg_cont.mono (hI_sub.trans Ioi_subset_Ici_self)).sub hSN_cont).abs.integrableOn_Icc
      have hint2 : IntegrableOn (fun s => |S_N s - f s|) I volume :=
        (hSN_cont.sub hf.continuous.continuousOn).abs.integrableOn_Icc
      have hint0 : IntegrableOn (fun s => |g s - f s|) I volume :=
        ((hg_cont.mono (hI_sub.trans Ioi_subset_Ici_self)).sub hf.continuous.continuousOn).abs.integrableOn_Icc
      rw [← integral_add hint1 hint2]
      refine setIntegral_mono_on hint0 (hint1.add hint2) measurableSet_Icc fun s _ => ?_
      have : g s - f s = (g s - S_N s) + (S_N s - f s) := by ring
      rw [this]; exact abs_add_le _ _
    have hlow : ε₀ * δ' ≤ ∫ s in I, |g s - f s| := by
      have hconst : ∫ _ in I, ε₀ = ε₀ * δ' := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_I]; ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const hvol_fin)
        (((hg_cont.mono (hI_sub.trans Ioi_subset_Ici_self)).sub hf.continuous.continuousOn).abs.integrableOn_Icc)
        measurableSet_Icc fun s hs => hdiff_ge s hs
    have hterm1 : ∫ s in I, |g s - S_N s| ≤ (ε₀ / 3) * δ' := by
      have hconst : ∫ _ in I, (ε₀ / 3) = (ε₀ / 3) * δ' := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_I]; ring
      rw [← hconst]
      refine setIntegral_mono_on
        (((hg_cont.mono (hI_sub.trans Ioi_subset_Ici_self)).sub hSN_cont).abs.integrableOn_Icc)
        (integrableOn_const hvol_fin) measurableSet_Icc fun s hs => by
          rw [abs_sub_comm]; exact (h1N s hs).le
    have hterm2 : ∫ s in I, |S_N s - f s| ≤ ‖fLp - S_NLp‖ * Real.sqrt δ' := by
      -- Cauchy-Schwarz on `I` with `1_I` and `|fLp - S_NLp|`!
      have h1I_L2 : MemLp (I.indicator (fun _ : ℝ => (1 : ℝ))) 2 halfLineVol := by
        refine (memLp_two_iff_integrable_sq (aestronglyMeasurable_const.indicator measurableSet_Icc)).mpr ?_
        have hrew : (fun s => (I.indicator (fun _ : ℝ => (1 : ℝ)) s) ^ 2) = I.indicator (fun _ : ℝ => (1 : ℝ)) := by
          ext s; by_cases hs : s ∈ I <;> simp [hs]
        rw [hrew]
        exact (integrableOn_const hvol_fin).integrable_indicator measurableSet_Icc |>.mono_measure Measure.restrict_le_self
      have hnorm_1I : Real.sqrt (∫ s in Ioi (0 : ℝ), (I.indicator (fun _ : ℝ => (1 : ℝ)) s) ^ 2) = Real.sqrt δ' := by
        congr 1
        have hrew : (fun s => (I.indicator (fun _ : ℝ => (1 : ℝ)) s) ^ 2) = I.indicator (fun _ : ℝ => (1 : ℝ)) := by
          ext s; by_cases hs : s ∈ I <;> simp [hs]
        rw [hrew, integral_indicator measurableSet_Icc]
        have h1 : halfLineVol.restrict I = volume.restrict I := by
          unfold halfLineVol
          rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hI_sub]
        change ∫ s in I, (1 : ℝ) ∂halfLineVol = δ'
        rw [h1, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, hvol_I]
      let dLp : L2Half := ((Lp.memLp (fLp - S_NLp)).abs).toLp _
      have hd_norm : ‖dLp‖ = ‖fLp - S_NLp‖ := by
        have hsq : ‖dLp‖ ^ 2 = ‖fLp - S_NLp‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [((Lp.memLp (fLp - S_NLp)).abs).coeFn_toLp] with s hs
          have hs' : (dLp : ℝ → ℝ) s = |(fLp - S_NLp : L2Half) s| := hs
          simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, hs', abs_abs]
        nlinarith [norm_nonneg dLp, norm_nonneg (fLp - S_NLp)]
      have hcs2 := (abs_integral_mul_le_L2 h1I_L2 dLp).2
      rw [hnorm_1I, hd_norm] at hcs2
      have hint_eq : ∫ s in Ioi (0 : ℝ), I.indicator (fun _ : ℝ => (1 : ℝ)) s * (dLp : ℝ → ℝ) s =
          ∫ s in I, |S_N s - f s| := by
        have h1 : ∫ s in Ioi (0 : ℝ), I.indicator (fun _ : ℝ => (1 : ℝ)) s * (dLp : ℝ → ℝ) s =
            ∫ s in I, |(fLp - S_NLp : L2Half) s| := by
          have hae : (fun s => I.indicator (fun _ : ℝ => (1 : ℝ)) s * (dLp : ℝ → ℝ) s) =ᵐ[halfLineVol]
              I.indicator (fun s => |(fLp - S_NLp : L2Half) s|) := by
            filter_upwards [((Lp.memLp (fLp - S_NLp)).abs).coeFn_toLp] with s hs
            have hs' : (dLp : ℝ → ℝ) s = |(fLp - S_NLp : L2Half) s| := hs
            by_cases hmem : s ∈ I
            · simp [hmem, hs']
            · simp [hmem]
          rw [integral_congr_ae hae, integral_indicator measurableSet_Icc]
          have hres : halfLineVol.restrict I = volume.restrict I := by
            unfold halfLineVol
            rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hI_sub]
          change ∫ s in I, |(fLp - S_NLp : L2Half) s| ∂halfLineVol = _
          rw [hres]
        rw [h1]
        refine integral_congr_ae ?_
        have hsub_ae : (fLp - S_NLp : L2Half) =ᵐ[halfLineVol] fun s => f s - S_N s := by
          filter_upwards [Lp.coeFn_sub fLp S_NLp, hf_memLp.coeFn_toLp, hps_ae N] with s hsub hf' hps'
          have hf'' : (fLp : ℝ → ℝ) s = f s := hf'
          have hps'' : (S_NLp : ℝ → ℝ) s = S_N s := hps'
          change ((fLp - S_NLp : L2Half) : ℝ → ℝ) s = f s - S_N s
          rw [hsub, Pi.sub_apply, hf'', hps'']
        have hsub_I : (fLp - S_NLp : L2Half) =ᵐ[volume.restrict I] fun s => f s - S_N s :=
          ae_restrict_of_ae_restrict_of_subset hI_sub hsub_ae
        filter_upwards [hsub_I] with s hs
        rw [hs, abs_sub_comm]
      rw [hint_eq, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun s _ => abs_nonneg _)] at hcs2
      linarith
    have hterm2_lt : ‖fLp - S_NLp‖ * Real.sqrt δ' < (ε₀ / 3) * δ' := by
      have h1 : ‖fLp - S_NLp‖ * Real.sqrt δ' < (ε₀ * Real.sqrt δ' / 3) * Real.sqrt δ' :=
        mul_lt_mul_of_pos_right h2N (Real.sqrt_pos.mpr hδ'_pos)
      have h2 : (ε₀ * Real.sqrt δ' / 3) * Real.sqrt δ' = (ε₀ / 3) * δ' := by
        rw [div_mul_eq_mul_div, mul_assoc, Real.mul_self_sqrt hδ'_pos.le]; ring
      linarith
    nlinarith [hε₀_pos, hδ'_pos]
  -- Extend `g t = f t` to `t = 0` by continuity!
  intro t ht
  have hgf_t : g t = f t := by
    rcases eq_or_lt_of_le ht with rfl | hgt
    · have h1 : Tendsto g (nhdsWithin 0 (Ioi 0)) (nhds (g 0)) :=
        (hg_cont 0 (Set.mem_Ici.mpr (le_refl 0))).mono Ioi_subset_Ici_self
      have h2 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds (f 0)) :=
        hf.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h1' : Tendsto g (nhdsWithin 0 (Ioi 0)) (nhds (f 0)) :=
        h2.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hgf_eq_Ioi s hs).symm)
      exact tendsto_nhds_unique h1 h1'
    · exact hgf_eq_Ioi t hgt
  rw [← hgf_t]
  exact (hsum_term t ht).hasSum

end InfoTheory.PaperProofs.DelsarteLpAirySecondOrder
