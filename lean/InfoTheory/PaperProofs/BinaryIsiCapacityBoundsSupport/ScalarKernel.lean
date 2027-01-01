import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Scalar & Algebraic Kernel

Self-contained Mathlib proofs of the scalar, Toeplitz, Szegő, and numerical inequalities:
- Global Padé inequality `x - log (1 + x) ≥ x² / (2 (1 + (2/3) x))` (Lemma 3);
- Universal quartic KL inequality `x log x - x + 1 ≤ (x-1)²/2 - (x-1)³/6 + (x-1)⁴/3` (Appendix A);
- Exact triangular Toeplitz sums `W_sum(p)` and `S_2(p)` (Theorem 2);
- Explicit non-asymptotic low-SNR scalar bound for `0 < s ≤ 1/16` (Theorem 2 & Theorem 3);
- Explicit Szegő order-1 algebraic bound `G(λ, s) ≤ 2s² - 4s³ + 28s⁴` (Proposition 1);
- Outward-rounded constants `√(3/8) > 0.6123` and `1 / (3 log 2) > 0.4808`;
- Calculus of the exponential remainder class `calE a`.
-/

noncomputable section

open scoped BigOperators
open Real Set Filter Topology

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-! ### 1. Global Padé Inequality (Lemma 3) -/

/-- Global Padé inequality: `x - log (1 + x) ≥ x² / (2 (1 + (2/3) x))` for all `x ≥ 0`. -/
theorem pade_scalar_ineq {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / (2 * (1 + (2 / 3 : ℝ) * x)) ≤ x - Real.log (1 + x) := by
  let h : ℝ → ℝ := fun t => t - Real.log (1 + t) - t ^ 2 / (2 * (1 + (2 / 3 : ℝ) * t))
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt h (4 * t ^ 3 / ((1 + t) * (6 + 4 * t) ^ 2)) t := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht
    have h1 : 0 < 1 + t := by linarith
    have h2 : 0 < 2 * (1 + (2 / 3 : ℝ) * t) := by linarith
    have hd1 : HasDerivAt (fun u => u - Real.log (1 + u)) (1 - 1 / (1 + t)) t := by
      have hlog : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + t)) t := by
        simpa [one_div] using ((hasDerivAt_id t).const_add 1).log (ne_of_gt h1)
      exact (hasDerivAt_id t).sub hlog
    have hd2 : HasDerivAt (fun u => u ^ 2 / (2 * (1 + (2 / 3 : ℝ) * u)))
        (((2 * t) * (2 * (1 + (2 / 3 : ℝ) * t)) - t ^ 2 * (4 / 3 : ℝ)) /
          (2 * (1 + (2 / 3 : ℝ) * t)) ^ 2) t := by
      have hnum : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hden : HasDerivAt (fun u : ℝ => 2 * (1 + (2 / 3 : ℝ) * u)) (4 / 3 : ℝ) t := by
        have hlin : HasDerivAt (fun u : ℝ => 1 + (2 / 3 : ℝ) * u) (2 / 3 : ℝ) t := by
          simpa using ((hasDerivAt_id t).const_mul (2 / 3 : ℝ)).const_add 1
        convert hlin.const_mul 2 using 1; ring
      exact hnum.div hden (ne_of_gt h2)
    convert hd1.sub hd2 using 1
    have h6 : (6 + 4 * t : ℝ) ≠ 0 := by linarith
    have h1' : (1 + t : ℝ) ≠ 0 := ne_of_gt h1
    have h2' : (2 * (1 + (2 / 3 : ℝ) * t) : ℝ) ≠ 0 := ne_of_gt h2
    field_simp [h1', h2', h6]
    ring
  have hmono : MonotoneOn h (Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hderiv t ht0).deriv]
      positivity
  have h0 : h 0 ≤ h x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [h] at h0
  norm_num at h0
  linarith

/-! ### 2. Universal Quartic KL Scalar Inequality (Appendix A) -/

/-- Universal quartic KL inequality: for all `x > 0`,
`x log x - x + 1 ≤ (x - 1)² / 2 - (x - 1)³ / 6 + (x - 1)⁴ / 3`. -/
theorem quartic_kl_scalar_ineq {x : ℝ} (hx : 0 < x) :
    x * Real.log x - x + 1 ≤
      (1 / 2 : ℝ) * (x - 1) ^ 2 - (1 / 6 : ℝ) * (x - 1) ^ 3 + (1 / 3 : ℝ) * (x - 1) ^ 4 := by
  let f : ℝ → ℝ := fun t =>
    (1 / 2 : ℝ) * (t - 1) ^ 2 - (1 / 6 : ℝ) * (t - 1) ^ 3 + (1 / 3 : ℝ) * (t - 1) ^ 4 -
      (t * Real.log t - t + 1)
  let g : ℝ → ℝ := fun t =>
    (t - 1) - (1 / 2 : ℝ) * (t - 1) ^ 2 + (4 / 3 : ℝ) * (t - 1) ^ 3 - Real.log t
  have hfg : ∀ t > 0, HasDerivAt f (g t) t := by
    intro t ht
    have hpoly : HasDerivAt (fun u : ℝ =>
        (1 / 2 : ℝ) * (u - 1) ^ 2 - (1 / 6 : ℝ) * (u - 1) ^ 3 + (1 / 3 : ℝ) * (u - 1) ^ 4)
        ((t - 1) - (1 / 2 : ℝ) * (t - 1) ^ 2 + (4 / 3 : ℝ) * (t - 1) ^ 3) t := by
      have hu : HasDerivAt (fun u : ℝ => u - 1) 1 t := (hasDerivAt_id' t).sub_const 1
      have h2 := (hu.pow 2).const_mul (1 / 2 : ℝ)
      have h3 := (hu.pow 3).const_mul (1 / 6 : ℝ)
      have h4 := (hu.pow 4).const_mul (1 / 3 : ℝ)
      convert (h2.sub h3).add h4 using 1; ring
    have hkl : HasDerivAt (fun u : ℝ => u * Real.log u - u + 1) (Real.log t) t := by
      have hm : HasDerivAt (fun u : ℝ => u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
        (hasDerivAt_id' t).mul (Real.hasDerivAt_log (ne_of_gt ht))
      have hsub : HasDerivAt (fun u : ℝ => u * Real.log u - u + 1) (1 * Real.log t + t * t⁻¹ - 1) t :=
        (hm.sub (hasDerivAt_id' t)).add_const 1
      convert hsub using 1
      field_simp [ne_of_gt ht]
      ring
    exact hpoly.sub hkl
  have hgg : ∀ t > 0, HasDerivAt g ((t - 1) ^ 2 * (4 * t - 1) / t) t := by
    intro t ht
    have hu : HasDerivAt (fun u : ℝ => u - 1) 1 t := by
      simpa using (hasDerivAt_id t).sub_const 1
    have h2 := (hu.pow 2).const_mul (1 / 2 : ℝ)
    have h3 := (hu.pow 3).const_mul (4 / 3 : ℝ)
    have hlog := Real.hasDerivAt_log (ne_of_gt ht)
    convert ((hu.sub h2).add h3).sub hlog using 1
    field_simp [ne_of_gt ht]
    ring
  have hg1 : g 1 = 0 := by simp [g]
  have hf1 : f 1 = 0 := by simp [f]
  have hg_mono : MonotoneOn g (Ici (1 / 4 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (1 / 4 : ℝ))
    · exact fun t ht => (hgg t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
    · exact fun t ht => (hgg t (by linarith [Set.mem_Ici.mp (interior_subset ht)])).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : (1 / 4 : ℝ) ≤ t := interior_subset ht
      have ht0 : 0 < t := by linarith
      rw [(hgg t ht0).deriv]
      have h4 : 0 ≤ 4 * t - 1 := by linarith
      positivity
  have hf_ge_quarter : ∀ t ≥ (1 / 4 : ℝ), 0 ≤ f t := by
    intro t ht
    by_cases ht1 : 1 ≤ t
    · have hf_mono : MonotoneOn f (Ici (1 : ℝ)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
        · exact fun u hu => (hfg u (by linarith [Set.mem_Ici.mp hu])).continuousAt.continuousWithinAt
        · exact fun u hu => (hfg u (by linarith [Set.mem_Ici.mp (interior_subset hu)])).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu1 : (1 : ℝ) ≤ u := interior_subset hu
          rw [(hfg u (by linarith)).deriv, ← hg1]
          exact hg_mono (by norm_num) (by linarith : (1 / 4 : ℝ) ≤ u) hu1
      rw [← hf1]
      exact hf_mono (Set.mem_Ici.mpr le_rfl) ht1 ht1
    · push_neg at ht1
      have hf_anti : AntitoneOn f (Icc (1 / 4 : ℝ) 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (1 / 4 : ℝ) 1)
        · exact fun u hu => (hfg u (by linarith [hu.1])).continuousAt.continuousWithinAt
        · exact fun u hu => (hfg u (by linarith [(interior_subset hu).1])).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu' := interior_subset hu
          rw [(hfg u (by linarith [hu'.1])).deriv, ← hg1]
          exact hg_mono hu'.1 (by norm_num) hu'.2
      rw [← hf1]
      exact hf_anti ⟨ht, le_of_lt ht1⟩ ⟨by norm_num, le_rfl⟩ (le_of_lt ht1)
  have hfx : 0 ≤ f x := by
    by_cases hx4 : (1 / 4 : ℝ) ≤ x
    · exact hf_ge_quarter x hx4
    · push_neg at hx4
      -- On (0, 1/4], f''(t) ≤ 0 so f is concave; extend continuously to [0, 1/4] with f_ext(0) = 0.
      let f_ext : ℝ → ℝ := fun t => if t = 0 then 0 else f t
      have hf_ext_eq : ∀ t > 0, f_ext t = f t := fun t ht => if_neg (ne_of_gt ht)
      have hf_ext_0 : f_ext 0 = 0 := if_pos rfl
      have hcont : ContinuousOn f_ext (Icc 0 (1 / 4 : ℝ)) := by
        intro t ht
        by_cases ht0 : t = 0
        · subst ht0
          rw [ContinuousWithinAt, hf_ext_0]
          have hlim_xlogx : Tendsto (fun u : ℝ => u * Real.log u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have hlo : Tendsto (fun u : ℝ => -2 * Real.sqrt u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              have hc : ContinuousAt (fun u : ℝ => -2 * Real.sqrt u) 0 :=
                (Real.continuous_sqrt.continuousAt).const_mul (-2)
              have h0 : -2 * Real.sqrt (0 : ℝ) = 0 := by norm_num
              simpa [h0] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
            have hhi : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
            · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
              have hu0 : 0 < u := hu.1
              have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
              have hlog_inv : Real.log (1 / Real.sqrt u) ≤ 1 / Real.sqrt u - 1 :=
                Real.log_le_sub_one_of_pos (by positivity)
              have hlog_u : -Real.log u = 2 * Real.log (1 / Real.sqrt u) := by
                rw [one_div, Real.log_inv, Real.log_sqrt (le_of_lt hu0)]; ring
              have hmul_eq : -u * Real.log u = 2 * u * Real.log (1 / Real.sqrt u) := by
                calc -u * Real.log u = u * (-Real.log u) := by ring
                  _ = u * (2 * Real.log (1 / Real.sqrt u)) := by rw [hlog_u]
                  _ = 2 * u * Real.log (1 / Real.sqrt u) := by ring
              have h1 : 2 * u * Real.log (1 / Real.sqrt u) ≤ 2 * u * (1 / Real.sqrt u) := by
                nlinarith [hlog_inv]
              have h2 : 2 * u * (1 / Real.sqrt u) = 2 * Real.sqrt u := by
                have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (le_of_lt hu0)
                field_simp [ne_of_gt hsu]; linarith
              linarith
            · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
              exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hu.1) (Real.log_nonpos (le_of_lt hu.1) (le_of_lt hu.2))
          have hlim_poly : Tendsto (fun u : ℝ =>
              (1 / 2 : ℝ) * (u - 1) ^ 2 - (1 / 6 : ℝ) * (u - 1) ^ 3 + (1 / 3 : ℝ) * (u - 1) ^ 4 + u - 1)
              (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have hc : Continuous (fun u : ℝ =>
                (1 / 2 : ℝ) * (u - 1) ^ 2 - (1 / 6 : ℝ) * (u - 1) ^ 3 + (1 / 3 : ℝ) * (u - 1) ^ 4 + u - 1) := by
              fun_prop
            have h0 : (1 / 2 : ℝ) * ((0 : ℝ) - 1) ^ 2 - (1 / 6 : ℝ) * ((0 : ℝ) - 1) ^ 3 +
                (1 / 3 : ℝ) * ((0 : ℝ) - 1) ^ 4 + 0 - 1 = 0 := by norm_num
            convert (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) using 2
            norm_num
          have hlim_f : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have heq : f = fun u => ((1 / 2 : ℝ) * (u - 1) ^ 2 - (1 / 6 : ℝ) * (u - 1) ^ 3 +
                (1 / 3 : ℝ) * (u - 1) ^ 4 + u - 1) - u * Real.log u := by
              ext u; simp [f]; ring
            rw [heq]
            simpa using hlim_poly.sub hlim_xlogx
          rw [Metric.tendsto_nhdsWithin_nhds] at hlim_f ⊢
          intro ε hε
          rcases hlim_f ε hε with ⟨δ, hδ, h⟩
          refine ⟨δ, hδ, fun u hu hdist => ?_⟩
          rcases eq_or_lt_of_le hu.1 with rfl | hu0
          · simp [hf_ext_0, hε]
          · rw [hf_ext_eq u hu0]
            exact h hu0 hdist
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have hc : ContinuousAt f t := (hfg t ht_pos).continuousAt
          have hev : f_ext =ᶠ[𝓝 t] f := by
            filter_upwards [Ioi_mem_nhds ht_pos] with u hu
            exact hf_ext_eq u hu
          exact (hc.congr hev.symm).continuousWithinAt
      have hconc : ConcaveOn ℝ (Icc 0 (1 / 4 : ℝ)) f_ext := by
        apply concaveOn_of_deriv2_nonpos (convex_Icc 0 (1 / 4 : ℝ)) hcont
        · intro t ht
          have ht0 : 0 < t := by rw [interior_Icc] at ht; exact ht.1
          have hev : f_ext =ᶠ[𝓝 t] f := by
            filter_upwards [Ioi_mem_nhds ht0] with u hu; exact hf_ext_eq u (Set.mem_Ioi.mp hu)
          exact ((hfg t ht0).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht0 : 0 < t := by rw [interior_Icc] at ht; exact ht.1
          have hev : deriv f_ext =ᶠ[𝓝 t] g := by
            filter_upwards [Ioi_mem_nhds ht0] with u hu
            have hu' : 0 < u := Set.mem_Ioi.mp hu
            have hev_u : f_ext =ᶠ[𝓝 u] f := by
              filter_upwards [Ioi_mem_nhds hu'] with v hv; exact hf_ext_eq v (Set.mem_Ioi.mp hv)
            exact ((hfg u hu').congr_of_eventuallyEq hev_u).deriv
          exact ((hgg t ht0).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hev : deriv f_ext =ᶠ[𝓝 t] g := by
            filter_upwards [Ioi_mem_nhds ht.1] with u hu
            have hu' : 0 < u := Set.mem_Ioi.mp hu
            have hev_u : f_ext =ᶠ[𝓝 u] f := by
              filter_upwards [Ioi_mem_nhds hu'] with v hv; exact hf_ext_eq v (Set.mem_Ioi.mp hv)
            exact ((hfg u hu').congr_of_eventuallyEq hev_u).deriv
          have h2 : deriv (deriv f_ext) t = (t - 1) ^ 2 * (4 * t - 1) / t :=
            ((hgg t ht.1).congr_of_eventuallyEq hev).deriv
          change deriv (deriv f_ext) t ≤ 0
          rw [h2]
          have h4 : 4 * t - 1 ≤ 0 := by linarith [ht.2]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h4) (le_of_lt ht.1)
      have hx_combo : x = (1 - 4 * x) * 0 + (4 * x) * (1 / 4 : ℝ) := by ring
      have h1 : 0 ≤ 1 - 4 * x := by linarith
      have h2 : 0 ≤ 4 * x := by linarith
      have hsum : (1 - 4 * x) + 4 * x = 1 := by ring
      have hineq := hconc.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ h1 h2 hsum
      simp only [smul_eq_mul] at hineq
      rw [← hx_combo, hf_ext_eq x hx, hf_ext_0, hf_ext_eq (1 / 4 : ℝ) (by norm_num)] at hineq
      have hq : 0 ≤ f (1 / 4 : ℝ) := hf_ge_quarter (1 / 4 : ℝ) le_rfl
      nlinarith
  simp only [f] at hfx
  linarith

/-! ### 3. Triangular Toeplitz Sums and Explicit Low-SNR Scalar Bound (Theorem 2) -/

/-- Triangular Toeplitz row-sum `W_sum(p) = 1 + 2 ∑_{k=1}^L (1 - 2kp)`. -/
def W_sum (p : ℝ) (L : ℕ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 L, (1 - 2 * (k : ℝ) * p)

/-- Triangular Toeplitz squared sum `S_2(p) = 1 + 2 ∑_{k=1}^L (1 - 2kp)²`. -/
def S2_sum (p : ℝ) (L : ℕ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 L, (1 - 2 * (k : ℝ) * p) ^ 2

private lemma sum_Icc_cast (L : ℕ) :
    ∑ k ∈ Finset.Icc 1 L, (k : ℝ) = (L : ℝ) * ((L : ℝ) + 1) / 2 := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast; ring

private lemma sum_Icc_sq_cast (L : ℕ) :
    ∑ k ∈ Finset.Icc 1 L, (k : ℝ) ^ 2 = (L : ℝ) * ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) / 6 := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast; ring

/-- Exact identity and upper bound for `W_sum(p)` with `L = ⌊1/(2p)⌋`. -/
theorem W_sum_le {p : ℝ} (hp : 0 < p) (L : ℕ) (hL_le : (L : ℝ) ≤ 1 / (2 * p))
    (hL_lt : 1 / (2 * p) < (L : ℝ) + 1) :
    W_sum p L ≤ 1 / (2 * p) + p / 2 := by
  set θ : ℝ := 1 / (2 * p) - (L : ℝ)
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have hL_eq : (L : ℝ) = 1 / (2 * p) - θ := by ring
  have hcalc : W_sum p L = 1 / (2 * p) + 2 * p * (θ * (1 - θ)) := by
    unfold W_sum
    have hsplit : ∑ k ∈ Finset.Icc 1 L, (1 - 2 * (k : ℝ) * p) =
        (L : ℝ) - 2 * p * ∑ k ∈ Finset.Icc 1 L, (k : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, sum_Icc_cast, hL_eq]
    field_simp [ne_of_gt hp]
    ring
  rw [hcalc]
  have hquad : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
  nlinarith

/-- Strict lower bound `S_2(p) > 1 / (3p)` with `L = ⌊1/(2p)⌋` and `0 < p < 1/2`. -/
theorem S2_sum_gt {p : ℝ} (hp : 0 < p) (hp2 : p < 1 / 2) (L : ℕ)
    (hL_le : (L : ℝ) ≤ 1 / (2 * p)) (hL_lt : 1 / (2 * p) < (L : ℝ) + 1) :
    1 / (3 * p) < S2_sum p L := by
  set θ : ℝ := 1 / (2 * p) - (L : ℝ)
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have hL1 : 1 ≤ (L : ℝ) := by
    have h1 : (1 : ℝ) < 1 / (2 * p) := by
      rw [one_lt_div (by positivity)]; linarith
    have : (0 : ℝ) < (L : ℝ) := by linarith
    have hLn : 1 ≤ L := by exact_mod_cast (by
      by_contra h0; push_neg at h0
      have hL0 : L = 0 := by omega
      rw [hL0] at this; simp at this)
    exact_mod_cast hLn
  have hL_eq : (L : ℝ) = 1 / (2 * p) - θ := by ring
  have hcalc : S2_sum p L =
      1 / (3 * p) + (4 / 3 : ℝ) * p ^ 2 * ((L : ℝ) + θ ^ 2 * (3 - 2 * θ)) := by
    unfold S2_sum
    have hsplit : ∑ k ∈ Finset.Icc 1 L, (1 - 2 * (k : ℝ) * p) ^ 2 =
        (L : ℝ) - 4 * p * (∑ k ∈ Finset.Icc 1 L, (k : ℝ)) +
          4 * p ^ 2 * (∑ k ∈ Finset.Icc 1 L, (k : ℝ) ^ 2) := by
      have hexp : ∀ k ∈ Finset.Icc 1 L,
          (1 - 2 * (k : ℝ) * p) ^ 2 = 1 - 4 * p * (k : ℝ) + 4 * p ^ 2 * (k : ℝ) ^ 2 := fun k _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Nat.card_Icc]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    rw [hsplit, sum_Icc_cast, sum_Icc_sq_cast, hL_eq]
    field_simp [ne_of_gt hp]
    ring
  rw [hcalc]
  have hpos : 0 < (L : ℝ) + θ ^ 2 * (3 - 2 * θ) := by nlinarith
  have hp2_pos : 0 < (4 / 3 : ℝ) * p ^ 2 := by positivity
  linarith [mul_pos hp2_pos hpos]

/-- Strict inequality `W_sum(p)² (1 - p) < 1 / (4 p²)` on `(0, 1/2)`. -/
theorem W_sum_sq_mul_one_sub_lt {p : ℝ} (hp : 0 < p) (hp2 : p < 1 / 2)
    (L : ℕ) (hL_le : (L : ℝ) ≤ 1 / (2 * p)) (hL_lt : 1 / (2 * p) < (L : ℝ) + 1) :
    (W_sum p L) ^ 2 * (1 - p) < 1 / (4 * p ^ 2) := by
  have hW_pos : 0 ≤ W_sum p L := by
    unfold W_sum
    have hsum : 0 ≤ ∑ k ∈ Finset.Icc 1 L, (1 - 2 * (k : ℝ) * p) := by
      refine Finset.sum_nonneg fun k hk => ?_
      have hkL : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hk_le : (k : ℝ) ≤ 1 / (2 * p) := hkL.trans hL_le
      have hmul : 2 * (k : ℝ) * p ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hk_le (show 0 ≤ 2 * p by positivity)
        have hsimp : 1 / (2 * p) * (2 * p) = 1 := by field_simp [ne_of_gt hp]
        linarith
      linarith
    linarith
  have hW_le := W_sum_le hp L hL_le hL_lt
  have h1p : 0 < 1 - p := by linarith
  have hkey : (1 + p ^ 2) ^ 2 * (1 - p) < 1 := by
    have : 1 - (1 + p ^ 2) ^ 2 * (1 - p) = p * ((1 - p) ^ 2 + p ^ 2 * (1 - p) + p ^ 4) := by ring
    have hpos : 0 < p * ((1 - p) ^ 2 + p ^ 2 * (1 - p) + p ^ 4) := by positivity
    linarith
  have hsq : (W_sum p L) ^ 2 ≤ (1 / (2 * p) + p / 2) ^ 2 := by nlinarith
  have heq : (1 / (2 * p) + p / 2) ^ 2 * (1 - p) =
      ((1 + p ^ 2) ^ 2 * (1 - p)) / (4 * p ^ 2) := by
    field_simp [ne_of_gt hp]; ring
  calc (W_sum p L) ^ 2 * (1 - p)
      ≤ (1 / (2 * p) + p / 2) ^ 2 * (1 - p) := by nlinarith
    _ = ((1 + p ^ 2) ^ 2 * (1 - p)) / (4 * p ^ 2) := heq
    _ < 1 / (4 * p ^ 2) := by
        exact div_lt_div_of_pos_right hkey (by positivity)

/-- Explicit low-SNR scalar optimization bound (Theorem 2, eq. (8)):
for `0 < s ≤ 1/16`, `0 < p < 2s`, and `S₂ > 1/(3p)`,
`2 p s² + 4 s⁴ (S₂ - p)² / (S₂ + 2 s² / (3 p²)) ≥ 4 √(2/3) s³ - 4 s⁴ - 96 √(2/3) s⁵`. -/
theorem low_snr_explicit_scalar {s p S2 : ℝ} (hs : 0 < s) (hs16 : s ≤ 1 / 16)
    (hp : 0 < p) (hp2s : p < 2 * s) (hS2 : 1 / (3 * p) < S2) :
    4 * Real.sqrt (2 / 3) * s ^ 3 - 4 * s ^ 4 - 96 * Real.sqrt (2 / 3) * s ^ 5 ≤
      2 * p * s ^ 2 + 4 * s ^ 4 * (S2 - p) ^ 2 / (S2 + 2 * s ^ 2 / (3 * p ^ 2)) := by
  have hS2_pos : 0 < S2 := lt_trans (by positivity) hS2
  have h1 : S2 ^ 2 * (1 - 24 * s ^ 2) ≤ (S2 - p) ^ 2 := by
    have h6p : 2 * p / S2 < 6 * p ^ 2 := by
      have hmul : 2 * p < 6 * p ^ 2 * S2 := by
        have := mul_lt_mul_of_pos_left hS2 (show 0 < 6 * p ^ 2 by positivity)
        have hsimp : 6 * p ^ 2 * (1 / (3 * p)) = 2 * p := by field_simp [ne_of_gt hp]; ring
        linarith
      rwa [div_lt_iff₀ hS2_pos]
    have h24 : 6 * p ^ 2 < 24 * s ^ 2 := by nlinarith
    have hsq : (S2 - p) ^ 2 = S2 ^ 2 * (1 - 2 * p / S2) + p ^ 2 := by
      field_simp [ne_of_gt hS2_pos]; ring
    nlinarith [sq_nonneg S2, sq_nonneg p]
  have h2 : 1 / (3 * (p + 2 * s ^ 2)) < S2 ^ 2 / (S2 + 2 * s ^ 2 / (3 * p ^ 2)) := by
    have hden_pos : 0 < S2 + 2 * s ^ 2 / (3 * p ^ 2) := by positivity
    rw [div_lt_div_iff₀ (by positivity) hden_pos]
    have h3pS : 1 < 3 * p * S2 := by
      have := mul_lt_mul_of_pos_left hS2 (show 0 < 3 * p by positivity)
      have hsimp : 3 * p * (1 / (3 * p)) = 1 := by field_simp [ne_of_gt hp]
      linarith
    have hkey : S2 + 2 * s ^ 2 / (3 * p ^ 2) < 3 * (p + 2 * s ^ 2) * S2 ^ 2 := by
      have hA : S2 < 3 * p * S2 ^ 2 := by nlinarith
      have hB : 2 * s ^ 2 / (3 * p ^ 2) < 6 * s ^ 2 * S2 ^ 2 := by
        have hsq : 1 / (9 * p ^ 2) < S2 ^ 2 := by
          have : (1 / (3 * p)) ^ 2 < S2 ^ 2 := by nlinarith [show (0 : ℝ) < 1 / (3 * p) by positivity]
          calc 1 / (9 * p ^ 2) = (1 / (3 * p)) ^ 2 := by ring
            _ < S2 ^ 2 := this
        have := mul_lt_mul_of_pos_left hsq (show 0 < 6 * s ^ 2 by positivity)
        have hsimp : 6 * s ^ 2 * (1 / (9 * p ^ 2)) = 2 * s ^ 2 / (3 * p ^ 2) := by
          field_simp [ne_of_gt hp]; ring
        linarith
      linarith
    linarith
  have h1_24 : 0 < 1 - 24 * s ^ 2 := by nlinarith
  have hstep1 : 2 * p * s ^ 2 + 4 * s ^ 4 * (1 - 24 * s ^ 2) / (3 * (p + 2 * s ^ 2)) ≤
      2 * p * s ^ 2 + 4 * s ^ 4 * (S2 - p) ^ 2 / (S2 + 2 * s ^ 2 / (3 * p ^ 2)) := by
    have hden_pos : 0 < S2 + 2 * s ^ 2 / (3 * p ^ 2) := by positivity
    have hfrac : (1 - 24 * s ^ 2) / (3 * (p + 2 * s ^ 2)) ≤
        (S2 - p) ^ 2 / (S2 + 2 * s ^ 2 / (3 * p ^ 2)) := by
      calc (1 - 24 * s ^ 2) / (3 * (p + 2 * s ^ 2))
          = (1 - 24 * s ^ 2) * (1 / (3 * (p + 2 * s ^ 2))) := by ring
        _ ≤ (1 - 24 * s ^ 2) * (S2 ^ 2 / (S2 + 2 * s ^ 2 / (3 * p ^ 2))) :=
            mul_le_mul_of_nonneg_left (le_of_lt h2) (le_of_lt h1_24)
        _ = (S2 ^ 2 * (1 - 24 * s ^ 2)) / (S2 + 2 * s ^ 2 / (3 * p ^ 2)) := by ring
        _ ≤ (S2 - p) ^ 2 / (S2 + 2 * s ^ 2 / (3 * p ^ 2)) :=
            div_le_div_of_nonneg_right h1 (le_of_lt hden_pos)
    have hmul := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ 4 * s ^ 4 by positivity)
    rw [← mul_div_assoc, ← mul_div_assoc] at hmul
    linarith
  -- AM-GM on q = p + 2 s²
  set q := p + 2 * s ^ 2
  have hq : 0 < q := by positivity
  have hamgm : 4 * Real.sqrt (2 / 3) * s ^ 3 ≤ 2 * q * s ^ 2 + 4 * s ^ 4 / (3 * q) := by
    have hsq_nonneg : 0 ≤ (Real.sqrt (2 * q * s ^ 2) - Real.sqrt (4 * s ^ 4 / (3 * q))) ^ 2 :=
      sq_nonneg _
    have hprod : Real.sqrt (2 * q * s ^ 2) * Real.sqrt (4 * s ^ 4 / (3 * q)) =
        2 * Real.sqrt (2 / 3) * s ^ 3 := by
      rw [← Real.sqrt_mul (by positivity)]
      have hsimp : 2 * q * s ^ 2 * (4 * s ^ 4 / (3 * q)) = (2 / 3) * (2 * s ^ 3) ^ 2 := by
        field_simp [ne_of_gt hq]; ring
      rw [hsimp, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      ring
    have ha : (Real.sqrt (2 * q * s ^ 2)) ^ 2 = 2 * q * s ^ 2 := Real.sq_sqrt (by positivity)
    have hb : (Real.sqrt (4 * s ^ 4 / (3 * q))) ^ 2 = 4 * s ^ 4 / (3 * q) := Real.sq_sqrt (by positivity)
    nlinarith
  have hid : 2 * p * s ^ 2 + 4 * s ^ 4 * (1 - 24 * s ^ 2) / (3 * q) =
      (1 - 24 * s ^ 2) * (2 * q * s ^ 2 + 4 * s ^ 4 / (3 * q)) +
        48 * p * s ^ 4 - 4 * (1 - 24 * s ^ 2) * s ^ 4 := by
    have : q = p + 2 * s ^ 2 := rfl
    rw [this]; field_simp [ne_of_gt hq]; ring
  have hstep2 : 4 * Real.sqrt (2 / 3) * s ^ 3 - 4 * s ^ 4 - 96 * Real.sqrt (2 / 3) * s ^ 5 ≤
      2 * p * s ^ 2 + 4 * s ^ 4 * (1 - 24 * s ^ 2) / (3 * q) := by
    rw [hid]
    have hmul := mul_le_mul_of_nonneg_left hamgm (le_of_lt h1_24)
    have hpos_extra : 0 ≤ 48 * p * s ^ 4 + 96 * s ^ 6 := by positivity
    linarith
  exact hstep2.trans hstep1

/-- Small-`p` exclusion for Theorem 3(1): if `0 < s ≤ 1/16` and `0 < p < s/10`,
then `2 p s² + 4 s⁴ (1 - 24 s²) / (3 (p + 2 s²)) > 4 s³`. -/
theorem low_snr_small_p_gt_four_s3 {s p : ℝ} (hs : 0 < s) (hs16 : s ≤ 1 / 16)
    (hp : 0 < p) (hps : p < s / 10) :
    4 * s ^ 3 < 2 * p * s ^ 2 + 4 * s ^ 4 * (1 - 24 * s ^ 2) / (3 * (p + 2 * s ^ 2)) := by
  have hden : p + 2 * s ^ 2 ≤ (9 / 40 : ℝ) * s := by nlinarith
  have hnum : (1 - 24 * s ^ 2) ≥ 232 / 256 := by nlinarith
  have hfrac : 4 * s ^ 3 < 4 * s ^ 4 * (1 - 24 * s ^ 2) / (3 * (p + 2 * s ^ 2)) := by
    rw [lt_div_iff₀ (by positivity)]
    have h1 : 4 * s ^ 3 * (3 * (p + 2 * s ^ 2)) ≤ (27 / 10 : ℝ) * s ^ 4 := by
      nlinarith [show 0 ≤ s ^ 3 by positivity]
    have h2 : (27 / 10 : ℝ) * s ^ 4 < 4 * s ^ 4 * (232 / 256 : ℝ) := by
      have : (0 : ℝ) < s ^ 4 := by positivity
      nlinarith
    have h3 : 4 * s ^ 4 * (232 / 256 : ℝ) ≤ 4 * s ^ 4 * (1 - 24 * s ^ 2) := by
      nlinarith [show (0 : ℝ) < s ^ 4 by positivity]
    linarith
  have : 0 < 2 * p * s ^ 2 := by positivity
  linarith

/-! ### 4. Explicit Order-1 Szegő Bound (Proposition 1) -/

private lemma prop1_alg_id {ε s : ℝ} (hden : ε + 2 * s ^ 2 * (2 - ε) ≠ 0) :
    ((2 - ε) / 4) * ((2 * (s ^ 2 * (2 - ε)) - 2 * (s ^ 2 * (2 - ε)) ^ 2 / (ε + 2 * (s ^ 2 * (2 - ε)))) + 2 * s ^ 2 * ε) =
      2 * s ^ 2 - s ^ 2 * ε - s ^ 4 * (2 - ε) ^ 3 / (2 * (ε + 2 * s ^ 2 * (2 - ε))) := by
  have hden' : ε + 2 * (s ^ 2 * (2 - ε)) = ε + 2 * s ^ 2 * (2 - ε) := by ring
  rw [hden']
  field_simp [hden]
  ring

private lemma prop1_eps_bound {ε s : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (hs : 0 < s) (hs6 : s ≤ 1 / 6) :
    2 * s ^ 2 - s ^ 2 * ε - s ^ 4 * (2 - ε) ^ 3 / (2 * (ε + 2 * s ^ 2 * (2 - ε))) ≤
      2 * s ^ 2 - 4 * s ^ 3 + 28 * s ^ 4 := by
  have h2ε : 0 < 2 - ε := by linarith
  by_cases hε4s : 4 * s ≤ ε
  · have hpos_term : 0 ≤ s ^ 4 * (2 - ε) ^ 3 / (2 * (ε + 2 * s ^ 2 * (2 - ε))) := by positivity
    have h4s3 : 4 * s ^ 3 ≤ s ^ 2 * ε := by nlinarith
    have h28 : 0 ≤ 28 * s ^ 4 := by positivity
    linarith
  · push Not at hε4s
    have hcube : 8 * (1 - 6 * s) ≤ (2 - ε) ^ 3 := by
      have h2ε_ge : 2 * (1 - 2 * s) ≤ 2 - ε := by linarith
      have h1_2s : 0 ≤ 1 - 2 * s := by linarith
      have hpow : (2 * (1 - 2 * s)) ^ 3 ≤ (2 - ε) ^ 3 :=
        pow_le_pow_left₀ (by linarith) h2ε_ge 3
      have hbern : 1 - 6 * s ≤ (1 - 2 * s) ^ 3 := by
        have : (1 - 2 * s) ^ 3 - (1 - 6 * s) = 4 * s ^ 2 * (3 - 2 * s) := by ring
        nlinarith [sq_nonneg s]
      linarith
    let z := ε + 4 * s ^ 2
    have hz_pos : 0 < z := by positivity
    have hden_le : ε + 2 * s ^ 2 * (2 - ε) ≤ z := by simp only [z]; nlinarith
    have h1_6s : 0 ≤ 1 - 6 * s := by linarith
    have hfrac_ge : 4 * s ^ 4 * (1 - 6 * s) / z ≤
        s ^ 4 * (2 - ε) ^ 3 / (2 * (ε + 2 * s ^ 2 * (2 - ε))) := by
      calc 4 * s ^ 4 * (1 - 6 * s) / z
          = s ^ 4 * (8 * (1 - 6 * s)) / (2 * z) := by field_simp [ne_of_gt hz_pos]; ring
        _ ≤ s ^ 4 * (2 - ε) ^ 3 / (2 * z) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcube (by positivity)) (by positivity)
        _ ≤ s ^ 4 * (2 - ε) ^ 3 / (2 * (ε + 2 * s ^ 2 * (2 - ε))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hamgm : 4 * s ^ 3 * Real.sqrt (1 - 6 * s) ≤ s ^ 2 * z + 4 * s ^ 4 * (1 - 6 * s) / z := by
      have hsq := sq_nonneg (Real.sqrt (s ^ 2 * z) - Real.sqrt (4 * s ^ 4 * (1 - 6 * s) / z))
      have hprod : Real.sqrt (s ^ 2 * z) * Real.sqrt (4 * s ^ 4 * (1 - 6 * s) / z) =
          2 * s ^ 3 * Real.sqrt (1 - 6 * s) := by
        rw [← Real.sqrt_mul (by positivity)]
        have hsimp : s ^ 2 * z * (4 * s ^ 4 * (1 - 6 * s) / z) = (2 * s ^ 3) ^ 2 * (1 - 6 * s) := by
          field_simp [ne_of_gt hz_pos]; ring
        rw [hsimp, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have ha : (Real.sqrt (s ^ 2 * z)) ^ 2 = s ^ 2 * z := Real.sq_sqrt (by positivity)
      have hb : (Real.sqrt (4 * s ^ 4 * (1 - 6 * s) / z)) ^ 2 = 4 * s ^ 4 * (1 - 6 * s) / z :=
        Real.sq_sqrt (by positivity)
      nlinarith
    have hsqrt_ge : 1 - 6 * s ≤ Real.sqrt (1 - 6 * s) := by
      have hsq : (1 - 6 * s) ^ 2 ≤ 1 - 6 * s := by nlinarith
      calc 1 - 6 * s = Real.sqrt ((1 - 6 * s) ^ 2) := (Real.sqrt_sq h1_6s).symm
        _ ≤ Real.sqrt (1 - 6 * s) := Real.sqrt_le_sqrt hsq
    have hεz : s ^ 2 * ε = s ^ 2 * z - 4 * s ^ 4 := by simp only [z]; ring
    nlinarith [show 0 < 4 * s ^ 3 by positivity]

/-- Algebraic core of Proposition 1: for every `λ ∈ (-1, 1)` and `0 < s ≤ 1/6`,
`G_szego λ s ≤ 2 s² - 4 s³ + 28 s⁴`. -/
theorem prop1_G_szego_le {lam s : ℝ} (hlam1 : -1 < lam) (hlam2 : lam < 1)
    (hs : 0 < s) (hs6 : s ≤ 1 / 6) :
    G_szego lam s ≤ 2 * s ^ 2 - 4 * s ^ 3 + 28 * s ^ 4 := by
  unfold G_szego
  set a := 1 + lam ^ 2 + 2 * s ^ 2 * (1 - lam ^ 2)
  set b := 2 * lam + 2 * s ^ 2 * (1 - lam ^ 2)
  set ε := 1 + lam
  have hε0 : 0 < ε := by linarith
  have hε2 : ε < 2 := by linarith
  have h2ε : 0 < 2 - ε := by linarith
  set c := s ^ 2 * (2 - ε)
  have hc0 : 0 < c := by positivity
  set T := Real.sqrt (ε ^ 2 + 4 * c * ε)
  have hT_sq : T ^ 2 = ε ^ 2 + 4 * c * ε := Real.sq_sqrt (by positivity)
  have hT_pos : 0 < T := Real.sqrt_pos.mpr (by positivity)
  have hab_sq : a ^ 2 - b ^ 2 = ((2 - ε) * T) ^ 2 := by
    rw [mul_pow, hT_sq]
    simp only [a, b, ε, c]
    ring
  have hsqrt_ab : Real.sqrt (a ^ 2 - b ^ 2) = (2 - ε) * T := by
    rw [hab_sq, Real.sqrt_sq (by positivity)]
  set w := (a + Real.sqrt (a ^ 2 - b ^ 2)) / 2
  have hw_sub : w - 1 = ((2 - ε) / 2) * ((T - ε) + 2 * s ^ 2 * ε) := by
    simp only [w, hsqrt_ab, a, ε]
    ring
  have hT_ge_ε : ε < T := by
    have : ε ^ 2 < T ^ 2 := by rw [hT_sq]; nlinarith
    nlinarith
  have hw_pos : 0 < w := by nlinarith [hw_sub]
  have hlog : (1 / 2 : ℝ) * Real.log w ≤ (1 / 2 : ℝ) * (w - 1) := by
    linarith [Real.log_le_sub_one_of_pos hw_pos]
  -- Bound T - ε ≤ 2 c - 2 c² / (ε + 2 c)
  have hT_le : T ≤ ε + 2 * c := by
    have : T ^ 2 ≤ (ε + 2 * c) ^ 2 := by rw [hT_sq]; nlinarith
    nlinarith
  have hT_sub_ge : 2 * c * ε / (ε + c) ≤ T - ε := by
    have hmul : (T - ε) * (T + ε) = 4 * c * ε := by nlinarith [hT_sq]
    have hsum_le : T + ε ≤ 2 * (ε + c) := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hT_add_ge : 2 * ε * (ε + 2 * c) / (ε + c) ≤ T + ε := by
    have : 2 * ε * (ε + 2 * c) / (ε + c) = 2 * ε + 2 * c * ε / (ε + c) := by
      field_simp [show (ε + c : ℝ) ≠ 0 by positivity]; ring
    linarith
  have hT_sub_le : T - ε ≤ 2 * c - 2 * c ^ 2 / (ε + 2 * c) := by
    have hmul : (T - ε) * (T + ε) = 4 * c * ε := by nlinarith [hT_sq]
    have hrhs : 2 * c - 2 * c ^ 2 / (ε + 2 * c) = 2 * c * (ε + c) / (ε + 2 * c) := by
      field_simp [show (ε + 2 * c : ℝ) ≠ 0 by positivity]; ring
    rw [hrhs]
    have hprod : (2 * c * (ε + c) / (ε + 2 * c)) * (2 * ε * (ε + 2 * c) / (ε + c)) = 4 * c * ε := by
      field_simp [show (ε + c : ℝ) ≠ 0 by positivity, show (ε + 2 * c : ℝ) ≠ 0 by positivity]
      ring
    have h1 : (T - ε) * (2 * ε * (ε + 2 * c) / (ε + c)) ≤ (T - ε) * (T + ε) :=
      mul_le_mul_of_nonneg_left hT_add_ge (by linarith)
    rw [hmul, ← hprod] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hG_bound : (1 / 2 : ℝ) * (w - 1) ≤
      2 * s ^ 2 - s ^ 2 * ε - s ^ 4 * (2 - ε) ^ 3 / (2 * (ε + 2 * s ^ 2 * (2 - ε))) := by
    rw [hw_sub]
    have hstep : ((2 - ε) / 4) * ((T - ε) + 2 * s ^ 2 * ε) ≤
        ((2 - ε) / 4) * ((2 * c - 2 * c ^ 2 / (ε + 2 * c)) + 2 * s ^ 2 * ε) := by
      nlinarith
    have hid : ((2 - ε) / 4) * ((2 * c - 2 * c ^ 2 / (ε + 2 * c)) + 2 * s ^ 2 * ε) =
        2 * s ^ 2 - s ^ 2 * ε - s ^ 4 * (2 - ε) ^ 3 / (2 * (ε + 2 * s ^ 2 * (2 - ε))) :=
      prop1_alg_id (by positivity)
    calc (1 / 2 : ℝ) * ((2 - ε) / 2 * (T - ε + 2 * s ^ 2 * ε))
        = ((2 - ε) / 4) * ((T - ε) + 2 * s ^ 2 * ε) := by ring
      _ ≤ ((2 - ε) / 4) * ((2 * c - 2 * c ^ 2 / (ε + 2 * c)) + 2 * s ^ 2 * ε) := hstep
      _ = 2 * s ^ 2 - s ^ 2 * ε - s ^ 4 * (2 - ε) ^ 3 / (2 * (ε + 2 * s ^ 2 * (2 - ε))) := hid
  exact hlog.trans (hG_bound.trans (prop1_eps_bound hε0 hε2 hs hs6))

/-! ### 5. Outward-Rounded Numerical Constants (Theorems 3 & 6) -/

/-- Outward-rounded critical-scale constant `√(3/8) > 0.6123` (Theorem 3(2)). -/
theorem sqrt_three_eighths_gt : (0.6123 : ℝ) < Real.sqrt (3 / 8) := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.6123)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Outward-rounded high-SNR Markov-order constant `1 / (3 log 2) > 0.4808` (Theorem 6(2)). -/
theorem inv_three_log_two_gt : (0.4808 : ℝ) < 1 / (3 * Real.log 2) := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-! ### 6. Calculus of the Exponential Remainder Class `calE a` -/

lemma calE_of_le {a : ℝ} {f g : ℝ → ℝ} (hg : calE a g)
    (hfg : ∀ᶠ t in atTop, |f t| ≤ |g t|) : calE a f := by
  rcases hg with ⟨C, d, T0, hC, h⟩
  rw [Filter.eventually_atTop] at hfg
  rcases hfg with ⟨T1, h1⟩
  refine ⟨C, d, max T0 T1, hC, fun t ht => ?_⟩
  exact (h1 t (le_trans (le_max_right _ _) ht)).trans (h t (le_trans (le_max_left _ _) ht))

lemma calE_mono {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : calE b f) : calE a f := by
  rcases hf with ⟨C, d, T0, hC, h⟩
  refine ⟨C, d, max T0 0, hC, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
  have hexp : Real.exp (-b * t) ≤ Real.exp (-a * t) := Real.exp_le_exp.mpr (by nlinarith)
  calc |f t| ≤ C * (1 + t) ^ d * Real.exp (-b * t) := h t (le_trans (le_max_left _ _) ht)
    _ ≤ C * (1 + t) ^ d * Real.exp (-a * t) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

lemma calE_add {a : ℝ} {f g : ℝ → ℝ} (hf : calE a f) (hg : calE a g) :
    calE a (fun t => f t + g t) := by
  rcases hf with ⟨C1, d1, T1, hC1, h1⟩
  rcases hg with ⟨C2, d2, T2, hC2, h2⟩
  refine ⟨C1 + C2, max d1 d2, max (max T1 T2) 0, by linarith, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
  have h1t : (1 : ℝ) ≤ 1 + t := by linarith
  have hp1 : (1 + t) ^ d1 ≤ (1 + t) ^ max d1 d2 := pow_le_pow_right₀ h1t (le_max_left _ _)
  have hp2 : (1 + t) ^ d2 ≤ (1 + t) ^ max d1 d2 := pow_le_pow_right₀ h1t (le_max_right _ _)
  have hf' := h1 t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht)
  have hg' := h2 t (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht)
  have hexp : 0 ≤ Real.exp (-a * t) := (Real.exp_pos _).le
  calc |f t + g t| ≤ |f t| + |g t| := abs_add_le _ _
    _ ≤ C1 * (1 + t) ^ d1 * Real.exp (-a * t) + C2 * (1 + t) ^ d2 * Real.exp (-a * t) := add_le_add hf' hg'
    _ ≤ C1 * (1 + t) ^ max d1 d2 * Real.exp (-a * t) + C2 * (1 + t) ^ max d1 d2 * Real.exp (-a * t) := by
        gcongr
    _ = (C1 + C2) * (1 + t) ^ max d1 d2 * Real.exp (-a * t) := by ring

lemma calE_mul {a b : ℝ} {f g : ℝ → ℝ} (hf : calE a f) (hg : calE b g) :
    calE (a + b) (fun t => f t * g t) := by
  rcases hf with ⟨C1, d1, T1, hC1, h1⟩
  rcases hg with ⟨C2, d2, T2, hC2, h2⟩
  refine ⟨C1 * C2, d1 + d2, max T1 T2, mul_pos hC1 hC2, fun t ht => ?_⟩
  have hf' := h1 t (le_trans (le_max_left _ _) ht)
  have hg' := h2 t (le_trans (le_max_right _ _) ht)
  rw [abs_mul]
  calc |f t| * |g t|
      ≤ (C1 * (1 + t) ^ d1 * Real.exp (-a * t)) * (C2 * (1 + t) ^ d2 * Real.exp (-b * t)) :=
        mul_le_mul hf' hg' (abs_nonneg _) (le_trans (abs_nonneg _) hf')
    _ = (C1 * C2) * (1 + t) ^ (d1 + d2) * Real.exp (-(a + b) * t) := by
        rw [pow_add]
        have hexp : Real.exp (-a * t) * Real.exp (-b * t) = Real.exp (-(a + b) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc C1 * (1 + t) ^ d1 * Real.exp (-a * t) * (C2 * (1 + t) ^ d2 * Real.exp (-b * t))
            = (C1 * C2) * ((1 + t) ^ d1 * (1 + t) ^ d2) * (Real.exp (-a * t) * Real.exp (-b * t)) := by ring
          _ = (C1 * C2) * ((1 + t) ^ d1 * (1 + t) ^ d2) * Real.exp (-(a + b) * t) := by rw [hexp]

lemma calE_neg {a : ℝ} {f : ℝ → ℝ} (hf : calE a f) : calE a (fun t => -f t) := by
  rcases hf with ⟨C, d, T0, hC, h⟩
  exact ⟨C, d, T0, hC, fun t ht => by simpa [abs_neg] using h t ht⟩

lemma calE_sub {a : ℝ} {f g : ℝ → ℝ} (hf : calE a f) (hg : calE a g) :
    calE a (fun t => f t - g t) := by
  simpa [sub_eq_add_neg] using calE_add hf (calE_neg hg)

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
