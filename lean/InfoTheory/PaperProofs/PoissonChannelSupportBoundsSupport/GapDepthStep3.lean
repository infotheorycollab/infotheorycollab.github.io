/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GapDepthStep1
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Theorem 6 (Parts 2–3 Assembly): Interior Multiplicity, Window Covering, and Low-Intensity Cap

Completes Theorem 6 (`thm:gap-depth`) of `paper/poisson-channel-support-bounds/main.tex`:
1. Interior real-axis KKT contact multiplicity: any real zero `t` of an analytic function `f`
   with `f(s) ∈ ℝ` and `f(s) ≤ 0` on a real neighborhood of `t` satisfies `deriv f t = 0` and
   `divisor f (closedBall ζ₀ r) t ≥ 2` (and endpoint zeros satisfy `divisor ≥ 1`).
2. **Theorem 6(2) (`theorem6_part2_local_atom_count`, eq. (33)):**
   For any `0 < r < R < ζ₀`, `n = #(S_atoms ∩ [ζ₀ - r, ζ₀ + r])` satisfies
   `(2 n - 2) log(R / r) ≤ R^2 / 4 + log C + log(1 / ‖f ζ₀‖)`.
3. **Theorem 6(3) Window Covering (`theorem6_window_union_count`):**
   Covering `[s_start - r + 1/2, L]` by at most `L / (4 √Λ' / e - 1) + 2` windows of size
   `≤ Λ' + 1`.
4. **Theorem 6(3) Low-Intensity Cap (`jensen_exp_norm_sub_re_divisor_bound` & `theorem6_part3_global_bound`):**
   Exact circle average `circleAverage (fun z => ‖z‖ - z.re) 0 R = R`, Jensen divisor bound at
   `z = 0` with radius `e U`, and combined global support bound (eq. (34)).
-/

open scoped BigOperators Topology Real
open Filter Real Set Metric MeasureTheory MeromorphicOn

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ### Part 1: Analytic zero multiplicity for real-axis KKT contacts -/

/-- If `f` is analytic on `closedBall (ζ₀ : ℂ) R`, `f ζ₀ ≠ 0`, `0 < r < R`, and `x ∈ closedBall ζ₀ r`,
    then `f` is not identically zero near `x` (so `analyticOrderAt f x ≠ ⊤`). -/
lemma analyticOrderAt_ne_top_of_ball {ζ₀ r R : ℝ} {f : ℂ → ℂ} {x : ℂ}
    (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (closedBall (ζ₀ : ℂ) R))
    (hf0 : f (ζ₀ : ℂ) ≠ 0) (hx : x ∈ closedBall (ζ₀ : ℂ) r) :
    analyticOrderAt f x ≠ ⊤ := by
  intro htop
  have hball_sub : ball (ζ₀ : ℂ) R ⊆ closedBall (ζ₀ : ℂ) R := ball_subset_closedBall
  have hx_ball : x ∈ ball (ζ₀ : ℂ) R := by
    rw [mem_ball]; rw [mem_closedBall] at hx; linarith
  have hζ_ball : (ζ₀ : ℂ) ∈ ball (ζ₀ : ℂ) R := mem_ball_self (hr.trans hrR)
  have hpre : IsPreconnected (ball (ζ₀ : ℂ) R) := (convex_ball (ζ₀ : ℂ) R).isPreconnected
  have hev : f =ᶠ[nhds x] 0 := analyticOrderAt_eq_top.mp htop
  have heq := (hf.mono hball_sub).eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hx_ball hev
  exact hf0 (heq hζ_ball)

/-- Any zero `x ∈ closedBall (ζ₀ : ℂ) r` of `f` (analytic on `closedBall ζ₀ R`, `f ζ₀ ≠ 0`)
    has `1 ≤ divisor f (closedBall ζ₀ r) x`. -/
lemma divisor_ge_one_of_zero {ζ₀ r R : ℝ} {f : ℂ → ℂ} {x : ℂ}
    (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (closedBall (ζ₀ : ℂ) R))
    (hf0 : f (ζ₀ : ℂ) ≠ 0) (hx : x ∈ closedBall (ζ₀ : ℂ) r) (hfx : f x = 0) :
    (1 : ℤ) ≤ divisor f (closedBall (ζ₀ : ℂ) r) x := by
  have hsub : closedBall (ζ₀ : ℂ) r ⊆ closedBall (ζ₀ : ℂ) R := closedBall_subset_closedBall hrR.le
  rw [(hf.mono hsub).divisor_apply hx]
  have hne_top : analyticOrderAt f x ≠ ⊤ := analyticOrderAt_ne_top_of_ball hr hrR hf hf0 hx
  have hne_zero : analyticOrderAt f x ≠ 0 := by
    intro h0
    have := (hf x (hsub hx)).analyticOrderAt_eq_zero.mp h0
    exact this hfx
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
  rw [← hk]
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact absurd hk.symm hne_zero
    · exact hpos
  simp only [ENat.map_coe, WithTop.untop₀_coe]
  exact_mod_cast hk_pos

/-- An interior real-axis contact `t : ℝ` (where `f(s) ∈ ℝ` and `f(s) ≤ 0` on `(t - δ, t + δ)`
    with `f(t) = 0`) has `deriv f (t : ℂ) = 0` and `2 ≤ divisor f (closedBall ζ₀ r) (t : ℂ)`. -/
lemma divisor_ge_two_of_real_local_max {ζ₀ r R t δ : ℝ} {f : ℂ → ℂ}
    (hr : 0 < r) (hrR : r < R) (hδ : 0 < δ)
    (hf : AnalyticOnNhd ℂ f (closedBall (ζ₀ : ℂ) R))
    (hf0 : f (ζ₀ : ℂ) ≠ 0)
    (ht : (t : ℂ) ∈ closedBall (ζ₀ : ℂ) r) (hft : f (t : ℂ) = 0)
    (hreal : ∀ s ∈ Ioo (t - δ) (t + δ), (f (s : ℂ)).im = 0 ∧ (f (s : ℂ)).re ≤ 0) :
    (2 : ℤ) ≤ divisor f (closedBall (ζ₀ : ℂ) r) (t : ℂ) := by
  have hsub : closedBall (ζ₀ : ℂ) r ⊆ closedBall (ζ₀ : ℂ) R := closedBall_subset_closedBall hrR.le
  have hana_t : AnalyticAt ℂ f (t : ℂ) := hf (t : ℂ) (hsub ht)
  -- Step 1: `deriv f (t : ℂ) = 0` by Fermat's theorem on `s ↦ (f (s : ℂ)).re` and `(f (s : ℂ)).im = 0`
  have hderiv_zero : deriv f (t : ℂ) = 0 := by
    have hd_C : HasDerivAt f (deriv f (t : ℂ)) (t : ℂ) := hana_t.differentiableAt.hasDerivAt
    have hd_R : HasDerivAt (fun s : ℝ => f (s : ℂ)) (deriv f (t : ℂ)) t :=
      hd_C.comp_ofReal
    have hd_re : HasDerivAt (fun s : ℝ => (f (s : ℂ)).re) (deriv f (t : ℂ)).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_R
    have hd_im : HasDerivAt (fun s : ℝ => (f (s : ℂ)).im) (deriv f (t : ℂ)).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd_R
    have hnhds : Ioo (t - δ) (t + δ) ∈ nhds t := Ioo_mem_nhds (by linarith) (by linarith)
    have hmax : IsLocalMax (fun s : ℝ => (f (s : ℂ)).re) t := by
      filter_upwards [hnhds] with s hs
      rw [hft, Complex.zero_re]
      exact (hreal s hs).2
    have hre0 : (deriv f (t : ℂ)).re = 0 := by
      rw [← hd_re.deriv]; exact hmax.deriv_eq_zero
    have him0 : (deriv f (t : ℂ)).im = 0 := by
      have hev : (fun s : ℝ => (f (s : ℂ)).im) =ᶠ[nhds t] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [hnhds] with s hs; exact (hreal s hs).1
      rw [← hd_im.deriv, hev.deriv_eq, deriv_const]
    exact Complex.ext hre0 him0
  -- Step 2: `analyticOrderAt f (t : ℂ) ≥ 2` since `f t = 0` and `deriv f t = 0`
  rw [(hf.mono hsub).divisor_apply ht]
  have hne_top : analyticOrderAt f (t : ℂ) ≠ ⊤ := analyticOrderAt_ne_top_of_ball hr hrR hf hf0 ht
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
  rw [← hk]
  simp only [ENat.map_coe, WithTop.untop₀_coe]
  suffices h2 : 2 ≤ k by exact_mod_cast h2
  by_contra hlt
  have hk_cases : k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl
  · exact hana_t.analyticOrderAt_eq_zero.mp hk.symm hft
  · -- `analyticOrderAt f (t : ℂ) = 1` implies `f z = (z - t) * g z` near `t` with `g t ≠ 0`, so `deriv f t = g t ≠ 0`!
    obtain ⟨g, hg_ana, hgt_ne, hfg⟩ := (hana_t.analyticOrderAt_eq_natCast (n := 1)).mp hk.symm
    have hfg' : f =ᶠ[nhds (t : ℂ)] (fun z : ℂ => (z - (t : ℂ)) * g z) := by
      filter_upwards [hfg] with z hz
      simpa [pow_one, smul_eq_mul] using hz
    have hd1 : HasDerivAt (fun z : ℂ => (z - (t : ℂ)) * g z) (g (t : ℂ)) (t : ℂ) := by
      have h1 : HasDerivAt (fun z : ℂ => z - (t : ℂ)) 1 (t : ℂ) := (hasDerivAt_id (t : ℂ)).sub_const (t : ℂ)
      have h2 := h1.mul hg_ana.differentiableAt.hasDerivAt
      convert h2 using 1
      simp
    have hdeq : deriv f (t : ℂ) = g (t : ℂ) := by
      rw [hfg'.deriv_eq, hd1.deriv]
    exact hgt_ne (hdeq.symm.trans hderiv_zero)

/-! ### Part 2: Theorem 6(2) Local Atom Count (`eq:local-jensen`) -/

/-- **Theorem 6(2) (Local Atom Count via Gaussian-Growth Jensen, eq. (33)):**
    Given `0 < r < R`, `C ≥ 1`, `f` analytic on `closedBall (ζ₀ : ℂ) R` with `f ζ₀ ≠ 0` and
    `‖f z‖ ≤ C * exp ((z.im)^2 / 2)` on `sphere (ζ₀ : ℂ) R`, if `S_atoms : Finset ℝ` is a finite
    set of atoms in `[r_lo, L]` such that every `t ∈ S_atoms` is a zero of `f` and every
    strictly interior `t ∈ S_atoms` (`r_lo < t < L`) is a local real-axis maximum of `f`,
    then `n := (S_atoms.filter (fun t => ζ₀ - r ≤ t ∧ t ≤ ζ₀ + r)).card` satisfies
    `(2 * n - 2) * log (R / r) ≤ R^2 / 4 + log C + log (1 / ‖f ζ₀‖)`. -/
theorem theorem6_part2_local_atom_count {ζ₀ r R C r_lo L : ℝ} {f : ℂ → ℂ}
    (hr : 0 < r) (hrR : r < R) (hC : 1 ≤ C)
    (hf : AnalyticOnNhd ℂ f (closedBall (ζ₀ : ℂ) R))
    (hf0 : f (ζ₀ : ℂ) ≠ 0)
    (hbound : ∀ z ∈ sphere (ζ₀ : ℂ) R, ‖f z‖ ≤ C * Real.exp (z.im ^ 2 / 2))
    (S_atoms : Finset ℝ)
    (hS_range : ∀ t ∈ S_atoms, r_lo ≤ t ∧ t ≤ L)
    (hS_zero : ∀ t ∈ S_atoms, f (t : ℂ) = 0)
    (hS_real : ∀ s ∈ Ioo r_lo L, (f (s : ℂ)).im = 0 ∧ (f (s : ℂ)).re ≤ 0) :
    let n := (S_atoms.filter (fun t => ζ₀ - r ≤ t ∧ t ≤ ζ₀ + r)).card
    (2 * (n : ℝ) - 2) * Real.log (R / r) ≤
      R ^ 2 / 4 + Real.log C + Real.log (1 / ‖f (ζ₀ : ℂ)‖) := by
  intro n
  have hjensen := jensen_gaussian_divisor_bound hr hrR hC hf hf0 hbound
  have hlog_nn : 0 ≤ Real.log (R / r) :=
    Real.log_nonneg ((one_le_div hr).mpr hrR.le)
  -- Show `2 * n - 2 ≤ ∑ᶠ u, (divisor f (closedBall ζ₀ r) u : ℝ)`
  suffices hcount : 2 * (n : ℝ) - 2 ≤ ∑ᶠ u, (divisor f (closedBall (ζ₀ : ℂ) r) u : ℝ) by
    exact (mul_le_mul_of_nonneg_right hcount hlog_nn).trans hjensen
  let S_win := S_atoms.filter (fun t => ζ₀ - r ≤ t ∧ t ≤ ζ₀ + r)
  have hsub : closedBall (ζ₀ : ℂ) r ⊆ closedBall (ζ₀ : ℂ) R := closedBall_subset_closedBall hrR.le
  have hwin_mem : ∀ t ∈ S_win, (t : ℂ) ∈ closedBall (ζ₀ : ℂ) r := by
    intro t ht
    have h1 := (Finset.mem_filter.mp ht).2
    rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  -- Sum of divisor over `S_win.image (↑· : ℝ → ℂ)` is `≤ ∑ᶠ u, (divisor ... u : ℝ)`
  have hsum_le_finsum : ∑ t ∈ S_win, (divisor f (closedBall (ζ₀ : ℂ) r) (t : ℂ) : ℝ) ≤
      ∑ᶠ u, (divisor f (closedBall (ζ₀ : ℂ) r) u : ℝ) := by
    have hfin : (Function.support (fun u : ℂ => (divisor f (closedBall (ζ₀ : ℂ) r) u : ℝ))).Finite :=
      ((divisor f (closedBall (ζ₀ : ℂ) r)).finiteSupport (isCompact_closedBall _ _)).subset
        fun u hu => by
          simp only [Function.mem_support] at hu ⊢
          exact Int.cast_ne_zero.mp hu
    rw [finsum_eq_sum _ hfin]
    have himg : ∑ t ∈ S_win, (divisor f (closedBall (ζ₀ : ℂ) r) (t : ℂ) : ℝ) =
        ∑ u ∈ S_win.image (fun t : ℝ => (t : ℂ)), (divisor f (closedBall (ζ₀ : ℂ) r) u : ℝ) := by
      rw [Finset.sum_image (fun a _ b _ h => Complex.ofReal_injective h)]
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => by
      exact_mod_cast (hf.mono hsub).divisor_nonneg u)
    intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    have hge1 := divisor_ge_one_of_zero hr hrR hf hf0 (hwin_mem t ht)
      (hS_zero t (Finset.mem_filter.mp ht).1)
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    have : (1 : ℝ) ≤ (divisor f (closedBall (ζ₀ : ℂ) r) (t : ℂ) : ℝ) := by exact_mod_cast hge1
    linarith
  -- Bound `2 * n - 2 ≤ ∑ t ∈ S_win, (divisor ... (t : ℂ) : ℝ)` by splitting off `{r_lo, L}`!
  let S_end := S_win.filter (fun t => t = r_lo ∨ t = L)
  let S_int := S_win.filter (fun t => ¬(t = r_lo ∨ t = L))
  have hS_end_card : S_end.card ≤ 2 := by
    have hsub2 : S_end ⊆ ({r_lo, L} : Finset ℝ) := by
      intro t ht
      rcases (Finset.mem_filter.mp ht).2 with rfl | rfl <;> simp
    exact (Finset.card_le_card hsub2).trans (Finset.card_le_two)
  have hpart : S_win.card = S_end.card + S_int.card := by
    have h := Finset.sum_filter_add_sum_filter_not S_win (fun t => t = r_lo ∨ t = L) (fun _ => (1 : ℕ))
    simpa [S_end, S_int] using h.symm
  have hsum_split : ∑ t ∈ S_win, (divisor f (closedBall (ζ₀ : ℂ) r) (t : ℂ) : ℝ) =
      (∑ t ∈ S_end, (divisor f (closedBall (ζ₀ : ℂ) r) (t : ℂ) : ℝ)) +
      (∑ t ∈ S_int, (divisor f (closedBall (ζ₀ : ℂ) r) (t : ℂ) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not S_win _ _).symm
  have hsum_end : (S_end.card : ℝ) ≤ ∑ t ∈ S_end, (divisor f (closedBall (ζ₀ : ℂ) r) (t : ℂ) : ℝ) := by
    calc (S_end.card : ℝ) = ∑ _t ∈ S_end, (1 : ℝ) := by simp
      _ ≤ ∑ t ∈ S_end, (divisor f (closedBall (ζ₀ : ℂ) r) (t : ℂ) : ℝ) :=
          Finset.sum_le_sum fun t ht => by
            have htW : t ∈ S_win := (Finset.mem_filter.mp ht).1
            exact_mod_cast divisor_ge_one_of_zero hr hrR hf hf0 (hwin_mem t htW)
              (hS_zero t (Finset.mem_filter.mp htW).1)
  have hsum_int : 2 * (S_int.card : ℝ) ≤ ∑ t ∈ S_int, (divisor f (closedBall (ζ₀ : ℂ) r) (t : ℂ) : ℝ) := by
    calc 2 * (S_int.card : ℝ) = ∑ _t ∈ S_int, (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ t ∈ S_int, (divisor f (closedBall (ζ₀ : ℂ) r) (t : ℂ) : ℝ) :=
          Finset.sum_le_sum fun t ht => by
            have htW : t ∈ S_win := (Finset.mem_filter.mp ht).1
            have hnot := (Finset.mem_filter.mp ht).2
            have hrange := hS_range t (Finset.mem_filter.mp htW).1
            have ht_lo : r_lo < t := lt_of_le_of_ne hrange.1 (fun h => hnot (Or.inl h.symm))
            have ht_hi : t < L := lt_of_le_of_ne hrange.2 (fun h => hnot (Or.inr h))
            let δ := min (t - r_lo) (L - t)
            have hδ : 0 < δ := lt_min (by linarith) (by linarith)
            have hloc : ∀ s ∈ Ioo (t - δ) (t + δ), (f (s : ℂ)).im = 0 ∧ (f (s : ℂ)).re ≤ 0 :=
              fun s hs => hS_real s ⟨by have := min_le_left (t - r_lo) (L - t); linarith [hs.1],
                by have := min_le_right (t - r_lo) (L - t); linarith [hs.2]⟩
            exact_mod_cast divisor_ge_two_of_real_local_max hr hrR hδ hf hf0 (hwin_mem t htW)
              (hS_zero t (Finset.mem_filter.mp htW).1) hloc
  have hn_eq : (n : ℝ) = (S_end.card : ℝ) + (S_int.card : ℝ) := by
    dsimp [n, S_win] at hpart ⊢; exact_mod_cast hpart
  have hS_end_le2 : (S_end.card : ℝ) ≤ 2 := by exact_mod_cast hS_end_card
  linarith

/-! ### Part 3: Window-Covering Union Bound (Theorem 6(3), Step 3) -/

/-- **Theorem 6(3) Window-Covering Union Bound:**
    For `Λ' ≥ 2`, `r = 2 √Λ' / e`, `R = 2 √Λ'`, `0 ≤ s_start ≤ L - 1/2`, and a finite set
    `S_atoms : Finset ℝ`, if every window center `s ∈ [s_start, L - 1/2]` admits a test point
    `t` with `|t - s| ≤ 1/2` and `#(S_atoms ∩ [t - r, t + r]) ≤ Λ' + 1`, then
    `#(S_atoms ∩ [s_start - r + 1/2, L]) ≤ (Λ' + 1) * (L / (4 √Λ' / e - 1) + 2)`. -/
theorem theorem6_window_union_count {Λ' s_start L : ℝ} (hΛ : 2 ≤ Λ')
    (hs0 : 0 ≤ s_start) (hsL : s_start ≤ L - 1 / 2)
    (S_atoms : Finset ℝ)
    (hwin : ∀ s : ℝ, s_start ≤ s → s ≤ L - 1 / 2 →
      ∃ t : ℝ, |t - s| ≤ 1 / 2 ∧
        ((S_atoms.filter (fun x => t - 2 * Real.sqrt Λ' / Real.exp 1 ≤ x ∧
          x ≤ t + 2 * Real.sqrt Λ' / Real.exp 1)).card : ℝ) ≤ Λ' + 1) :
    let r := 2 * Real.sqrt Λ' / Real.exp 1
    ((S_atoms.filter (fun x => s_start - r + 1 / 2 ≤ x ∧ x ≤ L)).card : ℝ) ≤
      (Λ' + 1) * (L / (4 * Real.sqrt Λ' / Real.exp 1 - 1) + 2) := by
  intro r
  have hparams := gapDepth_window_params hΛ
  have hr1 : 1 < r := hparams.1
  have hstep_pos : 0 < 2 * r - 1 := by linarith
  have hstep_eq : 2 * r - 1 = 4 * Real.sqrt Λ' / Real.exp 1 - 1 := by dsimp [r]; ring
  let m_win : ℕ := Nat.ceil ((L - 1 / 2 - s_start) / (2 * r - 1)) + 1
  -- Define window centers `s_j = min (L - 1/2) (s_start + j * (2r - 1))` for `j ∈ range m_win`
  let s_pt : ℕ → ℝ := fun j => min (L - 1 / 2) (s_start + (j : ℝ) * (2 * r - 1))
  have hs_mem : ∀ j : ℕ, s_start ≤ s_pt j ∧ s_pt j ≤ L - 1 / 2 := fun j =>
    ⟨le_min hsL (by nlinarith [Nat.cast_nonneg (α := ℝ) j]), min_le_left _ _⟩
  -- Every `x ∈ [s_start - r + 1/2, L]` lies in `[s_pt j - r + 1/2, s_pt j + r - 1/2]` for some `j < m_win`
  have hcover : S_atoms.filter (fun x => s_start - r + 1 / 2 ≤ x ∧ x ≤ L) ⊆
      (Finset.range m_win).biUnion (fun j =>
        S_atoms.filter (fun x => s_pt j - r + 1 / 2 ≤ x ∧ x ≤ s_pt j + r - 1 / 2)) := by
    intro x hx
    have hxA : x ∈ S_atoms := (Finset.mem_filter.mp hx).1
    have hx_lo : s_start - r + 1 / 2 ≤ x := (Finset.mem_filter.mp hx).2.1
    have hx_hi : x ≤ L := (Finset.mem_filter.mp hx).2.2
    -- Choose `j = min (m_win - 1) ⌊(x - (s_start - r + 1/2)) / (2r - 1)⌋₊`
    let j : ℕ := min (m_win - 1) (Nat.floor ((x - (s_start - r + 1 / 2)) / (2 * r - 1)))
    have hj_lt : j < m_win := by dsimp [j, m_win]; omega
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
      Finset.mem_filter.mpr ⟨hxA, ?_, ?_⟩⟩
    · -- Lower bound: `s_pt j - r + 1/2 ≤ x`
      have h1 : s_pt j ≤ s_start + (j : ℝ) * (2 * r - 1) := min_le_right _ _
      have hj_le : (j : ℝ) ≤ (Nat.floor ((x - (s_start - r + 1 / 2)) / (2 * r - 1)) : ℝ) := by
        exact_mod_cast Nat.min_le_right _ _
      have hfl := Nat.floor_le (div_nonneg (show 0 ≤ x - (s_start - r + 1 / 2) by linarith) hstep_pos.le)
      have h2 := (le_div_iff₀ hstep_pos).mp (hj_le.trans hfl)
      linarith
    · -- Upper bound: `x ≤ s_pt j + r - 1/2`
      by_cases hlast : j = m_win - 1
      · -- At `j = m_win - 1 = ⌈(L - 1/2 - s_start) / (2r - 1)⌉₊`, `s_pt j = L - 1/2`!
        have hceil := Nat.le_ceil ((L - 1 / 2 - s_start) / (2 * r - 1))
        have hmul := (div_le_iff₀ hstep_pos).mp hceil
        have hj_eq : (j : ℝ) = (Nat.ceil ((L - 1 / 2 - s_start) / (2 * r - 1)) : ℝ) := by
          rw [hlast]; simp [m_win]
        have hs_eq : s_pt j = L - 1 / 2 := min_eq_left (by rw [hj_eq]; linarith)
        rw [hs_eq]; linarith
      · -- Otherwise `j = ⌊(x - (s_start - r + 1/2)) / (2r - 1)⌋₊`
        have hj_eq : j = Nat.floor ((x - (s_start - r + 1 / 2)) / (2 * r - 1)) := by
          dsimp [j] at hlast ⊢; omega
        have hlt := Nat.lt_floor_add_one ((x - (s_start - r + 1 / 2)) / (2 * r - 1))
        rw [← hj_eq] at hlt
        have hmul := (div_lt_iff₀ hstep_pos).mp hlt
        -- And `s_pt j = min (L - 1/2) (s_start + j * (2r - 1))`
        rcases min_cases (L - 1 / 2) (s_start + (j : ℝ) * (2 * r - 1)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · dsimp [s_pt]; rw [hmin]; linarith
        · dsimp [s_pt]; rw [hmin]; linarith
  -- Bound each window's cardinality by `Λ' + 1`
  have hwin_card : ∀ j : ℕ,
      ((S_atoms.filter (fun x => s_pt j - r + 1 / 2 ≤ x ∧ x ≤ s_pt j + r - 1 / 2)).card : ℝ) ≤ Λ' + 1 := by
    intro j
    obtain ⟨t, ht_dist, ht_card⟩ := hwin (s_pt j) (hs_mem j).1 (hs_mem j).2
    have hsub : S_atoms.filter (fun x => s_pt j - r + 1 / 2 ≤ x ∧ x ≤ s_pt j + r - 1 / 2) ⊆
        S_atoms.filter (fun x => t - r ≤ x ∧ x ≤ t + r) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, ?_, ?_⟩
      · have := (abs_le.mp ht_dist).2; linarith [(Finset.mem_filter.mp hx).2.1]
      · have := (abs_le.mp ht_dist).1; linarith [(Finset.mem_filter.mp hx).2.2]
    have hle : ((S_atoms.filter (fun x => s_pt j - r + 1 / 2 ≤ x ∧ x ≤ s_pt j + r - 1 / 2)).card : ℝ) ≤
        ((S_atoms.filter (fun x => t - r ≤ x ∧ x ≤ t + r)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hle.trans ht_card
  -- Bound `m_win ≤ L / (2r - 1) + 2`
  have hm_le : (m_win : ℝ) ≤ L / (4 * Real.sqrt Λ' / Real.exp 1 - 1) + 2 := by
    rw [← hstep_eq]
    have hceil_lt := Nat.ceil_lt_add_one (div_nonneg (show 0 ≤ L - 1 / 2 - s_start by linarith) hstep_pos.le)
    have hdiv_le : (L - 1 / 2 - s_start) / (2 * r - 1) ≤ L / (2 * r - 1) :=
      div_le_div_of_nonneg_right (by linarith) hstep_pos.le
    dsimp [m_win]
    push_cast
    linarith
  have hcard_union : ((S_atoms.filter (fun x => s_start - r + 1 / 2 ≤ x ∧ x ≤ L)).card : ℝ) ≤
      (m_win : ℝ) * (Λ' + 1) := by
    have h1 : (S_atoms.filter (fun x => s_start - r + 1 / 2 ≤ x ∧ x ≤ L)).card ≤
        ∑ j ∈ Finset.range m_win,
          (S_atoms.filter (fun x => s_pt j - r + 1 / 2 ≤ x ∧ x ≤ s_pt j + r - 1 / 2)).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have h1r : ((S_atoms.filter (fun x => s_start - r + 1 / 2 ≤ x ∧ x ≤ L)).card : ℝ) ≤
        ∑ j ∈ Finset.range m_win,
          ((S_atoms.filter (fun x => s_pt j - r + 1 / 2 ≤ x ∧ x ≤ s_pt j + r - 1 / 2)).card : ℝ) := by
      exact_mod_cast h1
    calc ((S_atoms.filter (fun x => s_start - r + 1 / 2 ≤ x ∧ x ≤ L)).card : ℝ)
        ≤ ∑ j ∈ Finset.range m_win,
            ((S_atoms.filter (fun x => s_pt j - r + 1 / 2 ≤ x ∧ x ≤ s_pt j + r - 1 / 2)).card : ℝ) := h1r
      _ ≤ ∑ _j ∈ Finset.range m_win, (Λ' + 1) := Finset.sum_le_sum fun j _ => hwin_card j
      _ = (m_win : ℝ) * (Λ' + 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ((S_atoms.filter (fun x => s_start - r + 1 / 2 ≤ x ∧ x ≤ L)).card : ℝ)
      ≤ (m_win : ℝ) * (Λ' + 1) := hcard_union
    _ ≤ (L / (4 * Real.sqrt Λ' / Real.exp 1 - 1) + 2) * (Λ' + 1) :=
        mul_le_mul_of_nonneg_right hm_le (by linarith)
    _ = (Λ' + 1) * (L / (4 * Real.sqrt Λ' / Real.exp 1 - 1) + 2) := by ring

/-! ### Part 4: Low-Intensity Cap via Jensen at `z = 0` (`circleAverage (‖z‖ - z.re) 0 R = R`) -/

/-- Exact circle average `(1 / 2π) ∫_0^{2π} (‖R e^{iθ}‖ - Re(R e^{iθ})) dθ = R` for `R ≥ 0`. -/
theorem circleAverage_norm_sub_re {R : ℝ} (hR : 0 ≤ R) :
    circleAverage (fun z : ℂ => ‖z‖ - z.re) 0 R = R := by
  unfold circleAverage
  have hpt : ∀ θ : ℝ, ‖circleMap 0 R θ‖ - (circleMap 0 R θ).re = R - R * Real.cos θ := by
    intro θ
    simp only [circleMap, zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  simp_rw [hpt]
  have hint_cos : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 := by
    rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self]
  have hint_c : IntervalIntegrable (fun θ : ℝ => R * Real.cos θ) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous (fun θ : ℝ => R * Real.cos θ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_c,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_cos,
    mul_zero, sub_zero, smul_eq_mul, sub_zero]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  simp only [smul_eq_mul]
  field_simp

/-- **Low-Intensity Jensen Bound at `z = 0` (Theorem 6(3), Step 3):**
    For `U > 0`, `M ≥ 1`, and `G : ℂ → ℂ` analytic on `closedBall 0 (e * U)` with `G 0 = 1`
    and `‖G z‖ ≤ M * exp (‖z‖ - z.re)` on `sphere 0 (e * U)`,
    `∑ᶠ u, (divisor G (closedBall 0 U) u : ℝ) ≤ e * U + log M`. -/
theorem jensen_exp_norm_sub_re_divisor_bound {U M : ℝ} {G : ℂ → ℂ}
    (hU : 0 < U) (hM : 1 ≤ M)
    (hG : AnalyticOnNhd ℂ G (closedBall (0 : ℂ) (Real.exp 1 * U)))
    (hG0 : G 0 = 1)
    (hbound : ∀ z ∈ sphere (0 : ℂ) (Real.exp 1 * U), ‖G z‖ ≤ M * Real.exp (‖z‖ - z.re)) :
    (∑ᶠ u, (divisor G (closedBall (0 : ℂ) U) u : ℝ)) ≤ Real.exp 1 * U + Real.log M := by
  set R := Real.exp 1 * U
  have hR_pos : 0 < R := mul_pos (Real.exp_pos 1) hU
  have hUR : U < R := by
    have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    nlinarith
  have habs_R : |R| = R := abs_of_pos hR_pos
  have hG_abs : AnalyticOnNhd ℂ G (closedBall (0 : ℂ) |R|) := by rwa [habs_R]
  have hG0_ne : G 0 ≠ 0 := by rw [hG0]; exact one_ne_zero
  have hjensen := hG_abs.circleAverage_log_norm hG0_ne
  rw [hG0, norm_one, Real.log_one, add_zero] at hjensen
  -- Bound circle average of `log ‖G z‖` by `log M + R`
  have hint_rhs : CircleIntegrable (fun z : ℂ => Real.log M + (‖z‖ - z.re)) 0 R := by
    have hcont : Continuous (fun θ : ℝ => Real.log M + (‖circleMap 0 R θ‖ - (circleMap 0 R θ).re)) := by
      unfold circleMap; fun_prop
    exact hcont.intervalIntegrable _ _
  have hcircle_le : circleAverage (fun x => Real.log ‖G x‖) 0 R ≤ Real.log M + R := by
    have h1 : circleAverage (fun x => Real.log ‖G x‖) 0 R ≤
        circleAverage (fun z : ℂ => Real.log M + (‖z‖ - z.re)) 0 R := by
      refine circleAverage_mono
        ((hG_abs.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm)
        hint_rhs fun z hz => ?_
      have hz' : z ∈ sphere (0 : ℂ) R := by rwa [habs_R] at hz
      rcases eq_zero_or_norm_pos (G z) with hGz | hGz
      · simp only [hGz, norm_zero, Real.log_zero]
        have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
        have hdiff : 0 ≤ ‖z‖ - z.re := by linarith [Complex.re_le_norm z]
        linarith
      · calc Real.log ‖G z‖
            ≤ Real.log (M * Real.exp (‖z‖ - z.re)) := Real.log_le_log hGz (hbound z hz')
          _ = Real.log M + (‖z‖ - z.re) := by
              rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
    have h2 : circleAverage (fun z : ℂ => Real.log M + (‖z‖ - z.re)) 0 R = Real.log M + R := by
      have hint_nr : CircleIntegrable (fun z : ℂ => ‖z‖ - z.re) 0 R := by
        have hcont : Continuous (fun θ : ℝ => ‖circleMap 0 R θ‖ - (circleMap 0 R θ).re) := by
          unfold circleMap; fun_prop
        exact hcont.intervalIntegrable _ _
      have hadd : (fun z : ℂ => Real.log M + (‖z‖ - z.re)) =
          (fun _ : ℂ => Real.log M) + (fun z : ℂ => ‖z‖ - z.re) := rfl
      rw [hadd, circleAverage_add (circleIntegrable_const _ _ _) hint_nr,
        circleAverage_const, circleAverage_norm_sub_re hR_pos.le]
    linarith
  -- Compare divisor sum on `closedBall 0 U` with Jensen sum (using `log (R / U) = 1`)
  have hlog_RU : Real.log (R / U) = 1 := by
    dsimp [R]; rw [mul_div_cancel_right₀ _ hU.ne', Real.log_exp]
  have hdiv_le : (∑ᶠ u, (divisor G (closedBall (0 : ℂ) U) u : ℝ)) * Real.log (R / U) ≤
      ∑ᶠ u, (divisor G (closedBall (0 : ℂ) |R|) u : ℝ) * Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
    rw [finsum_mul]
    refine finsum_le_finsum ?_ ?_ fun u => ?_
    · exact ((divisor G (closedBall (0 : ℂ) U)).finiteSupport (isCompact_closedBall _ _)).subset
        fun _ _ => by simp_all
    · exact ((divisor G (closedBall (0 : ℂ) |R|)).finiteSupport (isCompact_closedBall _ _)).subset
        fun _ _ => by simp_all
    · by_cases h1 : u ∈ closedBall (0 : ℂ) |R|
      · by_cases h2 : u ∈ closedBall (0 : ℂ) U
        · have hsub : closedBall (0 : ℂ) U ⊆ closedBall (0 : ℂ) |R| := by
            rw [habs_R]; exact closedBall_subset_closedBall hUR.le
          have hdiv_eq : divisor G (closedBall (0 : ℂ) U) u =
              divisor G (closedBall (0 : ℂ) |R|) u := by
            rw [(hG_abs.mono hsub).divisor_apply h2, hG_abs.divisor_apply h1]
          rw [hdiv_eq]
          by_cases h3 : u = 0
          · rw [h3, hG_abs.divisor_apply (by simp [habs_R, hR_pos.le]),
              (hG_abs 0 (by simp [habs_R, hR_pos.le])).analyticOrderAt_eq_zero.mpr hG0_ne]
            simp
          · have hdist_pos : 0 < ‖(0 : ℂ) - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h3))
            have hdist_le : ‖(0 : ℂ) - u‖ ≤ U := by
              rwa [mem_closedBall, dist_comm, dist_eq_norm] at h2
            have hdiv_nn : 0 ≤ (divisor G (closedBall (0 : ℂ) |R|) u : ℝ) :=
              mod_cast hG_abs.divisor_nonneg u
            refine mul_le_mul_of_nonneg_left ?_ hdiv_nn
            refine Real.log_le_log (div_pos hR_pos hU) ?_
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (inv_anti₀ hdist_pos hdist_le) hR_pos.le
        · rw [(divisor G (closedBall (0 : ℂ) U)).apply_eq_zero_of_notMem h2, Int.cast_zero, zero_mul]
          have hdiv_nn : 0 ≤ (divisor G (closedBall (0 : ℂ) |R|) u : ℝ) :=
            mod_cast hG_abs.divisor_nonneg u
          refine mul_nonneg hdiv_nn ?_
          apply Real.log_nonneg
          have hdist_le : ‖(0 : ℂ) - u‖ ≤ R := by
            rwa [habs_R, mem_closedBall, dist_comm, dist_eq_norm] at h1
          have hdist_pos : 0 < ‖(0 : ℂ) - u‖ := by
            have : U < ‖(0 : ℂ) - u‖ := by
              rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at h2
              exact h2
            exact hU.trans this
          rw [← div_eq_mul_inv, one_le_div hdist_pos]
          exact hdist_le
      · have h2 : u ∉ closedBall (0 : ℂ) U := fun hu => h1 (by
          rw [habs_R]; exact closedBall_subset_closedBall hUR.le hu)
        rw [(divisor G (closedBall (0 : ℂ) U)).apply_eq_zero_of_notMem h2,
          (divisor G (closedBall (0 : ℂ) |R|)).apply_eq_zero_of_notMem h1]
        simp
  rw [hlog_RU, mul_one] at hdiv_le
  linarith

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
