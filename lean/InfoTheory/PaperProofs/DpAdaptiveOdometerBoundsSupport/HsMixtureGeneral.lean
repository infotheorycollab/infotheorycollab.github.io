import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.HsMixture
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Section IV (Completion of Theorem 3(a)): General Mixing Measures `μ` on `(0, ∞)`

Closes Handover item 9: generalizes the Full Hockey-Stick Mixture Odometer
`U_{δ_g}^{HS,full,μ}` from `DiscreteMixture` to arbitrary nonzero sub-probability
measures `μ` on `(0, ∞)` (`0 < μ((0, ∞)) ≤ 1`) using Mathlib's `MeasureTheory.Measure`:
- `GeneralMixture`: nonzero sub-probability measure on `(0, ∞)`.
- `mixMGeneral`: `M_s^{(μ)}(x) = ∫⁻ λ in (0, ∞), exp(λ x - Ψ_s(λ)) dμ(λ)`.
- `hs_mixture_general_optional_stopping`: `∑_{h ∈ leaves, P(h)>0} P(h) M_{s_h}^{(μ)}(L_h) ≤ 1`.
- `hs_full_general_attains`: finiteness, nonnegativity, and attainment `g_s(U*) ≤ δ_g`.
- `hs_full_general_d2_valid`: `D2ValidPure δ_g (hsFullOdomGeneral M δ_g)`.
- `DiscreteMixture.toGeneralMixture` & `mixMGeneral_toGeneralMixture`:
  shows every `DiscreteMixture` is a special case of `GeneralMixture` with identical `M_s^{(μ)}`.
-/

namespace InfoTheory.PaperProofs.DpAdaptiveOdometerBounds

open MeasureTheory Set
open scoped BigOperators Classical ENNReal

/-! ## General Nonzero Sub-Probability Mixing Measures on `(0, ∞)` -/

/-- A nonzero sub-probability measure `μ` on `(0, ∞)`: `0 < μ((0, ∞)) ≤ 1`. -/
structure GeneralMixture where
  μ : Measure ℝ
  pos_mass : 0 < μ (Ioi 0)
  sub_prob : μ (Ioi 0) ≤ 1

/-- Continuity of `λ ↦ ψ_ε(λ)` for any `ε : ℝ`. -/
lemma continuous_psi (ε : ℝ) : Continuous (fun lam : ℝ => psi ε lam) := by
  unfold psi
  have h1 : Continuous (fun lam : ℝ => Real.cosh ((lam + 1 / 2) * ε) / Real.cosh (ε / 2)) :=
    (Real.continuous_cosh.comp ((continuous_id.add continuous_const).mul continuous_const)).div_const _
  exact h1.log (fun lam => ne_of_gt (div_pos (Real.cosh_pos _) (Real.cosh_pos _)))

/-- Continuity of `λ ↦ Ψ_s(λ)` for any schedule `s`. -/
lemma continuous_schedPsi (s : Schedule) : Continuous (fun lam : ℝ => schedPsi s lam) := by
  induction s with
  | nil => simpa [schedPsi] using continuous_const
  | cons p ps ih =>
    have heq : (fun lam : ℝ => schedPsi (p :: ps) lam) = fun lam => psi p.eps lam + schedPsi ps lam := by
      funext lam; simp [schedPsi]
    rw [heq]
    exact (continuous_psi p.eps).add ih

/-- General mixture supermartingale value
`M_s^{(μ)}(x) = ∫⁻ λ in (0, ∞), exp(λ x - Ψ_s(λ)) dμ(λ) ∈ ENNReal`. -/
noncomputable def mixMGeneral (M : GeneralMixture) (s : Schedule) (x : ℝ) : ENNReal :=
  ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (lam * x - schedPsi s lam)) ∂M.μ

/-- Worst-case hockey-stick ratio for general `μ`:
`g_s(U) = sup_{x : ℝ} (1 - e^{U - x})_+ / M_s^{(μ)}(x)`. -/
noncomputable def hsRatioGeneral (M : GeneralMixture) (s : Schedule) (U : ℝ) : ENNReal :=
  ⨆ x : ℝ, ENNReal.ofReal (max (1 - Real.exp (U - x)) 0) / mixMGeneral M s x

/-- Full Hockey-Stick Mixture Odometer for a general mixing measure `μ` (Equation (8)). -/
noncomputable def hsFullOdomRealGeneral (M : GeneralMixture) (δ_g : ℝ) (s : Schedule) : ℝ :=
  sInf {U : ℝ | 0 ≤ U ∧ hsRatioGeneral M s U ≤ ENNReal.ofReal δ_g}

noncomputable def hsFullOdomGeneral (M : GeneralMixture) (δ_g : ℝ) : Odometer :=
  fun s => ENNReal.ofReal (hsFullOdomRealGeneral M δ_g s)

/-! ## Compact Positive-Mass Window and Positivity/Finiteness -/

/-- Any nonzero measure on `(0, ∞)` puts positive mass on some compact interval `[lam0, lam1] ⊂ (0, ∞)`. -/
lemma generalMixture_exists_compact_pos (M : GeneralMixture) :
    ∃ lam0 lam1 : ℝ, 0 < lam0 ∧ lam0 ≤ lam1 ∧ 0 < M.μ (Icc lam0 lam1) ∧ M.μ (Icc lam0 lam1) ≤ 1 := by
  have hunion : Ioi (0 : ℝ) = ⋃ n : ℕ, Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Icc]
    constructor
    · intro hx
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / x)
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt x
      set n := max n₁ n₂
      refine ⟨n, ?_, ?_⟩
      · have hn1 : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left n₁ n₂
        have h1 : 1 / x < (n : ℝ) + 1 := by linarith
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have h2 := (div_lt_iff₀ hx).mp h1
        linarith
      · have hn2 : (n₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right n₁ n₂
        linarith
    · rintro ⟨n, h1, _⟩
      exact lt_of_lt_of_le (div_pos zero_lt_one (by positivity)) h1
  have hex : ∃ n : ℕ, 0 < M.μ (Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
    by_contra h
    push Not at h
    have hzero : ∀ n : ℕ, M.μ (Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) = 0 :=
      fun n => le_antisymm (h n) bot_le
    have hnull : M.μ (Ioi (0 : ℝ)) = 0 := by
      rw [hunion]; exact measure_iUnion_null hzero
    exact ne_of_gt M.pos_mass hnull
  rcases hex with ⟨n, hn⟩
  have hsub : Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ⊆ Ioi (0 : ℝ) := fun x hx =>
    lt_of_lt_of_le (div_pos zero_lt_one (by positivity)) hx.1
  have hle1 : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  exact ⟨1 / ((n : ℝ) + 1), (n : ℝ) + 1, div_pos zero_lt_one (by positivity), hle1, hn,
    le_trans (measure_mono hsub) M.sub_prob⟩

/-- Lower bound on `mixMGeneral M s x` from any compact positive-mass window `[lam0, lam1]`. -/
lemma mixMGeneral_ge_of_compact (M : GeneralMixture) (s : Schedule) (x : ℝ)
    {lam0 lam1 : ℝ} (hlam0 : 0 < lam0) (hlam : lam0 ≤ lam1) :
    M.μ (Icc lam0 lam1) *
      ENNReal.ofReal (Real.exp (min (lam0 * x) (lam1 * x) - lam1 * (lam1 + 1) / 2 * schedV s)) ≤
    mixMGeneral M s x := by
  have hsub : Icc lam0 lam1 ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le hlam0 ht.1
  have hpt : ∀ lam ∈ Icc lam0 lam1,
      ENNReal.ofReal (Real.exp (min (lam0 * x) (lam1 * x) - lam1 * (lam1 + 1) / 2 * schedV s)) ≤
      ENNReal.ofReal (Real.exp (lam * x - schedPsi s lam)) := by
    intro lam hlam_mem
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hmul : min (lam0 * x) (lam1 * x) ≤ lam * x := by
      rcases le_total 0 x with hx | hx
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hlam_mem.1 hx)
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hlam_mem.2 hx)
    have hpsi : schedPsi s lam ≤ lam1 * (lam1 + 1) / 2 * schedV s := by
      have h1 := schedPsi_le_quad s (le_of_lt (lt_of_lt_of_le hlam0 hlam_mem.1))
      have h2 : lam * (lam + 1) / 2 ≤ lam1 * (lam1 + 1) / 2 := by
        have hpos : 0 < lam := lt_of_lt_of_le hlam0 hlam_mem.1
        nlinarith [hlam_mem.2]
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (schedV_nonneg s))
    linarith
  calc M.μ (Icc lam0 lam1) *
        ENNReal.ofReal (Real.exp (min (lam0 * x) (lam1 * x) - lam1 * (lam1 + 1) / 2 * schedV s))
      = ∫⁻ _ in Icc lam0 lam1,
          ENNReal.ofReal (Real.exp (min (lam0 * x) (lam1 * x) - lam1 * (lam1 + 1) / 2 * schedV s)) ∂M.μ := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ lam in Icc lam0 lam1, ENNReal.ofReal (Real.exp (lam * x - schedPsi s lam)) ∂M.μ :=
        setLIntegral_mono' measurableSet_Icc hpt
    _ ≤ ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (lam * x - schedPsi s lam)) ∂M.μ :=
        lintegral_mono_set hsub

lemma mixMGeneral_pos (M : GeneralMixture) (s : Schedule) (x : ℝ) :
    0 < mixMGeneral M s x := by
  obtain ⟨lam0, lam1, hlam0, hlam, hpos, _⟩ := generalMixture_exists_compact_pos M
  have hexp_pos : 0 < ENNReal.ofReal (Real.exp (min (lam0 * x) (lam1 * x) - lam1 * (lam1 + 1) / 2 * schedV s)) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  exact lt_of_lt_of_le (ENNReal.mul_pos (ne_of_gt hpos) (ne_of_gt hexp_pos))
    (mixMGeneral_ge_of_compact M s x hlam0 hlam)

/-! ## Optional Stopping, Attainment, and `(D2)` Validity for General `μ` -/

/-- **Theorem 3(a) (General mixture optional stopping):** for any nonzero sub-probability measure
`μ` on `(0, ∞)`, any pure-DP adversary `A`, stopping rule `stop`, and horizon `T`:
`∑_{h ∈ leaves, P(h) > 0} P(h) * M_{s_h}^{(μ)}(log(P(h)/Q(h))) ≤ 1`. -/
theorem hs_mixture_general_optional_stopping (M : GeneralMixture) {A : AdaptiveAdversary}
    (hA : A.IsPure) (stop : StoppingRule) (T : ℕ) :
    ∑ h ∈ (stoppedLeaves A stop T).filter (fun h => 0 < transP A h),
      ENNReal.ofReal (transP A h) * mixMGeneral M (sched A h) (Real.log (transP A h / transQ A h)) ≤ 1 := by
  let S := (stoppedLeaves A stop T).filter (fun h => 0 < transP A h)
  have hmeas : ∀ h ∈ S, Measurable
      (fun lam : ℝ => ENNReal.ofReal (transP A h) *
        ENNReal.ofReal (Real.exp (lam * Real.log (transP A h / transQ A h) - schedPsi (sched A h) lam))) := by
    intro h _
    have hcont : Continuous (fun lam : ℝ =>
        ENNReal.ofReal (Real.exp (lam * Real.log (transP A h / transQ A h) - schedPsi (sched A h) lam))) :=
      ENNReal.continuous_ofReal.comp
        (Real.continuous_exp.comp ((continuous_id.mul continuous_const).sub (continuous_schedPsi (sched A h))))
    exact hcont.measurable.const_mul _
  have hswap : ∑ h ∈ S, ENNReal.ofReal (transP A h) *
        mixMGeneral M (sched A h) (Real.log (transP A h / transQ A h)) =
      ∫⁻ lam in Ioi (0 : ℝ), ∑ h ∈ S,
        ENNReal.ofReal (transP A h) *
          ENNReal.ofReal (Real.exp (lam * Real.log (transP A h / transQ A h) - schedPsi (sched A h) lam)) ∂M.μ := by
    have hind : ∀ F : Finset (List ℕ),
        (∀ h ∈ F, Measurable (fun lam : ℝ => ENNReal.ofReal (transP A h) *
          ENNReal.ofReal (Real.exp (lam * Real.log (transP A h / transQ A h) - schedPsi (sched A h) lam)))) →
        ∑ h ∈ F, ENNReal.ofReal (transP A h) *
          mixMGeneral M (sched A h) (Real.log (transP A h / transQ A h)) =
        ∫⁻ lam in Ioi (0 : ℝ), ∑ h ∈ F,
          ENNReal.ofReal (transP A h) *
            ENNReal.ofReal (Real.exp (lam * Real.log (transP A h / transQ A h) - schedPsi (sched A h) lam)) ∂M.μ := by
      intro F
      induction F using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hm
        rw [Finset.sum_insert ha, ih (fun h hh => hm h (Finset.mem_insert_of_mem hh))]
        have h1 : ENNReal.ofReal (transP A a) *
            mixMGeneral M (sched A a) (Real.log (transP A a / transQ A a)) =
            ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal (transP A a) *
              ENNReal.ofReal (Real.exp (lam * Real.log (transP A a / transQ A a) - schedPsi (sched A a) lam)) ∂M.μ := by
          unfold mixMGeneral
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [h1, ← lintegral_add_left (hm a (Finset.mem_insert_self a s))]
        congr 1; funext lam; rw [Finset.sum_insert ha]
    exact hind S hmeas
  rw [hswap]
  have hpt : ∀ lam ∈ Ioi (0 : ℝ),
      ∑ h ∈ S, ENNReal.ofReal (transP A h) *
        ENNReal.ofReal (Real.exp (lam * Real.log (transP A h / transQ A h) - schedPsi (sched A h) lam)) ≤ 1 := by
    intro lam hlam
    have hsum_real : ∑ h ∈ S,
        transP A h * Real.exp (lam * Real.log (transP A h / transQ A h) - schedPsi (sched A h) lam) ≤ 1 := by
      have heq_rpow : ∀ h ∈ S,
          transP A h * Real.exp (lam * Real.log (transP A h / transQ A h) - schedPsi (sched A h) lam) =
          transP A h * (transP A h / transQ A h) ^ lam * Real.exp (-schedPsi (sched A h) lam) := by
        intro h hh
        have hppos : 0 < transP A h := (Finset.mem_filter.mp hh).2
        have hqpos : 0 < transQ A h := by
          have hbound : ∀ h', transP A h' ≤ Real.exp (schedE (sched A h')) * transQ A h' := by
            intro h'; induction h' with
            | nil => simp [transP, transQ, sched, schedE]
            | cons y t iht =>
              have hpt' := (isDP_zero_iff _ _ _).mp (hA t ▸ A.isDP t) y
              simp only [transP, transQ, sched, schedE_append, Real.exp_add]
              have hE1 : schedE [A.param t] = (A.param t).eps := by simp [schedE]
              rw [hE1]
              calc transP A t * (A.p t).pmf y
                  ≤ (Real.exp (schedE (sched A t)) * transQ A t) * (Real.exp (A.param t).eps * (A.q t).pmf y) :=
                    mul_le_mul iht hpt'.1 ((A.p t).nonneg y) (mul_nonneg (Real.exp_nonneg _) (transQ_nonneg A t))
                _ = Real.exp (schedE (sched A t)) * Real.exp (A.param t).eps * (transQ A t * (A.q t).pmf y) := by ring
          have := hbound h
          by_contra hle0; have hqz : transQ A h = 0 := le_antisymm (not_lt.mp hle0) (transQ_nonneg A h)
          rw [hqz, mul_zero] at this; linarith
        rw [sub_eq_add_neg, Real.exp_add, mul_comm lam, ← Real.rpow_def_of_pos (div_pos hppos hqpos)]
        ring
      rw [Finset.sum_congr rfl heq_rpow]
      calc ∑ h ∈ S, transP A h * (transP A h / transQ A h) ^ lam * Real.exp (-schedPsi (sched A h) lam)
          ≤ ∑ h ∈ stoppedLeaves A stop T,
              transP A h * (transP A h / transQ A h) ^ lam * Real.exp (-schedPsi (sched A h) lam) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun h _ _ =>
              mul_nonneg (mul_nonneg (transP_nonneg A h)
                (Real.rpow_nonneg (div_nonneg (transP_nonneg A h) (transQ_nonneg A h)) _))
                (Real.exp_nonneg _))
        _ ≤ 1 := single_tilt_optional_stopping hA lam (le_of_lt hlam) stop T
    calc ∑ h ∈ S, ENNReal.ofReal (transP A h) *
            ENNReal.ofReal (Real.exp (lam * Real.log (transP A h / transQ A h) - schedPsi (sched A h) lam))
        = ∑ h ∈ S, ENNReal.ofReal (transP A h *
            Real.exp (lam * Real.log (transP A h / transQ A h) - schedPsi (sched A h) lam)) := by
          apply Finset.sum_congr rfl; intro h _; exact (ENNReal.ofReal_mul (transP_nonneg A h)).symm
      _ = ENNReal.ofReal (∑ h ∈ S, transP A h *
            Real.exp (lam * Real.log (transP A h / transQ A h) - schedPsi (sched A h) lam)) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun h _ => mul_nonneg (transP_nonneg A h) (Real.exp_nonneg _))]
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hsum_real
      _ = 1 := ENNReal.ofReal_one
  calc ∫⁻ lam in Ioi (0 : ℝ), ∑ h ∈ S,
          ENNReal.ofReal (transP A h) *
            ENNReal.ofReal (Real.exp (lam * Real.log (transP A h / transQ A h) - schedPsi (sched A h) lam)) ∂M.μ
      ≤ ∫⁻ _ in Ioi (0 : ℝ), (1 : ENNReal) ∂M.μ := setLIntegral_mono' measurableSet_Ioi hpt
    _ = M.μ (Ioi 0) := by rw [setLIntegral_const, one_mul]
    _ ≤ 1 := M.sub_prob

/-- **Theorem 3(a) (Finiteness and attainment for general `μ`):**
`0 ≤ hsFullOdomRealGeneral M δ_g s` and `hsRatioGeneral M s (hsFullOdomRealGeneral M δ_g s) ≤ ENNReal.ofReal δ_g`. -/
theorem hs_full_general_attains (M : GeneralMixture) {δ_g : ℝ} (hδ0 : 0 < δ_g) (s : Schedule) :
    0 ≤ hsFullOdomRealGeneral M δ_g s ∧
      hsRatioGeneral M s (hsFullOdomRealGeneral M δ_g s) ≤ ENNReal.ofReal δ_g := by
  let S := {U : ℝ | 0 ≤ U ∧ hsRatioGeneral M s U ≤ ENNReal.ofReal δ_g}
  have hS_ne : S.Nonempty := by
    obtain ⟨lam0, lam1, hlam0, hlam, hw_pos, hw_le1⟩ := generalMixture_exists_compact_pos M
    have hw_ne_top : M.μ (Icc lam0 lam1) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hw_le1
    set w : ℝ := (M.μ (Icc lam0 lam1)).toReal
    have hw_rpos : 0 < w := ENNReal.toReal_pos (ne_of_gt hw_pos) hw_ne_top
    set U0 : ℝ := max 0 ((lam1 * (lam1 + 1) / 2 * schedV s + Real.log (1 / (w * δ_g))) / lam0)
    refine ⟨U0, le_max_left _ _, ?_⟩
    unfold hsRatioGeneral
    apply iSup_le
    intro x
    by_cases hxU : x ≤ U0
    · have h0 : max (1 - Real.exp (U0 - x)) 0 = 0 := by
        apply max_eq_right
        have : 1 ≤ Real.exp (U0 - x) := Real.one_le_exp (by linarith)
        linarith
      rw [h0, ENNReal.ofReal_zero, ENNReal.zero_div]; exact bot_le
    · push Not at hxU
      have hU0_nn : 0 ≤ U0 := le_max_left _ _
      have hx_pos : 0 < x := lt_of_le_of_lt hU0_nn hxU
      have hmin : lam0 * U0 ≤ min (lam0 * x) (lam1 * x) := by
        apply le_min
        · exact mul_le_mul_of_nonneg_left (le_of_lt hxU) (le_of_lt hlam0)
        · exact le_trans (mul_le_mul_of_nonneg_left (le_of_lt hxU) (le_of_lt hlam0))
            (mul_le_mul_of_nonneg_right hlam (le_of_lt hx_pos))
      have hM_ge : M.μ (Icc lam0 lam1) *
            ENNReal.ofReal (Real.exp (lam0 * U0 - lam1 * (lam1 + 1) / 2 * schedV s)) ≤
          mixMGeneral M s x := by
        refine le_trans ?_ (mixMGeneral_ge_of_compact M s x hlam0 hlam)
        gcongr
      have hM_pos : mixMGeneral M s x ≠ 0 := ne_of_gt (mixMGeneral_pos M s x)
      by_cases htop : mixMGeneral M s x = ⊤
      · rw [htop, ENNReal.div_top]; exact bot_le
      · rw [ENNReal.div_le_iff hM_pos htop]
        have h1_le : 1 ≤ δ_g * (w * Real.exp (lam0 * U0 - lam1 * (lam1 + 1) / 2 * schedV s)) := by
          have hU0_ge : (lam1 * (lam1 + 1) / 2 * schedV s + Real.log (1 / (w * δ_g))) / lam0 ≤ U0 :=
            le_max_right _ _
          have hmul : lam1 * (lam1 + 1) / 2 * schedV s + Real.log (1 / (w * δ_g)) ≤ lam0 * U0 := by
            have := (div_le_iff₀ hlam0).mp hU0_ge; linarith
          have hexp : 1 / (w * δ_g) ≤ Real.exp (lam0 * U0 - lam1 * (lam1 + 1) / 2 * schedV s) := by
            rw [← Real.exp_log (div_pos one_pos (mul_pos hw_rpos hδ0))]
            exact Real.exp_le_exp.mpr (by linarith)
          have h2 := mul_le_mul_of_nonneg_left hexp (le_of_lt (mul_pos hw_rpos hδ0))
          rw [mul_one_div_cancel (ne_of_gt (mul_pos hw_rpos hδ0))] at h2
          linarith
        have hmax_le1 : max (1 - Real.exp (U0 - x)) 0 ≤ 1 := by
          apply max_le _ zero_le_one
          linarith [Real.exp_pos (U0 - x)]
        calc ENNReal.ofReal (max (1 - Real.exp (U0 - x)) 0)
            ≤ ENNReal.ofReal (δ_g * (w * Real.exp (lam0 * U0 - lam1 * (lam1 + 1) / 2 * schedV s))) :=
              ENNReal.ofReal_le_ofReal (le_trans hmax_le1 h1_le)
          _ = ENNReal.ofReal δ_g * (ENNReal.ofReal w *
                ENNReal.ofReal (Real.exp (lam0 * U0 - lam1 * (lam1 + 1) / 2 * schedV s))) := by
              rw [ENNReal.ofReal_mul (le_of_lt hδ0), ENNReal.ofReal_mul (le_of_lt hw_rpos)]
          _ = ENNReal.ofReal δ_g * (M.μ (Icc lam0 lam1) *
                ENNReal.ofReal (Real.exp (lam0 * U0 - lam1 * (lam1 + 1) / 2 * schedV s))) := by
              rw [show ENNReal.ofReal w = M.μ (Icc lam0 lam1) from ENNReal.ofReal_toReal hw_ne_top]
          _ ≤ ENNReal.ofReal δ_g * mixMGeneral M s x := by gcongr
  have hS_bdd : BddBelow S := ⟨0, fun U hU => hU.1⟩
  have hnn : 0 ≤ hsFullOdomRealGeneral M δ_g s := le_csInf hS_ne (fun U hU => hU.1)
  refine ⟨hnn, ?_⟩
  unfold hsRatioGeneral
  apply iSup_le
  intro x
  by_cases htop : mixMGeneral M s x = ⊤
  · rw [htop, ENNReal.div_top]; exact bot_le
  · have hM_pos : mixMGeneral M s x ≠ 0 := ne_of_gt (mixMGeneral_pos M s x)
    rw [ENNReal.div_le_iff hM_pos htop]
    set Ustar := hsFullOdomRealGeneral M δ_g s
    have hle_real : max (1 - Real.exp (Ustar - x)) 0 ≤ δ_g * (mixMGeneral M s x).toReal := by
      by_contra hlt
      push Not at hlt
      have hcont : Continuous (fun U : ℝ => max (1 - Real.exp (U - x)) 0) :=
        ((continuous_const.sub (Real.continuous_exp.comp (continuous_id.sub continuous_const))).max continuous_const)
      have hopen : IsOpen {U : ℝ | δ_g * (mixMGeneral M s x).toReal < max (1 - Real.exp (U - x)) 0} :=
        isOpen_lt continuous_const hcont
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen Ustar hlt
      obtain ⟨U, hU_mem, hU_lt⟩ := exists_lt_of_csInf_lt hS_ne (show Ustar < Ustar + r by linarith)
      have hU_ge : Ustar ≤ U := csInf_le hS_bdd hU_mem
      have hdist : dist U Ustar < r := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      have hgt : δ_g * (mixMGeneral M s x).toReal < max (1 - Real.exp (U - x)) 0 := hr_sub hdist
      have hU_ratio : ENNReal.ofReal (max (1 - Real.exp (U - x)) 0) / mixMGeneral M s x ≤ ENNReal.ofReal δ_g :=
        le_trans (le_iSup (fun y => ENNReal.ofReal (max (1 - Real.exp (U - y)) 0) / mixMGeneral M s y) x) hU_mem.2
      rw [ENNReal.div_le_iff hM_pos htop, ← ENNReal.ofReal_toReal htop,
          ← ENNReal.ofReal_mul (le_of_lt hδ0)] at hU_ratio
      have hle' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_of_lt hδ0) ENNReal.toReal_nonneg)).mp hU_ratio
      linarith
    calc ENNReal.ofReal (max (1 - Real.exp (Ustar - x)) 0)
        ≤ ENNReal.ofReal (δ_g * (mixMGeneral M s x).toReal) := ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal δ_g * ENNReal.ofReal (mixMGeneral M s x).toReal := ENNReal.ofReal_mul (le_of_lt hδ0)
      _ = ENNReal.ofReal δ_g * mixMGeneral M s x := by rw [ENNReal.ofReal_toReal htop]

/-- **Theorem 3(a) (`(D2)` validity for general mixing measures `μ`):**
For any nonzero sub-probability measure `μ` on `(0, ∞)`, `U_{δ_g}^{HS,full,μ}` is a valid
pure-DP `(D2)` odometer. -/
theorem hs_full_general_d2_valid (M : GeneralMixture) {δ_g : ℝ} (hδ0 : 0 < δ_g) :
    D2ValidPure δ_g (hsFullOdomGeneral M δ_g) := by
  intro A hA stop T S hsub _
  let Spos := S.filter (fun h => 0 < transP A h)
  have hsum_le_pos : ∑ h ∈ S, transP A h - ∑ h ∈ S, Real.exp (hsFullOdomGeneral M δ_g (sched A h)).toReal * transQ A h ≤
      ∑ h ∈ Spos, max (transP A h - Real.exp (hsFullOdomGeneral M δ_g (sched A h)).toReal * transQ A h) 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not S (fun h => 0 < transP A h)]
    have hnonpos : ∑ h ∈ S.filter (fun h => ¬ 0 < transP A h),
        (transP A h - Real.exp (hsFullOdomGeneral M δ_g (sched A h)).toReal * transQ A h) ≤ 0 := by
      calc ∑ h ∈ S.filter (fun h => ¬ 0 < transP A h), _
          ≤ ∑ _h ∈ S.filter (fun h => ¬ 0 < transP A h), (0 : ℝ) := by
            apply Finset.sum_le_sum; intro h hh
            have hp0 : transP A h = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hh).2) (transP_nonneg A h)
            rw [hp0]; linarith [mul_nonneg (Real.exp_nonneg (hsFullOdomGeneral M δ_g (sched A h)).toReal) (transQ_nonneg A h)]
        _ = 0 := by simp
    have hpos_le : ∑ h ∈ Spos, (transP A h - Real.exp (hsFullOdomGeneral M δ_g (sched A h)).toReal * transQ A h) ≤
        ∑ h ∈ Spos, max (transP A h - Real.exp (hsFullOdomGeneral M δ_g (sched A h)).toReal * transQ A h) 0 :=
      Finset.sum_le_sum (fun _ _ => le_max_left _ _)
    linarith
  have henn : ENNReal.ofReal (∑ h ∈ Spos, max (transP A h - Real.exp (hsFullOdomGeneral M δ_g (sched A h)).toReal * transQ A h) 0) ≤
      ENNReal.ofReal δ_g := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_right _ _)]
    have hpt : ∀ h ∈ Spos,
        ENNReal.ofReal (max (transP A h - Real.exp (hsFullOdomGeneral M δ_g (sched A h)).toReal * transQ A h) 0) ≤
        ENNReal.ofReal δ_g * (ENNReal.ofReal (transP A h) * mixMGeneral M (sched A h) (Real.log (transP A h / transQ A h))) := by
      intro h hh
      have hppos : 0 < transP A h := (Finset.mem_filter.mp hh).2
      have hqpos : 0 < transQ A h := by
        have hbound : ∀ h', transP A h' ≤ Real.exp (schedE (sched A h')) * transQ A h' := by
          intro h'; induction h' with
          | nil => simp [transP, transQ, sched, schedE]
          | cons y t iht =>
            have hpt' := (isDP_zero_iff _ _ _).mp (hA t ▸ A.isDP t) y
            simp only [transP, transQ, sched, schedE_append, Real.exp_add]
            have hE1 : schedE [A.param t] = (A.param t).eps := by simp [schedE]
            rw [hE1]
            calc transP A t * (A.p t).pmf y
                ≤ (Real.exp (schedE (sched A t)) * transQ A t) * (Real.exp (A.param t).eps * (A.q t).pmf y) :=
                  mul_le_mul iht hpt'.1 ((A.p t).nonneg y) (mul_nonneg (Real.exp_nonneg _) (transQ_nonneg A t))
              _ = Real.exp (schedE (sched A t)) * Real.exp (A.param t).eps * (transQ A t * (A.q t).pmf y) := by ring
        have := hbound h
        by_contra hle0; have hqz : transQ A h = 0 := le_antisymm (not_lt.mp hle0) (transQ_nonneg A h)
        rw [hqz, mul_zero] at this; linarith
      set U := hsFullOdomRealGeneral M δ_g (sched A h)
      have hatt := hs_full_general_attains M hδ0 (sched A h)
      have hU_toReal : (hsFullOdomGeneral M δ_g (sched A h)).toReal = U := ENNReal.toReal_ofReal hatt.1
      rw [hU_toReal]
      set x := Real.log (transP A h / transQ A h)
      have hfactor : max (transP A h - Real.exp U * transQ A h) 0 =
          transP A h * max (1 - Real.exp (U - x)) 0 := by
        rw [mul_max_of_nonneg _ _ (le_of_lt hppos), mul_zero]
        congr 1
        have hexp_eq : Real.exp (U - x) = Real.exp U * (transQ A h / transP A h) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (div_pos hppos hqpos), inv_div]
        rw [hexp_eq]; field_simp [ne_of_gt hppos]
      rw [hfactor, ENNReal.ofReal_mul (le_of_lt hppos)]
      have hrat : ENNReal.ofReal (max (1 - Real.exp (U - x)) 0) / mixMGeneral M (sched A h) x ≤ ENNReal.ofReal δ_g :=
        le_trans (le_iSup (fun y => ENNReal.ofReal (max (1 - Real.exp (U - y)) 0) / mixMGeneral M (sched A h) y) x) hatt.2
      have hM_pos : mixMGeneral M (sched A h) x ≠ 0 := ne_of_gt (mixMGeneral_pos M (sched A h) x)
      have hle_mul : ENNReal.ofReal (max (1 - Real.exp (U - x)) 0) ≤ ENNReal.ofReal δ_g * mixMGeneral M (sched A h) x := by
        by_cases htop : mixMGeneral M (sched A h) x = ⊤
        · rw [htop, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hδ0))]; exact le_top
        · exact (ENNReal.div_le_iff hM_pos htop).mp hrat
      calc ENNReal.ofReal (transP A h) * ENNReal.ofReal (max (1 - Real.exp (U - x)) 0)
          ≤ ENNReal.ofReal (transP A h) * (ENNReal.ofReal δ_g * mixMGeneral M (sched A h) x) := by gcongr
        _ = ENNReal.ofReal δ_g * (ENNReal.ofReal (transP A h) * mixMGeneral M (sched A h) x) := by ring
    have hSpos_sub : Spos ⊆ (stoppedLeaves A stop T).filter (fun h => 0 < transP A h) :=
      Finset.filter_subset_filter _ hsub
    calc ∑ h ∈ Spos, ENNReal.ofReal (max (transP A h - Real.exp (hsFullOdomGeneral M δ_g (sched A h)).toReal * transQ A h) 0)
        ≤ ∑ h ∈ Spos, ENNReal.ofReal δ_g * (ENNReal.ofReal (transP A h) * mixMGeneral M (sched A h) (Real.log (transP A h / transQ A h))) :=
          Finset.sum_le_sum hpt
      _ = ENNReal.ofReal δ_g * ∑ h ∈ Spos, ENNReal.ofReal (transP A h) * mixMGeneral M (sched A h) (Real.log (transP A h / transQ A h)) := by
          rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal δ_g * ∑ h ∈ (stoppedLeaves A stop T).filter (fun h => 0 < transP A h),
            ENNReal.ofReal (transP A h) * mixMGeneral M (sched A h) (Real.log (transP A h / transQ A h)) := by
          gcongr
      _ ≤ ENNReal.ofReal δ_g * 1 := by gcongr; exact hs_mixture_general_optional_stopping M hA stop T
      _ = ENNReal.ofReal δ_g := mul_one _
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff (le_of_lt hδ0)).mp henn
  linarith

/-! ## Compatibility: Every `DiscreteMixture` Embeds as a `GeneralMixture` -/

/-- Embed any `DiscreteMixture` as a `GeneralMixture` via `∑' k, w_k • δ_{λ_k}`. -/
noncomputable def DiscreteMixture.toGeneralMixture (μ : DiscreteMixture) : GeneralMixture where
  μ := Measure.sum (fun k : ℤ => ENNReal.ofReal (μ.w k) • Measure.dirac (μ.lam k))
  pos_mass := by
    rw [Measure.sum_apply _ measurableSet_Ioi]
    rcases μ.w_pos_exists with ⟨k₀, hwk₀⟩
    have hdir : (Measure.dirac (μ.lam k₀)) (Ioi 0) = 1 := by
      rw [Measure.dirac_apply' _ measurableSet_Ioi, indicator_of_mem (μ.lam_pos k₀)]; rfl
    have hle : ENNReal.ofReal (μ.w k₀) ≤
        ∑' k : ℤ, (ENNReal.ofReal (μ.w k) • Measure.dirac (μ.lam k)) (Ioi 0) := by
      have := le_tsum (f := fun k : ℤ => (ENNReal.ofReal (μ.w k) • Measure.dirac (μ.lam k)) (Ioi 0)) k₀
      simpa [smul_eq_mul, hdir] using this
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hwk₀) hle
  sub_prob := by
    rw [Measure.sum_apply _ measurableSet_Ioi]
    have heq : (fun k : ℤ => (ENNReal.ofReal (μ.w k) • Measure.dirac (μ.lam k)) (Ioi 0)) =
        fun k : ℤ => ENNReal.ofReal (μ.w k) := by
      funext k
      have hdir : (Measure.dirac (μ.lam k)) (Ioi 0) = 1 := by
        rw [Measure.dirac_apply' _ measurableSet_Ioi, indicator_of_mem (μ.lam_pos k)]; rfl
      simp [smul_eq_mul, hdir]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg μ.w_nonneg μ.w_summable]
    exact le_trans (ENNReal.ofReal_le_ofReal μ.w_sum_le_one) (by simp)

/-- `mixMGeneral` agrees identically with `mixM` on embedded discrete mixtures. -/
theorem mixMGeneral_toGeneralMixture (μ : DiscreteMixture) (s : Schedule) (x : ℝ) :
    mixMGeneral μ.toGeneralMixture s x = mixM μ s x := by
  unfold mixMGeneral mixM DiscreteMixture.toGeneralMixture
  simp only
  rw [Measure.restrict_sum _ measurableSet_Ioi, lintegral_sum_measure]
  congr 1; funext k
  have hmeas : Measurable (fun lam : ℝ => ENNReal.ofReal (Real.exp (lam * x - schedPsi s lam))) :=
    (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp ((continuous_id.mul continuous_const).sub (continuous_schedPsi s)))).measurable
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
      ← lintegral_indicator measurableSet_Ioi, lintegral_dirac' _ (hmeas.indicator measurableSet_Ioi),
      indicator_of_mem (μ.lam_pos k), ENNReal.ofReal_mul (μ.w_nonneg k)]

end InfoTheory.PaperProofs.DpAdaptiveOdometerBounds
