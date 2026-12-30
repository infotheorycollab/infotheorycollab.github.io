import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.GaussianProfile
import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.ProductSplit

/-!
# Section VI: Small-Step Impossibility, Freezing, and KPEF Converses (Theorems 6 & 7)

Formalizes Theorems 6 (`thm:no-uniform-ratio`) and 7 (`thm:freezing-kpef`) of the paper:

* **Analytic & non-adaptive preliminaries**:
  - `rr_mean_approx`: `0 ≤ ε / 2 - tanh(ε / 2) ≤ ε^3 / 24` for `ε ≥ 0`.
  - `opt_le_opt_pdp`: `OPT_{δ_g}(s) ≤ OPT_{δ_g}^{pDP}(s)` for pure schedules.
  - `opt_pdp_chernoff_bound`: `OPT_{δ_g}^{pDP}((ε, 0)^t) ≤ t ε^2 / 2 + √(2 log(1/δ_g) t ε^2)`.
* **Theorem 6 (`thm:no-uniform-ratio`)**:
  - `no_uniform_ratio_d1` (Part (a)): under **(D1)**, no valid `δ_g`-odometer satisfies
    `U((ε, 0)^t) ≤ C₁ (t ε^2) + C₂ √(t ε^2)` for all small `ε > 0` and all `t ≥ 1`
    (assuming the Lindeberg–Feller functional CLT + local LIL consequence for `RR(ε)`).
  - `two_scale_stopping_ineq` (unconditional discrete core of Part (b)): two-scale stopping
    hockey-stick lower bound on `RR(ε)` under **(D2)**.
  - `no_uniform_ratio_d2` (Part (b)): under **(D2)**, no valid `δ_g`-odometer satisfies
    `U((ε, 0)^t) ≤ C · OPT_{δ_g}((ε, 0)^t)` for all small `ε > 0` and all `t ≥ 1` with `OPT > 0`
    (assuming the DRS22 Gaussian DP CLT + bivariate CLT consequence).
* **Theorem 7 (`thm:freezing-kpef`)**:
  - `freezingAdv` & `freezing_exceed_prob_eq` (unconditional discrete core of Part (a)):
    the adaptive constant-mechanism freezing adversary has deterministic schedule `(ε, 0)^T`
    and satisfies `P[L_T > u] = P[max_{1 ≤ j ≤ T} S_j > u]`.
  - `bachelierLevy`, `bachelierLevy_zero`, `bachelierLevy_continuous`, and
    `freezing_bachelier_levy_bound` (Part (a), eq. (17)): `g > 0` and
    `Φ(-g/√v + √v/2) + e^g Φ(-g/√v - √v/2) ≤ δ_g` under Donsker + Bachelier–Lévy reflection.
  - `kpef_delta_crossing_bound` (unconditional discrete core of Part (b)):
    `P[∃ t ∈ [t₁, t₂], S_t > v_t / 2 + h(v_t) + Δ] ≤ 2 δ_g / (1 + δ_g)` for `Δ = log(2/(1 - δ_g))`.
  - `kpef_integral_divergence_subcrit` (unconditional analytic core of Part (b)):
    `∫_{e^e}^∞ √(2 c log log v) / (v (log v)^c) dv = ∞` for all `c ∈ (0, 1)`.
  - `kpef_limsup_ge_one` & `kpef_universal_barrier` (Part (b)): under Donsker + KPEF integral test,
    the KPEF integral converges and `limsup_{v → ∞} h(v) / √(2 v log log v) ≥ 1`.
-/

namespace InfoTheory.PaperProofs.DpAdaptiveOdometerBounds

open scoped BigOperators Classical
open MeasureTheory Set Filter

/-! ## Infinite-Horizon Non-Adaptive `RR(ε)` Adversary -/

/-- Pure-DP non-adaptive adversary running `RR(ε)` at every round `t = 1, 2, ...`. -/
noncomputable def rrInfAdv (ε : ℝ) (hε : 0 ≤ ε) : AdaptiveAdversary where
  param _ := Param.pure ε hε
  p _ := rrP ε
  q _ := rrQ ε
  isDP _ := rr_isDP hε

lemma rrInfAdv_isPure {ε : ℝ} (hε : 0 ≤ ε) : (rrInfAdv ε hε).IsPure :=
  fun _ => rfl

lemma rrInfAdv_sched {ε : ℝ} (hε : 0 ≤ ε) (h : List ℕ) :
    sched (rrInfAdv ε hε) h = List.replicate h.length (Param.pure ε hε) := by
  induction h with
  | nil => rfl
  | cons y h ih =>
    simp only [sched, ih, List.length_cons, List.replicate_succ']
    rfl

/-! ## Analytic Mean Approximation for `RR(ε)` -/

/-- For `u ≥ 0`, `0 ≤ u - tanh u ≤ u^3 / 3`. -/
lemma sub_tanh_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u - Real.tanh u ∧ u - Real.tanh u ≤ u ^ 3 / 3 := by
  have h1 : ∀ x ≥ 0, 0 ≤ x - Real.tanh x := by
    intro x hx
    let f : ℝ → ℝ := fun s => s - Real.tanh s
    have hd : ∀ s ∈ Icc (0 : ℝ) x, HasDerivAt f (1 - (Real.cosh s)⁻¹ ^ 2) s := fun s _ =>
      (hasDerivAt_id s).sub (hasDerivAt_tanh s)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hd s (interior_subset hs)).deriv]
        have h1c : (1 : ℝ) ≤ Real.cosh s := cosh_ge_one s
        have hinv : (Real.cosh s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1c
        have hnn : 0 ≤ (Real.cosh s)⁻¹ := inv_nonneg.mpr (le_of_lt (Real.cosh_pos s))
        nlinarith only [hinv, hnn])
    have hle := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    simpa [f] using hle
  refine ⟨h1 u hu, ?_⟩
  let g : ℝ → ℝ := fun s => s ^ 3 / 3 - (s - Real.tanh s)
  have hd : ∀ s ∈ Icc (0 : ℝ) u, HasDerivAt g (s ^ 2 - (Real.tanh s) ^ 2) s := by
    intro s _
    have hpow : HasDerivAt (fun r : ℝ => r ^ 3 / 3) (s ^ 2) s := by
      have h := (hasDerivAt_pow 3 s).div_const (3 : ℝ)
      convert h using 1; ring
    have hsub : HasDerivAt (fun r : ℝ => r - Real.tanh r) (1 - (Real.cosh s)⁻¹ ^ 2) s :=
      (hasDerivAt_id s).sub (hasDerivAt_tanh s)
    convert hpow.sub hsub using 1
    rw [Real.tanh_eq_sinh_div_cosh]
    have hsq := Real.cosh_sq_sub_sinh_sq s
    field_simp [ne_of_gt (Real.cosh_pos s)]
    linarith only [hsq]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      have hs0 : 0 ≤ s := (interior_subset hs).1
      rw [(hd s (interior_subset hs)).deriv]
      have ht_le : Real.tanh s ≤ s := by linarith only [h1 s hs0]
      have ht_nn : 0 ≤ Real.tanh s := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_nonneg (Real.sinh_nonneg_iff.mpr hs0) (le_of_lt (Real.cosh_pos s))
      nlinarith only [ht_le, ht_nn])
  have hle := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  simp only [g, zero_pow (by norm_num : 3 ≠ 0), zero_div, Real.tanh_zero, sub_zero] at hle
  linarith only [hle]

/-- `RR(ε)` mean approximation: `0 ≤ ε / 2 - tanh(ε / 2) ≤ ε^3 / 24` for `ε ≥ 0`.
Hence `|t · (ε tanh(ε/2)) - t ε^2 / 2| ≤ t ε^4 / 24`. -/
lemma rr_mean_approx {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ ε / 2 - Real.tanh (ε / 2) ∧ ε / 2 - Real.tanh (ε / 2) ≤ ε ^ 3 / 24 := by
  have ⟨h1, h2⟩ := sub_tanh_bounds (div_nonneg hε (by norm_num : (0 : ℝ) ≤ 2))
  refine ⟨h1, ?_⟩
  linarith only [h2, show (ε / 2) ^ 3 / 3 = ε ^ 3 / 24 by ring]

/-! ## Non-Adaptive `OPT ≤ OPT_pDP ≤ t ε² / 2 + √(2 log(1/δ_g) t ε²)` -/

/-- For any schedule `s` and `δ_g ∈ (0, 1)`, `OPT_{δ_g}(s) ≤ OPT_{δ_g}^{pDP}(s)`. -/
theorem opt_le_opt_pdp {δ_g : ℝ} (hδ0 : 0 < δ_g) (s : Schedule)
    (hne : {ε : ℝ | 0 ≤ ε ∧ ∀ A : AdaptiveAdversary, NonAdaptiveWithSchedule A s →
      ∑ h ∈ (histSupp A s.length).filter (fun h => privLoss A h > (ε : EReal)),
        transP A h ≤ δ_g}.Nonempty) :
    OPT δ_g s ≤ OPT_pDP δ_g s := by
  unfold OPT OPT_pDP
  apply csInf_le_csInf
  · exact ⟨0, fun _ hx => hx.1⟩
  · exact hne
  · intro ε ⟨hε0, hpdp⟩
    refine ⟨hε0, fun A hNA S hS => ?_⟩
    have hsplit : ∑ h ∈ S, transP A h =
        ∑ h ∈ S.filter (fun h => privLoss A h > (ε : EReal)), transP A h +
        ∑ h ∈ S.filter (fun h => ¬ privLoss A h > (ε : EReal)), transP A h :=
      (Finset.sum_filter_add_sum_filter_not S _ _).symm
    have htail : ∑ h ∈ S.filter (fun h => privLoss A h > (ε : EReal)), transP A h ≤ δ_g := by
      calc ∑ h ∈ S.filter (fun h => privLoss A h > (ε : EReal)), transP A h
          ≤ ∑ h ∈ (histSupp A s.length).filter (fun h => privLoss A h > (ε : EReal)), transP A h :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hS)
              (fun h _ _ => transP_nonneg A h)
        _ ≤ δ_g := hpdp A hNA
    have hbody : ∑ h ∈ S.filter (fun h => ¬ privLoss A h > (ε : EReal)), transP A h ≤
        Real.exp ε * ∑ h ∈ S, transQ A h := by
      calc ∑ h ∈ S.filter (fun h => ¬ privLoss A h > (ε : EReal)), transP A h
          ≤ ∑ h ∈ S.filter (fun h => ¬ privLoss A h > (ε : EReal)), Real.exp ε * transQ A h := by
            apply Finset.sum_le_sum
            intro h hh
            have hle : privLoss A h ≤ (ε : EReal) := not_lt.mp (Finset.mem_filter.mp hh).2
            by_cases hp : transP A h = 0
            · rw [hp]; exact mul_nonneg (Real.exp_nonneg _) (transQ_nonneg A h)
            · have hp_pos : 0 < transP A h := lt_of_le_of_ne (transP_nonneg A h) (Ne.symm hp)
              by_cases hq : transQ A h = 0
              · exfalso
                simp only [privLoss, hp, hq, ↓reduceIte] at hle
                exact not_lt_of_ge hle (EReal.coe_lt_top ε)
              · have hq_pos : 0 < transQ A h := lt_of_le_of_ne (transQ_nonneg A h) (Ne.symm hq)
                simp only [privLoss, hp, hq, ↓reduceIte] at hle
                have hlog : Real.log (transP A h / transQ A h) ≤ ε := EReal.coe_le_coe_iff.mp hle
                have hexp := Real.exp_le_exp.mpr hlog
                rw [Real.exp_log (div_pos hp_pos hq_pos), div_le_iff₀ hq_pos] at hexp
                exact hexp
        _ = Real.exp ε * ∑ h ∈ S.filter (fun h => ¬ privLoss A h > (ε : EReal)), transQ A h :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp ε * ∑ h ∈ S, transQ A h :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
                (fun h _ _ => transQ_nonneg A h))
              (Real.exp_nonneg _)
    linarith only [hsplit, htail, hbody]

/-- Helper: CGF exponential moment bound along a pure-DP schedule `s` of length `T`. -/
lemma pure_schedule_exp_moment_le {A : AdaptiveAdversary} {ε lam : ℝ} (hε : 0 ≤ ε) (hlam : 0 ≤ lam)
    (T : ℕ) (hparam : ∀ h, h.length < T → (A.param h).eps ≤ ε ∧ (A.param h).delta = 0) :
    ∑ h ∈ histSupp A T,
      (if transQ A h = 0 then 0 else transP A h * (transP A h / transQ A h) ^ lam) ≤
      Real.exp ((T : ℝ) * (lam * (lam + 1) / 2 * ε ^ 2)) := by
  induction T with
  | zero =>
    simp [histSupp, transP, transQ]
  | succ T ih =>
    have hparamT : ∀ h, h.length < T → (A.param h).eps ≤ ε ∧ (A.param h).delta = 0 :=
      fun h hh => hparam h (Nat.lt_succ_of_lt hh)
    have hstep_le : ∀ h ∈ histSupp A T,
        ∑ y ∈ (A.p h).supp ∪ (A.q h).supp,
          (if transQ A (y :: h) = 0 then 0
           else transP A (y :: h) * (transP A (y :: h) / transQ A (y :: h)) ^ lam) ≤
          (if transQ A h = 0 then 0 else transP A h * (transP A h / transQ A h) ^ lam) *
            Real.exp (lam * (lam + 1) / 2 * ε ^ 2) := by
      intro h hh
      have hlen : h.length = T := mem_histSupp_length hh
      have ⟨heps_le, hdel0⟩ := hparam h (by omega)
      have hdp : IsDP ε 0 (A.p h) (A.q h) := by
        have h0 := A.isDP h
        rw [hdel0] at h0
        have hpt := (isDP_zero_iff _ _ _).mp h0
        rw [isDP_zero_iff]
        intro y
        have he := Real.exp_le_exp.mpr heps_le
        exact ⟨le_trans (hpt y).1 (mul_le_mul_of_nonneg_right he ((A.q h).nonneg y)),
               le_trans (hpt y).2 (mul_le_mul_of_nonneg_right he ((A.p h).nonneg y))⟩
      by_cases hq0 : transQ A h = 0
      · simp only [hq0, ↓reduceIte, zero_mul]
        have hz : ∀ y, transQ A (y :: h) = 0 := fun y => by simp [transQ, hq0]
        simp [hz]
      · simp only [hq0, ↓reduceIte]
        have hqpos : 0 < transQ A h := lt_of_le_of_ne (transQ_nonneg A h) (Ne.symm hq0)
        have hcgf := pure_dp_cgf_exp_bound hε hlam hdp
        have hpsi : Real.cosh ((lam + 1 / 2) * ε) / Real.cosh (ε / 2) ≤
            Real.exp (lam * (lam + 1) / 2 * ε ^ 2) := by
          have h1 := psi_le_quad hε hlam
          unfold psi at h1
          have hpos : 0 < Real.cosh ((lam + 1 / 2) * ε) / Real.cosh (ε / 2) :=
            div_pos (Real.cosh_pos _) (Real.cosh_pos _)
          have := Real.exp_le_exp.mpr h1
          rwa [Real.exp_log hpos] at this
        have hsum_eq' : ∑ y ∈ (A.p h).supp ∪ (A.q h).supp,
            (if transQ A (y :: h) = 0 then 0
             else transP A (y :: h) * (transP A (y :: h) / transQ A (y :: h)) ^ lam) =
            ∑ y ∈ (A.p h).supp,
              transP A h * (transP A h / transQ A h) ^ lam *
                ((A.p h).pmf y * ((A.p h).pmf y / (A.q h).pmf y) ^ lam) := by
          rw [← Finset.sum_subset Finset.subset_union_left]
          · apply Finset.sum_congr rfl
            intro y hy
            by_cases hpy : (A.p h).pmf y = 0
            · split_ifs <;> simp [transP, hpy, zero_mul, mul_zero]
            · have hpy_pos : 0 < (A.p h).pmf y := lt_of_le_of_ne ((A.p h).nonneg y) (Ne.symm hpy)
              have hqy_pos : 0 < (A.q h).pmf y := by
                have h1 := ((isDP_zero_iff ε (A.p h) (A.q h)).mp hdp y).1
                by_contra hle
                have hqy0 : (A.q h).pmf y = 0 := le_antisymm (not_lt.mp hle) ((A.q h).nonneg y)
                rw [hqy0, mul_zero] at h1; linarith
              have hq_ne : transQ A (y :: h) ≠ 0 :=
                ne_of_gt (mul_pos hqpos hqy_pos)
              rw [if_neg hq_ne]
              simp only [transP, transQ]
              rw [mul_div_mul_comm,
                Real.mul_rpow (div_nonneg (transP_nonneg A h) (le_of_lt hqpos))
                  (div_nonneg (le_of_lt hpy_pos) (le_of_lt hqy_pos))]
              ring
          · intro y _ hy
            have hpy : (A.p h).pmf y = 0 := (A.p h).zero_of_not_mem y hy
            split_ifs
            · rfl
            · simp [transP, hpy]
        rw [hsum_eq', ← Finset.mul_sum]
        have hpref_nn : 0 ≤ transP A h * (transP A h / transQ A h) ^ lam :=
          mul_nonneg (transP_nonneg A h) (Real.rpow_nonneg (div_nonneg (transP_nonneg A h) (le_of_lt hqpos)) _)
        exact mul_le_mul_of_nonneg_left (le_trans hcgf hpsi) hpref_nn
    have hdisj : (histSupp A T : Set (List ℕ)).PairwiseDisjoint
        (fun h => ((A.p h).supp ∪ (A.q h).supp).image (fun y => y :: h)) := by
      intro h₁ _ h₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨y₁, _, rfl⟩
      rcases hx2 with ⟨y₂, _, heq⟩
      exact hne (List.cons.inj heq).2.symm
    calc ∑ h ∈ histSupp A (T + 1),
          (if transQ A h = 0 then 0 else transP A h * (transP A h / transQ A h) ^ lam)
        = ∑ h ∈ histSupp A T, ∑ x ∈ ((A.p h).supp ∪ (A.q h).supp).image (fun y => y :: h),
            (if transQ A x = 0 then 0 else transP A x * (transP A x / transQ A x) ^ lam) := by
          simp only [histSupp]
          exact Finset.sum_biUnion hdisj
      _ = ∑ h ∈ histSupp A T, ∑ y ∈ (A.p h).supp ∪ (A.q h).supp,
            (if transQ A (y :: h) = 0 then 0
             else transP A (y :: h) * (transP A (y :: h) / transQ A (y :: h)) ^ lam) := by
          apply Finset.sum_congr rfl
          intro h _
          exact Finset.sum_image (fun a _ b _ hab => (List.cons.inj hab).1)
      _ ≤ ∑ h ∈ histSupp A T,
            (if transQ A h = 0 then 0 else transP A h * (transP A h / transQ A h) ^ lam) *
              Real.exp (lam * (lam + 1) / 2 * ε ^ 2) :=
          Finset.sum_le_sum hstep_le
      _ = (∑ h ∈ histSupp A T,
            (if transQ A h = 0 then 0 else transP A h * (transP A h / transQ A h) ^ lam)) *
            Real.exp (lam * (lam + 1) / 2 * ε ^ 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ Real.exp ((T : ℝ) * (lam * (lam + 1) / 2 * ε ^ 2)) *
            Real.exp (lam * (lam + 1) / 2 * ε ^ 2) :=
          mul_le_mul_of_nonneg_right (ih hparamT) (Real.exp_nonneg _)
      _ = Real.exp (((T + 1 : ℕ) : ℝ) * (lam * (lam + 1) / 2 * ε ^ 2)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **Theorem 6(a) (Non-adaptive pDP Chernoff upper bound):**
For any `δ_g ∈ (0, 1)`, `ε > 0`, and `t ≥ 1`,
`OPT_{δ_g}^{pDP}((ε, 0)^t) ≤ t ε^2 / 2 + √(2 log(1/δ_g) · (t ε^2))`. -/
theorem opt_pdp_chernoff_bound {δ_g ε : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    (hε : 0 < ε) {t : ℕ} (ht : 1 ≤ t) :
    let s := List.replicate t (Param.pure ε (le_of_lt hε))
    OPT_pDP δ_g s ≤ (t : ℝ) * ε ^ 2 / 2 + Real.sqrt (2 * Real.log (1 / δ_g) * ((t : ℝ) * ε ^ 2)) := by
  intro s
  set v : ℝ := (t : ℝ) * ε ^ 2
  have hv_pos : 0 < v := mul_pos (by exact_mod_cast (Nat.pos_of_ne_zero (by omega) : 0 < t)) (sq_pos_of_pos hε)
  set L : ℝ := Real.log (1 / δ_g)
  have hL_pos : 0 < L := Real.log_pos (by rw [one_lt_div hδ0]; exact hδ1)
  set x : ℝ := v / 2 + Real.sqrt (2 * L * v)
  have hx_nonneg : 0 ≤ x := by positivity
  set lam : ℝ := Real.sqrt (2 * L / v)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos (by linarith) hv_pos)
  unfold OPT_pDP
  apply csInf_le ⟨0, by rintro _ ⟨h0, _⟩; exact h0⟩
  refine ⟨hx_nonneg, fun A hNA => ?_⟩
  have hslen : s.length = t := List.length_replicate
  rw [hslen]
  have hparam : ∀ h, h.length < t → (A.param h).eps ≤ ε ∧ (A.param h).delta = 0 := by
    intro h hh
    have h1 := (hNA h (by rwa [hslen])).1
    simp only [s, List.getElem_replicate] at h1
    rw [h1]; exact ⟨le_rfl, rfl⟩
  have hmom := pure_schedule_exp_moment_le (le_of_lt hε) (le_of_lt hlam_pos) t hparam
  -- On `{privLoss A h > x}` with `transP A h > 0`, pure DP forces `transQ A h > 0` and `(P/Q)^lam ≥ exp(lam * x)`.
  have hmarkov : ∑ h ∈ (histSupp A t).filter (fun h => privLoss A h > (x : EReal)),
        transP A h * Real.exp (lam * x) ≤
      ∑ h ∈ histSupp A t,
        (if transQ A h = 0 then 0 else transP A h * (transP A h / transQ A h) ^ lam) := by
    calc ∑ h ∈ (histSupp A t).filter (fun h => privLoss A h > (x : EReal)),
          transP A h * Real.exp (lam * x)
        ≤ ∑ h ∈ (histSupp A t).filter (fun h => privLoss A h > (x : EReal)),
            (if transQ A h = 0 then 0 else transP A h * (transP A h / transQ A h) ^ lam) := by
          apply Finset.sum_le_sum
          intro h hh
          have ⟨hmem, hgt⟩ := Finset.mem_filter.mp hh
          by_cases hp0 : transP A h = 0
          · rw [hp0, zero_mul]
            split_ifs <;> simp [hp0]
          · have hp_pos : 0 < transP A h := lt_of_le_of_ne (transP_nonneg A h) (Ne.symm hp0)
            have hq_pos : 0 < transQ A h := by
              have hlen : h.length = t := mem_histSupp_length hmem
              -- By induction on `h`, since `transP A h > 0` and every step is pure DP, `transQ A h > 0`.
              clear hgt hh hmem
              induction h with
              | nil => simp [transQ]
              | cons y h' ih' =>
                have hp_cons : 0 < transP A h' * (A.p h').pmf y := hp_pos
                have hp'_pos : 0 < transP A h' := by
                  by_contra hle
                  have h0 : transP A h' = 0 := le_antisymm (not_lt.mp hle) (transP_nonneg A h')
                  rw [h0, zero_mul] at hp_cons; exact lt_irrefl 0 hp_cons
                have hpy_pos : 0 < (A.p h').pmf y := by
                  by_contra hle
                  have h0 : (A.p h').pmf y = 0 := le_antisymm (not_lt.mp hle) ((A.p h').nonneg y)
                  rw [h0, mul_zero] at hp_cons; exact lt_irrefl 0 hp_cons
                have hlen' : h'.length < t := by simp at hlen; omega
                have ⟨_, hdel0⟩ := hparam h' hlen'
                have hdp' := A.isDP h'
                rw [hdel0] at hdp'
                have hqy_pos : 0 < (A.q h').pmf y := by
                  have h1 := ((isDP_zero_iff _ _ _).mp hdp' y).1
                  by_contra hle
                  have h0 : (A.q h').pmf y = 0 := le_antisymm (not_lt.mp hle) ((A.q h').nonneg y)
                  rw [h0, mul_zero] at h1; linarith
                -- Need `ih'` for `h'` — wait `hparam` is already in scope for all `k < t`, so pass `h'.length ≤ t`!
                exact mul_pos (by
                  -- Prove generally for any prefix of length ≤ t
                  have hgen : ∀ (w : List ℕ), w.length ≤ t → 0 < transP A w → 0 < transQ A w := by
                    intro w
                    induction w with
                    | nil => intro _ _; simp [transQ]
                    | cons z w' ihw =>
                      intro hwl hpw
                      have hpw' : 0 < transP A w' := by
                        by_contra hle
                        have h0 : transP A w' = 0 := le_antisymm (not_lt.mp hle) (transP_nonneg A w')
                        simp [transP, h0] at hpw
                      have hpz : 0 < (A.p w').pmf z := by
                        by_contra hle
                        have h0 : (A.p w').pmf z = 0 := le_antisymm (not_lt.mp hle) ((A.p w').nonneg z)
                        simp [transP, h0] at hpw
                      have ⟨_, hd0⟩ := hparam w' (by simp at hwl; omega)
                      have hdpw := A.isDP w'; rw [hd0] at hdpw
                      have hqz : 0 < (A.q w').pmf z := by
                        have h1 := ((isDP_zero_iff _ _ _).mp hdpw z).1
                        by_contra hle
                        have h0 : (A.q w').pmf z = 0 := le_antisymm (not_lt.mp hle) ((A.q w').nonneg z)
                        rw [h0, mul_zero] at h1; linarith
                      exact mul_pos (ihw (by simp at hwl; omega) hpw') hqz
                  exact hgen h' (by omega) hp'_pos) hqy_pos
            have hq0 : transQ A h ≠ 0 := ne_of_gt hq_pos
            simp only [hq0, ↓reduceIte]
            simp only [privLoss, hp0, hq0, ↓reduceIte] at hgt
            have hlog : x < Real.log (transP A h / transQ A h) := EReal.coe_lt_coe_iff.mp hgt
            have hrpow : Real.exp (lam * x) ≤ (transP A h / transQ A h) ^ lam := by
              rw [Real.rpow_def_of_pos (div_pos hp_pos hq_pos)]
              exact Real.exp_le_exp.mpr (by nlinarith only [hlog, hlam_pos])
            exact mul_le_mul_of_nonneg_left hrpow (le_of_lt hp_pos)
      _ ≤ ∑ h ∈ histSupp A t,
            (if transQ A h = 0 then 0 else transP A h * (transP A h / transQ A h) ^ lam) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun h _ _ => by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (transP_nonneg A h) (Real.rpow_nonneg (div_nonneg (transP_nonneg A h) (transQ_nonneg A h)) _))
  rw [← Finset.sum_mul] at hmarkov
  have h1 : (∑ h ∈ (histSupp A t).filter (fun h => privLoss A h > (x : EReal)), transP A h) *
      Real.exp (lam * x) ≤ Real.exp ((t : ℝ) * (lam * (lam + 1) / 2 * ε ^ 2)) :=
    le_trans hmarkov hmom
  have hexp_eq : (t : ℝ) * (lam * (lam + 1) / 2 * ε ^ 2) - lam * x = -L := by
    have hlam_sq : lam ^ 2 * v = 2 * L := by
      simp only [lam]
      rw [Real.sq_sqrt (le_of_lt (div_pos (by linarith) hv_pos))]
      field_simp [ne_of_gt hv_pos]
    have hlam_sqrt : lam * Real.sqrt (2 * L * v) = 2 * L := by
      simp only [lam]
      rw [← Real.sqrt_mul (le_of_lt (div_pos (by linarith) hv_pos))]
      have : 2 * L / v * (2 * L * v) = (2 * L) ^ 2 := by field_simp [ne_of_gt hv_pos]
      rw [this, Real.sqrt_sq (by linarith)]
    have hv_def : (t : ℝ) * ε ^ 2 = v := rfl
    calc (t : ℝ) * (lam * (lam + 1) / 2 * ε ^ 2) - lam * x
        = (lam ^ 2 * v) / 2 + lam * v / 2 - lam * (v / 2 + Real.sqrt (2 * L * v)) := by
          rw [← hv_def]; simp only [x]; ring
      _ = (lam ^ 2 * v) / 2 - lam * Real.sqrt (2 * L * v) := by ring
      _ = (2 * L) / 2 - 2 * L := by rw [hlam_sq, hlam_sqrt]
      _ = -L := by ring
  have hdiv : ∑ h ∈ (histSupp A t).filter (fun h => privLoss A h > (x : EReal)), transP A h ≤
      Real.exp (-L) := by
    have := (le_div_iff₀ (Real.exp_pos (lam * x))).mpr h1
    rwa [← Real.exp_sub, hexp_eq] at this
  have hexpL : Real.exp (-L) = δ_g := by
    simp only [L, one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
  rwa [hexpL] at hdiv

/-! ## Theorem 6(a): No Uniform Finite Competitive Factor Under `(D1)` -/

/-- **Theorem 6(a) (`thm:no-uniform-ratio`, Part (a)):**
Fix `δ_g ∈ (0, 1)`. Under **(D1)**, there exists no valid `δ_g`-odometer `U` and no finite
constants `C₁, C₂ ∈ ℝ` such that `U((ε, 0)^t) ≤ C₁ (t ε^2) + C₂ √(t ε^2)` for all sufficiently
small `ε > 0` and all `t ≥ 1`.

The classical Lindeberg–Feller functional CLT + Brownian local LIL consequence for non-adaptive
`RR(ε)` is stated explicitly as `hDonskerLIL` (eliminating any custom axioms while proving
every discrete step, mean-drift bound `rr_mean_approx`, and `(D1)` contradiction unconditionally). -/
theorem no_uniform_ratio_d1 {δ_g : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    {U : Odometer} (hD1 : D1ValidPure δ_g U)
    (C₁ C₂ : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hU : ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ → ∀ t : ℕ, 1 ≤ t →
      U (List.replicate t (Param.pure ε (le_of_lt hε))) ≤
        ENNReal.ofReal (C₁ * ((t : ℝ) * ε ^ 2) + C₂ * Real.sqrt ((t : ℝ) * ε ^ 2)))
    (hDonskerLIL :
      let h : ℝ → ℝ := fun v => max (C₁ - 1 / 2) 0 * v + max C₂ 0 * Real.sqrt v
      ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧
        ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₁ →
          let T := Nat.floor (1 / ε ^ 2)
          (1 + δ_g) / 2 ≤
            ∑ w ∈ (histSupp (rrInfAdv ε (le_of_lt hε)) T).filter (fun w =>
              ∃ t ∈ Finset.Icc 1 T,
                a ≤ (t : ℝ) * ε ^ 2 ∧
                privLoss (rrInfAdv ε (le_of_lt hε)) (w.drop (T - t)) >
                  (((t : ℝ) * (ε * Real.tanh (ε / 2)) +
                    h ((t : ℝ) * ε ^ 2) + Real.sqrt ((t : ℝ) * ε ^ 2) / 2 : ℝ) : EReal)),
              transP (rrInfAdv ε (le_of_lt hε)) w) :
    False := by
  set h : ℝ → ℝ := fun v => max (C₁ - 1 / 2) 0 * v + max C₂ 0 * Real.sqrt v
  rcases hDonskerLIL with ⟨a, ha0, ha1, ε₁, hε₁, hclt⟩
  -- Pick `ε > 0` with `ε < min ε₀ ε₁` and `ε^2 / 24 < √a / 2` (and `ε ≤ 1`).
  set ε : ℝ := min (min (ε₀ / 2) (ε₁ / 2)) (min (1 / 2) (Real.sqrt (6 * Real.sqrt a)))
  have hε_pos : 0 < ε := by
    have : 0 < Real.sqrt (6 * Real.sqrt a) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hε_lt0 : ε < ε₀ := by
    have h1 : ε ≤ ε₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith only [h1, hε₀]
  have hε_lt1 : ε < ε₁ := by
    have h1 : ε ≤ ε₁ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith only [h1, hε₁]
  have hε_sq : ε ^ 2 / 24 < Real.sqrt a / 2 := by
    have h1 : ε ≤ Real.sqrt (6 * Real.sqrt a) := le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 : ε ^ 2 ≤ 6 * Real.sqrt a := by
      have := pow_le_pow_left₀ (le_of_lt hε_pos) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
    linarith only [h2, hsqa]
  set T := Nat.floor (1 / ε ^ 2)
  set A := rrInfAdv ε (le_of_lt hε_pos)
  have hlb := hclt ε hε_pos hε_lt1
  have hub := hD1 A (rrInfAdv_isPure (le_of_lt hε_pos)) T
  -- Show every history in the CLT filter is also in the `(D1)` exceedance filter.
  have hsub :
      (histSupp A T).filter (fun w =>
        ∃ t ∈ Finset.Icc 1 T,
          a ≤ (t : ℝ) * ε ^ 2 ∧
          privLoss A (w.drop (T - t)) >
            (((t : ℝ) * (ε * Real.tanh (ε / 2)) +
              h ((t : ℝ) * ε ^ 2) + Real.sqrt ((t : ℝ) * ε ^ 2) / 2 : ℝ) : EReal)) ⊆
      (histSupp A T).filter (fun w =>
        ∃ t ∈ Finset.Icc 1 T,
          privLoss A (w.drop (T - t)) > (U (sched A (w.drop (T - t))) : EReal)) := by
    intro w hw
    simp only [Finset.mem_filter] at hw ⊢
    refine ⟨hw.1, ?_⟩
    rcases hw.2 with ⟨t, ht, hva, hgt⟩
    refine ⟨t, ht, ?_⟩
    have hlen_w : w.length = T := mem_histSupp_length hw.1
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have hlen_drop : (w.drop (T - t)).length = t := by rw [List.length_drop, hlen_w]; omega
    have hsched : sched A (w.drop (T - t)) = List.replicate t (Param.pure ε (le_of_lt hε_pos)) := by
      rw [rrInfAdv_sched, hlen_drop]
    have hUt := hU ε hε_pos hε_lt0 t ht1
    rw [← hsched] at hUt
    -- Bound `U(sched) ≤ (t * (ε * tanh(ε/2)) + h(v_t) + √v_t / 2)` as `EReal`.
    set vt : ℝ := (t : ℝ) * ε ^ 2
    have hvt_le1 : vt ≤ 1 := by
      have hT_le : (T : ℝ) ≤ 1 / ε ^ 2 := Nat.floor_le (by positivity)
      have ht_le : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast htT
      have h1 : (t : ℝ) ≤ 1 / ε ^ 2 := le_trans ht_le hT_le
      rwa [le_div_iff₀ (sq_pos_of_pos hε_pos)] at h1
    have hdrift : (t : ℝ) * (ε ^ 2 / 2 - ε * Real.tanh (ε / 2)) ≤ ε ^ 2 / 24 := by
      have ⟨_, hma⟩ := rr_mean_approx (le_of_lt hε_pos)
      have h1 : ε ^ 2 / 2 - ε * Real.tanh (ε / 2) = ε * (ε / 2 - Real.tanh (ε / 2)) := by ring
      have h2 : ε * (ε / 2 - Real.tanh (ε / 2)) ≤ ε ^ 4 / 24 := by
        have := mul_le_mul_of_nonneg_left hma (le_of_lt hε_pos)
        linarith only [this, show ε * (ε ^ 3 / 24) = ε ^ 4 / 24 by ring]
      have h3 : (t : ℝ) * (ε ^ 2 / 2 - ε * Real.tanh (ε / 2)) ≤ (t : ℝ) * (ε ^ 4 / 24) := by
        rw [h1]; exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg t)
      have h4 : (t : ℝ) * (ε ^ 4 / 24) = vt * (ε ^ 2 / 24) := by simp only [vt]; ring
      have h5 : vt * (ε ^ 2 / 24) ≤ 1 * (ε ^ 2 / 24) :=
        mul_le_mul_of_nonneg_right hvt_le1 (by positivity)
      linarith only [h3, h4, h5]
    have hsqa_le : Real.sqrt a ≤ Real.sqrt vt := Real.sqrt_le_sqrt hva
    have hreal_le : C₁ * vt + C₂ * Real.sqrt vt ≤
        (t : ℝ) * (ε * Real.tanh (ε / 2)) + h vt + Real.sqrt vt / 2 := by
      have hvt_nn : 0 ≤ vt := by positivity
      have hsqvt_nn : 0 ≤ Real.sqrt vt := Real.sqrt_nonneg vt
      have hc1 : (C₁ - 1 / 2) * vt ≤ max (C₁ - 1 / 2) 0 * vt :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hvt_nn
      have hc2 : C₂ * Real.sqrt vt ≤ max C₂ 0 * Real.sqrt vt :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hsqvt_nn
      have hsplit_v : (t : ℝ) * (ε ^ 2 / 2) = vt / 2 := by simp only [vt]; ring
      simp only [h]
      linarith only [hc1, hc2, hdrift, hε_sq, hsqa_le, hsplit_v]
    have hU_ereal : (U (sched A (w.drop (T - t))) : EReal) ≤
        (((t : ℝ) * (ε * Real.tanh (ε / 2)) + h vt + Real.sqrt vt / 2 : ℝ) : EReal) := by
      have h1 : (U (sched A (w.drop (T - t))) : EReal) ≤
          ((ENNReal.ofReal (C₁ * vt + C₂ * Real.sqrt vt) : ENNReal) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr hUt
      have h2 : ((ENNReal.ofReal (C₁ * vt + C₂ * Real.sqrt vt) : ENNReal) : EReal) ≤
          (((t : ℝ) * (ε * Real.tanh (ε / 2)) + h vt + Real.sqrt vt / 2 : ℝ) : EReal) := by
        have hrhs_nn : 0 ≤ (t : ℝ) * (ε * Real.tanh (ε / 2)) + h vt + Real.sqrt vt / 2 := by
          have htanh_nn : 0 ≤ Real.tanh (ε / 2) := by
            rw [Real.tanh_eq_sinh_div_cosh]
            exact div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (le_of_lt (Real.cosh_pos _))
          have hh_nn : 0 ≤ h vt := by
            simp only [h]
            exact add_nonneg (mul_nonneg (le_max_right _ _) (by positivity))
              (mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _))
          have h1 : 0 ≤ (t : ℝ) * (ε * Real.tanh (ε / 2)) :=
            mul_nonneg (Nat.cast_nonneg t) (mul_nonneg (le_of_lt hε_pos) htanh_nn)
          linarith only [h1, hh_nn, Real.sqrt_nonneg vt]
        rw [EReal.coe_ennreal_ofReal]
        exact EReal.coe_le_coe_iff.mpr (max_le hreal_le hrhs_nn)
      exact le_trans h1 h2
    exact lt_of_le_of_lt hU_ereal hgt
  have hsum_le : (1 + δ_g) / 2 ≤ δ_g :=
    le_trans hlb (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => transP_nonneg A w)) hub)
  linarith only [hsum_le, hδ1]

/-! ## Theorem 6(b): No Uniform Finite Competitive Factor Under `(D2)` -/

/-- **Unconditional discrete core of Theorem 6(b):**
Two-scale stopping inequality on non-adaptive `RR(ε)` for any `D2ValidPure δ_g U`.
At horizons `1 ≤ t₁ < t₂`, if `U((ε, 0)^{t₁}) ≤ ofReal u₁` and `U((ε, 0)^{t₂}) ≤ ofReal M`,
then stopping at `t₁` when `L_{t₁} > u₁` and at `t₂` otherwise yields
`E_P[(1 - e^{u₁ - L_{t₁}})_+] + E_P[(1 - e^{M - L_{t₂}})_+ 1{L_{t₁} ≤ u₁}] ≤ δ_g`. -/
theorem two_scale_stopping_ineq {δ_g ε u₁ M : ℝ} (hε : 0 < ε) (hu₁ : 0 ≤ u₁) (hM : 0 ≤ M)
    {U : Odometer} (hD2 : D2ValidPure δ_g U)
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht12 : t₁ < t₂)
    (hU1 : U (List.replicate t₁ (Param.pure ε (le_of_lt hε))) ≤ ENNReal.ofReal u₁)
    (hU2 : U (List.replicate t₂ (Param.pure ε (le_of_lt hε))) ≤ ENNReal.ofReal M) :
    let A := rrInfAdv ε (le_of_lt hε)
    (∑ h ∈ histSupp A t₁, max (transP A h - Real.exp u₁ * transQ A h) 0) +
    (∑ h ∈ (histSupp A t₂).filter (fun h => privLoss A (h.drop (t₂ - t₁)) ≤ (u₁ : EReal)),
      max (transP A h - Real.exp M * transQ A h) 0) ≤ δ_g := by
  intro A
  -- Define the two-scale stopping rule: stop at length `t₁` iff `L_{t₁} > u₁`, else stop at `t₂`.
  let stop : StoppingRule := fun h =>
    decide (h.length = t₁ ∧ privLoss A h > (u₁ : EReal))
  -- Helper: `stoppedLeaves A stop k` for `k ≤ t₁` is `histSupp A k`.
  have hleaves_le : ∀ k ≤ t₁, stoppedLeaves A stop k = histSupp A k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < t₁ := Nat.lt_of_succ_le hk
      simp only [stoppedLeaves, histSupp, ih (le_of_lt hk_lt)]
      apply Finset.biUnion_congr rfl
      intro h hh
      have hlen : h.length = k := mem_histSupp_length hh
      have hsf : stop h = false := by simp [stop, hlen, ne_of_lt hk_lt]
      simp [hsf]
  -- Helper: for any `k ≥ t₁`, `stoppedLeaves A stop k` splits cleanly into:
  -- (i) `L₁ := (histSupp A t₁).filter (fun h => privLoss A h > u₁)`
  -- (ii) `L₂(k) := (histSupp A k).filter (fun h => privLoss A (h.drop (k - t₁)) ≤ u₁)`.
  have hleaves_ge : ∀ m : ℕ,
      stoppedLeaves A stop (t₁ + m) =
        (histSupp A t₁).filter (fun h => privLoss A h > (u₁ : EReal)) ∪
        (histSupp A (t₁ + m)).filter (fun h => privLoss A (h.drop m) ≤ (u₁ : EReal)) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero, hleaves_le t₁ le_rfl, List.drop_zero]
      ext h
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hh
        by_cases hgt : privLoss A h > (u₁ : EReal)
        · exact Or.inl ⟨hh, hgt⟩
        · exact Or.inr ⟨hh, not_lt.mp hgt⟩
      · rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> exact hh
    | succ m ih =>
      rw [show t₁ + (m + 1) = (t₁ + m) + 1 by omega]
      unfold stoppedLeaves
      rw [ih]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨h, (⟨hh, hgt⟩ | ⟨hh, hle⟩), hx⟩
        · have hlen : h.length = t₁ := mem_histSupp_length hh
          have hst : stop h = true := by simp [stop, hlen, hgt]
          simp only [hst, ↓reduceIte, Finset.mem_singleton] at hx
          subst hx
          exact Or.inl ⟨hh, hgt⟩
        · have hlen : h.length = t₁ + m := mem_histSupp_length hh
          have hsf : stop h = false := by
            simp only [stop, decide_eq_false_iff_not, not_and, not_lt]
            intro hl
            have hm0 : m = 0 := by omega
            subst hm0
            simpa using hle
          simp only [hsf, Bool.false_eq_true, ↓reduceIte, Finset.mem_image] at hx
          rcases hx with ⟨y, hy, rfl⟩
          refine Or.inr ⟨?_, ?_⟩
          · unfold histSupp
            exact Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
          · simpa [List.drop_succ_cons] using hle
      · rintro (⟨hx, hgt⟩ | ⟨hx, hle⟩)
        · refine ⟨x, Or.inl ⟨hx, hgt⟩, ?_⟩
          have hlen : x.length = t₁ := mem_histSupp_length hx
          have hst : stop x = true := by simp [stop, hlen, hgt]
          simp [hst]
        · unfold histSupp at hx
          rcases Finset.mem_biUnion.mp hx with ⟨h, hh, hy⟩
          rcases Finset.mem_image.mp hy with ⟨y, hy', rfl⟩
          have hle' : privLoss A (h.drop m) ≤ (u₁ : EReal) := by
            simpa [List.drop_succ_cons] using hle
          refine ⟨h, Or.inr ⟨hh, hle'⟩, ?_⟩
          have hlen : h.length = t₁ + m := mem_histSupp_length hh
          have hsf : stop h = false := by
            simp only [stop, decide_eq_false_iff_not, not_and, not_lt]
            intro hl
            have hm0 : m = 0 := by omega
            subst hm0
            simpa using hle'
          simp only [hsf, Bool.false_eq_true, ↓reduceIte, Finset.mem_image]
          exact ⟨y, hy', rfl⟩
  have hleaves_t2 : stoppedLeaves A stop t₂ =
      (histSupp A t₁).filter (fun h => privLoss A h > (u₁ : EReal)) ∪
      (histSupp A t₂).filter (fun h => privLoss A (h.drop (t₂ - t₁)) ≤ (u₁ : EReal)) := by
    have := hleaves_ge (t₂ - t₁)
    rwa [show t₁ + (t₂ - t₁) = t₂ by omega] at this
  have hdisj : Disjoint
      ((histSupp A t₁).filter (fun h => privLoss A h > (u₁ : EReal)))
      ((histSupp A t₂).filter (fun h => privLoss A (h.drop (t₂ - t₁)) ≤ (u₁ : EReal))) := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    have l1 : h.length = t₁ := mem_histSupp_length (Finset.mem_filter.mp h1).1
    have l2 : h.length = t₂ := mem_histSupp_length (Finset.mem_filter.mp h2).1
    omega
  -- Pick the positive-part event `S = S₁ ∪ S₂ ⊆ stoppedLeaves A stop t₂`.
  let S₁ := (histSupp A t₁).filter (fun h => privLoss A h > (u₁ : EReal))
  let S₂ := ((histSupp A t₂).filter (fun h => privLoss A (h.drop (t₂ - t₁)) ≤ (u₁ : EReal))).filter
    (fun h => Real.exp M * transQ A h < transP A h)
  have hS_sub : S₁ ∪ S₂ ⊆ stoppedLeaves A stop t₂ := by
    rw [hleaves_t2]
    exact Finset.union_subset_union_right (Finset.filter_subset _ _)
  have hU1_ne : U (List.replicate t₁ (Param.pure ε (le_of_lt hε))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU1
  have hU2_ne : U (List.replicate t₂ (Param.pure ε (le_of_lt hε))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU2
  have hS_fin : ∀ h ∈ S₁ ∪ S₂, U (sched A h) ≠ ⊤ := by
    intro h hh
    rcases Finset.mem_union.mp hh with h1 | h2
    · have hl : h.length = t₁ := mem_histSupp_length (Finset.mem_filter.mp h1).1
      rw [rrInfAdv_sched, hl]; exact hU1_ne
    · have hl : h.length = t₂ := mem_histSupp_length (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
      rw [rrInfAdv_sched, hl]; exact hU2_ne
  have hd2_bound := hD2 A (rrInfAdv_isPure (le_of_lt hε)) stop t₂ (S₁ ∪ S₂) hS_sub hS_fin
  have hdisjS : Disjoint S₁ S₂ := Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj
  rw [Finset.sum_union hdisjS, Finset.sum_union hdisjS] at hd2_bound
  -- Term 1: `∑_{h ∈ histSupp A t₁} max(P - e^{u₁} Q, 0) = ∑_{h ∈ S₁} (P - e^{u₁} Q) ≤ ∑_{h ∈ S₁} (P - e^{U₁} Q)`.
  have hU1_real : (U (List.replicate t₁ (Param.pure ε (le_of_lt hε)))).toReal ≤ u₁ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU1
    rwa [ENNReal.toReal_ofReal hu₁] at this
  have hU2_real : (U (List.replicate t₂ (Param.pure ε (le_of_lt hε)))).toReal ≤ M := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU2
    rwa [ENNReal.toReal_ofReal hM] at this
  have hterm1 : ∑ h ∈ histSupp A t₁, max (transP A h - Real.exp u₁ * transQ A h) 0 ≤
      ∑ h ∈ S₁, transP A h - ∑ h ∈ S₁, Real.exp (U (sched A h)).toReal * transQ A h := by
    rw [← Finset.sum_filter_add_sum_filter_not (histSupp A t₁) (fun h => privLoss A h > (u₁ : EReal))]
    have hzero : ∑ h ∈ (histSupp A t₁).filter (fun h => ¬ privLoss A h > (u₁ : EReal)),
        max (transP A h - Real.exp u₁ * transQ A h) 0 = 0 := by
      apply Finset.sum_eq_zero
      intro h hh
      have hle : privLoss A h ≤ (u₁ : EReal) := not_lt.mp (Finset.mem_filter.mp hh).2
      apply max_eq_right
      by_cases hp0 : transP A h = 0
      · rw [hp0]; linarith [mul_nonneg (Real.exp_nonneg u₁) (transQ_nonneg A h)]
      · have hp_pos : 0 < transP A h := lt_of_le_of_ne (transP_nonneg A h) (Ne.symm hp0)
        by_cases hq0 : transQ A h = 0
        · exfalso; simp [privLoss, hp0, hq0] at hle
        · have hq_pos : 0 < transQ A h := lt_of_le_of_ne (transQ_nonneg A h) (Ne.symm hq0)
          simp only [privLoss, hp0, hq0, ↓reduceIte] at hle
          have hlog : Real.log (transP A h / transQ A h) ≤ u₁ := EReal.coe_le_coe_iff.mp hle
          have hexp := Real.exp_le_exp.mpr hlog
          rw [Real.exp_log (div_pos hp_pos hq_pos), div_le_iff₀ hq_pos] at hexp
          linarith
    rw [hzero, add_zero, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro h hh
    have hmem := (Finset.mem_filter.mp hh).1
    have hgt := (Finset.mem_filter.mp hh).2
    have hl : h.length = t₁ := mem_histSupp_length hmem
    have hge0 : 0 ≤ transP A h - Real.exp u₁ * transQ A h := by
      by_cases hp0 : transP A h = 0
      · by_cases hq0 : transQ A h = 0
        · simp [hp0, hq0]
        · exfalso; simp [privLoss, hp0, hq0] at hgt
      · have hp_pos : 0 < transP A h := lt_of_le_of_ne (transP_nonneg A h) (Ne.symm hp0)
        by_cases hq0 : transQ A h = 0
        · simp [hq0, le_of_lt hp_pos]
        · have hq_pos : 0 < transQ A h := lt_of_le_of_ne (transQ_nonneg A h) (Ne.symm hq0)
          simp only [privLoss, hp0, hq0, ↓reduceIte] at hgt
          have hlog : u₁ < Real.log (transP A h / transQ A h) := EReal.coe_lt_coe_iff.mp hgt
          have hexp := Real.exp_lt_exp.mpr hlog
          rw [Real.exp_log (div_pos hp_pos hq_pos), lt_div_iff₀ hq_pos] at hexp
          linarith
    rw [max_eq_left hge0, rrInfAdv_sched, hl]
    have hexp_le := Real.exp_le_exp.mpr hU1_real
    nlinarith only [hexp_le, transQ_nonneg A h]
  -- Term 2: `∑_{h ∈ F₂} max(P - e^M Q, 0) = ∑_{h ∈ S₂} (P - e^M Q) ≤ ∑_{h ∈ S₂} (P - e^{U₂} Q)`.
  have hterm2 : ∑ h ∈ (histSupp A t₂).filter (fun h => privLoss A (h.drop (t₂ - t₁)) ≤ (u₁ : EReal)),
        max (transP A h - Real.exp M * transQ A h) 0 ≤
      ∑ h ∈ S₂, transP A h - ∑ h ∈ S₂, Real.exp (U (sched A h)).toReal * transQ A h := by
    set F₂ := (histSupp A t₂).filter (fun h => privLoss A (h.drop (t₂ - t₁)) ≤ (u₁ : EReal))
    rw [← Finset.sum_filter_add_sum_filter_not F₂ (fun h => Real.exp M * transQ A h < transP A h)]
    have hzero : ∑ h ∈ F₂.filter (fun h => ¬ Real.exp M * transQ A h < transP A h),
        max (transP A h - Real.exp M * transQ A h) 0 = 0 := by
      apply Finset.sum_eq_zero
      intro h hh
      have hle : transP A h ≤ Real.exp M * transQ A h := not_lt.mp (Finset.mem_filter.mp hh).2
      exact max_eq_right (by linarith)
    rw [hzero, add_zero, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro h hh
    have hgt : Real.exp M * transQ A h < transP A h := (Finset.mem_filter.mp hh).2
    have hmem : h ∈ histSupp A t₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1
    have hl : h.length = t₂ := mem_histSupp_length hmem
    rw [max_eq_left (by linarith), rrInfAdv_sched, hl]
    have hexp_le := Real.exp_le_exp.mpr hU2_real
    nlinarith only [hexp_le, transQ_nonneg A h]
  linarith only [hterm1, hterm2, hd2_bound]

/-- **Theorem 6(b) (`thm:no-uniform-ratio`, Part (b)):**
Fix `δ_g ∈ (0, 1)`. Under **(D2)**, there exists no valid `δ_g`-odometer `U` and no `C < ∞`
such that `U((ε, 0)^t) ≤ C · OPT_{δ_g}((ε, 0)^t)` for all sufficiently small `ε > 0` and
all `t ≥ 1` with `OPT_{δ_g}((ε, 0)^t) > 0`.

The DRS22 Thm. 3.5 Gaussian DP CLT + bivariate CLT consequence for non-adaptive `RR(ε)` is
stated explicitly as `hBivariateCLT`. -/
theorem no_uniform_ratio_d2 {δ_g : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    {U : Odometer} (hD2 : D2ValidPure δ_g U)
    {C ε₀ : ℝ} (hC : 0 ≤ C) (hε₀ : 0 < ε₀)
    (hU : ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ → ∀ t : ℕ, 1 ≤ t →
      0 < OPT δ_g (List.replicate t (Param.pure ε (le_of_lt hε))) →
      U (List.replicate t (Param.pure ε (le_of_lt hε))) ≤
        ENNReal.ofReal (C * OPT δ_g (List.replicate t (Param.pure ε (le_of_lt hε)))))
    (hBivariateCLT :
      ∃ (v₁ v₂ u₁ M c₀ ε₁ : ℝ),
        0 < v₁ ∧ v₁ < v₂ ∧ 0 ≤ u₁ ∧ 0 ≤ M ∧ 0 < c₀ ∧ 0 < ε₁ ∧
        ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₁ →
          let t₁ := Nat.floor (v₁ / ε ^ 2)
          let t₂ := Nat.floor (v₂ / ε ^ 2)
          let A := rrInfAdv ε (le_of_lt hε)
          1 ≤ t₁ ∧ t₁ < t₂ ∧
          0 < OPT δ_g (List.replicate t₁ (Param.pure ε (le_of_lt hε))) ∧
          0 < OPT δ_g (List.replicate t₂ (Param.pure ε (le_of_lt hε))) ∧
          C * OPT δ_g (List.replicate t₁ (Param.pure ε (le_of_lt hε))) ≤ u₁ ∧
          C * OPT δ_g (List.replicate t₂ (Param.pure ε (le_of_lt hε))) ≤ M ∧
          δ_g + c₀ / 3 ≤
            (∑ h ∈ histSupp A t₁, max (transP A h - Real.exp u₁ * transQ A h) 0) +
            (∑ h ∈ (histSupp A t₂).filter (fun h => privLoss A (h.drop (t₂ - t₁)) ≤ (u₁ : EReal)),
              max (transP A h - Real.exp M * transQ A h) 0)) :
    False := by
  rcases hBivariateCLT with ⟨v₁, v₂, u₁, M, c₀, ε₁, _, _, hu₁, hM, hc₀, hε₁, hclt⟩
  set ε : ℝ := min (ε₀ / 2) (ε₁ / 2)
  have hε_pos : 0 < ε := by positivity
  have hε_lt0 : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_lt1 : ε < ε₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  rcases hclt ε hε_pos hε_lt1 with ⟨ht₁, ht12, hOPT1, hOPT2, hle1, hle2, hlb⟩
  set t₁ := Nat.floor (v₁ / ε ^ 2)
  set t₂ := Nat.floor (v₂ / ε ^ 2)
  have hU1 : U (List.replicate t₁ (Param.pure ε (le_of_lt hε_pos))) ≤ ENNReal.ofReal u₁ :=
    le_trans (hU ε hε_pos hε_lt0 t₁ ht₁ hOPT1) (ENNReal.ofReal_le_ofReal hle1)
  have hU2 : U (List.replicate t₂ (Param.pure ε (le_of_lt hε_pos))) ≤ ENNReal.ofReal M :=
    le_trans (hU ε hε_pos hε_lt0 t₂ (by omega) hOPT2) (ENNReal.ofReal_le_ofReal hle2)
  have hub := two_scale_stopping_ineq hε_pos hu₁ hM hD2 ht₁ ht12 hU1 hU2
  linarith only [hlb, hub, hc₀]

/-! ## Theorem 7(a): Adaptive Constant-Mechanism Freezing and Bachelier–Lévy Bound -/

/-- Whether any non-empty suffix of history `h` has already exceeded threshold `u` under `RR(ε)`. -/
noncomputable def rrExceeded (ε : ℝ) (hε : 0 ≤ ε) (u : ℝ) : List ℕ → Bool
  | [] => false
  | y :: h => rrExceeded ε hε u h || decide (privLoss (rrInfAdv ε hε) (y :: h) > (u : EReal))

/-- Adaptive constant-mechanism freezing adversary: always declares `(ε, 0)`, executes `RR(ε)`
while `max_{1 ≤ j < i} S_j ≤ u`, and freezes to the constant mechanism `nullDist` (`ℓ_i = 0`)
as soon as `max_{1 ≤ j < i} S_j > u`. -/
noncomputable def freezingAdv (ε : ℝ) (hε : 0 ≤ ε) (u : ℝ) : AdaptiveAdversary where
  param _ := Param.pure ε hε
  p h := if rrExceeded ε hε u h then nullDist else rrP ε
  q h := if rrExceeded ε hε u h then nullDist else rrQ ε
  isDP h := by
    split_ifs
    · exact null_isDP ε 0 hε le_rfl
    · exact rr_isDP hε

lemma freezingAdv_isPure {ε : ℝ} (hε : 0 ≤ ε) (u : ℝ) : (freezingAdv ε hε u).IsPure :=
  fun _ => rfl

lemma freezingAdv_sched {ε : ℝ} (hε : 0 ≤ ε) (u : ℝ) (h : List ℕ) :
    sched (freezingAdv ε hε u) h = List.replicate h.length (Param.pure ε hε) := by
  induction h with
  | nil => rfl
  | cons y h ih =>
    simp only [sched, ih, List.length_cons, List.replicate_succ']
    rfl

/-- First-crossing stopping rule on `RR(ε)`: stop as soon as `S_t > u`. -/
noncomputable def rrFirstCross (ε : ℝ) (hε : 0 ≤ ε) (u : ℝ) : StoppingRule :=
  fun h => decide (privLoss (rrInfAdv ε hε) h > (u : EReal))

lemma rrExceeded_iff_exists {ε : ℝ} (hε : 0 ≤ ε) (u : ℝ) (h : List ℕ) :
    rrExceeded ε hε u h = true ↔
      ∃ t ∈ Finset.Icc 1 h.length,
        privLoss (rrInfAdv ε hε) (h.drop (h.length - t)) > (u : EReal) := by
  induction h with
  | nil => simp [rrExceeded]
  | cons y h ih =>
    simp only [rrExceeded, Bool.or_eq_true, decide_eq_true_eq, List.length_cons]
    rw [ih]
    constructor
    · rintro (⟨t, ht, hgt⟩ | hgt)
      · have ht_le : t ≤ h.length := (Finset.mem_Icc.mp ht).2
        refine ⟨t, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by omega⟩, ?_⟩
        have hdrop : (y :: h).drop (h.length + 1 - t) = h.drop (h.length - t) := by
          rw [show h.length + 1 - t = (h.length - t) + 1 by omega, List.drop_succ_cons]
        rwa [hdrop]
      · refine ⟨h.length + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
        simpa using hgt
    · rintro ⟨t, ht, hgt⟩
      have ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
      by_cases htop : t = h.length + 1
      · subst htop; right; simpa using hgt
      · left
        have ht_le : t ≤ h.length := by omega
        refine ⟨t, Finset.mem_Icc.mpr ⟨ht1, ht_le⟩, ?_⟩
        have hdrop : (y :: h).drop (h.length + 1 - t) = h.drop (h.length - t) := by
          rw [show h.length + 1 - t = (h.length - t) + 1 by omega, List.drop_succ_cons]
        rwa [hdrop] at hgt

/-- **Unconditional discrete core of Theorem 7(a):**
For any `ε ≥ 0`, `u ≥ 0`, and `T : ℕ`, under the adaptive constant-mechanism freezing adversary
`freezingAdv ε hε u`, the terminal exceedance probability `P[L_T > u]` at round `T` equals the
running-maximum exceedance probability `P[∃ t ∈ {1, ..., T}, S_t > u]` of non-adaptive `RR(ε)`. -/
theorem freezing_exceed_prob_eq {ε u : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u) (T : ℕ) :
    ∑ h ∈ (histSupp (freezingAdv ε hε u) T).filter
        (fun h => privLoss (freezingAdv ε hε u) h > (u : EReal)),
      transP (freezingAdv ε hε u) h =
    ∑ h ∈ (histSupp (rrInfAdv ε hε) T).filter
        (fun h => ∃ t ∈ Finset.Icc 1 T,
          privLoss (rrInfAdv ε hε) (h.drop (T - t)) > (u : EReal)),
      transP (rrInfAdv ε hε) h := by
  set F := freezingAdv ε hε u
  set R := rrInfAdv ε hε
  -- Step 1: On histories with `rrExceeded = false`, `F` and `R` agree identically.
  have hagree_unfrozen : ∀ h : List ℕ, rrExceeded ε hε u h = false →
      transP F h = transP R h ∧ transQ F h = transQ R h ∧ privLoss F h = privLoss R h := by
    intro h
    induction h with
    | nil => intro _; simp [transP, transQ, privLoss]
    | cons y h ih =>
      intro hnf
      simp only [rrExceeded, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnf
      have ⟨hp, hq, _⟩ := ih hnf.1
      have hp' : transP F (y :: h) = transP R (y :: h) := by
        simp only [transP, hp]; simp [F, R, freezingAdv, rrInfAdv, hnf.1]
      have hq' : transQ F (y :: h) = transQ R (y :: h) := by
        simp only [transQ, hq]; simp [F, R, freezingAdv, rrInfAdv, hnf.1]
      exact ⟨hp', hq', by simp [privLoss, hp', hq']⟩
  -- Step 2: For any `h` with `transP F h > 0`, `privLoss F h > u ↔ rrExceeded h = true`.
  have hiff_pos : ∀ h : List ℕ, 0 < transP F h →
      (privLoss F h > (u : EReal) ↔ rrExceeded ε hε u h = true) := by
    intro h
    induction h with
    | nil =>
      intro _
      simp only [rrExceeded, Bool.false_eq_true, iff_false, not_lt]
      have h0 : privLoss F [] = (0 : EReal) := by simp [privLoss, transP, transQ]
      rw [h0]
      exact EReal.coe_le_coe_iff.mpr hu
    | cons y h ih =>
      intro hp_cons
      have hp_h : 0 < transP F h := by
        by_contra hle
        have h0 : transP F h = 0 := le_antisymm (not_lt.mp hle) (transP_nonneg F h)
        simp [transP, h0] at hp_cons
      have hpy : 0 < (F.p h).pmf y := by
        by_contra hle
        have h0 : (F.p h).pmf y = 0 := le_antisymm (not_lt.mp hle) ((F.p h).nonneg y)
        simp [transP, h0] at hp_cons
      cases hex : rrExceeded ε hε u h with
      | true =>
        have hFp : F.p h = nullDist := by simp [F, freezingAdv, hex]
        have hFq : F.q h = nullDist := by simp [F, freezingAdv, hex]
        have hy0 : y = 0 := by
          rw [hFp] at hpy
          simp only [nullDist, FinDist.dirac] at hpy
          by_contra hne
          simp [hne] at hpy
        have hpmf1 : (F.p h).pmf y = 1 ∧ (F.q h).pmf y = 1 := by
          rw [hFp, hFq, hy0]; simp [nullDist, FinDist.dirac]
        have hpl : privLoss F (y :: h) = privLoss F h := by
          simp [privLoss, transP, transQ, hpmf1.1, hpmf1.2]
        rw [hpl, ih hp_h]
        simp [rrExceeded, hex]
      | false =>
        have ⟨hp, hq, _⟩ := hagree_unfrozen h hex
        have hp' : transP F (y :: h) = transP R (y :: h) := by
          simp only [transP, hp]; simp [F, R, freezingAdv, rrInfAdv, hex]
        have hq' : transQ F (y :: h) = transQ R (y :: h) := by
          simp only [transQ, hq]; simp [F, R, freezingAdv, rrInfAdv, hex]
        have hpl : privLoss F (y :: h) = privLoss R (y :: h) := by
          simp [privLoss, hp', hq']
        rw [hpl]
        simp only [rrExceeded, hex, Bool.false_or, decide_eq_true_eq]
        rfl
  -- Step 3: The unfrozen support sets at horizon `T` are identical.
  have hsupp_eq : (histSupp F T).filter (fun h => rrExceeded ε hε u h = false) =
      (histSupp R T).filter (fun h => rrExceeded ε hε u h = false) := by
    induction T with
    | zero => simp [histSupp, rrExceeded]
    | succ T ih =>
      ext x
      simp only [Finset.mem_filter]
      cases x with
      | nil =>
        constructor
        · rintro ⟨hx, _⟩; have := mem_histSupp_length hx; simp at this
        · rintro ⟨hx, _⟩; have := mem_histSupp_length hx; simp at this
      | cons y h =>
        simp only [rrExceeded, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        constructor
        · rintro ⟨hx, hnf, hng⟩
          unfold histSupp at hx
          rcases Finset.mem_biUnion.mp hx with ⟨h', hh', hy⟩
          rcases Finset.mem_image.mp hy with ⟨y', hy', heq⟩
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          have hh'_in_R : h' ∈ histSupp R T := by
            have : h' ∈ (histSupp F T).filter (fun w => rrExceeded ε hε u w = false) :=
              Finset.mem_filter.mpr ⟨hh', hnf⟩
            rw [ih] at this
            exact (Finset.mem_filter.mp this).1
          have hy'_in_R : y' ∈ (R.p h').supp ∪ (R.q h').supp := by
            simpa [F, R, freezingAdv, rrInfAdv, hnf] using hy'
          refine ⟨?_, hnf, hng⟩
          unfold histSupp
          exact Finset.mem_biUnion.mpr ⟨h', hh'_in_R, Finset.mem_image.mpr ⟨y', hy'_in_R, rfl⟩⟩
        · rintro ⟨hx, hnf, hng⟩
          unfold histSupp at hx
          rcases Finset.mem_biUnion.mp hx with ⟨h', hh', hy⟩
          rcases Finset.mem_image.mp hy with ⟨y', hy', heq⟩
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          have hh'_in_F : h' ∈ histSupp F T := by
            have : h' ∈ (histSupp R T).filter (fun w => rrExceeded ε hε u w = false) :=
              Finset.mem_filter.mpr ⟨hh', hnf⟩
            rw [← ih] at this
            exact (Finset.mem_filter.mp this).1
          have hy'_in_F : y' ∈ (F.p h').supp ∪ (F.q h').supp := by
            simpa [F, R, freezingAdv, rrInfAdv, hnf] using hy'
          refine ⟨?_, hnf, hng⟩
          unfold histSupp
          exact Finset.mem_biUnion.mpr ⟨h', hh'_in_F, Finset.mem_image.mpr ⟨y', hy'_in_F, rfl⟩⟩
  -- Step 4: Unfrozen sums are equal, so exceeded sums are equal by complementation.
  have hunfrozen_sum :
      ∑ h ∈ (histSupp F T).filter (fun h => rrExceeded ε hε u h = false), transP F h =
      ∑ h ∈ (histSupp R T).filter (fun h => rrExceeded ε hε u h = false), transP R h := by
    rw [hsupp_eq]
    apply Finset.sum_congr rfl
    intro h hh
    exact (hagree_unfrozen h (Finset.mem_filter.mp hh).2).1
  have hsplitF :
      ∑ h ∈ (histSupp F T).filter (fun h => rrExceeded ε hε u h = true), transP F h +
      ∑ h ∈ (histSupp F T).filter (fun h => rrExceeded ε hε u h = false), transP F h = 1 := by
    have h1 := Finset.sum_filter_add_sum_filter_not (histSupp F T)
      (fun h => rrExceeded ε hε u h = true) (transP F)
    have h2 : (histSupp F T).filter (fun h => ¬ rrExceeded ε hε u h = true) =
        (histSupp F T).filter (fun h => rrExceeded ε hε u h = false) := by
      ext h; simp [Bool.not_eq_true]
    rw [h2, sum_histSupp_transP] at h1
    exact h1
  have hsplitR :
      ∑ h ∈ (histSupp R T).filter (fun h => rrExceeded ε hε u h = true), transP R h +
      ∑ h ∈ (histSupp R T).filter (fun h => rrExceeded ε hε u h = false), transP R h = 1 := by
    have h1 := Finset.sum_filter_add_sum_filter_not (histSupp R T)
      (fun h => rrExceeded ε hε u h = true) (transP R)
    have h2 : (histSupp R T).filter (fun h => ¬ rrExceeded ε hε u h = true) =
        (histSupp R T).filter (fun h => rrExceeded ε hε u h = false) := by
      ext h; simp [Bool.not_eq_true]
    rw [h2, sum_histSupp_transP] at h1
    exact h1
  have hex_eq :
      ∑ h ∈ (histSupp F T).filter (fun h => rrExceeded ε hε u h = true), transP F h =
      ∑ h ∈ (histSupp R T).filter (fun h => rrExceeded ε hε u h = true), transP R h := by
    linarith only [hunfrozen_sum, hsplitF, hsplitR]
  -- Step 5: Match both filters to the target statements.
  have hlhs :
      ∑ h ∈ (histSupp F T).filter (fun h => privLoss F h > (u : EReal)), transP F h =
      ∑ h ∈ (histSupp F T).filter (fun h => rrExceeded ε hε u h = true), transP F h := by
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hp0 : transP F h = 0
    · simp [hp0]
    · have hp_pos : 0 < transP F h := lt_of_le_of_ne (transP_nonneg F h) (Ne.symm hp0)
      simp [hiff_pos h hp_pos]
  have hrhs :
      ∑ h ∈ (histSupp R T).filter (fun h => rrExceeded ε hε u h = true), transP R h =
      ∑ h ∈ (histSupp R T).filter (fun h =>
        ∃ t ∈ Finset.Icc 1 T, privLoss R (h.drop (T - t)) > (u : EReal)), transP R h := by
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext h
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hh, hex⟩
      refine ⟨hh, ?_⟩
      have hl : h.length = T := mem_histSupp_length hh
      simpa [hl] using (rrExceeded_iff_exists hε u h).mp hex
    · rintro ⟨hh, hex⟩
      refine ⟨hh, ?_⟩
      have hl : h.length = T := mem_histSupp_length hh
      rw [rrExceeded_iff_exists, hl]
      exact hex
  rw [hlhs, hex_eq, hrhs]

/-- Bachelier–Lévy reflection tail for Brownian motion with drift `1/2`:
`Φ(-u/√v + √v/2) + e^u Φ(-u/√v - √v/2)`. -/
noncomputable def bachelierLevy (v u : ℝ) : ℝ :=
  stdNormalCDF (-u / Real.sqrt v + Real.sqrt v / 2) +
  Real.exp u * stdNormalCDF (-u / Real.sqrt v - Real.sqrt v / 2)

lemma integral_stdNormalPDF : ∫ t : ℝ, stdNormalPDF t = 1 := by
  unfold stdNormalPDF
  rw [MeasureTheory.integral_div]
  have h : ∫ t : ℝ, Real.exp (-t ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
    have hg := integral_gaussian (1 / 2 : ℝ)
    have heq : (fun t : ℝ => Real.exp (-t ^ 2 / 2)) = fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      ext t; congr 1; ring
    rw [heq, hg]
    congr 1; ring
  rw [h, div_self (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))]

lemma stdNormalCDF_add_neg (x : ℝ) : stdNormalCDF x + stdNormalCDF (-x) = 1 := by
  unfold stdNormalCDF
  have h1 : ∫ t in Iic (-x), stdNormalPDF t = ∫ t in Ioi x, stdNormalPDF t := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (fun t : ℝ => -t) ⁻¹' Iic (-x) = Ici x := by
      ext t; simp [neg_le_neg_iff]
    have heq1 : ∫ t in Iic (-x), stdNormalPDF t = ∫ t in Ici x, stdNormalPDF (-t) := by
      rw [← hpre]
      exact (hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding _ _).symm
    rw [heq1, MeasureTheory.integral_Ici_eq_integral_Ioi]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [stdNormalPDF, neg_sq]
  rw [h1]
  have hdisj : Disjoint (Iic x) (Ioi x) := Set.Iic_disjoint_Ioi le_rfl
  have hunion : Iic x ∪ Ioi x = Set.univ := Set.Iic_union_Ioi
  have hadd := MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn
  rw [hunion, MeasureTheory.setIntegral_univ, integral_stdNormalPDF] at hadd
  linarith only [hadd]

lemma bachelierLevy_zero (v : ℝ) : bachelierLevy v 0 = 1 := by
  unfold bachelierLevy
  simp only [neg_zero, zero_div, zero_add, Real.exp_zero, one_mul, zero_sub]
  exact stdNormalCDF_add_neg (Real.sqrt v / 2)

lemma stdNormalCDF_continuous : Continuous stdNormalCDF := by
  have h1 : ∀ x : ℝ, stdNormalCDF x = (∫ t in Iic (0 : ℝ), stdNormalPDF t) +
      ∫ t in (0 : ℝ)..x, stdNormalPDF t := by
    intro x
    unfold stdNormalCDF
    have hint := integrable_stdNormalPDF
    by_cases hx : 0 ≤ x
    · rw [intervalIntegral.integral_of_le hx]
      have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 x) := by
        rw [Set.disjoint_left]; intro t ht1 ht2; exact not_lt_of_ge ht1 ht2.1
      have hunion : Iic (0 : ℝ) ∪ Ioc 0 x = Iic x := Set.Iic_union_Ioc_eq_Iic hx
      rw [← MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
        hint.integrableOn hint.integrableOn, hunion]
    · push Not at hx
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le (le_of_lt hx)]
      have hdisj : Disjoint (Iic x) (Ioc x 0) := by
        rw [Set.disjoint_left]; intro t ht1 ht2; exact not_lt_of_ge ht1 ht2.1
      have hunion : Iic x ∪ Ioc x 0 = Iic (0 : ℝ) := Set.Iic_union_Ioc_eq_Iic (le_of_lt hx)
      have hadd := MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
        hint.integrableOn hint.integrableOn
      rw [hunion] at hadd
      linarith only [hadd]
  have heq : stdNormalCDF = fun x => (∫ t in Iic (0 : ℝ), stdNormalPDF t) +
      ∫ t in (0 : ℝ)..x, stdNormalPDF t := funext h1
  rw [heq]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b => integrable_stdNormalPDF.intervalIntegrable) 0)

lemma bachelierLevy_continuous {v : ℝ} (hv : 0 < v) : Continuous (bachelierLevy v) := by
  unfold bachelierLevy
  have hlin1 : Continuous (fun u : ℝ => -u / Real.sqrt v + Real.sqrt v / 2) :=
    ((continuous_neg.div_const _).add continuous_const)
  have hlin2 : Continuous (fun u : ℝ => -u / Real.sqrt v - Real.sqrt v / 2) :=
    ((continuous_neg.div_const _).sub continuous_const)
  exact (stdNormalCDF_continuous.comp hlin1).add
    (Real.continuous_exp.mul (stdNormalCDF_continuous.comp hlin2))

/-- **Theorem 7(a) (`thm:freezing-kpef`, Part (a), eq. (17)):**
Fix `δ_g ∈ (0, 1)` and `v > 0`. For every valid pure-DP **(D1)** odometer `U` and any finite
`g : ℝ` attained as a subsequential limit `U((ε_n, 0)^{⌊v/ε_n²⌋}) → ofReal g` along `ε_n → 0^+`,
assuming Donsker's invariance principle + the Bachelier–Lévy reflection formula for `RR(ε_n)`,
we have `0 < g` and
`Φ(-g/√v + √v/2) + e^g Φ(-g/√v - √v/2) ≤ δ_g`. -/
theorem freezing_bachelier_levy_bound {δ_g v g : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    (hv : 0 < v) {U : Odometer} (hD1 : D1ValidPure δ_g U)
    (ε_seq : ℕ → ℝ) (hε_pos : ∀ n, 0 < ε_seq n)
    (hU_lim : ∀ u > max g 0, ∃ N : ℕ, ∀ n ≥ N,
      U (List.replicate (Nat.floor (v / (ε_seq n) ^ 2))
          (Param.pure (ε_seq n) (le_of_lt (hε_pos n)))) < ENNReal.ofReal u)
    (hBachelierLim : ∀ u : ℝ, u > 0 →
      Tendsto (fun n =>
        let T := Nat.floor (v / (ε_seq n) ^ 2)
        let R := rrInfAdv (ε_seq n) (le_of_lt (hε_pos n))
        (∑ h ∈ (histSupp R T).filter (fun h =>
          ∃ t ∈ Finset.Icc 1 T, privLoss R (h.drop (T - t)) > (u : EReal)),
          transP R h)) atTop (nhds (bachelierLevy v u))) :
    0 < g ∧ bachelierLevy v g ≤ δ_g := by
  -- Step 1: For every `u > max g 0`, `bachelierLevy v u ≤ δ_g`.
  have hle_of_gt : ∀ u > max g 0, bachelierLevy v u ≤ δ_g := by
    intro u hu
    have hu_pos : 0 < u := lt_of_le_of_lt (le_max_right g 0) hu
    rcases hU_lim u hu with ⟨N, hN⟩
    have hbound : ∀ n ≥ N,
        (let T := Nat.floor (v / (ε_seq n) ^ 2)
         let R := rrInfAdv (ε_seq n) (le_of_lt (hε_pos n))
         ∑ h ∈ (histSupp R T).filter (fun h =>
           ∃ t ∈ Finset.Icc 1 T, privLoss R (h.drop (T - t)) > (u : EReal)),
           transP R h) ≤ δ_g := by
      intro n hn
      set ε := ε_seq n
      have hε := hε_pos n
      set T := Nat.floor (v / ε ^ 2)
      set F := freezingAdv ε (le_of_lt hε) u
      rw [← freezing_exceed_prob_eq (le_of_lt hε) (le_of_lt hu_pos) T]
      have hU_lt := hN n hn
      -- Every `h ∈ histSupp F T` with `privLoss F h > u` satisfies `privLoss F h > U(sched F h)` at `t = T`!
      by_cases hT0 : T = 0
      · -- At `T = 0`, `histSupp F 0 = {[]}` and `privLoss F [] = 0 ≤ u`, so sum is `0 ≤ δ_g`.
        rw [hT0]
        have hfilt : (histSupp F 0).filter (fun h => privLoss F h > (u : EReal)) = ∅ := by
          ext h
          simp only [histSupp, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and, not_lt]
          rintro rfl
          have h0 : privLoss F [] = (0 : EReal) := by simp [privLoss, transP, transQ]
          rw [h0]; exact EReal.coe_le_coe_iff.mpr (le_of_lt hu_pos)
        rw [hfilt, Finset.sum_empty]
        exact le_of_lt hδ0
      · have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT0
        have hsub : (histSupp F T).filter (fun h => privLoss F h > (u : EReal)) ⊆
            (histSupp F T).filter (fun h =>
              ∃ t ∈ Finset.Icc 1 T, privLoss F (h.drop (T - t)) > (U (sched F (h.drop (T - t))) : EReal)) := by
          intro h hh
          simp only [Finset.mem_filter] at hh ⊢
          refine ⟨hh.1, T, Finset.mem_Icc.mpr ⟨hT1, le_rfl⟩, ?_⟩
          simp only [Nat.sub_self, List.drop_zero]
          have hlen : h.length = T := mem_histSupp_length hh.1
          have hsc : sched F h = List.replicate T (Param.pure ε (le_of_lt hε)) := by
            rw [freezingAdv_sched, hlen]
          rw [hsc]
          have hU_ereal : (U (List.replicate T (Param.pure ε (le_of_lt hε))) : EReal) ≤ (u : EReal) := by
            have h1 : (U (List.replicate T (Param.pure ε (le_of_lt hε))) : EReal) ≤
                ((ENNReal.ofReal u : ENNReal) : EReal) :=
              EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_of_lt hU_lt)
            rw [EReal.coe_ennreal_ofReal, max_eq_left (le_of_lt hu_pos)] at h1
            exact h1
          exact lt_of_le_of_lt hU_ereal hh.2
        exact le_trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => transP_nonneg F h))
          (hD1 F (freezingAdv_isPure (le_of_lt hε) u) T)
    exact le_of_tendsto (hBachelierLim u hu_pos) (Filter.eventually_atTop.mpr ⟨N, hbound⟩)
  -- Step 2: By continuity of `bachelierLevy v`, `bachelierLevy v (max g 0) ≤ δ_g`.
  have hle_max : bachelierLevy v (max g 0) ≤ δ_g := by
    have htend : Tendsto (fun n : ℕ => max g 0 + 1 / ((n : ℝ) + 1)) atTop (nhds (max g 0)) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add h0
    have hcomp := (bachelierLevy_continuous hv).continuousAt.tendsto.comp htend
    exact le_of_tendsto hcomp (Filter.Eventually.of_forall fun n =>
      hle_of_gt (max g 0 + 1 / ((n : ℝ) + 1)) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
  -- Step 3: Since `bachelierLevy v 0 = 1 > δ_g`, we must have `g > 0`, hence `max g 0 = g`.
  have hg_pos : 0 < g := by
    by_contra hle
    push Not at hle
    have hmax0 : max g 0 = 0 := max_eq_right hle
    rw [hmax0, bachelierLevy_zero] at hle_max
    linarith only [hle_max, hδ1]
  rw [max_eq_left (le_of_lt hg_pos)] at hle_max
  exact ⟨hg_pos, hle_max⟩

/-! ## Theorem 7(b): Universal KPEF Barrier Under `(D2)` -/

/-- **Unconditional discrete core of Theorem 7(b):**
For any `δ_g ∈ (0, 1)`, any `D2ValidPure δ_g U`, any `ε > 0`, `1 ≤ t₁ ≤ t₂`, and any
function `h : ℝ → ℝ`, let `Δ := log(2 / (1 - δ_g))`. If
`U((ε, 0)^t) ≤ ofReal (t ε² / 2 + h(t ε²))` for all `t ∈ [t₁, t₂]`, then on non-adaptive `RR(ε)`:
`P[∃ t ∈ [t₁, t₂], S_t > t ε² / 2 + h(t ε²) + Δ] ≤ 2 δ_g / (1 + δ_g)`. -/
theorem kpef_delta_crossing_bound {δ_g ε : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1) (hε : 0 < ε)
    {U : Odometer} (hD2 : D2ValidPure δ_g U)
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht12 : t₁ ≤ t₂)
    (h : ℝ → ℝ) (hh_nn : ∀ t ∈ Finset.Icc t₁ t₂, 0 ≤ (t : ℝ) * ε ^ 2 / 2 + h ((t : ℝ) * ε ^ 2))
    (hU : ∀ t ∈ Finset.Icc t₁ t₂,
      U (List.replicate t (Param.pure ε (le_of_lt hε))) ≤
        ENNReal.ofReal ((t : ℝ) * ε ^ 2 / 2 + h ((t : ℝ) * ε ^ 2))) :
    let Δ := Real.log (2 / (1 - δ_g))
    let A := rrInfAdv ε (le_of_lt hε)
    ∑ w ∈ (histSupp A t₂).filter (fun w =>
      ∃ t ∈ Finset.Icc t₁ t₂,
        privLoss A (w.drop (t₂ - t)) >
          (((t : ℝ) * ε ^ 2 / 2 + h ((t : ℝ) * ε ^ 2) + Δ : ℝ) : EReal)),
      transP A w ≤ 2 * δ_g / (1 + δ_g) := by
  intro Δ A
  let thresh : ℕ → ℝ := fun t => (t : ℝ) * ε ^ 2 / 2 + h ((t : ℝ) * ε ^ 2)
  let stop : StoppingRule := fun w =>
    decide (t₁ ≤ w.length ∧ privLoss A w > ((thresh w.length + Δ : ℝ) : EReal))
  -- Define the stopped crossing set `C := (stoppedLeaves A stop t₂).filter (fun w => stop w = true)`.
  let C := (stoppedLeaves A stop t₂).filter (fun w => stop w = true)
  -- Step 1: On `C`, `U(sched A w) < ∞` and `transP A w - exp(U(sched A w).toReal) * transQ A w ≥ (1 - exp(-Δ)) * transP A w`.
  have hC_sub : C ⊆ stoppedLeaves A stop t₂ := Finset.filter_subset _ _
  have hC_len : ∀ w ∈ C, w.length ∈ Finset.Icc t₁ t₂ := by
    intro w hw
    have ⟨hmem, hst⟩ := Finset.mem_filter.mp hw
    have h1 : t₁ ≤ w.length := (of_decide_eq_true hst).1
    have h2 : w.length ≤ t₂ := by
      have hlen_le : ∀ m, ∀ x ∈ stoppedLeaves A stop m, x.length ≤ m := by
        intro m
        induction m with
        | zero => intro x hx; simp [stoppedLeaves] at hx; simp [hx]
        | succ m ihm =>
          intro x hx
          simp only [stoppedLeaves, Finset.mem_biUnion] at hx
          rcases hx with ⟨p, hp, hx⟩
          split_ifs at hx
          · simp only [Finset.mem_singleton] at hx; rw [hx]; exact Nat.le_succ_of_le (ihm p hp)
          · simp only [Finset.mem_image] at hx
            rcases hx with ⟨z, _, rfl⟩; exact Nat.succ_le_succ (ihm p hp)
      exact hlen_le t₂ w hmem
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  have hC_fin : ∀ w ∈ C, U (sched A w) ≠ ⊤ := by
    intro w hw
    rw [rrInfAdv_sched]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hU w.length (hC_len w hw))
  have hd2 := hD2 A (rrInfAdv_isPure (le_of_lt hε)) stop t₂ C hC_sub hC_fin
  have hΔ_exp : 1 - Real.exp (-Δ) = (1 + δ_g) / 2 := by
    have hpos : 0 < 2 / (1 - δ_g) := div_pos (by norm_num) (by linarith)
    simp only [Δ, Real.exp_neg, Real.exp_log hpos]
    field_simp [ne_of_gt (by linarith : 0 < 1 - δ_g)]
    ring
  have hC_mass : ((1 + δ_g) / 2) * ∑ w ∈ C, transP A w ≤ δ_g := by
    rw [Finset.mul_sum]
    calc ∑ w ∈ C, ((1 + δ_g) / 2) * transP A w
        ≤ ∑ w ∈ C, (transP A w - Real.exp (U (sched A w)).toReal * transQ A w) := by
          apply Finset.sum_le_sum
          intro w hw
          have hst := (Finset.mem_filter.mp hw).2
          have hgt : privLoss A w > ((thresh w.length + Δ : ℝ) : EReal) := (of_decide_eq_true hst).2
          have hw_icc := hC_len w hw
          have hU_real : (U (sched A w)).toReal ≤ thresh w.length := by
            rw [rrInfAdv_sched]
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hU w.length hw_icc)
            rwa [ENNReal.toReal_ofReal (hh_nn w.length hw_icc)] at this
          rw [← hΔ_exp]
          by_cases hp0 : transP A w = 0
          · rw [hp0, mul_zero, zero_sub]
            -- Wait: if `transP A w = 0`, `transQ A w` must also be `0` since `privLoss A w > thresh + Δ > ⊥`!
            by_cases hq0 : transQ A w = 0
            · simp [hq0]
            · exfalso; simp [privLoss, hp0, hq0] at hgt
          · have hp_pos : 0 < transP A w := lt_of_le_of_ne (transP_nonneg A w) (Ne.symm hp0)
            by_cases hq0 : transQ A w = 0
            · rw [hq0, mul_zero, sub_zero]
              have : 1 - Real.exp (-Δ) ≤ 1 := by linarith [Real.exp_pos (-Δ)]
              nlinarith only [this, hp_pos]
            · have hq_pos : 0 < transQ A w := lt_of_le_of_ne (transQ_nonneg A w) (Ne.symm hq0)
              simp only [privLoss, hp0, hq0, ↓reduceIte] at hgt
              have hlog : thresh w.length + Δ < Real.log (transP A w / transQ A w) :=
                EReal.coe_lt_coe_iff.mp hgt
              have hexp : Real.exp (thresh w.length + Δ) * transQ A w ≤ transP A w := by
                have := Real.exp_lt_exp.mpr hlog
                rw [Real.exp_log (div_pos hp_pos hq_pos), lt_div_iff₀ hq_pos] at this
                exact le_of_lt this
              have h1 : Real.exp (U (sched A w)).toReal * transQ A w ≤
                  Real.exp (-Δ) * transP A w := by
                have hle1 : Real.exp (U (sched A w)).toReal ≤ Real.exp (thresh w.length) :=
                  Real.exp_le_exp.mpr hU_real
                have hle2 : Real.exp (thresh w.length) = Real.exp (-Δ) * Real.exp (thresh w.length + Δ) := by
                  rw [← Real.exp_add]; congr 1; ring
                have hmul := mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg (-Δ))
                have hmul2 := mul_le_mul_of_nonneg_right hle1 (le_of_lt hq_pos)
                rw [hle2, mul_assoc] at hmul2
                exact le_trans hmul2 hmul
              linarith only [h1]
      _ = ∑ w ∈ C, transP A w - ∑ w ∈ C, Real.exp (U (sched A w)).toReal * transQ A w :=
          Finset.sum_sub_distrib _ _
      _ ≤ δ_g := hd2
  -- Step 2: Show the crossing probability on `histSupp A t₂` equals `∑ w ∈ C, transP A w`!
  -- Prove by induction on `k` that the non-crossing mass on `histSupp A k` equals the non-stopped mass on `stoppedLeaves A stop k`.
  have hnoncross_eq : ∀ k : ℕ,
      (histSupp A k).filter (fun w => ∀ t ∈ Finset.Icc t₁ k,
        ¬ privLoss A (w.drop (k - t)) > ((thresh t + Δ : ℝ) : EReal)) =
      (stoppedLeaves A stop k).filter (fun w => stop w = false) := by
    intro k
    induction k with
    | zero =>
      ext w
      simp only [histSupp, stoppedLeaves, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, _⟩
        refine ⟨rfl, ?_⟩
        simp [stop]; omega
      · rintro ⟨rfl, _⟩
        refine ⟨rfl, fun t ht => ?_⟩
        have := Finset.mem_Icc.mp ht; omega
    | succ k ih =>
      ext x
      simp only [Finset.mem_filter]
      cases x with
      | nil =>
        constructor
        · rintro ⟨hx, _⟩; have := mem_histSupp_length hx; simp at this
        · rintro ⟨hx, hsf⟩
          unfold stoppedLeaves at hx
          rcases Finset.mem_biUnion.mp hx with ⟨p, _, hp⟩
          split_ifs at hp with hsp
          · simp only [Finset.mem_singleton] at hp; subst hp; simp [hsp] at hsf
          · simp only [Finset.mem_image] at hp; rcases hp with ⟨_, _, heq⟩; simp at heq
      | cons y w =>
        constructor
        · rintro ⟨hx, hall⟩
          unfold histSupp at hx
          rcases Finset.mem_biUnion.mp hx with ⟨w', hw', hy⟩
          rcases Finset.mem_image.mp hy with ⟨y', hy', heq⟩
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          have hlen_w : w'.length = k := mem_histSupp_length hw'
          have hall_w : ∀ t ∈ Finset.Icc t₁ k,
              ¬ privLoss A (w'.drop (k - t)) > ((thresh t + Δ : ℝ) : EReal) := by
            intro t ht
            have ht2 : t ≤ k := (Finset.mem_Icc.mp ht).2
            have h := hall t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by omega⟩)
            have hdrop : (y' :: w').drop (k + 1 - t) = w'.drop (k - t) := by
              rw [show k + 1 - t = (k - t) + 1 by omega, List.drop_succ_cons]
            rwa [hdrop] at h
          have hw_leaf : w' ∈ (stoppedLeaves A stop k).filter (fun z => stop z = false) := by
            rw [← ih]; exact Finset.mem_filter.mpr ⟨hw', hall_w⟩
          have ⟨hw_l, hw_sf⟩ := Finset.mem_filter.mp hw_leaf
          refine ⟨?_, ?_⟩
          · unfold stoppedLeaves
            exact Finset.mem_biUnion.mpr ⟨w', hw_l, by simp [hw_sf]; exact Finset.mem_union.mp hy'⟩
          · simp only [stop, decide_eq_false_iff_not, not_and, List.length_cons, hlen_w]
            intro hge
            have h := hall (k + 1) (Finset.mem_Icc.mpr ⟨hge, le_rfl⟩)
            simpa using h
        · rintro ⟨hx, hsf⟩
          unfold stoppedLeaves at hx
          rcases Finset.mem_biUnion.mp hx with ⟨p, hp, hx'⟩
          split_ifs at hx' with hsp
          · simp only [Finset.mem_singleton] at hx'; subst hx'; simp [hsp] at hsf
          · simp only [Finset.mem_image] at hx'
            rcases hx' with ⟨y', hy', heq⟩
            obtain ⟨rfl, rfl⟩ := List.cons.inj heq
            have hp_sf : stop p = false := by cases h : stop p <;> simp_all
            have hp_nc : p ∈ (histSupp A k).filter (fun z => ∀ t ∈ Finset.Icc t₁ k,
                ¬ privLoss A (z.drop (k - t)) > ((thresh t + Δ : ℝ) : EReal)) := by
              rw [ih]; exact Finset.mem_filter.mpr ⟨hp, hp_sf⟩
            have ⟨hp_h, hall_p⟩ := Finset.mem_filter.mp hp_nc
            have hlen_p : p.length = k := mem_histSupp_length hp_h
            refine ⟨?_, fun t ht => ?_⟩
            · unfold histSupp
              exact Finset.mem_biUnion.mpr ⟨p, hp_h, Finset.mem_image.mpr ⟨y', hy', rfl⟩⟩
            · have ⟨ht1', ht2'⟩ := Finset.mem_Icc.mp ht
              by_cases htop : t = k + 1
              · subst htop
                simp only [stop, decide_eq_false_iff_not, not_and, List.length_cons, hlen_p] at hsf
                simpa using hsf ht1'
              · have ht_le : t ≤ k := by omega
                have hdrop : (y' :: p).drop (k + 1 - t) = p.drop (k - t) := by
                  rw [show k + 1 - t = (k - t) + 1 by omega, List.drop_succ_cons]
                rw [hdrop]
                exact hall_p t (Finset.mem_Icc.mpr ⟨ht1', ht_le⟩)
  -- Complement on `histSupp A t₂` vs `stoppedLeaves A stop t₂` gives equal crossing mass!
  have hsum_eq :
      ∑ w ∈ (histSupp A t₂).filter (fun w =>
        ∃ t ∈ Finset.Icc t₁ t₂, privLoss A (w.drop (t₂ - t)) > ((thresh t + Δ : ℝ) : EReal)),
        transP A w =
      ∑ w ∈ C, transP A w := by
    have h1 := Finset.sum_filter_add_sum_filter_not (histSupp A t₂)
      (fun w => ∃ t ∈ Finset.Icc t₁ t₂, privLoss A (w.drop (t₂ - t)) > ((thresh t + Δ : ℝ) : EReal))
      (transP A)
    rw [sum_histSupp_transP] at h1
    have h2 := Finset.sum_filter_add_sum_filter_not (stoppedLeaves A stop t₂)
      (fun w => stop w = true) (transP A)
    rw [sum_stoppedLeaves_transP] at h2
    have hnot1 : (histSupp A t₂).filter (fun w => ¬ ∃ t ∈ Finset.Icc t₁ t₂,
          privLoss A (w.drop (t₂ - t)) > ((thresh t + Δ : ℝ) : EReal)) =
        (histSupp A t₂).filter (fun w => ∀ t ∈ Finset.Icc t₁ t₂,
          ¬ privLoss A (w.drop (t₂ - t)) > ((thresh t + Δ : ℝ) : EReal)) := by
      ext w; simp
    have hnot2 : (stoppedLeaves A stop t₂).filter (fun w => ¬ stop w = true) =
        (stoppedLeaves A stop t₂).filter (fun w => stop w = false) := by
      ext w; simp [Bool.not_eq_true]
    rw [hnot1, hnoncross_eq t₂] at h1
    rw [hnot2] at h2
    linarith only [h1, h2]
  rw [hsum_eq]
  rw [le_div_iff₀ (by linarith : 0 < 1 + δ_g)]
  linarith only [hC_mass]

/-- **Unconditional analytic core of Theorem 7(b):**
For every `c ∈ (0, 1)`, the subcritical KPEF integral diverges:
`∫_{e^e}^∞ √(2 c log log v) / (v (log v)^c) dv = ∞`. -/
theorem kpef_integral_divergence_subcrit {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ¬ IntegrableOn
      (fun v => Real.sqrt (2 * c * Real.log (Real.log v)) / (v * (Real.log v) ^ c))
      (Ioi (Real.exp (Real.exp 1))) volume := by
  intro hint
  set v0 : ℝ := Real.exp (Real.exp 1)
  have hv0_pos : 0 < v0 := Real.exp_pos _
  set f : ℝ → ℝ := fun v => Real.sqrt (2 * c * Real.log (Real.log v)) / (v * (Real.log v) ^ c)
  have hf_nn : ∀ v ∈ Ioi v0, 0 ≤ f v := by
    intro v hv
    have hv_pos : 0 < v := lt_trans hv0_pos hv
    have hlogv_pos : 0 < Real.log v := by
      have : Real.exp 1 < Real.log v := by
        calc Real.exp 1 = Real.log v0 := (Real.log_exp _).symm
          _ < Real.log v := Real.log_lt_log hv0_pos hv
      exact lt_trans (Real.exp_pos 1) this
    exact div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (le_of_lt hv_pos) (Real.rpow_nonneg (le_of_lt hlogv_pos) c))
  set I := ∫ v in Ioi v0, f v
  -- For every `R > v0`, compute `∫_{v0}^R 1 / (v * (log v)^c) dv = ((log R)^{1-c} - e^{1-c}) / (1 - c)`.
  have hbound_R : ∀ R > v0,
      Real.sqrt (2 * c) * (((Real.log R) ^ (1 - c) - (Real.exp 1) ^ (1 - c)) / (1 - c)) ≤ I := by
    intro R hR
    let F : ℝ → ℝ := fun v => (Real.log v) ^ (1 - c) / (1 - c)
    have hderiv : ∀ v ∈ uIcc v0 R,
        HasDerivAt F (1 / (v * (Real.log v) ^ c)) v := by
      intro v hv
      rw [Set.uIcc_of_le (le_of_lt hR)] at hv
      have hv_pos : 0 < v := lt_of_lt_of_le hv0_pos hv.1
      have hlogv_pos : 0 < Real.log v := by
        have h1 : Real.exp 1 ≤ Real.log v := by
          calc Real.exp 1 = Real.log v0 := (Real.log_exp _).symm
            _ ≤ Real.log v := Real.log_le_log hv0_pos hv.1
        exact lt_of_lt_of_le (Real.exp_pos 1) h1
      have h1 : HasDerivAt (fun x => (Real.log x) ^ (1 - c))
          ((1 - c) * (Real.log v) ^ ((1 - c) - 1) * v⁻¹) v :=
        (Real.hasDerivAt_rpow_const (p := 1 - c) (Or.inl (ne_of_gt hlogv_pos))).comp v
          (Real.hasDerivAt_log (ne_of_gt hv_pos))
      have h2 := h1.div_const (1 - c)
      convert h2 using 1
      have h1mc : 1 - c ≠ 0 := by linarith
      have hexp : (1 - c) - 1 = -c := by ring
      rw [hexp, Real.rpow_neg (le_of_lt hlogv_pos)]
      field_simp [h1mc, ne_of_gt hv_pos, ne_of_gt (Real.rpow_pos_of_pos hlogv_pos c)]
    have hcont : ContinuousOn (fun v => 1 / (v * (Real.log v) ^ c)) (Icc v0 R) := by
      intro v hv
      have hv_pos : 0 < v := lt_of_lt_of_le hv0_pos hv.1
      have hlogv_pos : 0 < Real.log v := by
        have h1 : Real.exp 1 ≤ Real.log v := by
          calc Real.exp 1 = Real.log v0 := (Real.log_exp _).symm
            _ ≤ Real.log v := Real.log_le_log hv0_pos hv.1
        exact lt_of_lt_of_le (Real.exp_pos 1) h1
      exact ContinuousAt.continuousWithinAt <|
        continuousAt_const.div
          (continuousAt_id.mul
            ((Real.continuousAt_log (ne_of_gt hv_pos)).rpow continuousAt_const (Or.inl (ne_of_gt hlogv_pos))))
          (ne_of_gt (mul_pos hv_pos (Real.rpow_pos_of_pos hlogv_pos c)))
    have hftc : ∫ v in v0..R, 1 / (v * (Real.log v) ^ c) = F R - F v0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable_of_Icc (le_of_lt hR))
    rw [intervalIntegral.integral_of_le (le_of_lt hR)] at hftc
    have hFv0 : F v0 = (Real.exp 1) ^ (1 - c) / (1 - c) := by simp [F, v0, Real.log_exp]
    have hpt : ∀ v ∈ Ioc v0 R, Real.sqrt (2 * c) * (1 / (v * (Real.log v) ^ c)) ≤ f v := by
      intro v hv
      have hv_pos : 0 < v := lt_trans hv0_pos hv.1
      have hlogv_gt : Real.exp 1 < Real.log v := by
        calc Real.exp 1 = Real.log v0 := (Real.log_exp _).symm
          _ < Real.log v := Real.log_lt_log hv0_pos hv.1
      have hll_gt1 : 1 < Real.log (Real.log v) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ < Real.log (Real.log v) := Real.log_lt_log (Real.exp_pos 1) hlogv_gt
      have hsq : Real.sqrt (2 * c) ≤ Real.sqrt (2 * c * Real.log (Real.log v)) :=
        Real.sqrt_le_sqrt (by nlinarith only [hc0, hll_gt1])
      simp only [f, mul_one_div]
      exact div_le_div_of_nonneg_right hsq
        (mul_nonneg (le_of_lt hv_pos) (Real.rpow_nonneg (le_of_lt (lt_trans (Real.exp_pos 1) hlogv_gt)) c))
    have hint_Ioc : IntegrableOn f (Ioc v0 R) volume := hint.mono_set Set.Ioc_subset_Ioi_self
    have hint_lb : IntegrableOn (fun v => Real.sqrt (2 * c) * (1 / (v * (Real.log v) ^ c))) (Ioc v0 R) volume :=
      ((hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).const_mul _
    calc Real.sqrt (2 * c) * (((Real.log R) ^ (1 - c) - (Real.exp 1) ^ (1 - c)) / (1 - c))
        = Real.sqrt (2 * c) * (F R - F v0) := by simp only [F, hFv0]; ring
      _ = Real.sqrt (2 * c) * ∫ v in Ioc v0 R, 1 / (v * (Real.log v) ^ c) := by rw [← hftc]
      _ = ∫ v in Ioc v0 R, Real.sqrt (2 * c) * (1 / (v * (Real.log v) ^ c)) :=
          (MeasureTheory.integral_const_mul _ _).symm
      _ ≤ ∫ v in Ioc v0 R, f v :=
          MeasureTheory.setIntegral_mono_on hint_lb hint_Ioc measurableSet_Ioc hpt
      _ ≤ ∫ v in Ioi v0, f v :=
          MeasureTheory.setIntegral_mono_set hint
            (ae_restrict_of_forall_mem measurableSet_Ioi hf_nn)
            (MeasureTheory.ae_of_all _ (fun _ hx => Set.Ioc_subset_Ioi_self hx))
  -- Choose `R > v0` large enough that `(log R)^{1-c}` exceeds the bound from `I`.
  set M : ℝ := max (Real.exp 1) ((max I 0 / Real.sqrt (2 * c) * (1 - c) + (Real.exp 1) ^ (1 - c) + 1) ^ (1 / (1 - c)))
  set R : ℝ := Real.exp (M + 1)
  have hM_ge : Real.exp 1 ≤ M := le_max_left _ _
  have hR_gt : v0 < R := Real.exp_lt_exp.mpr (by linarith only [hM_ge])
  have hlogR : Real.log R = M + 1 := Real.log_exp _
  have hbound := hbound_R R hR_gt
  rw [hlogR] at hbound
  have hbase_pos : 0 < max I 0 / Real.sqrt (2 * c) * (1 - c) + (Real.exp 1) ^ (1 - c) + 1 := by
    have hsq : 0 < Real.sqrt (2 * c) := Real.sqrt_pos.mpr (by linarith)
    have h1 : 0 ≤ max I 0 / Real.sqrt (2 * c) * (1 - c) := by positivity
    have h2 : 0 < (Real.exp 1) ^ (1 - c) := Real.rpow_pos_of_pos (Real.exp_pos 1) _
    linarith only [h1, h2]
  have hpow_gt : max I 0 / Real.sqrt (2 * c) * (1 - c) + (Real.exp 1) ^ (1 - c) + 1 < (M + 1) ^ (1 - c) := by
    have hle : (max I 0 / Real.sqrt (2 * c) * (1 - c) + (Real.exp 1) ^ (1 - c) + 1) ^ (1 / (1 - c)) < M + 1 :=
      lt_of_le_of_lt (le_max_right _ _) (by linarith)
    have hrp := Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hbase_pos) _) hle (by linarith : 0 < 1 - c)
    rw [← Real.rpow_mul (le_of_lt hbase_pos), one_div_mul_cancel (by linarith : 1 - c ≠ 0), Real.rpow_one] at hrp
    exact hrp
  have hsq_pos : 0 < Real.sqrt (2 * c) := Real.sqrt_pos.mpr (by linarith)
  have h1mc_pos : 0 < 1 - c := by linarith
  have hcontrad : max I 0 < Real.sqrt (2 * c) * (((M + 1) ^ (1 - c) - (Real.exp 1) ^ (1 - c)) / (1 - c)) := by
    have h1 : max I 0 / Real.sqrt (2 * c) * (1 - c) < (M + 1) ^ (1 - c) - (Real.exp 1) ^ (1 - c) := by
      linarith only [hpow_gt]
    have h2 := (lt_div_iff₀ h1mc_pos).mpr h1
    have h3 := mul_lt_mul_of_pos_left h2 hsq_pos
    rw [mul_div_cancel₀ _ (ne_of_gt hsq_pos)] at h3
    exact h3
  have hI_le : I ≤ max I 0 := le_max_left I 0
  linarith only [hbound, hcontrad, hI_le]

/-- Helper: `t ↦ t * exp(-t^2 / 2)` is antitone on `[1, ∞)`. -/
lemma mul_exp_neg_sq_div_two_antitone :
    AntitoneOn (fun t : ℝ => t * Real.exp (-(t ^ 2) / 2)) (Ici 1) := by
  have hderiv : ∀ t ∈ Ici (1 : ℝ),
      HasDerivAt (fun x : ℝ => x * Real.exp (-(x ^ 2) / 2))
        ((1 - t ^ 2) * Real.exp (-(t ^ 2) / 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-t) t := by
      have h := ((hasDerivAt_pow 2 t).neg).div_const (2 : ℝ)
      convert h using 1; ring
    have h2 := (hasDerivAt_id' t).mul h1.exp
    convert h2 using 1
    ring
  exact antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht1 : 1 ≤ t := interior_subset ht
      rw [(hderiv t ht1).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [ht1]) (Real.exp_nonneg _))

/-- **Unconditional KPEF implication (`∫ < ∞ ⇒ limsup h(v) / √(2 v log log v) ≥ 1`):**
If `ψ(v) = h(v) / √v` is positive and monotone on `[v₁, ∞)` with `v₁ > 1` and
`∫_{v₁}^∞ (ψ(v) / v) e^{-ψ(v)^2 / 2} dv < ∞`, then
`∀ c ∈ (0, 1), ∀ V, ∃ v ≥ V, c * √(2 v log log v) ≤ h(v)`. -/
theorem kpef_limsup_ge_one {v₁ : ℝ} (hv₁ : 1 < v₁) (h : ℝ → ℝ)
    (hψ_pos : ∀ v ≥ v₁, 0 < h v / Real.sqrt v)
    (hψ_mono : MonotoneOn (fun v => h v / Real.sqrt v) (Ici v₁))
    (hint : IntegrableOn
      (fun v => (h v / Real.sqrt v) / v * Real.exp (-((h v / Real.sqrt v) ^ 2) / 2))
      (Ioi v₁) volume) :
    ∀ c ∈ Ioo (0 : ℝ) 1, ∀ V : ℝ, ∃ v ≥ max V (Real.exp (Real.exp 1)),
      c * Real.sqrt (2 * v * Real.log (Real.log v)) ≤ h v := by
  set ψ : ℝ → ℝ := fun v => h v / Real.sqrt v
  set g : ℝ → ℝ := fun v => (ψ v / v) * Real.exp (-(ψ v) ^ 2 / 2)
  -- Step 1: `ψ(v)` is unbounded above (so eventually `ψ(v) ≥ 1`).
  have hψ_ge1 : ∃ v₂ ≥ v₁, ∀ v ≥ v₂, 1 ≤ ψ v := by
    by_contra hnot
    push Not at hnot
    -- If `∀ v₂ ≥ v₁, ∃ v ≥ v₂, ψ v < 1`, then by monotonicity `ψ v < 1` for all `v ≥ v₁`!
    have hψ_lt1 : ∀ v ≥ v₁, ψ v < 1 := by
      intro v hv
      rcases hnot v hv with ⟨w, hw, hlt⟩
      exact lt_of_le_of_lt (hψ_mono hv (le_trans hv hw) hw) hlt
    -- Then on `(v₁, ∞)`, `g v ≥ (ψ v₁ * e^{-1/2}) / v`, contradicting integrability of `g`!
    set a := ψ v₁ * Real.exp (-(1 : ℝ) / 2)
    have ha_pos : 0 < a := mul_pos (hψ_pos v₁ le_rfl) (Real.exp_pos _)
    have hI := ∫ v in Ioi v₁, g v
    have hlog_bd : ∀ R > v₁, a * (Real.log R - Real.log v₁) ≤ ∫ v in Ioi v₁, g v := by
      intro R hR
      have hftc : ∫ v in v₁..R, (1 : ℝ) / v = Real.log R - Real.log v₁ := by
        have hder : ∀ v ∈ uIcc v₁ R, HasDerivAt Real.log (1 / v) v := fun v hv => by
          rw [Set.uIcc_of_le (le_of_lt hR)] at hv
          have hvpos : 0 < v := lt_of_lt_of_le (by linarith) hv.1
          simpa [one_div] using Real.hasDerivAt_log (ne_of_gt hvpos)
        have hcont : ContinuousOn (fun v : ℝ => (1 : ℝ) / v) (Icc v₁ R) := fun v hv =>
          (continuousAt_const.div continuousAt_id (ne_of_gt (lt_of_lt_of_le (by linarith) hv.1))).continuousWithinAt
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable_of_Icc (le_of_lt hR))
      rw [intervalIntegral.integral_of_le (le_of_lt hR)] at hftc
      have hcont_inv : ContinuousOn (fun v : ℝ => (1 : ℝ) / v) (Icc v₁ R) := fun v hv =>
        (continuousAt_const.div continuousAt_id (ne_of_gt (lt_of_lt_of_le (by linarith) hv.1))).continuousWithinAt
      have hint_lb : IntegrableOn (fun v => a * (1 / v)) (Ioc v₁ R) volume :=
        ((hcont_inv.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).const_mul a
      have hpt : ∀ v ∈ Ioc v₁ R, a * (1 / v) ≤ g v := by
        intro v hv
        have hv_ge : v₁ ≤ v := le_of_lt hv.1
        have hv_pos : 0 < v := lt_trans (by linarith) hv.1
        have h1 : ψ v₁ ≤ ψ v := hψ_mono (le_rfl : v₁ ≤ v₁) hv_ge hv_ge
        have h2 : ψ v < 1 := hψ_lt1 v hv_ge
        have h3 : Real.exp (-(1 : ℝ) / 2) ≤ Real.exp (-(ψ v) ^ 2 / 2) := by
          apply Real.exp_le_exp.mpr
          have hsq : (ψ v) ^ 2 ≤ 1 := by
            have := hψ_pos v hv_ge; nlinarith only [h2, this]
          linarith only [hsq]
        have hmul : a ≤ ψ v * Real.exp (-(ψ v) ^ 2 / 2) :=
          mul_le_mul h1 h3 (Real.exp_nonneg _) (le_of_lt (hψ_pos v hv_ge))
        simp only [g, mul_one_div, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hmul (le_of_lt hv_pos)
      calc a * (Real.log R - Real.log v₁)
          = a * ∫ v in Ioc v₁ R, (1 : ℝ) / v := by rw [← hftc]
        _ = ∫ v in Ioc v₁ R, a * (1 / v) := (MeasureTheory.integral_const_mul _ _).symm
        _ ≤ ∫ v in Ioc v₁ R, g v :=
            MeasureTheory.setIntegral_mono_on hint_lb (hint.mono_set Set.Ioc_subset_Ioi_self)
              measurableSet_Ioc hpt
        _ ≤ ∫ v in Ioi v₁, g v :=
            MeasureTheory.setIntegral_mono_set hint
              (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv =>
                mul_nonneg (div_nonneg (le_of_lt (hψ_pos v (le_of_lt hv))) (by linarith [hv.out]))
                  (Real.exp_nonneg _))
              (MeasureTheory.ae_of_all _ (fun _ hx => Set.Ioc_subset_Ioi_self hx))
    set R := Real.exp (Real.log v₁ + max (∫ v in Ioi v₁, g v) 0 / a + 1)
    have hR_gt : v₁ < R := by
      have : Real.log v₁ < Real.log v₁ + max (∫ v in Ioi v₁, g v) 0 / a + 1 := by
        linarith [show 0 ≤ max (∫ v in Ioi v₁, g v) 0 / a by positivity]
      have := Real.exp_lt_exp.mpr this
      rwa [Real.exp_log (by linarith)] at this
    have hbd := hlog_bd R hR_gt
    rw [Real.log_exp] at hbd
    have h1 : a * (Real.log v₁ + max (∫ v in Ioi v₁, g v) 0 / a + 1 - Real.log v₁) =
        max (∫ v in Ioi v₁, g v) 0 + a := by field_simp [ne_of_gt ha_pos]; ring
    rw [h1] at hbd
    linarith only [hbd, le_max_left (∫ v in Ioi v₁, g v) 0, ha_pos]
  -- Step 2: Suppose for contradiction that for some `c ∈ (0, 1)` and `V`, `h v < c √(2 v log log v)` for all `v ≥ V'`.
  intro c ⟨hc0, hc1⟩ V
  by_contra hnot
  push Not at hnot
  rcases hψ_ge1 with ⟨v₂, hv₂_ge, hψ_ge1'⟩
  set c2 := c ^ 2
  have hc2_0 : 0 < c2 := sq_pos_of_pos hc0
  have hc2_1 : c2 < 1 := by nlinarith only [hc0, hc1]
  set V' := max (max V (Real.exp (Real.exp 1))) (max v₂ (Real.exp (Real.exp (1 / (2 * c2)))))
  -- On `Ioi V'`, `1 ≤ ψ v < √(2 c^2 log log v)`, so by `mul_exp_neg_sq_div_two_antitone`,
  -- `g v ≥ √(2 c^2 log log v) / (v * (log v)^{c^2})`.
  have hdom : IntegrableOn
      (fun v => Real.sqrt (2 * c2 * Real.log (Real.log v)) / (v * (Real.log v) ^ c2))
      (Ioi V') volume := by
    have hint_V' : IntegrableOn g (Ioi V') volume :=
      hint.mono_set (Set.Ioi_subset_Ioi (le_trans hv₂_ge (le_trans (le_max_left _ _) (le_max_right _ _))))
    have hmeas : AEStronglyMeasurable
        (fun v => Real.sqrt (2 * c2 * Real.log (Real.log v)) / (v * (Real.log v) ^ c2))
        (volume.restrict (Ioi V')) := by
      have hv0_le : Real.exp (Real.exp 1) ≤ V' := le_trans (le_max_right _ _) (le_max_left _ _)
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro v hv
      have hv_gt : Real.exp (Real.exp 1) < v := lt_of_le_of_lt hv0_le hv
      have hv_pos : 0 < v := lt_trans (Real.exp_pos _) hv_gt
      have hlogv_gt : Real.exp 1 < Real.log v := by
        calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
          _ < Real.log v := Real.log_lt_log (Real.exp_pos _) hv_gt
      have hlogv_pos : 0 < Real.log v := lt_trans (Real.exp_pos 1) hlogv_gt
      exact ContinuousAt.continuousWithinAt <|
        ((continuousAt_const.mul ((Real.continuousAt_log (ne_of_gt hlogv_pos)).comp
            (Real.continuousAt_log (ne_of_gt hv_pos)))).sqrt).div
          (continuousAt_id.mul
            ((Real.continuousAt_log (ne_of_gt hv_pos)).rpow continuousAt_const (Or.inl (ne_of_gt hlogv_pos))))
          (ne_of_gt (mul_pos hv_pos (Real.rpow_pos_of_pos hlogv_pos c2)))
    refine hint_V'.mono' hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun v hv => ?_
    have hv_V : max V (Real.exp (Real.exp 1)) ≤ v := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hv)
    have hv_v2 : v₂ ≤ v := le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hv)
    have hv_ee : Real.exp (Real.exp 1) < v :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hv
    have hv_pos : 0 < v := lt_trans (Real.exp_pos _) hv_ee
    have hlogv_gt : Real.exp 1 < Real.log v := by
      calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
        _ < Real.log v := Real.log_lt_log (Real.exp_pos _) hv_ee
    have hlogv_pos : 0 < Real.log v := lt_trans (Real.exp_pos 1) hlogv_gt
    have hll_pos : 0 < Real.log (Real.log v) :=
      lt_trans zero_lt_one (by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ < Real.log (Real.log v) := Real.log_lt_log (Real.exp_pos 1) hlogv_gt)
    have hlt_h := hnot v hv_V
    have hψ_lt : ψ v ≤ Real.sqrt (2 * c2 * Real.log (Real.log v)) := by
      have hsqv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
      have heq : c * Real.sqrt (2 * v * Real.log (Real.log v)) / Real.sqrt v =
          Real.sqrt (2 * c2 * Real.log (Real.log v)) := by
        rw [show 2 * v * Real.log (Real.log v) = v * (2 * Real.log (Real.log v)) by ring,
          Real.sqrt_mul (le_of_lt hv_pos)]
        have hcancel : c * (Real.sqrt v * Real.sqrt (2 * Real.log (Real.log v))) / Real.sqrt v =
            c * Real.sqrt (2 * Real.log (Real.log v)) := by field_simp [ne_of_gt hsqv]
        rw [hcancel, ← Real.sqrt_sq (le_of_lt hc0), ← Real.sqrt_mul (sq_nonneg c)]
        congr 1; simp only [c2]; ring
      rw [← heq]
      exact div_le_div_of_nonneg_right (le_of_lt hlt_h) (le_of_lt hsqv)
    have h1_le_ψ : 1 ≤ ψ v := hψ_ge1' v hv_v2
    have h1_le_sq : 1 ≤ Real.sqrt (2 * c2 * Real.log (Real.log v)) := le_trans h1_le_ψ hψ_lt
    have hanti := mul_exp_neg_sq_div_two_antitone h1_le_ψ h1_le_sq hψ_lt
    have hexp_eq : Real.exp (-(Real.sqrt (2 * c2 * Real.log (Real.log v))) ^ 2 / 2) =
        ((Real.log v) ^ c2)⁻¹ := by
      rw [Real.sq_sqrt (by positivity)]
      have h1 : -(2 * c2 * Real.log (Real.log v)) / 2 = -c2 * Real.log (Real.log v) := by ring
      rw [h1, Real.rpow_def_of_pos hlogv_pos, ← Real.exp_neg]
      congr 1; ring
    dsimp only at hanti
    rw [hexp_eq] at hanti
    rw [Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (le_of_lt hv_pos) (Real.rpow_nonneg (le_of_lt hlogv_pos) c2)))]
    have h1 : Real.sqrt (2 * c2 * Real.log (Real.log v)) / (v * (Real.log v) ^ c2) =
        (Real.sqrt (2 * c2 * Real.log (Real.log v)) * ((Real.log v) ^ c2)⁻¹) / v := by
      rw [div_eq_mul_inv, mul_inv, mul_comm v⁻¹, ← mul_assoc, div_eq_mul_inv]
    rw [h1]
    simp only [g, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hanti (le_of_lt hv_pos)
  -- Since `f` is continuous on `[e^e, V']` and integrable on `(V', ∞)`, it is integrable on `(e^e, ∞)`!
  have hfull : IntegrableOn
      (fun v => Real.sqrt (2 * c2 * Real.log (Real.log v)) / (v * (Real.log v) ^ c2))
      (Ioi (Real.exp (Real.exp 1))) volume := by
    have hv0_le : Real.exp (Real.exp 1) ≤ V' := le_trans (le_max_right _ _) (le_max_left _ _)
    have hcont : ContinuousOn
        (fun v => Real.sqrt (2 * c2 * Real.log (Real.log v)) / (v * (Real.log v) ^ c2))
        (Icc (Real.exp (Real.exp 1)) V') := by
      intro v hv
      have hv_pos : 0 < v := lt_of_lt_of_le (Real.exp_pos _) hv.1
      have hlogv_ge : Real.exp 1 ≤ Real.log v := by
        calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
          _ ≤ Real.log v := Real.log_le_log (Real.exp_pos _) hv.1
      have hlogv_pos : 0 < Real.log v := lt_of_lt_of_le (Real.exp_pos 1) hlogv_ge
      exact ContinuousAt.continuousWithinAt <|
        ((continuousAt_const.mul ((Real.continuousAt_log (ne_of_gt hlogv_pos)).comp
            (Real.continuousAt_log (ne_of_gt hv_pos)))).sqrt).div
          (continuousAt_id.mul
            ((Real.continuousAt_log (ne_of_gt hv_pos)).rpow continuousAt_const (Or.inl (ne_of_gt hlogv_pos))))
          (ne_of_gt (mul_pos hv_pos (Real.rpow_pos_of_pos hlogv_pos c2)))
    have hint1 : IntegrableOn
        (fun v => Real.sqrt (2 * c2 * Real.log (Real.log v)) / (v * (Real.log v) ^ c2))
        (Ioc (Real.exp (Real.exp 1)) V') volume :=
      (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hunion : Ioc (Real.exp (Real.exp 1)) V' ∪ Ioi V' = Ioi (Real.exp (Real.exp 1)) :=
      Set.Ioc_union_Ioi_eq_Ioi hv0_le
    rw [← hunion]
    exact hint1.union hdom
  exact kpef_integral_divergence_subcrit hc2_0 hc2_1 hfull

/-- **Theorem 7(b) (`thm:freezing-kpef`, Part (b)):**
For every valid **(D2)** pure-DP odometer `U` (and hence every **(D1)** odometer), if
`U((ε, 0)^t) ≤ t ε² / 2 + h(t ε²)` for all sufficiently small `ε > 0` and all `t` with
`t ε² ≥ v₁` (`v₁ > 1`), where `ψ(v) = h(v)/√v` is positive and monotone on `[v₁, ∞)`, then
(under the Donsker + KPEF integral-test consequence applied to `kpef_delta_crossing_bound`)
`∫_{v₁}^∞ (ψ(v)/v) e^{-ψ(v)^2/2} dv < ∞` and `limsup_{v → ∞} h(v) / √(2 v log log v) ≥ 1`. -/
theorem kpef_universal_barrier {δ_g v₁ ε₀ : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    (hv₁ : 1 < v₁) (hε₀ : 0 < ε₀)
    {U : Odometer} (hD2 : D2ValidPure δ_g U)
    (h : ℝ → ℝ)
    (hψ_pos : ∀ v ≥ v₁, 0 < h v / Real.sqrt v)
    (hψ_mono : MonotoneOn (fun v => h v / Real.sqrt v) (Ici v₁))
    (hU : ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ → ∀ t : ℕ, v₁ ≤ (t : ℝ) * ε ^ 2 →
      U (List.replicate t (Param.pure ε (le_of_lt hε))) ≤
        ENNReal.ofReal ((t : ℝ) * ε ^ 2 / 2 + h ((t : ℝ) * ε ^ 2)))
    (hDonskerKPEF :
      (∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ → ∀ t₁ t₂ : ℕ, 1 ≤ t₁ → t₁ ≤ t₂ →
        v₁ ≤ (t₁ : ℝ) * ε ^ 2 →
        let Δ := Real.log (2 / (1 - δ_g))
        let A := rrInfAdv ε (le_of_lt hε)
        ∑ w ∈ (histSupp A t₂).filter (fun w =>
          ∃ t ∈ Finset.Icc t₁ t₂,
            privLoss A (w.drop (t₂ - t)) >
              (((t : ℝ) * ε ^ 2 / 2 + h ((t : ℝ) * ε ^ 2) + Δ : ℝ) : EReal)),
          transP A w ≤ 2 * δ_g / (1 + δ_g)) →
      IntegrableOn
        (fun v => (h v / Real.sqrt v) / v * Real.exp (-((h v / Real.sqrt v) ^ 2) / 2))
        (Ioi v₁) volume) :
    IntegrableOn
      (fun v => (h v / Real.sqrt v) / v * Real.exp (-((h v / Real.sqrt v) ^ 2) / 2))
      (Ioi v₁) volume ∧
    ∀ c ∈ Ioo (0 : ℝ) 1, ∀ V : ℝ, ∃ v ≥ max V (Real.exp (Real.exp 1)),
      c * Real.sqrt (2 * v * Real.log (Real.log v)) ≤ h v := by
  have hint : IntegrableOn
      (fun v => (h v / Real.sqrt v) / v * Real.exp (-((h v / Real.sqrt v) ^ 2) / 2))
      (Ioi v₁) volume := by
    apply hDonskerKPEF
    intro ε hε hεlt t₁ t₂ ht₁ ht12 hvt₁
    refine kpef_delta_crossing_bound hδ0 hδ1 hε hD2 ht₁ ht12 h ?_ ?_
    · intro t ht
      have hvt : v₁ ≤ (t : ℝ) * ε ^ 2 := by
        have ht_le : (t₁ : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).1
        have hmul := mul_le_mul_of_nonneg_right ht_le (sq_nonneg ε)
        linarith only [hvt₁, hmul]
      have hhp : 0 < h ((t : ℝ) * ε ^ 2) := by
        have h1 := hψ_pos ((t : ℝ) * ε ^ 2) hvt
        have hsq : 0 < Real.sqrt ((t : ℝ) * ε ^ 2) := Real.sqrt_pos.mpr (by linarith only [hv₁, hvt])
        exact (div_pos_iff_of_pos_right hsq).mp h1
      linarith only [hhp, hv₁, hvt]
    · intro t ht
      have hvt : v₁ ≤ (t : ℝ) * ε ^ 2 := by
        have ht_le : (t₁ : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).1
        have hmul := mul_le_mul_of_nonneg_right ht_le (sq_nonneg ε)
        linarith only [hvt₁, hmul]
      exact hU ε hε hεlt t hvt
  exact ⟨hint, kpef_limsup_ge_one hv₁ h hψ_pos hψ_mono hint⟩

end InfoTheory.PaperProofs.DpAdaptiveOdometerBounds