import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.SmoothBranch
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.WeakContinuity
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.MonotonicityStaircase

/-!
# Items 4 & 5: Theorem 3(1) (Global Staircase Monotonicity for Actual $K^*$) and Corollary 1

Closes Handover Items 4 and 5:
- `local_stability_contacts`: Step 2 of Theorem 3(1) — near any `P₀ > 0` with `m = opt.card P₀`,
  for all `Q` sufficiently close to `P₀`:
  1. `opt.card Q ∈ {m, m + 1}`;
  2. the first `m` rates, probabilities, and coefficients converge to those at `P₀`;
  3. any incoming `(m + 1)`-st atom satisfies `r_{Q,m} → 0` and `p_{Q,m} → 0`.
- `hasLocalUnitJumpDichotomy_actual`: Step 3 of Theorem 3(1) — proves
  `HasLocalUnitJumpDichotomy opt.card` and the exact boundary equivalence
  `right jump at P₀ ↔ r_m(P₀) = C'(P₀)` from Step 2, Lemma 2 (`contact_smooth_branch`),
  Theorem 1 sufficiency (`contact_sufficiency_actual`), and Theorem 2
  (`crossing_direction_lt_one_actual`).
- `theorem_3_part1_actual`: **Theorem 3(1)** for actual `opt.card` (global monotonicity,
  left-continuity, local finiteness of transitions, unit `+1` jumps, and `r_m = C'(P)` at every
  transition).
- `finiteMutualInfo_le_log_card` and `tendsto_optCard_atTop`: `C(P) ≤ log K*(P)` and `K*(P) → ∞`.
- `corollary_1_actual`: **Corollary 1** for actual `opt.card` given `CertifiedFirstTransition`:
  exact binary regime `K*(P) = 2 ↔ P ≤ P₂` with `0.4578432399 < P₂ < 0.4578432400`,
  attainment of every `m ≥ 2`, ordered thresholds `0 < P₂ < P₃ < ⋯ → ∞`, and characterization
  of `P_m` via `ContactTest` with `r_m = λ`.
-/

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-! ### Step 2 of Theorem 3(1): Local Stability of Contacts -/

/-- Continuous plateau bump function: `1` on `[c - η, c + η]`, `0` outside `(c - 2η, c + 2η)`,
and valued in `[0, 1]`. -/
private noncomputable def plateauBump (c η x : ℝ) : ℝ :=
  max 0 (min 1 (2 - |x - c| / η))

private lemma continuous_plateauBump (c η : ℝ) : Continuous (plateauBump c η) := by
  unfold plateauBump; fun_prop

private lemma plateauBump_eq_one {c η x : ℝ} (hη : 0 < η) (hx : |x - c| ≤ η) :
    plateauBump c η x = 1 := by
  unfold plateauBump
  have h1 : |x - c| / η ≤ 1 := (div_le_one hη).mpr hx
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma plateauBump_eq_zero {c η x : ℝ} (hη : 0 < η) (hx : 2 * η ≤ |x - c|) :
    plateauBump c η x = 0 := by
  unfold plateauBump
  have h1 : 2 ≤ |x - c| / η := (le_div_iff₀ hη).mpr hx
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma continuousAt_iteratedDeriv_contactLaplace (k : ℕ) {m : ℕ} [NeZero m]
    {a r : Fin m → ℝ} (ha : ∀ i, 0 < a i) (lam : ℝ) {z : ℝ} (hz : 0 < z) :
    ContinuousAt (iteratedDeriv k (contactLaplace a r lam)) z := by
  have hc : ContinuousAt (fun w : ℝ => paramLaplace k (a, r, lam, w)) z := by
    have h1 := (hasStrictFDerivAt_paramLaplace k (p₀ := (a, r, lam, z)) ha hz).continuousAt
    have h2 : Continuous (fun w : ℝ => ((a, r, lam, w) : FullContactParam m)) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact ContinuousAt.comp (g := paramLaplace k) (f := fun w => (a, r, lam, w)) h1 h2.continuousAt
  refine hc.congr ?_
  filter_upwards [eventually_gt_nhds hz] with w hw
  exact paramLaplace_eq_iteratedDeriv k ha lam hw

private lemma abs_triple_prod_sub_lt {M M₀ p p₀ r r₀ ε : ℝ}
    (hM_pos : 0 < M) (hM₀_pos : 0 < M₀) (hp_pos : 0 < p) (hp₀_pos : 0 < p₀) (hr₀_pos : 0 < r₀)
    (hp_le1 : p ≤ 1) (hp₀_le1 : p₀ ≤ 1) (hr₀_le1 : r₀ ≤ 1)
    (hM_le : M ≤ M₀ + 1) (hM_d : |M - M₀| < ε / 3)
    (hp_d : |p - p₀| < ε / (6 * (M₀ + 2))) (hr_d : |r - r₀| < ε / (6 * (M₀ + 2))) :
    |M * (p * r) - M₀ * (p₀ * r₀)| < ε := by
  have hsplit : M * (p * r) - M₀ * (p₀ * r₀) =
      (M - M₀) * (p₀ * r₀) + M * (p - p₀) * r₀ + M * p * (r - r₀) := by ring
  rw [hsplit]
  have h1 := abs_add_le ((M - M₀) * (p₀ * r₀) + M * (p - p₀) * r₀) (M * p * (r - r₀))
  have h2 := abs_add_le ((M - M₀) * (p₀ * r₀)) (M * (p - p₀) * r₀)
  have ht1 : |(M - M₀) * (p₀ * r₀)| < ε / 3 := by
    rw [abs_mul, abs_of_pos (mul_pos hp₀_pos hr₀_pos)]
    have hpr1 : p₀ * r₀ ≤ 1 := mul_le_one₀ hp₀_le1 hr₀_pos.le hr₀_le1
    nlinarith [abs_nonneg (M - M₀)]
  have hden : (M₀ + 2) * (ε / (6 * (M₀ + 2))) = ε / 6 := by
    have hne : M₀ + 2 ≠ 0 := by positivity
    field_simp [hne]
  have ht2 : |M * (p - p₀) * r₀| < ε / 3 := by
    rw [abs_mul, abs_mul, abs_of_pos hM_pos, abs_of_pos hr₀_pos]
    have ha : M * |p - p₀| * r₀ ≤ M * |p - p₀| := mul_le_of_le_one_right (by positivity) hr₀_le1
    have hb : M * |p - p₀| ≤ (M₀ + 2) * |p - p₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hc : (M₀ + 2) * |p - p₀| < ε / 6 := by
      rw [← hden]; exact mul_lt_mul_of_pos_left hp_d (by positivity)
    linarith [hM_d, abs_nonneg (M - M₀)]
  have ht3 : |M * p * (r - r₀)| < ε / 3 := by
    rw [abs_mul, abs_mul, abs_of_pos hM_pos, abs_of_pos hp_pos]
    have ha : M * p ≤ M := mul_le_of_le_one_right hM_pos.le hp_le1
    have hb : M * p * |r - r₀| ≤ (M₀ + 2) * |r - r₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hc : (M₀ + 2) * |r - r₀| < ε / 6 := by
      rw [← hden]; exact mul_lt_mul_of_pos_left hr_d (by positivity)
    linarith [hM_d, abs_nonneg (M - M₀)]
  linarith

/-- **Step 2 of Theorem 3(1) (Local Stability of Contacts):**
At any `P₀ > 0` with `m = opt.card P₀`, for every `ε > 0`, eventually for `Q` in `𝓝 P₀`:
- `opt.card Q = m ∨ opt.card Q = m + 1`;
- the first `m` rates, probabilities, and exponential-mixture coefficients lie within `ε` of
  those at `P₀`;
- if `opt.card Q = m + 1`, the incoming `(m + 1)`-st atom satisfies `r < ε` and `p < ε`. -/
theorem local_stability_contacts (opt : CitedOptimalLaw) {P₀ : ℝ} (hP₀ : 0 < P₀)
    {ε : ℝ} (hε : 0 < ε) :
    let m := opt.card P₀
    let r₀ := (opt.law P₀ hP₀).r
    let p₀ := (opt.law P₀ hP₀).p
    let a₀ := optCoeffs opt hP₀
    ∀ᶠ Q in 𝓝 P₀, ∃ hQ : 0 < Q,
      (opt.card Q = m ∨ opt.card Q = m + 1) ∧
      (∀ i : Fin m, ∃ hi : i.1 < opt.card Q,
        |(opt.law Q hQ).r ⟨i.1, hi⟩ - r₀ i| < ε ∧
        |(opt.law Q hQ).p ⟨i.1, hi⟩ - p₀ i| < ε ∧
        |optCoeffs opt hQ ⟨i.1, hi⟩ - a₀ i| < ε) ∧
      (∀ hcard : opt.card Q = m + 1,
        (opt.law Q hQ).r ⟨m, by omega⟩ < ε ∧
        (opt.law Q hQ).p ⟨m, by omega⟩ < ε) := by
  intro m r₀ p₀ a₀
  have hm : 2 ≤ m := optimal_card_ge_two opt hP₀
  have : NeZero m := ⟨by omega⟩
  let lam₀ := deriv rayleighCapacity P₀
  have hlam₀_pos : 0 < lam₀ := deriv_rayleighCapacity_pos opt hP₀
  have hL0_kkt := optimal_contactLaplace_kkt opt hP₀
  have hct0 : ContactTest hm a₀ r₀ lam₀ := hL0_kkt.2.2
  have hr0_zero : r₀ ⟨0, by omega⟩ = 1 := (opt.law P₀ hP₀).hr_zero_atom (by omega)
  have hr0_pos : ∀ i : Fin m, 0 < r₀ i := (opt.law P₀ hP₀).hr_pos
  have hr0_anti : StrictAnti r₀ := (opt.law P₀ hP₀).hr_anti
  have hsat0 := contact_saturation hm (optCoeffs_pos opt hP₀) hr0_anti hr0_zero hr0_pos hct0
  let L₀ := contactLaplace a₀ r₀ lam₀
  have hL0'_1 : deriv L₀ 1 < 0 := hsat0.2.2.1
  have hL0''_pos : ∀ i : Fin m, 0 < i.1 → 0 < iteratedDeriv 2 L₀ (r₀ i) := hsat0.2.2.2.1
  have hL0_pos_out : ∀ z ∈ Ioo (0 : ℝ) 1, (∀ i, z ≠ r₀ i) → 0 < L₀ z := hsat0.2.2.2.2.1
  have hgap_ex : ∃ d > 0, ∀ i j : Fin m, i ≠ j → d ≤ |r₀ i - r₀ j| := by
    let S := (Finset.univ.product Finset.univ).filter fun p : Fin m × Fin m => p.1 ≠ p.2
    have hS_ne : S.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩⟩
    obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image S (fun p => |r₀ p.1 - r₀ p.2|) hS_ne
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hd_pos : 0 < |r₀ p.1 - r₀ p.2| := abs_pos.mpr (sub_ne_zero.mpr (hr0_anti.injective.ne hne))
    exact ⟨|r₀ p.1 - r₀ p.2|, hd_pos, fun i j hij =>
      hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)⟩
  obtain ⟨d_gap, hd_gap, hgap⟩ := hgap_ex
  have h1_ball : ∃ η₁ > 0, ∀ z ∈ Icc (1 - η₁) 1, deriv L₀ z ≤ deriv L₀ 1 / 2 := by
    have hc : ContinuousAt (deriv L₀) 1 := by
      have hcd := continuousAt_iteratedDeriv_contactLaplace 1 (r := r₀) (optCoeffs_pos opt hP₀) lam₀ one_pos
      simpa [iteratedDeriv_one, L₀] using hcd
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (gt_mem_nhds (by linarith : deriv L₀ 1 < deriv L₀ 1 / 2)))
    refine ⟨δ / 2, half_pos hδ, fun z hz => ?_⟩
    exact (hδ_prop (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])).le
  obtain ⟨η₁, hη₁, hL0'_bd⟩ := h1_ball
  have h2_ball : ∃ η₂ > 0, ∃ c₂ > 0, ∀ i : Fin m, 0 < i.1 →
      ∀ z ∈ Icc (r₀ i - η₂) (r₀ i + η₂), c₂ ≤ iteratedDeriv 2 L₀ z := by
    have hper : ∀ i : Fin m, 0 < i.1 → ∃ δ > 0, ∀ z ∈ Icc (r₀ i - δ) (r₀ i + δ),
        iteratedDeriv 2 L₀ (r₀ i) / 2 ≤ iteratedDeriv 2 L₀ z := by
      intro i hi
      have hc : ContinuousAt (iteratedDeriv 2 L₀) (r₀ i) :=
        continuousAt_iteratedDeriv_contactLaplace 2 (r := r₀) (optCoeffs_pos opt hP₀) lam₀ (hr0_pos i)
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
        (hc.eventually (lt_mem_nhds (half_lt_self (hL0''_pos i hi))))
      exact ⟨δ / 2, half_pos hδ, fun z hz => (hδ_prop (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])).le⟩
    let Spos : Finset (Fin m) := Finset.univ.filter fun i => 0 < i.1
    have hSpos_ne : Spos.Nonempty := ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_one⟩⟩
    choose δf hδf_pos hδf_bd using fun i : {i : Fin m // 0 < i.1} => hper i.1 i.2
    let δ_all : Fin m → ℝ := fun i => if h : 0 < i.1 then δf ⟨i, h⟩ else 1
    let c_all : Fin m → ℝ := fun i => if h : 0 < i.1 then iteratedDeriv 2 L₀ (r₀ i) / 2 else 1
    obtain ⟨i₁, hi₁, hmin_δ⟩ := Finset.exists_min_image Spos δ_all hSpos_ne
    obtain ⟨i₂, hi₂, hmin_c⟩ := Finset.exists_min_image Spos c_all hSpos_ne
    have hi₁_pos : 0 < i₁.1 := (Finset.mem_filter.mp hi₁).2
    have hi₂_pos : 0 < i₂.1 := (Finset.mem_filter.mp hi₂).2
    refine ⟨δ_all i₁, ?_, c_all i₂, ?_, fun i hi z hz => ?_⟩
    · simp only [δ_all, hi₁_pos, ↓reduceDIte]; exact hδf_pos ⟨i₁, hi₁_pos⟩
    · simp only [c_all, hi₂_pos, ↓reduceDIte]; exact half_pos (hL0''_pos i₂ hi₂_pos)
    · have hle_δ : δ_all i₁ ≤ δf ⟨i, hi⟩ := by
        have := hmin_δ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        simpa only [δ_all, hi, ↓reduceDIte] using this
      have hle_c : c_all i₂ ≤ iteratedDeriv 2 L₀ (r₀ i) / 2 := by
        have := hmin_c i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        simpa only [c_all, hi, ↓reduceDIte] using this
      exact hle_c.trans (hδf_bd ⟨i, hi⟩ z ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  obtain ⟨η₂, hη₂, c₂, hc₂, hL0''_bd⟩ := h2_ball
  let M₀ := optScaleM opt P₀
  have hM₀_pos : 0 < M₀ := Real.exp_pos _
  let r_last := r₀ ⟨m - 1, by omega⟩
  have hr_last_pos : 0 < r_last := hr0_pos _
  let η := min (min (min η₁ η₂) (min (d_gap / 5) (r_last / 5))) (min (ε / (6 * (M₀ + 2))) (lam₀ / 4))
  have hη_pos : 0 < η := by positivity
  have hη_le_η₁ : η ≤ η₁ := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hη_le_η₂ : η ≤ η₂ := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hη_le_gap : η ≤ d_gap / 5 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hη_le_last : η ≤ r_last / 5 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hη_le_a : η ≤ ε / (6 * (M₀ + 2)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_le_ε : η < ε := by
    have h1 : 1 < 6 * (M₀ + 2) := by linarith
    have h2 : ε / (6 * (M₀ + 2)) < ε := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    exact lt_of_le_of_lt hη_le_a h2
  let ρ := min (r_last - 2 * η) (min (lam₀ / 2) (ε / 2)) / 2
  have hρ_pos : 0 < ρ := by
    have : 0 < r_last - 2 * η := by linarith
    positivity
  have hρ_lt_last : ρ < r_last - 2 * η := by
    have : ρ ≤ (r_last - 2 * η) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hρ_lt_lam : ρ < lam₀ / 2 := by
    have : ρ ≤ (lam₀ / 2) / 2 := div_le_div_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
    linarith
  have hρ_lt_ε : ρ < ε := by
    have : ρ ≤ (ε / 2) / 2 := div_le_div_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)
    linarith
  have hρ_le_one : ρ ≤ 1 := by
    have hlast_le1 : r_last ≤ 1 := (opt.law P₀ hP₀).hr_le_one ⟨m - 1, by omega⟩
    linarith
  let K_out : Set ℝ := Icc ρ (1 - η) \ ⋃ i : Fin m, if 0 < i.1 then Ioo (r₀ i - η) (r₀ i + η) else ∅
  have hK_out_compact : IsCompact K_out := by
    refine isCompact_Icc.diff ?_
    refine isOpen_iUnion fun i => ?_
    split_ifs <;> [exact isOpen_Ioo; exact isOpen_empty]
  have hc_out_ex : ∃ c_out > 0, ∀ z ∈ K_out, c_out ≤ L₀ z := by
    by_cases hne : K_out.Nonempty
    · have hcont : ContinuousOn L₀ K_out := fun z hz =>
        (differentiableAt_contactLaplace (optCoeffs_pos opt hP₀) lam₀ (lt_of_lt_of_le hρ_pos hz.1.1)).continuousAt.continuousWithinAt
      obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_out_compact.exists_isMinOn hne hcont
      have hz₀_pos : 0 < L₀ z₀ := by
        refine hL0_pos_out z₀ ⟨lt_of_lt_of_le hρ_pos hz₀K.1.1, by linarith [hz₀K.1.2]⟩ fun i => ?_
        intro hzi
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi_eq, hr0_zero] at hzi; linarith [hz₀K.1.2]
        · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
          have hmem : z₀ ∈ ⋃ j : Fin m, if 0 < j.1 then Ioo (r₀ j - η) (r₀ j + η) else ∅ := by
            rw [mem_iUnion]; refine ⟨i, ?_⟩; rw [if_pos hi_pos, hzi]; exact ⟨by linarith, by linarith⟩
          exact hz₀K.2 hmem
      exact ⟨L₀ z₀, hz₀_pos, fun z hz => hz₀_min hz⟩
    · exact ⟨1, one_pos, fun z hz => (hne ⟨z, hz⟩).elim⟩
  obtain ⟨c_out, hc_out, hL0_out_bd⟩ := hc_out_ex
  have hu0 := tendsto_uniform_contactLaplace_derivs opt hP₀ 0 hρ_pos hρ_le_one (c_out / 2) (half_pos hc_out)
  have hu1 := tendsto_uniform_contactLaplace_derivs opt hP₀ 1 hρ_pos hρ_le_one
    (|deriv L₀ 1| / 4) (by have : 0 < |deriv L₀ 1| := abs_pos.mpr hL0'_1.ne; positivity)
  have hu2 := tendsto_uniform_contactLaplace_derivs opt hP₀ 2 hρ_pos hρ_le_one (c₂ / 2) (half_pos hc₂)
  have hlam_gt : ∀ᶠ Q in 𝓝 P₀, ρ < deriv rayleighCapacity Q := by
    have hc : ContinuousAt (deriv rayleighCapacity) P₀ :=
      (continuousOn_deriv_rayleighCapacity opt P₀ hP₀).continuousAt (isOpen_Ioi.mem_nhds hP₀)
    exact hc.eventually (lt_mem_nhds (lt_trans hρ_lt_lam (half_lt_self hlam₀_pos)))
  let δp := min (ε / (2 * (m : ℝ))) ((Finset.univ.inf' Finset.univ_nonempty p₀) / 2)
  have hδp_pos : 0 < δp := by
    have hinf : 0 < Finset.univ.inf' Finset.univ_nonempty p₀ := by
      rw [Finset.lt_inf'_iff]; intro i _; exact (opt.law P₀ hP₀).hp_pos i
    positivity
  let δ_par := min (min δp (ε / 2)) (ε / (6 * (M₀ + 2)))
  have hδ_par_pos : 0 < δ_par := by positivity
  have hM_ev : ∀ᶠ Q in 𝓝 P₀, |optScaleM opt Q - M₀| < min 1 (ε / 3) := by
    have h := (Metric.tendsto_nhds.mp (tendsto_optScaleM opt hP₀)) (min 1 (ε / 3)) (by positivity)
    filter_upwards [h] with Q hM
    simpa [Real.dist_eq] using hM
  have hweak_ev : ∀ᶠ Q in 𝓝 P₀, ∀ i : Fin m, ∃ hQ : 0 < Q,
      |(∑ j, (opt.law Q hQ).p j * plateauBump (r₀ i) η ((opt.law Q hQ).r j)) - p₀ i| < δ_par := by
    rw [eventually_all]
    intro i
    have hval_P0 : ∑ j, p₀ j * plateauBump (r₀ i) η (r₀ j) = p₀ i := by
      rw [Finset.sum_eq_single i]
      · rw [plateauBump_eq_one hη_pos (by simp [hη_pos.le]), mul_one]
      · intro j _ hji
        have hdist : 2 * η ≤ |r₀ j - r₀ i| := by have := hgap j i hji; linarith
        rw [plateauBump_eq_zero hη_pos hdist, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hw := (Metric.tendsto_nhds.mp (tendsto_weak_optimal opt hP₀
      (continuous_plateauBump (r₀ i) η).continuousOn)) δ_par hδ_par_pos
    filter_upwards [eventually_gt_nhds hP₀, hw] with Q hQ hQw
    rw [dif_pos hQ, Real.dist_eq, hval_P0] at hQw
    exact ⟨hQ, hQw⟩
  have hweak_sharp : ∀ᶠ Q in 𝓝 P₀, ∀ i : Fin m, ∃ hQ : 0 < Q,
      0 < ∑ j, (opt.law Q hQ).p j * plateauBump (r₀ i) (η / 2) ((opt.law Q hQ).r j) := by
    rw [eventually_all]
    intro i
    have hval_P0 : ∑ j, p₀ j * plateauBump (r₀ i) (η / 2) (r₀ j) = p₀ i := by
      rw [Finset.sum_eq_single i]
      · rw [plateauBump_eq_one (half_pos hη_pos) (by simp [(half_pos hη_pos).le]), mul_one]
      · intro j _ hji
        have hdist : 2 * (η / 2) ≤ |r₀ j - r₀ i| := by have := hgap j i hji; linarith
        rw [plateauBump_eq_zero (half_pos hη_pos) hdist, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hw := (tendsto_weak_optimal opt hP₀ (continuous_plateauBump (r₀ i) (η / 2)).continuousOn).eventually
      (lt_mem_nhds (by rw [hval_P0]; exact (opt.law P₀ hP₀).hp_pos i))
    filter_upwards [eventually_gt_nhds hP₀, hw] with Q hQ hQw
    rw [dif_pos hQ] at hQw; exact ⟨hQ, hQw⟩
  filter_upwards [hu0, hu1, hu2, hlam_gt, hM_ev, hweak_ev, hweak_sharp] with
    Q ⟨hQ, hL0_u⟩ ⟨_, hL1_u⟩ ⟨_, hL2_u⟩ hlamQ hMQ hw_all hw_sharp
  refine ⟨hQ, ?_⟩
  let K := opt.card Q
  have hK_ge2 : 2 ≤ K := optimal_card_ge_two opt hQ
  have : NeZero K := ⟨by omega⟩
  let rQ := (opt.law Q hQ).r
  let pQ := (opt.law Q hQ).p
  let aQ := optCoeffs opt hQ
  let LQ := contactLaplace aQ rQ (deriv rayleighCapacity Q)
  have hrQ_zero : rQ ⟨0, by omega⟩ = 1 := (opt.law Q hQ).hr_zero_atom (by omega)
  have hrQ_pos : ∀ j : Fin K, 0 < rQ j := (opt.law Q hQ).hr_pos
  have hrQ_anti : StrictAnti rQ := (opt.law Q hQ).hr_anti
  have hLQ_kkt := optimal_contactLaplace_kkt opt hQ
  have hLQ_sat := contact_saturation hK_ge2 (optCoeffs_pos opt hQ) hrQ_anti hrQ_zero hrQ_pos hLQ_kkt.2.2
  have hno_out : ∀ j : Fin K, rQ j ∉ K_out := by
    intro j hj
    have h0 := hL0_u (rQ j) ⟨hj.1.1, by linarith [hj.1.2]⟩
    rw [iteratedDeriv_zero, iteratedDeriv_zero, hLQ_kkt.2.1 j, zero_sub, abs_neg] at h0
    have hge := hL0_out_bd (rQ j) hj
    rw [abs_of_pos (lt_of_lt_of_le hc_out hge)] at h0
    linarith
  have huniq_0 : ∀ j : Fin K, 1 - η ≤ rQ j → j = ⟨0, by omega⟩ := by
    intro j hj
    by_contra hne
    have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
    have hrj_lt1 : rQ j < 1 := by
      rw [← hrQ_zero]; exact hrQ_anti (Fin.mk_lt_mk.mpr hj_pos)
    have hcont : ContinuousOn LQ (Icc (rQ j) 1) := fun z hz =>
      (differentiableAt_contactLaplace (optCoeffs_pos opt hQ) (deriv rayleighCapacity Q)
        (lt_of_lt_of_le (hrQ_pos j) hz.1)).continuousAt.continuousWithinAt
    have hval1 : LQ 1 = 0 := by rw [← hrQ_zero]; exact hLQ_kkt.2.1 ⟨0, by omega⟩
    have hvalj : LQ (rQ j) = 0 := hLQ_kkt.2.1 j
    obtain ⟨c, hc, hder_c⟩ := exists_deriv_eq_zero hrj_lt1 hcont (by rw [hvalj, hval1])
    have hc_mem : c ∈ Icc ρ 1 := ⟨by linarith [hρ_lt_last, hη_le_last, (opt.law P₀ hP₀).hr_le_one ⟨m - 1, by omega⟩, hj, hc.1], hc.2.le⟩
    have h1 := hL1_u c hc_mem
    change |iteratedDeriv 1 LQ c - iteratedDeriv 1 L₀ c| < |deriv L₀ 1| / 4 at h1
    rw [iteratedDeriv_one, iteratedDeriv_one, hder_c, zero_sub, abs_neg] at h1
    have hbd := hL0'_bd c ⟨by linarith [hc.1, hj], hc.2.le⟩
    have habs : |deriv L₀ c| ≥ |deriv L₀ 1| / 2 := by
      rw [abs_of_neg (by linarith : deriv L₀ c < 0), abs_of_neg hL0'_1]; linarith
    linarith [abs_pos.mpr hL0'_1.ne]
  have huniq_i : ∀ i : Fin m, 0 < i.1 → ∀ j₁ j₂ : Fin K,
      rQ j₁ ∈ Icc (r₀ i - η) (r₀ i + η) → rQ j₂ ∈ Icc (r₀ i - η) (r₀ i + η) → j₁ = j₂ := by
    intro i hi j₁ j₂ h1 h2
    by_contra hne
    have hboth : ∀ a b : Fin K, rQ a < rQ b → rQ a ∈ Icc (r₀ i - η) (r₀ i + η) →
        rQ b ∈ Icc (r₀ i - η) (r₀ i + η) → False := by
      intro a b hab ha_mem hb_mem
      have hlt1 : r₀ i + η < 1 := by
        have := hgap ⟨0, by omega⟩ i (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        rw [hr0_zero, abs_of_pos (sub_pos.mpr (hr0_zero ▸ hr0_anti (Fin.mk_lt_mk.mpr hi)))] at this
        linarith
      have ha_pos : 0 < a.1 := by
        by_contra h0; push Not at h0
        have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [ha0, hrQ_zero] at ha_mem; linarith [ha_mem.2]
      have hb_pos : 0 < b.1 := by
        by_contra h0; push Not at h0
        have hb0 : b = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hb0, hrQ_zero] at hb_mem; linarith [hb_mem.2]
      have hder_a : deriv LQ (rQ a) = 0 := hLQ_kkt.2.2.2.1 a ha_pos
      have hder_b : deriv LQ (rQ b) = 0 := hLQ_kkt.2.2.2.1 b hb_pos
      have hcont' : ContinuousOn (deriv LQ) (Icc (rQ a) (rQ b)) := fun z hz => by
        have hcd := continuousAt_iteratedDeriv_contactLaplace 1 (r := rQ) (optCoeffs_pos opt hQ)
          (deriv rayleighCapacity Q) (lt_of_lt_of_le (hrQ_pos a) hz.1)
        rw [iteratedDeriv_one] at hcd; exact hcd.continuousWithinAt
      obtain ⟨c, hc, hder2_c⟩ := exists_deriv_eq_zero hab hcont' (by rw [hder_a, hder_b])
      have hc_in : c ∈ Icc (r₀ i - η) (r₀ i + η) := ⟨by linarith [ha_mem.1, hc.1], by linarith [hb_mem.2, hc.2]⟩
      have hc_mem : c ∈ Icc ρ 1 := by
        have hge_last : r_last ≤ r₀ i := hr0_anti.antitone (by simp [Fin.le_def]; have := i.2; omega)
        exact ⟨by linarith [hρ_lt_last, hc_in.1], by linarith [hc_in.2]⟩
      have h2u := hL2_u c hc_mem
      have hiter2 : iteratedDeriv 2 LQ c = 0 := by rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hder2_c
      rw [hiter2, zero_sub, abs_neg] at h2u
      have hbd := hL0''_bd i hi c ⟨by linarith [hc_in.1], by linarith [hc_in.2]⟩
      rw [abs_of_pos (lt_of_lt_of_le hc₂ hbd)] at h2u
      linarith
    rcases lt_or_gt_of_ne (show rQ j₁ ≠ rQ j₂ from hrQ_anti.injective.ne hne) with hlt | hgt
    · exact hboth j₁ j₂ hlt h1 h2
    · exact hboth j₂ j₁ hgt h2 h1
  have hex_i : ∀ i : Fin m, ∃ j : Fin K, |rQ j - r₀ i| < η := by
    intro i
    obtain ⟨_, hpos⟩ := hw_sharp i
    by_contra hall; push Not at hall
    have hzero : ∑ j, pQ j * plateauBump (r₀ i) (η / 2) (rQ j) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [plateauBump_eq_zero (half_pos hη_pos) (by linarith [hall j]), mul_zero]
    linarith
  have huniq_low : ∀ j : Fin K, rQ j < ρ → j = ⟨K - 1, by omega⟩ := by
    intro j hj
    by_contra hne
    have hj_ne : j.1 ≠ K - 1 := fun h => hne (Fin.ext h)
    have hj_le : j.1 ≤ K - 2 := by have := j.2; omega
    have hge : rQ ⟨K - 2, by omega⟩ ≤ rQ j :=
      hrQ_anti.antitone (by simp [Fin.le_def]; exact hj_le)
    linarith [hLQ_sat.1]
  have hclassify : ∀ j : Fin K, rQ j < ρ ∨ ∃ i : Fin m, |rQ j - r₀ i| < η := by
    intro j
    by_cases hlow : rQ j < ρ
    · exact Or.inl hlow
    · push Not at hlow
      by_cases hhi : 1 - η < rQ j
      · refine Or.inr ⟨⟨0, by omega⟩, ?_⟩
        rw [hr0_zero, abs_lt]; exact ⟨by linarith, by linarith [(opt.law Q hQ).hr_le_one j]⟩
      · push Not at hhi
        have hnot := hno_out j
        simp only [K_out, mem_diff, mem_Icc, hlow, hhi, and_self, true_and, not_not, mem_iUnion] at hnot
        obtain ⟨i, hi_mem⟩ := hnot
        split_ifs at hi_mem with hi_pos
        · exact Or.inr ⟨i, abs_lt.mpr ⟨by linarith [hi_mem.1], by linarith [hi_mem.2]⟩⟩
        · exact hi_mem.elim
  choose φ hφ using hex_i
  have hφ_strictMono : StrictMono φ := by
    intro i₁ i₂ h12
    have hgap12 : d_gap ≤ r₀ i₁ - r₀ i₂ := by
      have := hgap i₁ i₂ h12.ne
      rwa [abs_of_pos (sub_pos.mpr (hr0_anti h12))] at this
    have hlt : rQ (φ i₂) < rQ (φ i₁) := by
      have h1 := (abs_lt.mp (hφ i₁)).1
      have h2 := (abs_lt.mp (hφ i₂)).2
      linarith
    by_contra hle; push Not at hle
    have := hrQ_anti.antitone hle
    linarith
  have hsurj_hi : ∀ j : Fin K, ρ ≤ rQ j → ∃ i : Fin m, j = φ i := by
    intro j hj
    rcases hclassify j with hlow | ⟨i, hi⟩
    · linarith
    · refine ⟨i, ?_⟩
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        have hi' := hi
        rw [hi_eq, hr0_zero, abs_lt] at hi'
        have hj0 := huniq_0 j (by linarith [hi'.1])
        have hφ0 := huniq_0 (φ i) (by
          have h1 := (abs_lt.mp (hφ i)).1
          have hr0_i : r₀ i = 1 := by rw [hi_eq, hr0_zero]
          linarith)
        rw [hj0, hφ0]
      · exact huniq_i i (Nat.pos_of_ne_zero hi0) j (φ i)
          ⟨by linarith [(abs_lt.mp hi).1], by linarith [(abs_lt.mp hi).2]⟩
          ⟨by linarith [(abs_lt.mp (hφ i)).1], by linarith [(abs_lt.mp (hφ i)).2]⟩
  have hK_ge_m : m ≤ K := by
    have := Fintype.card_le_of_injective φ hφ_strictMono.injective
    simpa using this
  have hK_le_m1 : K ≤ m + 1 := by
    have hsub : (Finset.univ : Finset (Fin K)) ⊆ Finset.image φ Finset.univ ∪ {⟨K - 1, by omega⟩} := by
      intro j _
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
      by_cases hlow : rQ j < ρ
      · exact Or.inr (huniq_low j hlow)
      · obtain ⟨i, rfl⟩ := hsurj_hi j (not_lt.mp hlow)
        exact Or.inl ⟨i, Finset.mem_univ i, rfl⟩
    calc K = (Finset.univ : Finset (Fin K)).card := (Finset.card_fin K).symm
      _ ≤ (Finset.image φ Finset.univ ∪ {⟨K - 1, by omega⟩}).card := Finset.card_le_card hsub
      _ ≤ (Finset.image φ Finset.univ).card + ({⟨K - 1, by omega⟩} : Finset (Fin K)).card := Finset.card_union_le _ _
      _ ≤ m + 1 := by rw [Finset.card_image_of_injective _ hφ_strictMono.injective, Finset.card_fin, Finset.card_singleton]
  have hK_cases : K = m ∨ K = m + 1 := by omega
  have hφ_ge_ρ : ∀ i : Fin m, ρ ≤ rQ (φ i) := fun i => by
    have hge_last : r_last ≤ r₀ i := hr0_anti.antitone (by simp [Fin.le_def]; have := i.2; omega)
    linarith [(abs_lt.mp (hφ i)).1, hρ_lt_last]
  have hφ_eq : ∀ i : Fin m, (φ i).1 = i.1 := by
    have hge_nat : ∀ n (hn : n < m), n ≤ (φ ⟨n, hn⟩).1 := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : (φ ⟨k, by omega⟩).1 < (φ ⟨k + 1, hk⟩).1 :=
          hφ_strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
        have := ih (by omega)
        omega
    intro i
    have hge : i.1 ≤ (φ i).1 := hge_nat i.1 i.2
    by_contra hne
    have hgt : i.1 < (φ i).1 := by omega
    have hex_miss : ∃ j : Fin K, j < φ i ∧ ∀ k : Fin m, φ k ≠ j := by
      let S_lt := Finset.univ.filter fun j : Fin K => j < φ i
      let S_img := Finset.image φ (Finset.univ.filter fun k : Fin m => k < i)
      have hcard_lt : S_lt.card = (φ i).1 := by
        have heq_set : Finset.univ.map ⟨fun n : Fin (φ i).1 => (⟨n.1, by omega⟩ : Fin K),
            fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩ = S_lt := by
          ext j; simp only [S_lt, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, Finset.mem_filter, Fin.lt_def]
          exact ⟨fun ⟨n, hn⟩ => by rw [← hn]; exact n.2, fun hj => ⟨⟨j.1, hj⟩, rfl⟩⟩
        rw [← heq_set, Finset.card_map, Finset.card_fin]
      have hcard_img : S_img.card ≤ i.1 := by
        rw [Finset.card_image_of_injective _ hφ_strictMono.injective]
        have hsub : (Finset.univ.filter fun k : Fin m => k < i) ⊆
            Finset.univ.map ⟨fun n : Fin i.1 => (⟨n.1, by omega⟩ : Fin m),
              fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
          intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk, Fin.lt_def] at hk ⊢
          exact ⟨⟨k.1, hk⟩, rfl⟩
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_map, Finset.card_fin])
      have hnot_sub : ¬ S_lt ⊆ S_img := fun h => by have := Finset.card_le_card h; omega
      obtain ⟨j, hj_lt, hj_not⟩ := Finset.not_subset.mp hnot_sub
      refine ⟨j, (Finset.mem_filter.mp hj_lt).2, fun k hk => hj_not ?_⟩
      rw [Finset.mem_image]
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hk⟩
      have : φ k < φ i := hk ▸ (Finset.mem_filter.mp hj_lt).2
      exact hφ_strictMono.lt_iff_lt.mp this
    obtain ⟨j, hj_lt, hj_miss⟩ := hex_miss
    have hj_ge_ρ : ρ ≤ rQ j := le_trans (hφ_ge_ρ i) (hrQ_anti hj_lt).le
    obtain ⟨k, hk⟩ := hsurj_hi j hj_ge_ρ
    exact hj_miss k hk.symm
  have hlast_lt_ρ : ∀ hcard : K = m + 1, rQ ⟨m, by omega⟩ < ρ := by
    intro hcard
    by_contra hge; push Not at hge
    obtain ⟨i, hi⟩ := hsurj_hi ⟨m, by omega⟩ hge
    have := congrArg Fin.val hi
    rw [hφ_eq i] at this
    dsimp at this; omega
  have hp_close : ∀ i : Fin m, |pQ ⟨i.1, by omega⟩ - p₀ i| < δ_par := by
    intro i
    obtain ⟨_, hwi⟩ := hw_all i
    have hsum_eq : ∑ j : Fin K, pQ j * plateauBump (r₀ i) η (rQ j) = pQ ⟨i.1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨i.1, by omega⟩]
      · have hφi : φ i = ⟨i.1, by omega⟩ := Fin.ext (hφ_eq i)
        rw [plateauBump_eq_one hη_pos (by have h := hφ i; rw [hφi] at h; exact h.le), mul_one]
      · intro j _ hne
        have hdist : 2 * η ≤ |rQ j - r₀ i| := by
          by_cases hj_lt : j.1 < m
          · let i' : Fin m := ⟨j.1, hj_lt⟩
            have hi'_ne : i' ≠ i := fun h => hne (Fin.ext (by simpa [i'] using congrArg Fin.val h))
            have hφi' : φ i' = j := Fin.ext (hφ_eq i')
            have h1 := hgap i' i hi'_ne
            have h2 := hφ i'; rw [hφi'] at h2
            have htri := abs_sub_abs_le_abs_sub (r₀ i' - r₀ i) (r₀ i' - rQ j)
            have heq : (r₀ i' - r₀ i) - (r₀ i' - rQ j) = rQ j - r₀ i := by ring
            rw [heq, abs_sub_comm (r₀ i') (rQ j)] at htri
            linarith
          · have hcard : K = m + 1 := by omega
            have hj_eq : j = ⟨m, by omega⟩ := Fin.ext (by have := j.2; dsimp; omega)
            rw [hj_eq]
            have hlow := hlast_lt_ρ hcard
            have hge_last : r_last ≤ r₀ i := hr0_anti.antitone (by simp [Fin.le_def]; have := i.2; omega)
            rw [abs_of_neg (by linarith)]
            linarith
        rw [plateauBump_eq_zero hη_pos hdist, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum_eq] at hwi
    exact hwi
  refine ⟨hK_cases, fun i => ⟨by omega, ?_, ?_, ?_⟩, fun hcard => ⟨?_, ?_⟩⟩
  · have hφi : φ i = ⟨i.1, by omega⟩ := Fin.ext (hφ_eq i)
    have h1 := hφ i; rw [hφi] at h1
    exact lt_trans h1 hη_le_ε
  · exact lt_of_lt_of_le (hp_close i) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (half_lt_self hε).le))
  · -- |aQ i - a₀ i| = |M_Q pQ i rQ i - M₀ p₀ i r₀ i| < ε
    have hφi : φ i = ⟨i.1, by omega⟩ := Fin.ext (hφ_eq i)
    have hr_d : |rQ ⟨i.1, by omega⟩ - r₀ i| < ε / (6 * (M₀ + 2)) :=
      lt_of_lt_of_le (by rw [← hφi]; exact hφ i) hη_le_a
    have hp_d : |pQ ⟨i.1, by omega⟩ - p₀ i| < ε / (6 * (M₀ + 2)) :=
      lt_of_lt_of_le (hp_close i) (min_le_right _ _)
    have hMQ_le : optScaleM opt Q ≤ M₀ + 1 := by
      have : |optScaleM opt Q - M₀| < 1 := lt_of_lt_of_le hMQ (min_le_left _ _)
      linarith [(abs_lt.mp this).2]
    have hM_d : |optScaleM opt Q - M₀| < ε / 3 := lt_of_lt_of_le hMQ (min_le_right _ _)
    have hp0_le1 : p₀ i ≤ 1 := by
      have := Finset.single_le_sum (f := p₀) (fun j _ => ((opt.law P₀ hP₀).hp_pos j).le) (Finset.mem_univ i)
      rw [(opt.law P₀ hP₀).hp_sum] at this; exact this
    have hpQ_le1 : pQ ⟨i.1, by omega⟩ ≤ 1 := by
      have := Finset.single_le_sum (f := pQ) (fun j _ => ((opt.law Q hQ).hp_pos j).le) (Finset.mem_univ ⟨i.1, by omega⟩)
      rw [(opt.law Q hQ).hp_sum] at this; exact this
    have hr0_le1 : r₀ i ≤ 1 := (opt.law P₀ hP₀).hr_le_one i
    exact abs_triple_prod_sub_lt (Real.exp_pos _) hM₀_pos ((opt.law Q hQ).hp_pos _)
      ((opt.law P₀ hP₀).hp_pos i) (hr0_pos i) hpQ_le1 hp0_le1 hr0_le1 hMQ_le hM_d hp_d hr_d
  · exact lt_trans (hlast_lt_ρ hcard) hρ_lt_ε
  · have hsum_all : ∑ j : Fin K, pQ j = 1 := (opt.law Q hQ).hp_sum
    have hsum_split : (∑ i : Fin m, pQ ⟨i.1, by omega⟩) + pQ ⟨m, by omega⟩ = 1 := by
      rw [← hsum_all]
      have heq : ∑ j : Fin K, pQ j = ∑ j : Fin (m + 1), pQ ⟨j.1, by omega⟩ := by
        refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
      rw [heq, Fin.sum_univ_castSucc]
      rfl
    have hdiff : pQ ⟨m, by omega⟩ = ∑ i : Fin m, (p₀ i - pQ ⟨i.1, by omega⟩) := by
      rw [Finset.sum_sub_distrib, (opt.law P₀ hP₀).hp_sum]; linarith
    change pQ ⟨m, by omega⟩ < ε
    rw [hdiff]
    calc ∑ i : Fin m, (p₀ i - pQ ⟨i.1, by omega⟩)
        ≤ ∑ i : Fin m, |pQ ⟨i.1, by omega⟩ - p₀ i| := Finset.sum_le_sum fun i _ => by
          rw [abs_sub_comm]; exact le_abs_self _
      _ < ∑ _i : Fin m, δ_par := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hp_close i
      _ = (m : ℝ) * δ_par := by simp
      _ ≤ (m : ℝ) * (ε / (2 * (m : ℝ))) := mul_le_mul_of_nonneg_left
          (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))) (Nat.cast_nonneg m)
      _ = ε / 2 := by
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hm_ne]
      _ < ε := half_lt_self hε

/-! ### Step 3 of Theorem 3(1): Local Unit-Jump Dichotomy and Global Staircase -/

/-- **Step 3 of Theorem 3(1):** The actual support cardinality `opt.card` satisfies
`HasLocalUnitJumpDichotomy opt.card`, and a right jump at `P₀ > 0` occurs if and only if
the slowest rate equals `deriv rayleighCapacity P₀`. -/
theorem hasLocalUnitJumpDichotomy_actual (opt : CitedOptimalLaw) :
    HasLocalUnitJumpDichotomy opt.card ∧
    ∀ P₀ (hP₀ : 0 < P₀), (∃ ε > 0, ∀ Q ∈ Ioo P₀ (P₀ + ε), opt.card Q = opt.card P₀ + 1) ↔
      (opt.law P₀ hP₀).r ⟨opt.card P₀ - 1, by have := optimal_card_ge_two opt hP₀; omega⟩ =
        deriv rayleighCapacity P₀ := by
  have hmain : ∀ P₀ (hP₀ : 0 < P₀), ∃ ε > 0,
      ((opt.law P₀ hP₀).r ⟨opt.card P₀ - 1, by have := optimal_card_ge_two opt hP₀; omega⟩ <
          deriv rayleighCapacity P₀ ∧
        ∀ Q ∈ Ioo (P₀ - ε) (P₀ + ε), opt.card Q = opt.card P₀) ∨
      ((opt.law P₀ hP₀).r ⟨opt.card P₀ - 1, by have := optimal_card_ge_two opt hP₀; omega⟩ =
          deriv rayleighCapacity P₀ ∧
        (∀ Q ∈ Ioc (P₀ - ε) P₀, opt.card Q = opt.card P₀) ∧
        (∀ Q ∈ Ioo P₀ (P₀ + ε), opt.card Q = opt.card P₀ + 1)) := by
    intro P₀ hP₀
    let m := opt.card P₀
    have hm : 2 ≤ m := optimal_card_ge_two opt hP₀
    let r₀ := (opt.law P₀ hP₀).r
    let a₀ := optCoeffs opt hP₀
    let lam₀ := deriv rayleighCapacity P₀
    have hlam₀_pos : 0 < lam₀ := deriv_rayleighCapacity_pos opt hP₀
    have hr0_zero : r₀ ⟨0, by omega⟩ = 1 := (opt.law P₀ hP₀).hr_zero_atom (by omega)
    have hct0 : ContactTest hm a₀ r₀ lam₀ := (optimal_contactLaplace_kkt opt hP₀).2.2
    have hrm_le : r₀ ⟨m - 1, by omega⟩ ≤ lam₀ := hct0.2.2
    rcases lt_or_eq_of_le hrm_le with hrm_lt | hrm_eq
    · let δ := (lam₀ - r₀ ⟨m - 1, by omega⟩) / 3
      have hδ : 0 < δ := by positivity
      have hstab := local_stability_contacts opt hP₀ hδ
      have hlam_ev : ∀ᶠ Q in 𝓝 P₀, lam₀ - δ < deriv rayleighCapacity Q :=
        ((continuousOn_deriv_rayleighCapacity opt P₀ hP₀).continuousAt (isOpen_Ioi.mem_nhds hP₀)).eventually
          (lt_mem_nhds (show lam₀ - δ < lam₀ by linarith [hδ]))
      obtain ⟨ε, hε, hε_prop⟩ := Metric.eventually_nhds_iff.mp (hstab.and hlam_ev)
      refine ⟨ε, hε, Or.inl ⟨hrm_lt, fun Q hQ => ?_⟩⟩
      obtain ⟨⟨hQ_pos, hcases, hclose, _⟩, hlamQ⟩ :=
        @hε_prop Q (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hQ.1, hQ.2])
      rcases hcases with heq | hplus
      · exact heq
      · exfalso
        obtain ⟨hi, hr_close, _, _⟩ := hclose ⟨m - 1, by omega⟩
        have hK_ge2 : 2 ≤ opt.card Q := optimal_card_ge_two opt hQ_pos
        have hsatQ := contact_saturation hK_ge2 (optCoeffs_pos opt hQ_pos) (opt.law Q hQ_pos).hr_anti
          ((opt.law Q hQ_pos).hr_zero_atom (by omega)) (opt.law Q hQ_pos).hr_pos (optimal_contactLaplace_kkt opt hQ_pos).2.2
        have hidx : (⟨opt.card Q - 2, by omega⟩ : Fin (opt.card Q)) = ⟨m - 1, hi⟩ := Fin.ext (by dsimp; omega)
        have hgt := hsatQ.1
        rw [hidx] at hgt
        have hδ_def : δ = (lam₀ - r₀ ⟨m - 1, by omega⟩) / 3 := rfl
        linarith [(abs_lt.mp hr_close).2, hδ_def]
    · obtain ⟨branch, v₀, hbr_at, hbr_deriv, hbr_sol, hbr_uniq, _⟩ :=
        contact_smooth_branch hm (optCoeffs_pos opt hP₀) (opt.law P₀ hP₀).hr_anti
          hr0_zero (opt.law P₀ hP₀).hr_pos hct0
      have hv_lt1 : drOfCLM hm v₀ ⟨m - 1, by omega⟩ < 1 :=
        crossing_direction_lt_one_actual hm (optCoeffs_pos opt hP₀) (opt.law P₀ hP₀).hr_anti
          hr0_zero (opt.law P₀ hP₀).hr_pos hlam₀_pos hrm_eq hct0
          hbr_at hbr_deriv hbr_sol
      let f : ℝ → ℝ := fun lam => rOf hm (branch lam) ⟨m - 1, by omega⟩ - lam
      have hf_at : f lam₀ = 0 := by
        dsimp [f]; rw [hbr_at, rOf_packContactParams hm hr0_zero, hrm_eq, sub_self]
      have hf_deriv : HasDerivAt f (drOfCLM hm v₀ ⟨m - 1, by omega⟩ - 1) lam₀ := by
        have haff : (fun x : ContactParams m => rOf hm x ⟨m - 1, by omega⟩) =
            fun x => drOfCLM hm x ⟨m - 1, by omega⟩ + (if (⟨m - 1, by omega⟩ : Fin m).1 = 0 then 1 else 0) := by
          ext x; simp only [rOf, drOfCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs <;> ring
        have h1 : HasDerivAt (fun lam => rOf hm (branch lam) ⟨m - 1, by omega⟩)
            (drOfCLM hm v₀ ⟨m - 1, by omega⟩) lam₀ := by
          have hclm : HasDerivAt (fun lam => drOfCLM hm (branch lam)) (drOfCLM hm v₀) lam₀ :=
            (drOfCLM hm).hasFDerivAt.comp_hasDerivAt lam₀ hbr_deriv.hasDerivAt
          have hpi := (hasDerivAt_pi.mp hclm ⟨m - 1, by omega⟩).add_const
            (if (⟨m - 1, by omega⟩ : Fin m).1 = 0 then (1 : ℝ) else 0)
          convert hpi using 1; ext lam; exact congrFun haff (branch lam)
        exact h1.sub (hasDerivAt_id lam₀)
      have hf_sign : ∀ᶠ lam in 𝓝 lam₀, (lam₀ < lam → f lam < 0) ∧ (lam < lam₀ → 0 < f lam) := by
        have hslope := hasDerivAt_iff_tendsto_slope.mp hf_deriv
        have hev := hslope.eventually (gt_mem_nhds (by linarith : drOfCLM hm v₀ ⟨m - 1, by omega⟩ - 1 < 0))
        rw [eventually_nhdsWithin_iff] at hev
        filter_upwards [hev] with lam hlam
        constructor
        · intro hgt
          have h1 := hlam hgt.ne'
          rw [slope_def_field, hf_at, sub_zero, div_lt_iff₀ (sub_pos.mpr hgt), zero_mul] at h1
          exact h1
        · intro hlt
          have h1 := hlam hlt.ne
          rw [slope_def_field, hf_at, sub_zero, div_neg_iff] at h1
          rcases h1 with ⟨hpos, _⟩ | ⟨_, hpos⟩
          · exact hpos
          · linarith
      have hbr_cont : ContinuousAt branch lam₀ := hbr_deriv.hasDerivAt.continuousAt
      have hbr_a_pos : ∀ᶠ lam in 𝓝 lam₀, ∀ i : Fin m, 0 < aOf (branch lam) i := by
        rw [eventually_all]; intro i
        have hc : ContinuousAt (fun lam => aOf (branch lam) i) lam₀ :=
          ((continuous_apply i).comp continuous_fst).continuousAt.comp hbr_cont
        exact hc.eventually (lt_mem_nhds (by simpa [aOf, hbr_at, packContactParams] using optCoeffs_pos opt hP₀ i))
      have hbr_r_pos : ∀ᶠ lam in 𝓝 lam₀, ∀ i : Fin m, 0 < rOf hm (branch lam) i := by
        rw [eventually_all]; intro i
        have hc : ContinuousAt (fun lam => rOf hm (branch lam) i) lam₀ := by
          have haff : (fun x : ContactParams m => rOf hm x i) =
              fun x => drOfCLM hm x i + (if i.1 = 0 then 1 else 0) := by
            ext x; simp only [rOf, drOfCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
            split_ifs <;> ring
          rw [show (fun lam => rOf hm (branch lam) i) = fun lam => drOfCLM hm (branch lam) i + (if i.1 = 0 then 1 else 0) from
            funext fun lam => congrFun haff (branch lam)]
          exact (((continuous_apply i).comp (drOfCLM hm).continuous).continuousAt.comp hbr_cont).add continuousAt_const
        exact hc.eventually (lt_mem_nhds (by dsimp only; rw [hbr_at, rOf_packContactParams hm hr0_zero]; exact (opt.law P₀ hP₀).hr_pos i))
      have hbr_r_anti : ∀ᶠ lam in 𝓝 lam₀, StrictAnti (rOf hm (branch lam)) := by
        have hstep : ∀ᶠ lam in 𝓝 lam₀, ∀ i j : Fin m, i < j → rOf hm (branch lam) j < rOf hm (branch lam) i := by
          rw [eventually_all]; intro i; rw [eventually_all]; intro j
          by_cases hij : i < j
          · have hc : ContinuousAt (fun lam => rOf hm (branch lam) i - rOf hm (branch lam) j) lam₀ := by
              have haff : ∀ k : Fin m, ContinuousAt (fun lam => rOf hm (branch lam) k) lam₀ := fun k => by
                have h1 : (fun lam => rOf hm (branch lam) k) = fun lam => drOfCLM hm (branch lam) k + (if k.1 = 0 then 1 else 0) := by
                  ext lam; simp only [rOf, drOfCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
                  split_ifs <;> ring
                rw [h1]
                exact (((continuous_apply k).comp (drOfCLM hm).continuous).continuousAt.comp hbr_cont).add continuousAt_const
              exact (haff i).sub (haff j)
            have hpos : 0 < rOf hm (branch lam₀) i - rOf hm (branch lam₀) j := by
              rw [hbr_at, rOf_packContactParams hm hr0_zero]
              exact sub_pos.mpr ((opt.law P₀ hP₀).hr_anti hij)
            filter_upwards [hc.eventually (lt_mem_nhds hpos)] with lam hlam _
            linarith
          · filter_upwards with _ h; exact (hij h).elim
        filter_upwards [hstep] with lam hlam i j hij; exact hlam i j hij
      have hlam_cont : ContinuousAt (deriv rayleighCapacity) P₀ :=
        (continuousOn_deriv_rayleighCapacity opt P₀ hP₀).continuousAt (isOpen_Ioi.mem_nhds hP₀)
      have hbr_Q : ∀ᶠ Q in 𝓝 P₀,
          let lam := deriv rayleighCapacity Q
          contactMap hm (branch lam, lam) = 0 ∧
          (∀ i, 0 < aOf (branch lam) i) ∧ (∀ i, 0 < rOf hm (branch lam) i) ∧
          StrictAnti (rOf hm (branch lam)) ∧
          (lam₀ < lam → f lam < 0) ∧ (lam < lam₀ → 0 < f lam) :=
        hlam_cont.eventually (hbr_sol.and (hbr_a_pos.and (hbr_r_pos.and (hbr_r_anti.and hf_sign))))
      obtain ⟨δu, hδu, huniq_ball⟩ := Metric.eventually_nhds_iff.mp hbr_uniq
      have hstab_u := local_stability_contacts opt hP₀ (ε := min (δu / 2) 1) (by positivity)
      have hlam_ball : ∀ᶠ Q in 𝓝 P₀, |deriv rayleighCapacity Q - lam₀| < δu / 2 := by
        have h := (Metric.tendsto_nhds.mp hlam_cont.tendsto) (δu / 2) (half_pos hδu)
        filter_upwards [h] with Q hQ; simpa [Real.dist_eq] using hQ
      obtain ⟨ε, hε, hε_prop⟩ := Metric.eventually_nhds_iff.mp (hbr_Q.and (hstab_u.and hlam_ball))
      refine ⟨ε, hε, Or.inr ⟨hrm_eq, fun Q hQ => ?_, fun Q hQ => ?_⟩⟩
      · rcases eq_or_lt_of_le hQ.2 with rfl | hQlt
        · rfl
        obtain ⟨⟨hsol, ha_p, hr_p, hr_a, hf_pos_lam, _⟩, ⟨hQ_pos, _, _, _⟩, _⟩ :=
          @hε_prop Q (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hQ.1, hQlt])
        have hlam_gt : lam₀ < deriv rayleighCapacity Q :=
          deriv_rayleighCapacity_strictAntiOn opt hQ_pos hP₀ hQlt
        have hct_br : ContactTest hm (aOf (branch (deriv rayleighCapacity Q)))
            (rOf hm (branch (deriv rayleighCapacity Q))) (deriv rayleighCapacity Q) := by
          refine ⟨fun i => congrFun (congrArg Prod.fst hsol) i, fun i hi => ?_, by
            have := hf_pos_lam hlam_gt; dsimp [f] at this; linarith⟩
          let j : Fin (m - 1) := ⟨i.1 - 1, by omega⟩
          have hj_eq : (⟨j.1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp [j]; omega)
          have h2 := congrFun (congrArg Prod.snd hsol) j
          dsimp [contactMap] at h2
          rwa [← hj_eq, rOf_succ hm (branch (deriv rayleighCapacity Q)) j]
        obtain ⟨hQ'_pos, _, hQ'_uniq, _, hcard_eq, _, _⟩ :=
          contact_sufficiency_actual opt hm (deriv_rayleighCapacity_pos opt hQ_pos) ha_p hr_a (rOf_zero hm _) hr_p hct_br
        have hQ'_eq := hQ'_uniq Q hQ_pos rfl
        rw [hQ'_eq]; exact hcard_eq.symm
      · obtain ⟨⟨_, _, _, _, _, hf_neg_lam⟩, ⟨hQ_pos, hcases, hclose, _⟩, hlam_b⟩ :=
          @hε_prop Q (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hQ.1, hQ.2])
        rcases hcases with heq | hplus
        · exfalso
          have hlam_lt : deriv rayleighCapacity Q < lam₀ :=
            deriv_rayleighCapacity_strictAntiOn opt hP₀ hQ_pos hQ.1
          let aQ_m : Fin m → ℝ := fun i => optCoeffs opt hQ_pos ⟨i.1, by omega⟩
          let rQ_m : Fin m → ℝ := fun i => (opt.law Q hQ_pos).r ⟨i.1, by omega⟩
          let xQ : ContactParams m := packContactParams hm aQ_m rQ_m
          have hrQ_m0 : rQ_m ⟨0, by omega⟩ = 1 := (opt.law Q hQ_pos).hr_zero_atom (by omega)
          have hdist_x : dist (xQ, deriv rayleighCapacity Q) (packContactParams hm a₀ r₀, lam₀) < δu := by
            rw [Prod.dist_eq, max_lt_iff]
            refine ⟨?_, by rw [Real.dist_eq]; exact lt_trans hlam_b (half_lt_self hδu)⟩
            rw [Prod.dist_eq, max_lt_iff]
            constructor
            · rw [dist_pi_lt_iff hδu]
              intro i
              obtain ⟨_, _, _, ha_c⟩ := hclose i
              rw [Real.dist_eq]
              exact lt_of_lt_of_le ha_c (le_trans (min_le_left _ _) (half_lt_self hδu).le)
            · rw [dist_pi_lt_iff hδu]
              intro j
              obtain ⟨_, hr_c, _, _⟩ := hclose ⟨j.1 + 1, by omega⟩
              rw [Real.dist_eq]
              exact lt_of_lt_of_le hr_c (le_trans (min_le_left _ _) (half_lt_self hδu).le)
          have hPhi_Q : contactMap hm (xQ, deriv rayleighCapacity Q) = 0 := by
            have hctQ := (optimal_contactLaplace_kkt opt hQ_pos).2.2
            have hL_eq : contactLaplace (aOf xQ) (rOf hm xQ) (deriv rayleighCapacity Q) =
                contactLaplace (optCoeffs opt hQ_pos) (opt.law Q hQ_pos).r (deriv rayleighCapacity Q) := by
              ext z; unfold contactLaplace contactIntegrand exponentialMixture
              congr 1; ext t; congr 2; congr 1; congr 1
              rw [rOf_packContactParams hm hrQ_m0]
              refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
            apply Prod.ext
            · ext i; dsimp [contactMap]; rw [hL_eq, rOf_packContactParams hm hrQ_m0]; exact hctQ.1 ⟨i.1, by omega⟩
            · ext j; dsimp [contactMap]; rw [hL_eq]; exact hctQ.2.1 ⟨j.1 + 1, by omega⟩ (Nat.succ_pos j.1)
          have hx_eq : xQ = branch (deriv rayleighCapacity Q) := huniq_ball hdist_x hPhi_Q
          have hrm_gt : deriv rayleighCapacity Q < rQ_m ⟨m - 1, by omega⟩ := by
            have h1 := hf_neg_lam hlam_lt
            dsimp [f] at h1
            rw [← hx_eq, rOf_packContactParams hm hrQ_m0] at h1
            linarith
          have hrm_le_Q : rQ_m ⟨m - 1, by omega⟩ ≤ deriv rayleighCapacity Q := by
            have h := (optimal_contactLaplace_kkt opt hQ_pos).2.2.2.2
            convert h using 2; exact Fin.ext (by dsimp; omega)
          linarith
        · exact hplus
  refine ⟨fun P₀ hP₀ => ?_, fun P₀ hP₀ => ?_⟩
  · obtain ⟨ε, hε, ⟨_, hconst⟩ | ⟨_, hL, hR⟩⟩ := hmain P₀ hP₀
    · exact ⟨ε, hε, Or.inl hconst⟩
    · exact ⟨ε, hε, Or.inr ⟨hL, hR⟩⟩
  · constructor
    · rintro ⟨δ, hδ, hjump⟩
      obtain ⟨ε, hε, ⟨_, hconst⟩ | ⟨hrm_eq, _, _⟩⟩ := hmain P₀ hP₀
      · exfalso
        let Q := P₀ + min (ε / 2) (δ / 2)
        have h1 := hconst Q ⟨by linarith [lt_min (half_pos hε) (half_pos hδ)], by linarith [min_le_left (ε / 2) (δ / 2)]⟩
        have h2 := hjump Q ⟨by linarith [lt_min (half_pos hε) (half_pos hδ)], by linarith [min_le_right (ε / 2) (δ / 2)]⟩
        omega
      · exact hrm_eq
    · intro hrm_eq
      obtain ⟨ε, hε, ⟨hrm_lt, _⟩ | ⟨_, _, hR⟩⟩ := hmain P₀ hP₀
      · linarith
      · exact ⟨ε, hε, hR⟩

/-- **Theorem 3 (Part 1 — Full Version for Actual `opt.card`):**
The optimal support cardinality `opt.card` is globally nondecreasing on `(0, ∞)`, left-continuous
at every `P > 0`, has locally finite transition points on every `[a, b] ⊂ (0, ∞)`, jumps by
exactly `+1` at every transition point, and satisfies `r_m = C'(P)` at every transition point. -/
theorem theorem_3_part1_actual (opt : CitedOptimalLaw) :
    MonotoneOn opt.card (Ioi (0 : ℝ)) ∧
    (∀ P > 0, ∀ᶠ Q in 𝓝[≤] P, opt.card Q = opt.card P) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b →
      Set.Finite {P ∈ Icc a b | ∃ ε > 0, ∀ Q ∈ Ioo P (P + ε), opt.card Q = opt.card P + 1}) ∧
    (∀ P (hP : 0 < P), (∃ ε > 0, ∀ Q ∈ Ioo P (P + ε), opt.card Q = opt.card P + 1) ↔
      (opt.law P hP).r ⟨opt.card P - 1, by have := optimal_card_ge_two opt hP; omega⟩ =
        deriv rayleighCapacity P) := by
  obtain ⟨hdich, hbdry⟩ := hasLocalUnitJumpDichotomy_actual opt
  obtain ⟨hmono, hleft, hfin⟩ := global_monotonicity_staircase hdich
  exact ⟨hmono, hleft, hfin, hbdry⟩

/-! ### Item 5: Entropy Bound `C(P) ≤ log K*(P)` and Corollary 1 for Actual `K*` -/

/-- Elementary mutual-information upper bound `I(μ) ≤ log m` for any `m`-point discrete input. -/
theorem finiteMutualInfo_le_log_card {m : ℕ} [NeZero m] (μ : FiniteRateInput m) :
    finiteMutualInfo μ ≤ Real.log (m : ℝ) := by
  have hterm : ∀ i : Fin m,
      ∫ t in Ioi (0 : ℝ), expChannelPdf (μ.r i) t * Real.log (expChannelPdf (μ.r i) t / finiteOutputPdf μ t) ≤
        -Real.log (μ.p i) := by
    intro i
    have hpt : ∀ t > 0, expChannelPdf (μ.r i) t * Real.log (expChannelPdf (μ.r i) t / finiteOutputPdf μ t) ≤
        (-Real.log (μ.p i)) * expChannelPdf (μ.r i) t := by
      intro t ht
      have hci : 0 < expChannelPdf (μ.r i) t := mul_pos (μ.hr_pos i) (Real.exp_pos _)
      have hf := finiteOutputPdf_pos μ t
      have hf_ge : μ.p i * expChannelPdf (μ.r i) t ≤ finiteOutputPdf μ t :=
        Finset.single_le_sum (f := fun j => μ.p j * expChannelPdf (μ.r j) t)
          (fun j _ => mul_nonneg (μ.hp_pos j).le (mul_pos (μ.hr_pos j) (Real.exp_pos _)).le)
          (Finset.mem_univ i)
      have hdiv_le : expChannelPdf (μ.r i) t / finiteOutputPdf μ t ≤ (μ.p i)⁻¹ := by
        rw [div_le_iff₀ hf, inv_mul_eq_div, le_div_iff₀' (μ.hp_pos i)]
        linarith
      have hlog_le : Real.log (expChannelPdf (μ.r i) t / finiteOutputPdf μ t) ≤ -Real.log (μ.p i) := by
        rw [← Real.log_inv]; exact Real.log_le_log (div_pos hci hf) hdiv_le
      nlinarith
    have hint1 : IntegrableOn (fun t => expChannelPdf (μ.r i) t * Real.log (expChannelPdf (μ.r i) t / finiteOutputPdf μ t)) (Ioi (0 : ℝ)) := by
      have hch : IntegrableOn (fun t => expChannelPdf (μ.r i) t * Real.log (expChannelPdf (μ.r i) t)) (Ioi (0 : ℝ)) := by
        have h1 : IntegrableOn (fun t => (μ.r i * Real.log (μ.r i)) * Real.exp (-μ.r i * t) -
            (μ.r i ^ 2) * (Real.exp (-μ.r i * t) * t)) (Ioi (0 : ℝ)) :=
          ((integrable_exp_rate (μ.hr_pos i)).const_mul _).sub ((integrable_time_exp_rate (μ.hr_pos i)).const_mul _)
        exact h1.congr_fun (fun t _ => by
          unfold expChannelPdf; rw [Real.log_mul (μ.hr_pos i).ne' (Real.exp_pos _).ne', Real.log_exp]; ring) measurableSet_Ioi
      have hsub : IntegrableOn (fun t => expChannelPdf (μ.r i) t * Real.log (expChannelPdf (μ.r i) t) -
          expChannelPdf (μ.r i) t * Real.log (finiteOutputPdf μ t)) (Ioi (0 : ℝ)) :=
        hch.sub (integrable_expChannelPdf_mul_log_finiteOutputPdf μ (μ.hr_pos i))
      exact hsub.congr_fun (fun t _ => by
        dsimp only
        have hci : 0 < expChannelPdf (μ.r i) t := mul_pos (μ.hr_pos i) (Real.exp_pos _)
        rw [Real.log_div hci.ne' (finiteOutputPdf_pos μ t).ne', mul_sub]) measurableSet_Ioi
    have hint2 : IntegrableOn (fun t => (-Real.log (μ.p i)) * expChannelPdf (μ.r i) t) (Ioi (0 : ℝ)) := by
      have h1 : IntegrableOn (fun t => ((-Real.log (μ.p i)) * μ.r i) * Real.exp (-μ.r i * t)) (Ioi (0 : ℝ)) :=
        (integrable_exp_rate (μ.hr_pos i)).const_mul _
      exact h1.congr_fun (fun t _ => by unfold expChannelPdf; ring) measurableSet_Ioi
    calc ∫ t in Ioi (0 : ℝ), expChannelPdf (μ.r i) t * Real.log (expChannelPdf (μ.r i) t / finiteOutputPdf μ t)
        ≤ ∫ t in Ioi (0 : ℝ), (-Real.log (μ.p i)) * expChannelPdf (μ.r i) t :=
          setIntegral_mono_on hint1 hint2 measurableSet_Ioi hpt
      _ = (-Real.log (μ.p i)) * ∫ t in Ioi (0 : ℝ), expChannelPdf (μ.r i) t := integral_const_mul _ _
      _ = -Real.log (μ.p i) := by rw [integral_expChannelPdf (μ.hr_pos i), mul_one]
  have hlog_m : ∑ i : Fin m, μ.p i * (-Real.log (μ.p i)) ≤ Real.log (m : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    have hsub : ∑ i : Fin m, μ.p i * (-Real.log (μ.p i) - Real.log (m : ℝ)) ≤ 0 := by
      calc ∑ i : Fin m, μ.p i * (-Real.log (μ.p i) - Real.log (m : ℝ))
          = ∑ i : Fin m, μ.p i * Real.log (((m : ℝ) * μ.p i)⁻¹) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Real.log_inv, Real.log_mul hm_pos.ne' (μ.hp_pos i).ne']; ring
        _ ≤ ∑ i : Fin m, μ.p i * (((m : ℝ) * μ.p i)⁻¹ - 1) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hm_pos (μ.hp_pos i)))) (μ.hp_pos i).le
        _ = ∑ i : Fin m, ((m : ℝ)⁻¹ - μ.p i) := Finset.sum_congr rfl fun i _ => by
            field_simp [hm_pos.ne', (μ.hp_pos i).ne']
        _ = (m : ℝ) * (m : ℝ)⁻¹ - ∑ i : Fin m, μ.p i := by simp [Finset.sum_sub_distrib]
        _ = 0 := by rw [mul_inv_cancel₀ hm_pos.ne', μ.hp_sum, sub_self]
    have hrew : ∑ i : Fin m, μ.p i * (-Real.log (μ.p i) - Real.log (m : ℝ)) =
        (∑ i : Fin m, μ.p i * (-Real.log (μ.p i))) - Real.log (m : ℝ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.hp_sum, one_mul]
    linarith
  unfold finiteMutualInfo
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hterm i) (μ.hp_pos i).le).trans hlog_m

/-- Unbounded growth of optimal support cardinality: `opt.card P → ∞` as `P → ∞`. -/
theorem tendsto_optCard_atTop (opt : CitedOptimalLaw) :
    Tendsto opt.card atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  have hC_top := rayleighCapacity_tendsto_atTop
  obtain ⟨P₀, hP₀⟩ := (hC_top.eventually (Ici_mem_atTop (Real.log (N : ℝ) + 1))).exists_forall_of_atTop
  refine ⟨max P₀ 1, fun P hP => ?_⟩
  have hP_pos : 0 < P := lt_of_lt_of_le one_pos (le_trans (le_max_right P₀ 1) hP)
  have hC_ge : Real.log (N : ℝ) + 1 ≤ rayleighCapacity P := hP₀ P (le_trans (le_max_left P₀ 1) hP)
  have : NeZero (opt.card P) := ⟨by have := optimal_card_ge_two opt hP_pos; omega⟩
  have hC_le : rayleighCapacity P ≤ Real.log (opt.card P : ℝ) := by
    rw [rayleighCapacity_eq_optimal opt hP_pos]
    exact finiteMutualInfo_le_log_card (opt.law P hP_pos).toFiniteRateInput
  by_contra hlt; push Not at hlt
  have hlog_le : Real.log (opt.card P : ℝ) ≤ Real.log (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · omega
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (opt.card P)))
        (by exact_mod_cast hlt.le)
  linarith

/-- **Corollary 1 (Exact Binary Regime and Full Integer Staircase for Actual `opt.card`):**
Given `opt : CitedOptimalLaw` and the certified first transition `cert : CertifiedFirstTransition`
from Theorem 4, let `P₂ = (a 0 / r 0² + a 1 / r 1²) / (a 0 / r 0 + a 1 / r 1) - 1`:
1. `0.4578432399 < P₂ ∧ P₂ < 0.4578432400` and `∀ P > 0, opt.card P = 2 ↔ P ≤ P₂`;
2. Every integer `m ≥ 2` is attained, with a unique exit threshold `P_m > 0` such that
   `opt.card P_m = m` and `∀ᶠ P in 𝓝[>] P_m, opt.card P = m + 1`;
3. The thresholds are strictly increasing (`P_m < P_{m+1}`) and diverge (`P_m → ∞`);
4. Each `P_m` is characterized by the boundary contact system (`r_m(P_m) = C'(P_m)`). -/
theorem corollary_1_actual (opt : CitedOptimalLaw) (cert : CertifiedFirstTransition) :
    let P₂ := (cert.a 0 / cert.r 0 ^ 2 + cert.a 1 / cert.r 1 ^ 2) /
      (cert.a 0 / cert.r 0 + cert.a 1 / cert.r 1) - 1
    (0.4578432399 < P₂ ∧ P₂ < 0.4578432400) ∧
    (∀ P > 0, opt.card P = 2 ↔ P ≤ P₂) ∧
    (∃ P_thr : ℕ → ℝ,
      P_thr 2 = P₂ ∧
      (∀ m ≥ 2, 0 < P_thr m ∧ opt.card (P_thr m) = m ∧
        (∀ᶠ P in 𝓝[>] (P_thr m), opt.card P = m + 1) ∧
        (∀ Q > 0, opt.card Q = m → (∀ᶠ P in 𝓝[>] Q, opt.card P = m + 1) → Q = P_thr m)) ∧
      (∀ m ≥ 2, P_thr m < P_thr (m + 1)) ∧
      Tendsto P_thr atTop atTop ∧
      (∀ m ≥ 2, ∀ hPm : 0 < P_thr m,
        (opt.law (P_thr m) hPm).r ⟨opt.card (P_thr m) - 1, by have := optimal_card_ge_two opt hPm; omega⟩ =
          deriv rayleighCapacity (P_thr m))) := by
  intro P₂
  have hr_anti : StrictAnti cert.r := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [cert.hr0, cert.hr1, cert.hlam₂_lt_one]
  have hr_pos : ∀ i : Fin 2, 0 < cert.r i := fun i => by
    fin_cases i
    · simp [cert.hr0]
    · simpa [cert.hr1] using cert.hlam₂_pos
  have hP₂_eq : (∑ i : Fin 2, cert.a i / ((∑ j : Fin 2, cert.a j / cert.r j) * cert.r i) / cert.r i) - 1 = P₂ := by
    dsimp [P₂]
    simp only [Fin.sum_univ_two]
    have hM_ne : cert.a 0 / cert.r 0 + cert.a 1 / cert.r 1 ≠ 0 :=
      (add_pos (div_pos (cert.ha_pos 0) (hr_pos 0)) (div_pos (cert.ha_pos 1) (hr_pos 1))).ne'
    have hr0_ne : cert.r 0 ≠ 0 := (hr_pos 0).ne'
    have hr1_ne : cert.r 1 ≠ 0 := (hr_pos 1).ne'
    field_simp [hM_ne, hr0_ne, hr1_ne]
  have hsuff := contact_sufficiency_actual opt (le_refl 2) cert.hlam₂_pos cert.ha_pos hr_anti cert.hr0 hr_pos cert.hct
  dsimp only at hsuff
  rw [hP₂_eq] at hsuff
  obtain ⟨hP'_pos, hlam', _, _, hcard', hr', _⟩ := hsuff
  have hK_P₂ : opt.card P₂ = 2 := hcard'.symm
  obtain ⟨hdich, hbdry⟩ := hasLocalUnitJumpDichotomy_actual opt
  have hK_P₂_right : ∀ᶠ P in 𝓝[>] P₂, opt.card P = 3 := by
    have hr1_eq : (opt.law P₂ hP'_pos).r ⟨opt.card P₂ - 1, by have := optimal_card_ge_two opt hP'_pos; omega⟩ =
        deriv rayleighCapacity P₂ := by
      have h1 := hr' 1
      have hidx : (1 : Fin 2).cast hcard' = ⟨opt.card P₂ - 1, by have := optimal_card_ge_two opt hP'_pos; omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      rw [← h1, cert.hr1, hlam']
    obtain ⟨ε, hε, hR⟩ := (hbdry P₂ hP'_pos).mpr hr1_eq
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds P₂ hε] with Q hQ hQgt
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hQ
    rw [hR Q ⟨hQgt, by linarith⟩, hK_P₂]
  obtain ⟨hbin, hstair⟩ := exact_binary_regime_and_staircase
    (fun P hP => optimal_card_ge_two opt hP) hdich (tendsto_optCard_atTop opt) hP'_pos hK_P₂ hK_P₂_right
  choose P_thr hP_thr_prop hP_thr_uniq using fun m : {m : ℕ // 2 ≤ m} => hstair m.1 m.2
  let P_fn : ℕ → ℝ := fun m => if h : 2 ≤ m then P_thr ⟨m, h⟩ else 0
  have hP2_eq : P_fn 2 = P₂ := by
    simp only [P_fn, le_refl, ↓reduceDIte]
    exact (hP_thr_uniq ⟨2, le_refl 2⟩ P₂ ⟨hP'_pos, hK_P₂, hK_P₂_right⟩).symm
  have hP_lt : ∀ m ≥ 2, P_fn m < P_fn (m + 1) := by
    intro m hm
    have hm1 : 2 ≤ m + 1 := by omega
    simp only [P_fn, hm, hm1, ↓reduceDIte]
    obtain ⟨hPm_pos, hKm, _⟩ := hP_thr_prop ⟨m, hm⟩
    obtain ⟨hPm1_pos, hKm1, _⟩ := hP_thr_prop ⟨m + 1, hm1⟩
    by_contra hle; push Not at hle
    have hmono := (theorem_3_part1_actual opt).1
    have hK_le := hmono hPm1_pos hPm_pos hle
    dsimp only at hKm hKm1
    rw [hKm, hKm1] at hK_le
    omega
  have hP_top : Tendsto P_fn atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    let P_hi := max B 1
    have hPhi_pos : 0 < P_hi := lt_of_lt_of_le one_pos (le_max_right B 1)
    let M := max 2 (opt.card P_hi + 1)
    refine ⟨M, fun m hm => ?_⟩
    have hm2 : 2 ≤ m := le_trans (le_max_left 2 _) hm
    simp only [P_fn, hm2, ↓reduceDIte]
    obtain ⟨hPm_pos, hKm, _⟩ := hP_thr_prop ⟨m, hm2⟩
    by_contra hlt; push Not at hlt
    have hle_Phi : P_thr ⟨m, hm2⟩ ≤ P_hi := le_trans hlt.le (le_max_left B 1)
    have hmono := (theorem_3_part1_actual opt).1
    have hK_le : m ≤ opt.card P_hi := by
      have h := hmono hPm_pos hPhi_pos hle_Phi
      dsimp only at hKm
      rwa [hKm] at h
    have : opt.card P_hi + 1 ≤ m := le_trans (le_max_right 2 _) hm
    omega
  refine ⟨⟨cert.hP₂_lo, cert.hP₂_hi⟩, hbin, P_fn, hP2_eq, fun m hm => ?_, hP_lt, hP_top, fun m hm hPm => ?_⟩
  · simp only [P_fn, hm, ↓reduceDIte]
    obtain ⟨hpos, hKm, hKr⟩ := hP_thr_prop ⟨m, hm⟩
    exact ⟨hpos, hKm, hKr, fun Q hQ hKQ hQr => hP_thr_uniq ⟨m, hm⟩ Q ⟨hQ, hKQ, hQr⟩⟩
  · refine (hbdry (P_fn m) hPm).mp ?_
    simp only [P_fn, hm, ↓reduceDIte] at hPm ⊢
    obtain ⟨_, hKm, hKr⟩ := hP_thr_prop ⟨m, hm⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hKr
    obtain ⟨ε, hε, hε_p⟩ := hKr
    exact ⟨ε, hε, fun Q hQ => by rw [hε_p (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hQ.1, hQ.2]) hQ.1, hKm]⟩

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity
