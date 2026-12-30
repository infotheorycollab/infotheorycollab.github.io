import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.ExtremeLawsCore
import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.Comparison

/-!
# Theorem 1: Universal Gumbel Peak Laws and Sublinear-Cap Asymptotics

This module proves **Theorem 1** (`theorem1_main`) of the manuscript:
1. Under the cap conditions of Table 1 (`γ_N = o(N / log⁶ N)` for periodic or aperiodic ranging,
   no cap for joint periodic), along every sequence of feasible bases `U_N`,
   `P(M - b_N ≤ x) → exp(-exp(-x))` for all `x ∈ ℝ` and `E M = b_N + γ_E + o(1)`.
2. Under the weaker sublinear cap `γ_N = o(N)` in either ranging search, `E M / log N → 1`.
-/

open scoped BigOperators Matrix ComplexConjugate NNReal Topology
open MeasureTheory ProbabilityTheory Filter

namespace InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling

private lemma finset_prod_le_prod' {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a s))
    have hfs : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
          (fun x hx => hfg x (Finset.mem_insert_of_mem hx))) hfs hga

private lemma gamma_nonneg_of_feasible {μ : SymbolLaw} {N : ℕ} (hN : 0 < N) {γ : ℝ}
    {U : Matrix (Fin N) (Fin N) ℂ} (hfeas : IsFeasibleBasis μ N γ U) : 0 ≤ γ := by
  obtain ⟨c₀, hc₀⟩ := μ.supp_nonempty
  have hc0_ne : c₀ ≠ 0 := fun h => μ.zero_notMem (h ▸ hc₀)
  have hc0_pos : 0 < ‖c₀‖ ^ 2 := by positivity
  have hf := hfeas.2 (fun _ => c₀) (fun _ => hc₀) ⟨0, hN⟩
  have hsum_pos : 0 < ∑ _i : Fin N, ‖c₀‖ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; positivity
  exact nonneg_of_mul_nonneg_left (le_trans (by positivity) hf) hsum_pos

/-! ### 1. Table 1 Cap Condition Implies `D_N (log N)² e^{-b_N} → 0` -/

/-- Cap condition of Table 1 for each search kind. -/
def TableCapCondition (kind : SearchKind) (μ : SymbolLaw) (γ : ℕ → ℝ)
    (U : ∀ N, Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∀ N, U N ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
  match kind with
  | .jointPeriodic => True
  | .periodicRanging =>
      (∀ N, IsFeasibleBasis μ N (γ N) (U N)) ∧
      Tendsto (fun N : ℕ => γ N * (Real.log (N : ℝ)) ^ 6 / (N : ℝ)) atTop (𝓝 0)
  | .aperiodicRanging =>
      (∀ N, IsFeasibleBasis μ N (γ N) (U N)) ∧
      Tendsto (fun N : ℕ => γ N * (Real.log (N : ℝ)) ^ 6 / (N : ℝ)) atTop (𝓝 0)

private lemma tableCap_implies_diagEnergy_tendsto (kind : SearchKind) (μ : SymbolLaw)
    (γ : ℕ → ℝ) (U : ∀ N, Matrix (Fin N) (Fin N) ℂ)
    (hcap : TableCapCondition kind μ γ U) :
    Tendsto (fun N =>
      (∑ z ∈ nonexcReps kind N, diagEnergy kind N (U N) z) *
        (Real.log (N : ℝ)) ^ 2 * Real.exp (-centering kind N)) atTop (𝓝 0) := by
  have hD_nn : ∀ N, 0 ≤ ∑ z ∈ nonexcReps kind N, diagEnergy kind N (U N) z := fun N =>
    Finset.sum_nonneg fun z _ => by unfold diagEnergy; positivity
  have hD_sub : ∀ N, ∑ z ∈ nonexcReps kind N, diagEnergy kind N (U N) z ≤
      ∑ z ∈ searchShifts kind N, diagEnergy kind N (U N) z := fun N =>
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun z hz => by
        cases kind with
        | aperiodicRanging => exact hz
        | periodicRanging => exact (Finset.mem_filter.mp hz).1
        | jointPeriodic => exact (Finset.mem_filter.mp hz).1)
      (fun _ _ _ => by unfold diagEnergy; positivity)
  cases kind with
  | jointPeriodic =>
    have hlog2_N : Tendsto (fun N : ℕ => 2 * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => Real.log y / y ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
        simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
      have h2 := ((h1.comp tendsto_natCast_atTop_atTop).pow 2).const_mul 2
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      dsimp [Function.comp_def]
      rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hNpos.le]
      norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog2_N
      (Filter.Eventually.of_forall fun N => mul_nonneg (mul_nonneg (hD_nn N) (sq_nonneg _)) (Real.exp_pos _).le) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with N hN
    have hNpos : 0 < N := by omega
    have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hle : ∑ z ∈ nonexcReps .jointPeriodic N, diagEnergy .jointPeriodic N (U N) z ≤ (N : ℝ) :=
      (hD_sub N).trans (sum_diagEnergy_joint_le hNpos (hcap.1 N))
    have hexp : Real.exp (-centering .jointPeriodic N) = 2 / (N : ℝ) ^ 2 := by
      dsimp [centering]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [hexp]
    calc (∑ z ∈ nonexcReps .jointPeriodic N, diagEnergy .jointPeriodic N (U N) z) *
          (Real.log (N : ℝ)) ^ 2 * (2 / (N : ℝ) ^ 2)
        ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (2 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (by positivity)
      _ = 2 * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ)) := by field_simp [hNreal.ne']
  | periodicRanging =>
    have ⟨hfeas, hγ_lim⟩ := hcap.2
    have h8 : Tendsto (fun N : ℕ => 8 * (γ N * (Real.log (N : ℝ)) ^ 6 / (N : ℝ))) atTop (𝓝 0) := by
      simpa using hγ_lim.const_mul 8
    have hdom : Tendsto (fun N : ℕ =>
        Real.sqrt (8 * (γ N * (Real.log (N : ℝ)) ^ 6 / (N : ℝ)))) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp h8
      rw [Real.sqrt_zero] at h; exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Filter.Eventually.of_forall fun N => mul_nonneg (mul_nonneg (hD_nn N) (sq_nonneg _)) (Real.exp_pos _).le) ?_
    filter_upwards [Filter.eventually_ge_atTop (10 : ℕ)] with N hN
    have hNpos : 0 < N := by omega
    have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hN10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hL_ge1 : 1 ≤ Real.log (N : ℝ) := by
      have := Real.exp_one_lt_d9
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ (N : ℝ))
    have hγ_nn : 0 ≤ γ N := gamma_nonneg_of_feasible hNpos (hfeas N)
    have hle : ∑ z ∈ nonexcReps .periodicRanging N, diagEnergy .periodicRanging N (U N) z ≤
        Real.sqrt (2 * (N : ℝ) * γ N) :=
      (hD_sub N).trans (sum_diagEnergy_ranging_le hNpos (hfeas N) .periodicRanging (Or.inl rfl))
    have hexp : Real.exp (-centering .periodicRanging N) = 2 / (N : ℝ) := by
      dsimp [centering]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [hexp]
    have hsq_eq : Real.sqrt (2 * (N : ℝ) * γ N) * (Real.log (N : ℝ)) ^ 2 * (2 / (N : ℝ)) =
        Real.sqrt (8 * (γ N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ))) := by
      have h1 : (Real.log (N : ℝ)) ^ 2 * (2 / (N : ℝ)) =
          Real.sqrt (4 * (Real.log (N : ℝ)) ^ 4 / (N : ℝ) ^ 2) := by
        rw [show 4 * (Real.log (N : ℝ)) ^ 4 / (N : ℝ) ^ 2 = ((Real.log (N : ℝ)) ^ 2 * (2 / (N : ℝ))) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
      rw [mul_assoc, h1, ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hNreal.ne']; ring
    calc (∑ z ∈ nonexcReps .periodicRanging N, diagEnergy .periodicRanging N (U N) z) *
          (Real.log (N : ℝ)) ^ 2 * (2 / (N : ℝ))
        ≤ Real.sqrt (2 * (N : ℝ) * γ N) * (Real.log (N : ℝ)) ^ 2 * (2 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (by positivity)
      _ = Real.sqrt (8 * (γ N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ))) := hsq_eq
      _ ≤ Real.sqrt (8 * (γ N * (Real.log (N : ℝ)) ^ 6 / (N : ℝ))) := by
          refine Real.sqrt_le_sqrt ?_
          have hpow : (Real.log (N : ℝ)) ^ 4 ≤ (Real.log (N : ℝ)) ^ 6 := by
            have : (Real.log (N : ℝ)) ^ 4 * 1 ≤ (Real.log (N : ℝ)) ^ 4 * (Real.log (N : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
            linarith [show (Real.log (N : ℝ)) ^ 4 * (Real.log (N : ℝ)) ^ 2 = (Real.log (N : ℝ)) ^ 6 by ring]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hγ_nn) hNreal.le) (by norm_num)
  | aperiodicRanging =>
    have ⟨hfeas, hγ_lim⟩ := hcap.2
    have h2 : Tendsto (fun N : ℕ => 2 * (γ N * (Real.log (N : ℝ)) ^ 6 / (N : ℝ))) atTop (𝓝 0) := by
      simpa using hγ_lim.const_mul 2
    have hdom : Tendsto (fun N : ℕ =>
        Real.sqrt (2 * (γ N * (Real.log (N : ℝ)) ^ 6 / (N : ℝ)))) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp h2
      rw [Real.sqrt_zero] at h; exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Filter.Eventually.of_forall fun N => mul_nonneg (mul_nonneg (hD_nn N) (sq_nonneg _)) (Real.exp_pos _).le) ?_
    filter_upwards [Filter.eventually_ge_atTop (10 : ℕ)] with N hN
    have hNpos : 0 < N := by omega
    have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hγ_nn : 0 ≤ γ N := gamma_nonneg_of_feasible hNpos (hfeas N)
    have hle : ∑ z ∈ nonexcReps .aperiodicRanging N, diagEnergy .aperiodicRanging N (U N) z ≤
        Real.sqrt (2 * (N : ℝ) * γ N) :=
      (hD_sub N).trans (sum_diagEnergy_ranging_le hNpos (hfeas N) .aperiodicRanging (Or.inr rfl))
    have hexp : Real.exp (-centering .aperiodicRanging N) = Real.log (N : ℝ) / (N : ℝ) := by
      dsimp [centering]
      rw [show -(Real.log (N : ℝ) - Real.log (Real.log (N : ℝ))) =
          -Real.log (N : ℝ) + Real.log (Real.log (N : ℝ)) by ring,
          Real.exp_add, Real.exp_neg, Real.exp_log hNreal, Real.exp_log hL_pos, inv_mul_eq_div]
    rw [hexp]
    have hsq_eq : Real.sqrt (2 * (N : ℝ) * γ N) * (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ) / (N : ℝ)) =
        Real.sqrt (2 * (γ N * (Real.log (N : ℝ)) ^ 6 / (N : ℝ))) := by
      have h1 : (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ) / (N : ℝ)) =
          Real.sqrt ((Real.log (N : ℝ)) ^ 6 / (N : ℝ) ^ 2) := by
        rw [show (Real.log (N : ℝ)) ^ 6 / (N : ℝ) ^ 2 =
            ((Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ) / (N : ℝ))) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
      rw [mul_assoc, h1, ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hNreal.ne']
    calc (∑ z ∈ nonexcReps .aperiodicRanging N, diagEnergy .aperiodicRanging N (U N) z) *
          (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ) / (N : ℝ))
        ≤ Real.sqrt (2 * (N : ℝ) * γ N) * (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (by positivity)
      _ = Real.sqrt (2 * (γ N * (Real.log (N : ℝ)) ^ 6 / (N : ℝ))) := hsq_eq

/-! ### 2. Sublinear Caps (`γ_N = o(N)`) Give `E M / log N → 1` -/

private lemma log_le_harmonic (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m : ℝ) ≤ (harmonic m : ℝ) := by
  have hstrong : ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (harmonic n : ℝ) := by
    intro n; induction n with
    | zero => simp [harmonic]
    | succ j ihj =>
      rw [harmonic_succ]; push_cast
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hdiff : Real.log ((j : ℝ) + 1 + 1) - Real.log ((j : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := by
        rw [← Real.log_div (by positivity) hj_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < ((j : ℝ) + 1 + 1) / ((j : ℝ) + 1))
        have h2 : ((j : ℝ) + 1 + 1) / ((j : ℝ) + 1) - 1 = 1 / ((j : ℝ) + 1) := by
          field_simp [hj_pos.ne']; ring
        linarith
      rw [one_div] at hdiff
      linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact (Real.log_le_log hm_pos (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)).trans (hstrong m)

private lemma harmonic_le_log_add_one (m : ℕ) (hm : 1 ≤ m) :
    (harmonic m : ℝ) ≤ Real.log (m : ℝ) + 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [harmonic]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      rw [harmonic_succ]; push_cast
      have h1 : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ (k : ℝ) / ((k : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hk_pos.ne' (by positivity)] at h1
      have h3 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
        field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
      rw [one_div] at h3
      linarith [ih hk1]

private lemma integral_one_sub_pow_exp_scaled {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ), (1 - (1 - Real.exp (-u / c)) ^ m) = c * (harmonic m : ℝ) := by
  rw [← integral_one_sub_pow_exp m]
  have h1 := integral_comp_mul_left_Ioi (fun t : ℝ => 1 - (1 - Real.exp (-t)) ^ m) (0 : ℝ) (inv_pos.mpr hc)
  simp only [mul_zero, smul_eq_mul, inv_inv] at h1
  rw [← h1]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  congr 3; rw [show -(c⁻¹ * u) = -u / c by ring]

private lemma sublinear_cap_upper (μ : SymbolLaw) (kind : SearchKind)
    (hkind : kind = .periodicRanging ∨ kind = .aperiodicRanging)
    (U : ∀ N, Matrix (Fin N) (Fin N) ℂ) (hU : ∀ N, U N ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∀ᶠ N : ℕ in atTop,
      (∫ ω, gaussPeakSq kind μ.energyVar N (U N) ω ∂(gaussMeasure N)) / Real.log (N : ℝ) ≤
        1 + 7 / Real.log (N : ℝ) := by
  have hv0 : 0 ≤ μ.energyVar := μ.energyVar_nonneg
  have hv1 : μ.energyVar ≤ 1 := μ.energyVar_le_one
  filter_upwards [Filter.eventually_ge_atTop (10 : ℕ)] with N hN
  have hNpos : 0 < N := by omega
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let Y : GaussOmega N → ℝ := fun ω => max (gaussPeakSq kind μ.energyVar N (U N) ω - Real.log (N : ℝ)) 0
  have hMZ_int := integrable_gaussPeakSq hv0 hv1 hNpos kind (hU N)
  have hY_int : Integrable Y (gaussMeasure N) :=
    hMZ_int.mono' (((continuous_gaussPeakSq μ.energyVar N kind (U N)).sub continuous_const).max continuous_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [zero_le_fold_max (searchShifts kind N) (fun z => ‖ZField μ.energyVar N (modShiftMat kind N (U N) z) ω‖ ^ 2)]) (zero_le_fold_max _ _))
  have hEMZ_le : ∫ ω, gaussPeakSq kind μ.energyVar N (U N) ω ∂(gaussMeasure N) ≤
      Real.log (N : ℝ) + ∫ ω, Y ω ∂(gaussMeasure N) := by
    calc ∫ ω, gaussPeakSq kind μ.energyVar N (U N) ω ∂(gaussMeasure N)
        ≤ ∫ ω, (Real.log (N : ℝ) + Y ω) ∂(gaussMeasure N) :=
          integral_mono hMZ_int ((integrable_const _).add hY_int) fun ω => by
            dsimp [Y]; linarith [le_max_left (gaussPeakSq kind μ.energyVar N (U N) ω - Real.log (N : ℝ)) 0]
      _ = Real.log (N : ℝ) + ∫ ω, Y ω ∂(gaussMeasure N) := by
          rw [integral_add (integrable_const _) hY_int, integral_const]; simp
  have hO_le : ∀ ω, gaussPeakSq kind μ.energyVar N (U N) ω ≤
      (nonexcReps kind N ∪ excShifts kind hNpos).fold max (0 : ℝ)
        (fun z => ‖ZField μ.energyVar N (modShiftMat kind N (U N) z) ω‖ ^ 2) := fun ω => by
    refine (Finset.fold_max_le _).mpr ⟨zero_le_fold_max _ _, fun z hz => ?_⟩
    by_cases hE : z ∈ excShifts kind hNpos
    · exact le_fold_max_of_mem (Finset.mem_union_right _ hE) _
    · rcases hkind with rfl | rfl
      · rcases mem_nonexcReps_or_negShift hNpos .periodicRanging hz hE with hrep | hneg
        · exact le_fold_max_of_mem (Finset.mem_union_left _ hrep) _
        · rw [← norm_ZField_negShift hNpos .periodicRanging (Or.inl rfl) (U N) z ω]
          exact le_fold_max_of_mem (Finset.mem_union_left _ hneg) _
      · exact le_fold_max_of_mem (Finset.mem_union_left _ hz) _
  have hEY_le : ∫ ω, Y ω ∂(gaussMeasure N) ≤
      ((nonexcReps kind N).card : ℝ) * Real.exp (-Real.log (N : ℝ)) + 6 * Real.exp (-Real.log (N : ℝ) / 2) := by
    rw [expect_eq_integral_tail (fun _ => le_max_right _ _) hY_int]
    have htail_Y : ∀ t : ℝ, 0 < t →
        (gaussMeasure N).real {ω | t < Y ω} ≤
          ((nonexcReps kind N).card : ℝ) * Real.exp (-(Real.log (N : ℝ) + t)) +
            3 * Real.exp (-(Real.log (N : ℝ) + t) / 2) := by
      intro t ht
      have hsub : {ω : GaussOmega N | t < Y ω} ⊆
          (⋃ z ∈ nonexcReps kind N, {ω | ‖ZField μ.energyVar N (modShiftMat kind N (U N) z) ω‖ ^ 2 > Real.log (N : ℝ) + t}) ∪
          (⋃ z ∈ excShifts kind hNpos, {ω | ‖ZField μ.energyVar N (modShiftMat kind N (U N) z) ω‖ ^ 2 > Real.log (N : ℝ) + t}) := by
        intro ω hω
        have hMt : Real.log (N : ℝ) + t < gaussPeakSq kind μ.energyVar N (U N) ω := by
          have h1 : t < max (gaussPeakSq kind μ.energyVar N (U N) ω - Real.log (N : ℝ)) 0 := hω
          by_cases h0 : gaussPeakSq kind μ.energyVar N (U N) ω - Real.log (N : ℝ) ≤ 0
          · rw [max_eq_right h0] at h1; linarith
          · push Not at h0; rw [max_eq_left h0.le] at h1; linarith
        by_contra hno
        simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_lt] at hno
        have hle : gaussPeakSq kind μ.energyVar N (U N) ω ≤ Real.log (N : ℝ) + t :=
          (hO_le ω).trans ((Finset.fold_max_le (Real.log (N : ℝ) + t)).mpr ⟨by linarith, fun z hz => by
            rcases Finset.mem_union.mp hz with h1 | h2
            · exact hno.1 z h1
            · exact hno.2 z h2⟩)
        linarith
      have hbi1 : (gaussMeasure N).real
          (⋃ z ∈ nonexcReps kind N, {ω | ‖ZField μ.energyVar N (modShiftMat kind N (U N) z) ω‖ ^ 2 > Real.log (N : ℝ) + t}) ≤
          ∑ z ∈ nonexcReps kind N, (gaussMeasure N).real
            {ω | ‖ZField μ.energyVar N (modShiftMat kind N (U N) z) ω‖ ^ 2 > Real.log (N : ℝ) + t} := by
        simp_rw [Measure.real]; rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
        exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) (measure_biUnion_finset_le _ _)
      have hbi2 : (gaussMeasure N).real
          (⋃ z ∈ excShifts kind hNpos, {ω | ‖ZField μ.energyVar N (modShiftMat kind N (U N) z) ω‖ ^ 2 > Real.log (N : ℝ) + t}) ≤
          ∑ z ∈ excShifts kind hNpos, (gaussMeasure N).real
            {ω | ‖ZField μ.energyVar N (modShiftMat kind N (U N) z) ω‖ ^ 2 > Real.log (N : ℝ) + t} := by
        simp_rw [Measure.real]; rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
        exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) (measure_biUnion_finset_le _ _)
      have hord := (lemma2_structure_indep_and_tail hv0 hv1 hNpos kind (hU N)).2.2
      have hsum1 : ∑ z ∈ nonexcReps kind N, (gaussMeasure N).real
          {ω | ‖ZField μ.energyVar N (modShiftMat kind N (U N) z) ω‖ ^ 2 > Real.log (N : ℝ) + t} ≤
          ((nonexcReps kind N).card : ℝ) * Real.exp (-(Real.log (N : ℝ) + t)) := by
        calc _ ≤ ∑ _z ∈ nonexcReps kind N, Real.exp (-(Real.log (N : ℝ) + t)) := by
              refine Finset.sum_le_sum fun z hz => ?_
              refine (hord z hz (Real.log (N : ℝ) + t) (by linarith)).trans (Real.exp_le_exp.mpr ?_)
              rw [shiftWeight_eq kind hNpos]
              rcases hkind with rfl | rfl
              · simp
              · have hlt : (z.1.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr z.1.isLt
                have hw0 : 0 < 1 - (z.1.val : ℝ) / (N : ℝ) := by linarith [(div_lt_one hNreal).mpr hlt]
                have hw1 : 1 - (z.1.val : ℝ) / (N : ℝ) ≤ 1 := by linarith [div_nonneg (Nat.cast_nonneg z.1.val) hNreal.le]
                rw [neg_div]
                have : Real.log (N : ℝ) + t ≤ (Real.log (N : ℝ) + t) / (1 - (z.1.val : ℝ) / (N : ℝ)) :=
                  (le_div_iff₀ hw0).mpr (by nlinarith)
                linarith
          _ = ((nonexcReps kind N).card : ℝ) * Real.exp (-(Real.log (N : ℝ) + t)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hsum2 : ∑ z ∈ excShifts kind hNpos, (gaussMeasure N).real
          {ω | ‖ZField μ.energyVar N (modShiftMat kind N (U N) z) ω‖ ^ 2 > Real.log (N : ℝ) + t} ≤
          3 * Real.exp (-(Real.log (N : ℝ) + t) / 2) := by
        calc _ ≤ ∑ _z ∈ excShifts kind hNpos, Real.exp (-(Real.log (N : ℝ) + t) / 2) :=
              Finset.sum_le_sum fun z _ => prob_ZField_sq_gt_le_two hv0 hv1 hNpos kind (hU N) z (by linarith)
          _ = ((excShifts kind hNpos).card : ℝ) * Real.exp (-(Real.log (N : ℝ) + t) / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 3 * Real.exp (-(Real.log (N : ℝ) + t) / 2) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_excShifts_le_three kind hNpos) (Real.exp_pos _).le
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans (add_le_add (hbi1.trans hsum1) (hbi2.trans hsum2)))
    have hint1 : IntegrableOn (fun t : ℝ => ((nonexcReps kind N).card : ℝ) * Real.exp (-(Real.log (N : ℝ) + t)))
        (Set.Ioi 0) volume := by
      have hrew : (fun t : ℝ => ((nonexcReps kind N).card : ℝ) * Real.exp (-(Real.log (N : ℝ) + t))) =
          fun t => (((nonexcReps kind N).card : ℝ) * Real.exp (-Real.log (N : ℝ))) * Real.exp ((-1 : ℝ) * t) :=
        funext fun t => by rw [show -(Real.log (N : ℝ) + t) = -Real.log (N : ℝ) + (-1 : ℝ) * t by ring, Real.exp_add]; ring
      rw [hrew]; exact (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul _
    have hint2 : IntegrableOn (fun t : ℝ => 3 * Real.exp (-(Real.log (N : ℝ) + t) / 2)) (Set.Ioi 0) volume := by
      have hrew : (fun t : ℝ => 3 * Real.exp (-(Real.log (N : ℝ) + t) / 2)) =
          fun t => (3 * Real.exp (-Real.log (N : ℝ) / 2)) * Real.exp (-(1 / 2 : ℝ) * t) :=
        funext fun t => by rw [show -(Real.log (N : ℝ) + t) / 2 = -Real.log (N : ℝ) / 2 + -(1 / 2 : ℝ) * t by ring, Real.exp_add]; ring
      rw [hrew]; exact (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _
    have hYt_int : IntegrableOn (fun t : ℝ => (gaussMeasure N).real {ω | t < Y ω}) (Set.Ioi 0) volume := by
      have hanti : Antitone (fun t : ℝ => (gaussMeasure N).real {ω | t < Y ω}) := fun a b hab =>
        measureReal_mono fun ω hω => lt_of_le_of_lt hab hω
      exact (hint1.add hint2).mono' hanti.measurable.aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact htail_Y t ht)
    calc ∫ t in Set.Ioi (0 : ℝ), (gaussMeasure N).real {ω | t < Y ω}
        ≤ ∫ t in Set.Ioi (0 : ℝ), (((nonexcReps kind N).card : ℝ) * Real.exp (-(Real.log (N : ℝ) + t)) +
            3 * Real.exp (-(Real.log (N : ℝ) + t) / 2)) :=
          setIntegral_mono_on hYt_int (hint1.add hint2) measurableSet_Ioi htail_Y
      _ = ((nonexcReps kind N).card : ℝ) * Real.exp (-Real.log (N : ℝ)) + 6 * Real.exp (-Real.log (N : ℝ) / 2) := by
          have h1 : ∫ t in Set.Ioi (0 : ℝ), ((nonexcReps kind N).card : ℝ) * Real.exp (-(Real.log (N : ℝ) + t)) =
              ((nonexcReps kind N).card : ℝ) * Real.exp (-Real.log (N : ℝ)) := by
            have hrew : (fun t : ℝ => ((nonexcReps kind N).card : ℝ) * Real.exp (-(Real.log (N : ℝ) + t))) =
                fun t => (((nonexcReps kind N).card : ℝ) * Real.exp (-Real.log (N : ℝ))) * Real.exp ((-1 : ℝ) * t) :=
              funext fun t => by rw [show -(Real.log (N : ℝ) + t) = -Real.log (N : ℝ) + (-1 : ℝ) * t by ring, Real.exp_add]; ring
            rw [hrew, integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0]; simp
          have h2 : ∫ t in Set.Ioi (0 : ℝ), 3 * Real.exp (-(Real.log (N : ℝ) + t) / 2) =
              6 * Real.exp (-Real.log (N : ℝ) / 2) := by
            have hrew : (fun t : ℝ => 3 * Real.exp (-(Real.log (N : ℝ) + t) / 2)) =
                fun t => (3 * Real.exp (-Real.log (N : ℝ) / 2)) * Real.exp (-(1 / 2 : ℝ) * t) :=
              funext fun t => by rw [show -(Real.log (N : ℝ) + t) / 2 = -Real.log (N : ℝ) / 2 + -(1 / 2 : ℝ) * t by ring, Real.exp_add]; ring
            rw [hrew, integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0]; norm_num; ring
          rw [integral_add hint1 hint2, h1, h2]
  have hcard_le : ((nonexcReps kind N).card : ℝ) ≤ (N : ℝ) := by
    rcases hkind with rfl | rfl
    · linarith [(card_nonexcReps_periodic (by omega : 2 ≤ N)).2]
    · have hsub : nonexcReps .aperiodicRanging N ⊆ Finset.univ.image (fun k : Fin N => (k, ⟨0, hNpos⟩)) := by
        intro z hz
        have hl0 : z.2.val = 0 := (Finset.mem_filter.mp hz).2.2
        exact Finset.mem_image.mpr ⟨z.1, Finset.mem_univ _, Prod.ext rfl (Fin.ext hl0.symm)⟩
      have hc : (nonexcReps .aperiodicRanging N).card ≤ N :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      exact_mod_cast hc
  have hEY_le7 : ∫ ω, Y ω ∂(gaussMeasure N) ≤ 7 := by
    have h1 : ((nonexcReps kind N).card : ℝ) * Real.exp (-Real.log (N : ℝ)) ≤ 1 := by
      rw [Real.exp_neg, Real.exp_log hNreal, ← div_eq_mul_inv]
      exact (div_le_one hNreal).mpr hcard_le
    have h2 : Real.exp (-Real.log (N : ℝ) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  rw [div_le_iff₀ hL_pos]
  have h7 : (1 + 7 / Real.log (N : ℝ)) * Real.log (N : ℝ) = Real.log (N : ℝ) + 7 := by
    field_simp [hL_pos.ne']
  linarith

private lemma indep_peak_expect_bounds {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {N : ℕ} (hNpos : 0 < N) (kind : SearchKind)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {S : Finset (Fin N × Fin N)} (hS_sub : S ⊆ nonexcReps kind N)
    {c : ℝ} (hc_pos : 0 < c)
    (hw_range : ∀ z ∈ S, c ≤ shiftWeight kind N z ∧ shiftWeight kind N z ≤ 1) :
    let T : GaussOmega N → ℝ := fun ω =>
      S.fold max (0 : ℝ) fun z => ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2
    c * (harmonic S.card : ℝ) ≤ ∫ ω, T ω ∂(gaussMeasure N) ∧
      ∫ ω, T ω ∂(gaussMeasure N) ≤ (harmonic S.card : ℝ) := by
  intro T
  have ⟨hT_cont, hT_int⟩ := continuous_and_integrable_max_Z1 hv0 hv1 hNpos kind hU hS_sub
  have hT_tail_int : IntegrableOn (fun u : ℝ => (gaussMeasure N).real {ω | u < T ω}) (Set.Ioi 0) volume := by
    have hanti : Antitone (fun u : ℝ => (gaussMeasure N).real {ω | u < T ω}) := fun a b hab =>
      measureReal_mono fun ω hω => lt_of_le_of_lt hab hω
    refine ⟨hanti.measurable.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlc := MeasureTheory.lintegral_eq_lintegral_meas_lt (gaussMeasure N)
      (ae_of_all _ fun _ => zero_le_fold_max _ _) hT_cont.measurable.aemeasurable
    have heq : ∫⁻ u in Set.Ioi (0 : ℝ), ‖(gaussMeasure N).real {ω | u < T ω}‖ₑ =
        ∫⁻ u in Set.Ioi (0 : ℝ), (gaussMeasure N) {ω | u < T ω} :=
      lintegral_congr fun u => by rw [Real.eNorm_eq_ofReal measureReal_nonneg]; exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [heq, ← hlc]
    have hrew : (∫⁻ ω, ENNReal.ofReal (T ω) ∂(gaussMeasure N)) = ∫⁻ ω, ‖T ω‖ₑ ∂(gaussMeasure N) :=
      lintegral_congr fun ω => (Real.eNorm_eq_ofReal (zero_le_fold_max _ _)).symm
    rw [hrew]; exact hT_int.2
  rw [expect_eq_integral_tail (fun _ => zero_le_fold_max _ _) hT_int]
  constructor
  · rw [← integral_one_sub_pow_exp_scaled hc_pos S.card]
    have hpt_ge : ∀ u ∈ Set.Ioi (0 : ℝ),
        1 - (1 - Real.exp (-u / c)) ^ S.card ≤ (gaussMeasure N).real {ω | u < T ω} := by
      intro u hu
      have hu0 : 0 ≤ u := le_of_lt (Set.mem_Ioi.mp hu)
      have hc : {ω : GaussOmega N | u < T ω} = {ω | T ω ≤ u}ᶜ := by ext ω; simp
      have hms : MeasurableSet {ω : GaussOmega N | T ω ≤ u} := isClosed_le hT_cont continuous_const |>.measurableSet
      rw [hc, probReal_compl_eq_one_sub hms, prob_max_Z1_le hv0 hv1 hNpos kind hU hS_sub hu0]
      have hprod : ∏ z ∈ S, (1 - Real.exp (-u / shiftWeight kind N z)) ≤ (1 - Real.exp (-u / c)) ^ S.card := by
        rw [← Finset.prod_const]
        refine finset_prod_le_prod' S _ _ (fun z hz => ?_) (fun z hz => ?_)
        · have hw0 : 0 < shiftWeight kind N z := lt_of_lt_of_le hc_pos (hw_range z hz).1
          linarith [Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu0) hw0.le)]
        · have he : Real.exp (-u / c) ≤ Real.exp (-u / shiftWeight kind N z) := by
            refine Real.exp_le_exp.mpr ?_
            rw [neg_div, neg_div]
            linarith [div_le_div_of_nonneg_left hu0 hc_pos (hw_range z hz).1]
          linarith
      linarith
    have hint_lo : IntegrableOn (fun u : ℝ => 1 - (1 - Real.exp (-u / c)) ^ S.card) (Set.Ioi 0) volume := by
      have hdom : IntegrableOn (fun u : ℝ => (S.card : ℝ) * Real.exp (-c⁻¹ * u)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hc_pos)) 0).const_mul _
      have hcont : Continuous (fun u : ℝ => 1 - (1 - Real.exp (-u / c)) ^ S.card) :=
        continuous_const.sub ((continuous_const.sub (Real.continuous_exp.comp (continuous_neg.div_const _))).pow _)
      refine hdom.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have he1 : Real.exp (-u / c) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [Set.mem_Ioi.mp hu]) hc_pos.le)
      have hnn : 0 ≤ 1 - (1 - Real.exp (-u / c)) ^ S.card := by
        linarith [pow_le_one₀ (n := S.card) (by linarith : 0 ≤ 1 - Real.exp (-u / c)) (by linarith [Real.exp_pos (-u / c)])]
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, show -c⁻¹ * u = -u / c by ring]
      have hbern : 1 - (S.card : ℝ) * Real.exp (-u / c) ≤ (1 - Real.exp (-u / c)) ^ S.card := by
        simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -Real.exp (-u / c)) (by linarith) S.card
      linarith
    exact setIntegral_mono_on hint_lo hT_tail_int measurableSet_Ioi hpt_ge
  · rw [← integral_one_sub_pow_exp S.card]
    have hpt_le : ∀ u ∈ Set.Ioi (0 : ℝ),
        (gaussMeasure N).real {ω | u < T ω} ≤ 1 - (1 - Real.exp (-u)) ^ S.card := by
      intro u hu
      have hu0 : 0 ≤ u := le_of_lt (Set.mem_Ioi.mp hu)
      have hc : {ω : GaussOmega N | u < T ω} = {ω | T ω ≤ u}ᶜ := by ext ω; simp
      have hms : MeasurableSet {ω : GaussOmega N | T ω ≤ u} := isClosed_le hT_cont continuous_const |>.measurableSet
      rw [hc, probReal_compl_eq_one_sub hms, prob_max_Z1_le hv0 hv1 hNpos kind hU hS_sub hu0]
      have hprod : (1 - Real.exp (-u)) ^ S.card ≤ ∏ z ∈ S, (1 - Real.exp (-u / shiftWeight kind N z)) := by
        rw [← Finset.prod_const]
        refine finset_prod_le_prod' S _ _ (fun _ _ => by linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]) fun z hz => ?_
        have ⟨hwl, hwu⟩ := hw_range z hz
        have he : Real.exp (-u / shiftWeight kind N z) ≤ Real.exp (-u) := by
          refine Real.exp_le_exp.mpr ?_
          rw [neg_div]
          have : u ≤ u / shiftWeight kind N z := (le_div_iff₀ (lt_of_lt_of_le hc_pos hwl)).mpr (by nlinarith)
          linarith
        linarith
      linarith
    have hint_hi : IntegrableOn (fun u : ℝ => 1 - (1 - Real.exp (-u)) ^ S.card) (Set.Ioi 0) volume := by
      have hdom : IntegrableOn (fun u : ℝ => (S.card : ℝ) * Real.exp ((-1 : ℝ) * u)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul _
      have hcont : Continuous (fun u : ℝ => 1 - (1 - Real.exp (-u)) ^ S.card) :=
        continuous_const.sub ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow _)
      refine hdom.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])
      have hnn : 0 ≤ 1 - (1 - Real.exp (-u)) ^ S.card := by
        linarith [pow_le_one₀ (n := S.card) (by linarith : 0 ≤ 1 - Real.exp (-u)) (by linarith [Real.exp_pos (-u)])]
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, neg_one_mul]
      have hbern : 1 - (S.card : ℝ) * Real.exp (-u) ≤ (1 - Real.exp (-u)) ^ S.card := by
        simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -Real.exp (-u)) (by linarith) S.card
      linarith
    exact setIntegral_mono_on hT_tail_int hint_hi measurableSet_Ioi hpt_le

private lemma sublinear_cap_lower (μ : SymbolLaw) (kind : SearchKind)
    (hkind : kind = .periodicRanging ∨ kind = .aperiodicRanging)
    (γ : ℕ → ℝ) (U : ∀ N, Matrix (Fin N) (Fin N) ℂ)
    (hfeas : ∀ N, IsFeasibleBasis μ N (γ N) (U N))
    (hγ : Tendsto (fun N : ℕ => γ N / (N : ℝ)) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
      1 - ε ≤ (∫ ω, gaussPeakSq kind μ.energyVar N (U N) ω ∂(gaussMeasure N)) / Real.log (N : ℝ) := by
  have hv0 : 0 ≤ μ.energyVar := μ.energyVar_nonneg
  have hv1 : μ.energyVar ≤ 1 := μ.energyVar_le_one
  have hU : ∀ N, U N ∈ Matrix.unitaryGroup (Fin N) ℂ := fun N => (hfeas N).1
  let η : ℕ → ℝ := fun N => Real.sqrt (2 * max (γ N) 0 / (N : ℝ))
  let q : ℕ → ℝ := fun N => max ((η N) ^ (1 / 3 : ℝ)) (1 / Real.log (N : ℝ))
  have hη_0 : Tendsto η atTop (𝓝 0) := by
    have hmax0 : Tendsto (fun N : ℕ => 2 * max (γ N) 0 / (N : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => 2 * max (γ N / (N : ℝ)) 0) atTop (𝓝 0) := by
        have h0 := (hγ.max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul 2
        simpa using h0
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      by_cases h0 : 0 ≤ γ N
      · rw [max_eq_left h0, max_eq_left (div_nonneg h0 hNpos.le)]; ring
      · push Not at h0
        rw [max_eq_right h0.le, max_eq_right (div_nonpos_of_nonpos_of_nonneg h0.le hNpos.le)]; ring
    have h2 : Tendsto (fun N : ℕ => Real.sqrt (2 * max (γ N) 0 / (N : ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hmax0
    simpa [η, Real.sqrt_zero] using h2
  have hq_0 : Tendsto q atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (η N) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
      have hcont : ContinuousAt (fun x : ℝ => x ^ (1 / 3 : ℝ)) 0 :=
        Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))
      have hcomp := hcont.tendsto.comp hη_0
      rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at hcomp
      exact hcomp
    have h2 : Tendsto (fun N : ℕ => 1 / Real.log (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h12 := h1.max h2
    simpa [q] using h12
  intro ε hε
  have hloglog_0 : Tendsto (fun N : ℕ => Real.log (2 * Real.log (N : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => Real.log (2 * y) / y) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
        simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
      have h2 := (h0.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_mul 2
      simp only [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
      dsimp [Function.comp_def]; field_simp [hy.ne']
    exact h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlb_tendsto : Tendsto (fun N : ℕ =>
      (1 - q N) * (1 - Real.log (2 * Real.log (N : ℝ)) / Real.log (N : ℝ)) -
        (2 * Real.sqrt (8 * q N * 4) + 4 * q N * 4)) atTop (𝓝 1) := by
    have hsq : Tendsto (fun N : ℕ => Real.sqrt (8 * q N * 4)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => 8 * q N * 4) atTop (𝓝 0) := by
        have h0 := (hq_0.const_mul 8).mul_const 4
        simpa [mul_assoc] using h0
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h2
      exact h2
    have h3 : Tendsto (fun N : ℕ => 2 * Real.sqrt (8 * q N * 4) + 4 * q N * 4) atTop (𝓝 0) := by
      have ha : Tendsto (fun N : ℕ => 2 * Real.sqrt (8 * q N * 4)) atTop (𝓝 0) := by
        simpa using hsq.const_mul 2
      have hb : Tendsto (fun N : ℕ => 4 * q N * 4) atTop (𝓝 0) := by
        have h0 := (hq_0.const_mul 4).mul_const 4
        simpa [mul_assoc] using h0
      simpa using ha.add hb
    have h12 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_0).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hloglog_0)
    simpa using h12.sub h3
  have hN_div_log : Tendsto (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ)) atTop atTop := by
    have h0 : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
        simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
      exact h1.comp tendsto_natCast_atTop_atTop
    have hpos : ∀ᶠ N : ℕ in atTop, 0 < Real.log (N : ℝ) / (N : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with N hN
      exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N))) (Nat.cast_pos.mpr (by omega))
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 hpos)
    exact hinv.congr fun N => by dsimp only [Function.comp_def, Pi.inv_apply]; rw [inv_div]
  filter_upwards [Filter.eventually_ge_atTop (20 : ℕ),
    hq_0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hN_div_log.eventually_ge_atTop (16 : ℝ),
    hlb_tendsto.eventually (Ioi_mem_nhds (by linarith : 1 - ε < 1))] with N hN20 hq_lt hNdiv hlb_gt
  have hNpos : 0 < N := by omega
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hL_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have hN20r : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20
    have := Real.exp_one_lt_d9
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ (N : ℝ))
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  have hq_ge_inv : 1 / Real.log (N : ℝ) ≤ q N := le_max_right _ _
  have hq_pos : 0 < q N := lt_of_lt_of_le (by positivity) hq_ge_inv
  have hqN_ge : 16 ≤ q N * (N : ℝ) := by
    calc (16 : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) := hNdiv
      _ = (1 / Real.log (N : ℝ)) * (N : ℝ) := by ring
      _ ≤ q N * (N : ℝ) := mul_le_mul_of_nonneg_right hq_ge_inv hNreal.le
  let kmax : ℕ := Nat.floor (q N * (N : ℝ))
  let allSmall : Finset (Fin N × Fin N) := (nonexcReps kind N).filter fun z => z.1.val ≤ kmax
  let S : Finset (Fin N × Fin N) := allSmall.filter fun z => diagEnergy kind N (U N) z ≤ q N
  have hS_sub : S ⊆ nonexcReps kind N := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hkmax_lt : 2 * kmax < N := by
    have h1 : (kmax : ℝ) ≤ q N * (N : ℝ) := Nat.floor_le (by positivity)
    have h2 : (2 * kmax : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast h2
  have hallSmall_card : allSmall.card = kmax := by
    have heq : allSmall = (Finset.Icc 1 kmax).attach.image
        (fun k => (⟨k.1, lt_of_le_of_lt (Finset.mem_Icc.mp k.2).2 (by omega)⟩, ⟨0, hNpos⟩)) := by
      ext ⟨k, l⟩
      simp only [allSmall, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc]
      constructor
      · intro ⟨hrep, hkle⟩
        have hmemS : (k, l) ∈ searchShifts kind N := by
          rcases hkind with rfl | rfl
          · exact (Finset.mem_filter.mp hrep).1
          · exact hrep
        have ⟨hk0, hl0⟩ : k.val ≠ 0 ∧ l.val = 0 := by
          rcases hkind with rfl | rfl <;> exact (Finset.mem_filter.mp hmemS).2
        exact ⟨k.val, ⟨by omega, hkle⟩, Prod.ext (Fin.ext rfl) (Fin.ext hl0.symm)⟩
      · rintro ⟨m, ⟨hm1, hm2⟩, hmk⟩
        have hk : k.val = m := congrArg (fun p => p.1.val) hmk.symm
        have hl : l.val = 0 := congrArg (fun p => p.2.val) hmk.symm
        refine ⟨?_, by omega⟩
        rcases hkind with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hl⟩, by dsimp only; omega⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hl⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by simpa using congrArg (fun p => p.1.val) h)),
        Finset.card_attach, Nat.card_Icc]
    omega
  have hbad_card : ((allSmall \ S).card : ℝ) ≤ (q N) ^ 2 * (N : ℝ) := by
    have hsum_le : ∑ z ∈ allSmall \ S, diagEnergy kind N (U N) z ≤ Real.sqrt (2 * (N : ℝ) * γ N) := by
      have hsub_s : allSmall \ S ⊆ searchShifts kind N := fun z hz => by
        have hrep := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).1
        rcases hkind with rfl | rfl
        · exact (Finset.mem_filter.mp hrep).1
        · exact hrep
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_s fun _ _ _ => by unfold diagEnergy; positivity).trans
        (sum_diagEnergy_ranging_le hNpos (hfeas N) kind hkind)
    have hmarkov : ((allSmall \ S).card : ℝ) * q N ≤ Real.sqrt (2 * (N : ℝ) * γ N) := by
      calc ((allSmall \ S).card : ℝ) * q N
          = ∑ _z ∈ allSmall \ S, q N := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ allSmall \ S, diagEnergy kind N (U N) z := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hnot : ¬ diagEnergy kind N (U N) z ≤ q N := fun hle =>
              (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1, hle⟩)
            linarith
        _ ≤ Real.sqrt (2 * (N : ℝ) * γ N) := hsum_le
    have hη_eq : Real.sqrt (2 * (N : ℝ) * γ N) ≤ η N * (N : ℝ) := by
      have h1 : 2 * (N : ℝ) * γ N ≤ (2 * max (γ N) 0 / (N : ℝ)) * (N : ℝ) ^ 2 := by
        have hle : γ N ≤ max (γ N) 0 := le_max_left _ _
        have heq : (2 * max (γ N) 0 / (N : ℝ)) * (N : ℝ) ^ 2 = 2 * (N : ℝ) * max (γ N) 0 := by
          field_simp [hNreal.ne']
        rw [heq]; nlinarith
      calc Real.sqrt (2 * (N : ℝ) * γ N)
          ≤ Real.sqrt ((2 * max (γ N) 0 / (N : ℝ)) * (N : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
        _ = η N * Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_mul (by positivity) _
        _ = η N * (N : ℝ) := by rw [Real.sqrt_sq hNreal.le]
    have hη_le_q3 : η N ≤ (q N) ^ 3 := by
      have h1 : (η N) ^ (1 / 3 : ℝ) ≤ q N := le_max_left _ _
      have hη_nn : 0 ≤ η N := Real.sqrt_nonneg _
      calc η N = ((η N) ^ (1 / 3 : ℝ)) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hη_nn]; norm_num
        _ ≤ (q N) ^ 3 := pow_le_pow_left₀ (Real.rpow_nonneg hη_nn _) h1 3
    nlinarith [hmarkov, hη_eq, hη_le_q3]
  have hm_ge : (N : ℝ) / (2 * Real.log (N : ℝ)) ≤ (S.card : ℝ) := by
    have hsplit_c : S.card + (allSmall \ S).card = allSmall.card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun z => diagEnergy kind N (U N) z ≤ q N) allSmall)
      change (allSmall \ S).card + S.card = allSmall.card at h
      omega
    have hkmax_ge : q N * (N : ℝ) - 1 ≤ (kmax : ℝ) := le_of_lt (Nat.sub_one_lt_floor _)
    have hS_ge : (1 / 2) * (q N * (N : ℝ)) ≤ (S.card : ℝ) := by
      have hcast : (S.card : ℝ) + ((allSmall \ S).card : ℝ) = (kmax : ℝ) := by
        rw [← hallSmall_card]; exact_mod_cast hsplit_c
      nlinarith
    calc (N : ℝ) / (2 * Real.log (N : ℝ))
        = (1 / 2) * ((1 / Real.log (N : ℝ)) * (N : ℝ)) := by ring
      _ ≤ (1 / 2) * (q N * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq_ge_inv hNreal.le) (by norm_num)
      _ ≤ (S.card : ℝ) := hS_ge
  have hm_ge1 : 1 ≤ S.card := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) / (2 * Real.log (N : ℝ)) := by
      have : (N : ℝ) / (2 * Real.log (N : ℝ)) = ((N : ℝ) / Real.log (N : ℝ)) / 2 := by ring
      linarith
    exact_mod_cast (h1.trans hm_ge)
  let T : GaussOmega N → ℝ := fun ω =>
    S.fold max (0 : ℝ) fun z => ‖Z1Field μ.energyVar N (modShiftMat kind N (U N) z) ω‖ ^ 2
  let T' : GaussOmega N → ℝ := fun ω =>
    S.fold max (0 : ℝ) fun z => ‖ZField μ.energyVar N (modShiftMat kind N (U N) z) ω‖ ^ 2
  have ⟨_, hT_int⟩ := continuous_and_integrable_max_Z1 hv0 hv1 hNpos kind (hU N) hS_sub
  have hw_range : ∀ z ∈ S, 1 - q N ≤ shiftWeight kind N z ∧ shiftWeight kind N z ≤ 1 := fun z hz => by
    rw [shiftWeight_eq kind hNpos]
    rcases hkind with rfl | rfl
    · exact ⟨by linarith, le_refl 1⟩
    · have hkle : z.1.val ≤ kmax := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
      have h1 : (z.1.val : ℝ) ≤ q N * (N : ℝ) :=
        le_trans (by exact_mod_cast hkle) (Nat.floor_le (by positivity))
      have h2 : (z.1.val : ℝ) / (N : ℝ) ≤ q N := (div_le_iff₀ hNreal).mpr h1
      have h3 : 0 ≤ (z.1.val : ℝ) / (N : ℝ) := by positivity
      exact ⟨by linarith, by linarith⟩
  have ⟨hET_ge, hET_le_harm⟩ := indep_peak_expect_bounds hv0 hv1 hNpos kind (hU N) hS_sub (by linarith) hw_range
  have hET_le : ∫ ω, T ω ∂(gaussMeasure N) ≤ 2 * Real.log (N : ℝ) := by
    have hScard_le : (S.card : ℝ) ≤ (N : ℝ) := by
      have h1 : S.card ≤ allSmall.card := Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : kmax ≤ N := by omega
      exact_mod_cast (h1.trans (hallSmall_card.le.trans h2))
    calc ∫ ω, T ω ∂(gaussMeasure N)
        ≤ (harmonic S.card : ℝ) := hET_le_harm
      _ ≤ Real.log (S.card : ℝ) + 1 := harmonic_le_log_add_one S.card hm_ge1
      _ ≤ Real.log (N : ℝ) + 1 := add_le_add (Real.log_le_log (by exact_mod_cast hm_ge1) hScard_le) (le_refl 1)
      _ ≤ 2 * Real.log (N : ℝ) := by linarith
  have ⟨hD_int, hED_le⟩ := expect_max_RField_sq_le hv0 hv1 hNpos kind (U N) (G := S) hq_pos
    (fun z hz => (Finset.mem_filter.mp hz).2)
  have hlog4 : Real.log (4 * (N : ℝ) ^ 2 + 1) + 1 ≤ 4 * Real.log (N : ℝ) := by
    have hN20r : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20
    have hle : 4 * (N : ℝ) ^ 2 + 1 ≤ (N : ℝ) ^ 3 := by nlinarith
    have hl : Real.log (4 * (N : ℝ) ^ 2 + 1) ≤ 3 * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hle
      rw [Real.log_pow] at h1; push_cast at h1; exact h1
    linarith
  have hED_le' : ∫ ω, (S.fold max (0 : ℝ) fun z => ‖RField μ.energyVar N (modShiftMat kind N (U N) z) ω‖ ^ 2)
      ∂(gaussMeasure N) ≤ 4 * q N * (4 * Real.log (N : ℝ)) :=
    hED_le.trans (mul_le_mul_of_nonneg_left hlog4 (by positivity))
  have hMZ_int := integrable_gaussPeakSq hv0 hv1 hNpos kind (hU N)
  have hT'_le_MZ : ∀ ω, T' ω ≤ gaussPeakSq kind μ.energyVar N (U N) ω := fun ω =>
    (Finset.fold_max_le _).mpr ⟨zero_le_fold_max _ _, fun z hz => by
      have hrep := hS_sub hz
      rcases hkind with rfl | rfl
      · exact le_fold_max_of_mem (Finset.mem_filter.mp hrep).1 _
      · exact le_fold_max_of_mem hrep _⟩
  have hT'_int : Integrable T' (gaussMeasure N) :=
    hMZ_int.mono' (by
      have hterm : ∀ z : Fin N × Fin N, Continuous (fun ω : GaussOmega N =>
          ‖ZField μ.energyVar N (modShiftMat kind N (U N) z) ω‖ ^ 2) := fun z => by
        have hre : Continuous (fun ω : GaussOmega N => (ZField μ.energyVar N (modShiftMat kind N (U N) z) ω).re) := by
          simp_rw [ZField_re_eq_sum]
          have : ∀ s : Finset (GaussIdx N), Continuous (fun ω : GaussOmega N =>
              ∑ idx ∈ s, coeffZRe μ.energyVar N (modShiftMat kind N (U N) z) idx * ω idx) := by
            intro s; induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]; exact (continuous_const.mul (continuous_apply a)).add ih
          exact this Finset.univ
        have him : Continuous (fun ω : GaussOmega N => (ZField μ.energyVar N (modShiftMat kind N (U N) z) ω).im) := by
          simp_rw [ZField_im_eq_sum]
          have : ∀ s : Finset (GaussIdx N), Continuous (fun ω : GaussOmega N =>
              ∑ idx ∈ s, coeffZIm μ.energyVar N (modShiftMat kind N (U N) z) idx * ω idx) := by
            intro s; induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]; exact (continuous_const.mul (continuous_apply a)).add ih
          exact this Finset.univ
        have hsq : (fun ω : GaussOmega N => ‖ZField μ.energyVar N (modShiftMat kind N (U N) z) ω‖ ^ 2) =
            fun ω => (ZField μ.energyVar N (modShiftMat kind N (U N) z) ω).re ^ 2 +
              (ZField μ.energyVar N (modShiftMat kind N (U N) z) ω).im ^ 2 := funext fun ω => by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [hsq]; exact (hre.pow 2).add (him.pow 2)
      have : ∀ t : Finset (Fin N × Fin N), Continuous (fun ω : GaussOmega N =>
          t.fold max (0 : ℝ) fun z => ‖ZField μ.energyVar N (modShiftMat kind N (U N) z) ω‖ ^ 2) := by
        intro t; induction t using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          have heq : (fun ω : GaussOmega N => (insert a s).fold max (0 : ℝ) fun z =>
              ‖ZField μ.energyVar N (modShiftMat kind N (U N) z) ω‖ ^ 2) =
              fun ω => max (‖ZField μ.energyVar N (modShiftMat kind N (U N) a) ω‖ ^ 2)
                (s.fold max (0 : ℝ) fun z => ‖ZField μ.energyVar N (modShiftMat kind N (U N) z) ω‖ ^ 2) :=
            funext fun ω => Finset.fold_insert ha
          rw [heq]; exact (hterm a).max ih
      exact (this S).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_fold_max _ _)]; exact hT'_le_MZ ω)
  have hfg : ∀ ω z, Z1Field μ.energyVar N (modShiftMat kind N (U N) z) ω +
      (-RField μ.energyVar N (modShiftMat kind N (U N) z) ω) =
      ZField μ.energyVar N (modShiftMat kind N (U N) z) ω := fun ω z => by unfold Z1Field; ring
  have hdiff := expect_abs_peak_diff_le (gaussMeasure N) S
    (fun ω z => Z1Field μ.energyVar N (modShiftMat kind N (U N) z) ω)
    (fun ω z => -RField μ.energyVar N (modShiftMat kind N (U N) z) ω)
    hT_int (by simpa only [hfg] using hT'_int) (by simpa only [norm_neg] using hD_int)
  simp only [hfg, norm_neg] at hdiff
  have hdiff_le : ∫ ω, |T' ω - T ω| ∂(gaussMeasure N) ≤
      (2 * Real.sqrt (8 * q N * 4) + 4 * q N * 4) * Real.log (N : ℝ) := by
    have hED_nn : 0 ≤ ∫ ω, (S.fold max (0 : ℝ) fun z => ‖RField μ.energyVar N (modShiftMat kind N (U N) z) ω‖ ^ 2)
        ∂(gaussMeasure N) := integral_nonneg fun _ => zero_le_fold_max _ _
    have hmul := mul_le_mul hET_le hED_le' hED_nn (by positivity)
    have hsqrt : Real.sqrt ((2 * Real.log (N : ℝ)) * (4 * q N * (4 * Real.log (N : ℝ)))) =
        Real.sqrt (8 * q N * 4) * Real.log (N : ℝ) := by
      rw [show (2 * Real.log (N : ℝ)) * (4 * q N * (4 * Real.log (N : ℝ))) =
          (8 * q N * 4) * (Real.log (N : ℝ)) ^ 2 by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hL_pos.le]
    have hsq_le := (Real.sqrt_le_sqrt hmul).trans_eq hsqrt
    linarith
  have hET'_ge : (∫ ω, T ω ∂(gaussMeasure N)) - ∫ ω, |T' ω - T ω| ∂(gaussMeasure N) ≤
      ∫ ω, gaussPeakSq kind μ.energyVar N (U N) ω ∂(gaussMeasure N) := by
    have h1 : ∫ ω, T' ω ∂(gaussMeasure N) ≤ ∫ ω, gaussPeakSq kind μ.energyVar N (U N) ω ∂(gaussMeasure N) :=
      integral_mono hT'_int hMZ_int hT'_le_MZ
    have h2 : (∫ ω, T ω ∂(gaussMeasure N)) - (∫ ω, T' ω ∂(gaussMeasure N)) ≤
        ∫ ω, |T' ω - T ω| ∂(gaussMeasure N) := by
      rw [← integral_sub hT_int hT'_int]
      exact integral_mono (hT_int.sub hT'_int) (hT'_int.sub hT_int).abs fun ω => by
        rw [abs_sub_comm]; exact le_abs_self _
    linarith
  have hlogm_ge : Real.log (N : ℝ) * (1 - Real.log (2 * Real.log (N : ℝ)) / Real.log (N : ℝ)) ≤
      Real.log (S.card : ℝ) := by
    have h1 := Real.log_le_log (by positivity : 0 < (N : ℝ) / (2 * Real.log (N : ℝ))) hm_ge
    rw [Real.log_div hNreal.ne' (by positivity)] at h1
    have h2 : Real.log (N : ℝ) * (1 - Real.log (2 * Real.log (N : ℝ)) / Real.log (N : ℝ)) =
        Real.log (N : ℝ) - Real.log (2 * Real.log (N : ℝ)) := by field_simp [hL_pos.ne']
    linarith
  have hET_ge_log : (1 - q N) * (Real.log (N : ℝ) * (1 - Real.log (2 * Real.log (N : ℝ)) / Real.log (N : ℝ))) ≤
      ∫ ω, T ω ∂(gaussMeasure N) :=
    (mul_le_mul_of_nonneg_left (hlogm_ge.trans (log_le_harmonic S.card hm_ge1)) (by linarith)).trans hET_ge
  rw [le_div_iff₀ hL_pos]
  have hcomb : ((1 - q N) * (1 - Real.log (2 * Real.log (N : ℝ)) / Real.log (N : ℝ)) -
      (2 * Real.sqrt (8 * q N * 4) + 4 * q N * 4)) * Real.log (N : ℝ) ≤
      ∫ ω, gaussPeakSq kind μ.energyVar N (U N) ω ∂(gaussMeasure N) := by
    linarith
  have hgt_mul : (1 - ε) * Real.log (N : ℝ) ≤
      ((1 - q N) * (1 - Real.log (2 * Real.log (N : ℝ)) / Real.log (N : ℝ)) -
        (2 * Real.sqrt (8 * q N * 4) + 4 * q N * 4)) * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right (le_of_lt hlb_gt) hL_pos.le
  exact hgt_mul.trans hcomb

/-- Sublinear-cap theorem (last sentence of Theorem 1):
In either ranging search, `γ_N = o(N)` suffices for `E M / log N → 1`. -/
lemma theorem1_sublinear_cap (μ : SymbolLaw) (kind : SearchKind)
    (hkind : kind = .periodicRanging ∨ kind = .aperiodicRanging)
    (γ : ℕ → ℝ) (U : ∀ N, Matrix (Fin N) (Fin N) ℂ)
    (hfeas : ∀ N, IsFeasibleBasis μ N (γ N) (U N))
    (hγ : Tendsto (fun N : ℕ => γ N / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ =>
      (∫ s, normPeakSq kind N (U N) s ∂(μ.payloadMeasure N)) / Real.log (N : ℝ))
      atTop (𝓝 1) := by
  have hU : ∀ N, U N ∈ Matrix.unitaryGroup (Fin N) ℂ := fun N => (hfeas N).1
  have hgauss_lim : Tendsto (fun N : ℕ =>
      (∫ ω, gaussPeakSq kind μ.energyVar N (U N) ω ∂(gaussMeasure N)) / Real.log (N : ℝ))
      atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h7div : Tendsto (fun N : ℕ => 7 / Real.log (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hall := (sublinear_cap_upper μ kind hkind U hU).and
      ((h7div.eventually (Iio_mem_nhds hε)).and (sublinear_cap_lower μ kind hkind γ U hfeas hγ (ε / 2) (by positivity)))
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hall
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨hup, h7lt, hlo⟩ := hN₀ N hN
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hdiff_0 : Tendsto (fun N : ℕ =>
      ((∫ s, normPeakSq kind N (U N) s ∂(μ.payloadMeasure N)) -
        (∫ ω, gaussPeakSq kind μ.energyVar N (U N) ω ∂(gaussMeasure N))) / Real.log (N : ℝ))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := (lemma1_compare μ).1 ε hε
    refine ⟨max N₁ 10, fun N hN => ?_⟩
    have hN10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hN)
    have hL_ge1 : 1 ≤ Real.log (N : ℝ) := by
      have := Real.exp_one_lt_d9
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ (N : ℝ))
    have h1 := hN₁ N (le_trans (le_max_left _ _) hN) kind (U N) (hU N)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by linarith : 0 < Real.log (N : ℝ))]
    exact (div_le_self (abs_nonneg _) hL_ge1).trans_lt h1
  have hadd := hgauss_lim.add hdiff_0
  simp only [add_zero] at hadd
  exact hadd.congr fun N => by ring

/-! ### 3. Theorem 1 (Main Statement) -/

/-- **Theorem 1** (`thm:main` in the manuscript):
1. For each search in Table 1 under the indicated cap condition (`TableCapCondition`), along every
   sequence of feasible bases `U_N`:
   - `P(M - b_N ≤ x) → exp(-exp(-x))` for all `x ∈ ℝ`,
   - `E M = b_N + γ_E + o(1)`.
2. In either ranging search, the weaker sublinear cap `γ_N = o(N)` suffices for `E M / log N → 1`. -/
theorem theorem1_main (μ : SymbolLaw) :
    -- Part (a): Table 1 Gumbel limit and mean asymptotics
    (∀ (kind : SearchKind) (γ : ℕ → ℝ) (U : ∀ N, Matrix (Fin N) (Fin N) ℂ),
      TableCapCondition kind μ γ U →
      (∀ x : ℝ, Tendsto (fun N =>
        (μ.payloadMeasure N).real {s | normPeakSq kind N (U N) s - centering kind N ≤ x})
        atTop (𝓝 (Real.exp (-Real.exp (-x))))) ∧
      Tendsto (fun N =>
        (∫ s, normPeakSq kind N (U N) s ∂(μ.payloadMeasure N)) - centering kind N)
        atTop (𝓝 Real.eulerMascheroniConstant)) ∧
    -- Part (b): Sublinear caps γ_N = o(N) in either ranging search give E M ~ log N
    (∀ (kind : SearchKind), (kind = .periodicRanging ∨ kind = .aperiodicRanging) →
      ∀ (γ : ℕ → ℝ) (U : ∀ N, Matrix (Fin N) (Fin N) ℂ),
        (∀ N, IsFeasibleBasis μ N (γ N) (U N)) →
        Tendsto (fun N : ℕ => γ N / (N : ℝ)) atTop (𝓝 0) →
        Tendsto (fun N : ℕ =>
          (∫ s, normPeakSq kind N (U N) s ∂(μ.payloadMeasure N)) / Real.log (N : ℝ))
          atTop (𝓝 1)) := by
  refine ⟨fun kind γ U hcap => ?_, fun kind hkind γ U hfeas hγ =>
    theorem1_sublinear_cap μ kind hkind γ U hfeas hγ⟩
  have hD := tableCap_implies_diagEnergy_tendsto kind μ γ U hcap
  have ⟨hZ_cdf, hZ_mean⟩ := gaussPeakSq_gumbel_and_mean kind μ.energyVar_nonneg μ.energyVar_le_one U hcap.1 hD
  have ⟨hL1_mean, hL1_cdf⟩ := lemma1_compare μ
  constructor
  · exact hL1_cdf kind U hcap.1 (centering kind) (centering_eq_O_log kind)
      (fun x => Real.exp (-Real.exp (-x)))
      (Real.continuous_exp.comp (Real.continuous_exp.comp continuous_neg).neg) hZ_cdf
  · have hdiff_0 : Tendsto (fun N =>
        (∫ s, normPeakSq kind N (U N) s ∂(μ.payloadMeasure N)) -
          (∫ ω, gaussPeakSq kind μ.energyVar N (U N) ω ∂(gaussMeasure N))) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hL1_mean ε hε
      refine ⟨N₀, fun N hN => ?_⟩
      rw [Real.dist_eq, sub_zero]
      exact hN₀ N hN kind (U N) (hcap.1 N)
    have hadd := hZ_mean.add hdiff_0
    simp only [add_zero] at hadd
    exact hadd.congr fun N => by ring

end InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling
