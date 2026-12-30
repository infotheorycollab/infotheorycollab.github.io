import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Resample
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Lemma 2: the null false-selection budget of the actual screening stage. -/

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped ENNReal Topology

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

variable {n p : ℕ}

theorem mem_screeningStep {X : Matrix (Fin n) (Fin p) ℝ} {y : Obs n} {t : ℝ}
    {allowed A : Finset (Fin p)} {j : Fin p} :
    j ∈ screeningStep X y t allowed A ↔ j ∈ A ∨ (screeningResidual X y A ≠ 0 ∧ j ∈ allowed ∧
      j ∉ A ∧ t * ‖screeningResidual X y A‖ ≤ columnScore X (screeningResidual X y A) j) := by
  classical
  unfold screeningStep
  dsimp only
  split_ifs with h
  · simp [h]
  · simp [h, and_assoc]

/-! ### The leave-one-out run does not see column `j` -/

theorem replaceColumn_of_ne {j m : Fin p} (h : m ≠ j) (X : Matrix (Fin n) (Fin p) ℝ)
    (x : Fin n → ℝ) (i : Fin n) : replaceColumn j X x i m = X i m := Function.update_of_ne h _ _

theorem mulVec_replaceColumn {j : Fin p} {v : Fin p → ℝ} (hv : v j = 0)
    (X : Matrix (Fin n) (Fin p) ℝ) (x : Fin n → ℝ) :
    (replaceColumn j X x).mulVec v = X.mulVec v := by
  funext i
  unfold Matrix.mulVec dotProduct
  refine sum_congr rfl fun m _ => ?_
  by_cases h : m = j
  · subst h; rw [hv, mul_zero, mul_zero]
  · dsimp only; rw [replaceColumn_of_ne h]

theorem columnScore_replaceColumn {j m : Fin p} (h : m ≠ j) (X : Matrix (Fin n) (Fin p) ℝ)
    (x : Fin n → ℝ) (r : Obs n) : columnScore (replaceColumn j X x) r m = columnScore X r m := by
  unfold columnScore
  exact sum_congr rfl fun i _ => by rw [replaceColumn_of_ne h]

theorem screeningResidual_replaceColumn {j : Fin p} {A : Finset (Fin p)} (h : j ∉ A)
    (X : Matrix (Fin n) (Fin p) ℝ) (x : Fin n → ℝ) (y : Obs n) :
    screeningResidual (replaceColumn j X x) y A = screeningResidual X y A := by
  unfold screeningResidual
  rw [mulVec_replaceColumn (by simp [regressionIndicator, h])]

theorem screeningActive_subset (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (t : ℝ)
    (allowed : Finset (Fin p)) (r : ℕ) : screeningActive X y t allowed r ⊆ allowed := by
  induction r with
  | zero => simp [screeningActive]
  | succ r ih =>
    intro j hj
    rcases mem_screeningStep.mp hj with h | h
    · exact ih h
    · exact h.2.1

theorem screeningActive_replaceColumn (j : Fin p) (X : Matrix (Fin n) (Fin p) ℝ) (x : Fin n → ℝ)
    (y : Obs n) (t : ℝ) (r : ℕ) :
    screeningActive (replaceColumn j X x) y t (univ.erase j) r =
      screeningActive X y t (univ.erase j) r := by
  classical
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [screeningActive]
    rw [ih]
    set A := screeningActive X y t (univ.erase j) r with hA
    have hj : j ∉ A := fun h => by simpa using screeningActive_subset X y t _ r h
    ext m
    rw [mem_screeningStep, mem_screeningStep, screeningResidual_replaceColumn hj]
    by_cases hm : m = j
    · subst hm; simp
    · rw [columnScore_replaceColumn hm]

theorem observation_replaceColumn {j : Fin p} {S : Finset (Fin p)} (h : j ∉ S)
    (X : Matrix (Fin n) (Fin p) ℝ) (x : Fin n → ℝ) (z : Obs n) :
    observation S (replaceColumn j X x, z) = observation S (X, z) := by
  unfold observation designApply
  rw [mulVec_replaceColumn (by simp [regressionIndicator, h])]

/-! ### Measurability of the finite-valued trajectory -/

theorem measurable_select {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable ι]
    (T : α → ι) (hT : ∀ a, MeasurableSet {x | T x = a}) (g : ι → α → β) (hg : ∀ a, Measurable (g a)) :
    Measurable (fun x => g (T x) x) := by
  intro s hs
  have he : (fun x => g (T x) x) ⁻¹' s = ⋃ a, {x | T x = a} ∩ g a ⁻¹' s := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion fun a => (hT a).inter (hg a hs)

theorem measurable_designApply (v : Fin p → ℝ) :
    Measurable (fun X : Matrix (Fin n) (Fin p) ℝ => designApply X v) := by
  have h : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → Obs n) := by fun_prop
  exact h.comp (measurable_mulVec v)

theorem measurable_observation (S : Finset (Fin p)) :
    Measurable (fun ω : Sample n p => observation S ω) :=
  ((measurable_designApply _).comp measurable_fst).add measurable_snd

theorem screeningResidual_eq (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (A : Finset (Fin p)) :
    screeningResidual X y A = y - designApply X (regressionIndicator A) := rfl

theorem measurable_screeningResidual (S A : Finset (Fin p)) :
    Measurable (fun ω : Sample n p => screeningResidual ω.1 (observation S ω) A) :=
  (measurable_observation S).sub ((measurable_designApply _).comp measurable_fst)

theorem measurable_score_of {f : Sample n p → Obs n} (hf : Measurable f) (j : Fin p) :
    Measurable (fun ω : Sample n p => columnScore ω.1 (f ω) j) := by
  have hpair : Measurable (fun ω : Sample n p => (ω.1, f ω)) := measurable_fst.prodMk hf
  exact (measurable_columnScore_pair j).comp hpair

theorem measurableSet_finset_eq {α : Type*} [MeasurableSpace α] (T : α → Finset (Fin p))
    (h : ∀ j, MeasurableSet {x | j ∈ T x}) (A : Finset (Fin p)) : MeasurableSet {x | T x = A} := by
  have he : {x | T x = A} = ⋂ j, {x | j ∈ T x ↔ j ∈ A} := by
    ext x; simp [Finset.ext_iff]
  rw [he]
  refine MeasurableSet.iInter fun j => ?_
  by_cases hj : j ∈ A
  · simpa [hj] using h j
  · have he : {x | j ∈ T x ↔ j ∈ A} = {x | j ∈ T x}ᶜ := by ext x; simp [hj]
    rw [he]
    exact (h j).compl

theorem measurableSet_mem_screeningActive (S allowed : Finset (Fin p)) (t : ℝ) (r : ℕ) (j : Fin p) :
    MeasurableSet {ω : Sample n p | j ∈ screeningActive ω.1 (observation S ω) t allowed r} := by
  induction r generalizing j with
  | zero => simp [screeningActive]
  | succ r ih =>
    have hT := measurableSet_finset_eq
      (fun ω : Sample n p => screeningActive ω.1 (observation S ω) t allowed r) ih
    have he : {ω : Sample n p | j ∈ screeningActive ω.1 (observation S ω) t allowed (r+1)} =
        ⋃ A : Finset (Fin p), {ω | screeningActive ω.1 (observation S ω) t allowed r = A} ∩
          {ω | j ∈ screeningStep ω.1 (observation S ω) t allowed A} := by
      ext ω
      simp [screeningActive]
    rw [he]
    refine MeasurableSet.iUnion fun A => (hT A).inter ?_
    have hr := measurable_screeningResidual (n := n) S A
    simp_rw [mem_screeningStep]
    have h0 : MeasurableSet {ω : Sample n p | screeningResidual ω.1 (observation S ω) A = 0} :=
      hr (measurableSet_singleton 0)
    have h1 : MeasurableSet {ω : Sample n p | t * ‖screeningResidual ω.1 (observation S ω) A‖ ≤
        columnScore ω.1 (screeningResidual ω.1 (observation S ω) A) j} :=
      measurableSet_le ((measurable_norm.comp hr).const_mul t) (measurable_score_of hr j)
    exact (MeasurableSet.const _).union (h0.compl.inter
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter h1)))

/-! ### The budget -/

/-- A null column enters in at most `R` rounds with probability at most `R exp(-t²/2)`. -/
theorem null_selected_prob (σ : ℝ) {S : Finset (Fin p)} {j : Fin p} (hj : j ∉ S) {t : ℝ}
    (ht : 0 ≤ t) (R : ℕ) :
    (regressionMeasure n p σ).real {ω | j ∈ screeningActive ω.1 (observation S ω) t univ R} ≤
      R * exp (-t^2/2) := by
  let f (r : ℕ) : Sample n p → Obs n := fun ω =>
    screeningResidual ω.1 (observation S ω) (screeningActive ω.1 (observation S ω) t (univ.erase j) r)
  have hf (r) : Measurable (f r) :=
    measurable_select (fun ω : Sample n p => screeningActive ω.1 (observation S ω) t (univ.erase j) r)
      (measurableSet_finset_eq _ (measurableSet_mem_screeningActive S _ t r))
      (fun A ω => screeningResidual ω.1 (observation S ω) A) (measurable_screeningResidual S)
  have hind (r) (X x z) : f r (replaceColumn j X x, z) = f r (X, z) := by
    simp only [f]
    rw [observation_replaceColumn hj, screeningActive_replaceColumn]
    refine screeningResidual_replaceColumn (fun h => ?_) _ _ _
    simpa using screeningActive_subset X _ t _ r h
  have hsub : {ω : Sample n p | j ∈ screeningActive ω.1 (observation S ω) t univ R} ⊆
      ⋃ r ∈ range R, {ω | f r ω ≠ 0 ∧ t * ‖f r ω‖ ≤ columnScore ω.1 (f r ω) j} := by
    intro ω hω
    obtain ⟨r, hr, h1, h2⟩ := screening_firstHit_leave_one_out ω.1 (observation S ω) t j R hω
    simp only [Set.mem_iUnion]
    exact ⟨r, mem_range.mpr hr, h1, h2⟩
  calc _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ r ∈ range R, _ := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _r ∈ range R, exp (-t^2/2) := sum_le_sum fun r _ => null_column_test σ j (f r) (hf r) (hind r) ht
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- The final set of false selections `F = A \ S`. -/
def falseSelections (k : ℕ) (S : Finset (Fin p)) (ω : Sample n p) : Finset (Fin p) :=
  screeningOutput k ω.1 (observation S ω) \ S

/-- `exp(-t²/2) < (k/p) L^{-6}` at the printed threshold. -/
theorem threshold_tail {k : ℕ} (hk : 0 < k) (hL : 1 < parL p k) :
    exp (-(parT p k)^2/2) < (k:ℝ)/p / parL p k^6 := by
  have hL0 : 0 < parL p k := one_pos.trans hL
  have hell : 0 < parEll p k := log_pos hL
  have hb : 0 < parB p k := sqrt_pos.mpr (by positivity)
  have hb2 : parB p k^2 = 2 * parL p k := sq_sqrt (by positivity)
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hpR : (0:ℝ) < p := by
    rcases (Nat.cast_nonneg (α := ℝ) p).eq_or_lt with h | h
    · unfold parL at hL; rw [← h] at hL; simp at hL; linarith
    · exact h
  have ht : 2 * parL p k + 12 * parEll p k < parT p k^2 := by
    have e : parT p k^2 = parB p k^2 + 12 * parEll p k + (6 * parEll p k / parB p k)^2 := by
      unfold parT; field_simp; ring
    rw [e, hb2]
    have : 0 < (6 * parEll p k / parB p k)^2 := by positivity
    linarith
  have h1 : (k:ℝ)/p / parL p k^6 = exp (-(parL p k) - 6 * parEll p k) := by
    rw [exp_sub, show exp (6 * parEll p k) = parL p k^6 by
      unfold parEll; rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, exp_nat_mul, exp_log hL0]]
    congr 1
    unfold parL
    rw [exp_neg, exp_log (by positivity), inv_div]
  rw [h1]
  exact exp_lt_exp.mpr (by linarith)

theorem parT_nonneg {k : ℕ} (hL : 1 < parL p k) : 0 ≤ parT p k := by
  have hell : 0 < parEll p k := log_pos hL
  unfold parT parB
  positivity

/-- The expected number of false selections is below `k ⌈ℓ⌉ L^{-6}`, for every `n` and `σ`. -/
theorem expected_false_selections_lt (σ : ℝ) {k : ℕ} (hk : 0 < k) {S : Finset (Fin p)}
    (hS : S.card = k) (hL : 1 < parL p k) :
    ∫ ω, ((falseSelections k S ω).card : ℝ) ∂(regressionMeasure n p σ) <
      k * roundsMax p k / parL p k^6 := by
  classical
  have hL0 : 0 < parL p k := one_pos.trans hL
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hell : 0 < parEll p k := log_pos hL
  have hR : 0 < roundsMax p k := Nat.ceil_pos.mpr hell
  have hkp : k ≤ p := by simpa [hS] using card_le_univ S
  have hpR : (0:ℝ) < p := by exact_mod_cast hk.trans_le hkp
  let E (j : Fin p) : Set (Sample n p) :=
    {ω | j ∈ screeningActive ω.1 (observation S ω) (parT p k) univ (roundsMax p k)}
  have hE (j) : MeasurableSet (E j) := measurableSet_mem_screeningActive S univ _ _ j
  have hsum (ω : Sample n p) : ((falseSelections k S ω).card : ℝ) =
      ∑ j ∈ Sᶜ, (E j).indicator (fun _ => (1:ℝ)) ω := by
    have h1 : falseSelections k S ω = Sᶜ.filter (fun j => ω ∈ E j) := by
      ext j
      simp [falseSelections, screeningOutput, E, and_comm]
    rw [h1, card_filter]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    by_cases h : ω ∈ E j <;> simp [h]
  simp_rw [hsum]
  rw [integral_finsetSum _ fun j _ => (integrable_const (1:ℝ)).indicator (hE j)]
  have h1 (j) (hj : j ∈ Sᶜ) : ∫ ω, (E j).indicator (fun _ => (1:ℝ)) ω ∂(regressionMeasure n p σ) ≤
      roundsMax p k * exp (-(parT p k)^2/2) := by
    rw [integral_indicator (hE j), setIntegral_const, smul_eq_mul, mul_one]
    exact null_selected_prob σ (mem_compl.mp hj) (parT_nonneg hL) _
  have hcard : ((Sᶜ).card : ℝ) ≤ p := by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin p)
  calc _ ≤ ∑ _j ∈ Sᶜ, roundsMax p k * exp (-(parT p k)^2/2) := sum_le_sum h1
    _ = (Sᶜ).card * (roundsMax p k * exp (-(parT p k)^2/2)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ p * (roundsMax p k * exp (-(parT p k)^2/2)) := by gcongr
    _ < p * (roundsMax p k * ((k:ℝ)/p / parL p k^6)) := by
        have hR' : (0:ℝ) < roundsMax p k := by exact_mod_cast hR
        have := threshold_tail hk hL
        gcongr
    _ = _ := by field_simp

theorem measurable_card_falseSelections (k : ℕ) (S : Finset (Fin p)) :
    Measurable (fun ω : Sample n p => ((falseSelections k S ω).card : ℝ)) := by
  refine measurable_select (fun ω : Sample n p => falseSelections k S ω)
    (measurableSet_finset_eq _ fun j => ?_) (fun A _ => (A.card : ℝ)) (fun _ => measurable_const)
  have h := measurableSet_mem_screeningActive (n := n) S univ (parT p k) (roundsMax p k) j
  have he : {ω : Sample n p | j ∈ falseSelections k S ω} =
      {ω | j ∈ screeningActive ω.1 (observation S ω) (parT p k) univ (roundsMax p k)} ∩ {_ω | j ∉ S} := by
    ext ω; simp [falseSelections, screeningOutput]
  rw [he]
  exact h.inter (MeasurableSet.const _)

/-- Lemma 2: `P(|F| ≤ k L^{-3}) ≥ 1 - ⌈ℓ⌉ L^{-3}`, for every `n` and `σ`. -/
theorem false_selection_budget (σ : ℝ) {k : ℕ} (hk : 0 < k) {S : Finset (Fin p)}
    (hS : S.card = k) (hL : 1 < parL p k) :
    1 - roundsMax p k / parL p k^3 ≤ (regressionMeasure n p σ).real
      {ω | ((falseSelections k S ω).card : ℝ) ≤ k / parL p k^3} := by
  have hL0 : 0 < parL p k := one_pos.trans hL
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  let g : Sample n p → ℝ := fun ω => (falseSelections k S ω).card
  have hg : Measurable g := measurable_card_falseSelections k S
  have hint : Integrable g (regressionMeasure n p σ) := by
    refine Integrable.of_bound hg.aestronglyMeasurable (p:ℝ) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have h : (falseSelections k S ω).card ≤ p := (card_le_univ _).trans_eq (Fintype.card_fin p)
    exact Nat.cast_le.mpr h
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := regressionMeasure n p σ) (f := g)
    (Eventually.of_forall fun ω => Nat.cast_nonneg _) hint (k / parL p k^3)
  have hlt := expected_false_selections_lt (n := n) σ hk hS hL
  have hc : 0 < (k:ℝ) / parL p k^3 := by positivity
  have h1 : (regressionMeasure n p σ).real {ω | k / parL p k^3 ≤ g ω} ≤ roundsMax p k / parL p k^3 := by
    have h2 := hmark.trans hlt.le
    rw [← le_div_iff₀' hc] at h2
    refine h2.trans_eq ?_
    field_simp
  have hm : MeasurableSet {ω : Sample n p | g ω ≤ k / parL p k^3} := measurableSet_le hg measurable_const
  have h3 := measureReal_compl (μ := regressionMeasure n p σ) hm
  rw [probReal_univ] at h3
  have h4 : (regressionMeasure n p σ).real {ω | g ω ≤ k / parL p k^3}ᶜ ≤
      (regressionMeasure n p σ).real {ω | k / parL p k^3 ≤ g ω} := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω ⊢
    exact hω.le
  change 1 - _ ≤ (regressionMeasure n p σ).real {ω | g ω ≤ k / parL p k^3}
  linarith

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
