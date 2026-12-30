import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Separation
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Achievability

/-! Theorem 3(a): subset enumeration, one screening step, cleanup, and minimum-residual selection for
small growing supports `k → ∞`, `k ≤ L/ℓ`. -/

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped Topology ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

open InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

variable {n p : ℕ}

/-! ### The algorithm -/

/-- `v = √(L/k)`. -/
def parV (p k : ℕ) : ℝ := √(parL p k / k)
/-- `n = ⌈k (√(2L) - √(L/k))²⌉`. -/
def smallSampleSize (p k : ℕ) : ℕ := ⌈(k:ℝ) * (parB p k - parV p k)^2⌉₊
/-- `s₀ = ⌈3√k⌉`. -/
def enumerationSize (k : ℕ) : ℕ := ⌈3 * √(k:ℝ)⌉₊
/-- The list cap `k e^{4L/√k}`. -/
def listCap (p k : ℕ) : ℝ := k * exp (4 * (parL p k / √(k:ℝ)))

/-- The candidate list `{j : X_jᵀ y ≥ (b - 2v) ‖y‖}`. -/
def candidateList (k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) : Finset (Fin p) :=
  univ.filter fun j => (parB p k - 2 * parV p k) * ‖y‖ ≤ columnScore X y j

/-- The candidate produced from the subset `W`: one residual screening step at level `t`, then
`S_max` rounding steps. -/
def enumerationBranch (k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (W : Finset (Fin p)) : Fin p → ℝ :=
  (cleanupStep X y)^[cleanupSteps p] (regressionIndicator (screeningStep X y (parT p k) univ W))

/-- `‖u‖₀`. -/
def weight (u : Fin p → ℝ) : ℕ := (univ.filter fun j => u j ≠ 0).card

/-- The output specification of the enumeration algorithm, for any tie-breaking rule in the last step. -/
def IsEnumerationOutput (k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (u : Fin p → ℝ) : Prop :=
  if y = 0 ∨ listCap p k < (candidateList k X y).card then u = 0 else
    (∃ W ∈ (candidateList k X y).powersetCard (enumerationSize k), weight (enumerationBranch k X y W) = k ∧
      u = enumerationBranch k X y W ∧
      ∀ W' ∈ (candidateList k X y).powersetCard (enumerationSize k), weight (enumerationBranch k X y W') = k →
        ‖y - designApply X u‖ ≤ ‖y - designApply X (enumerationBranch k X y W')‖) ∨
    ((∀ W ∈ (candidateList k X y).powersetCard (enumerationSize k), weight (enumerationBranch k X y W) ≠ k) ∧ u = 0)

/-- The algorithm always returns some output. -/
theorem exists_enumerationOutput (k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) :
    ∃ u, IsEnumerationOutput k X y u := by
  classical
  unfold IsEnumerationOutput
  by_cases h0 : y = 0 ∨ listCap p k < (candidateList k X y).card
  · exact ⟨0, by rw [if_pos h0]⟩
  · simp only [if_neg h0]
    by_cases h1 : (((candidateList k X y).powersetCard (enumerationSize k)).filter
        fun W => weight (enumerationBranch k X y W) = k).Nonempty
    · obtain ⟨W, hW, hmin⟩ := exists_min_image _ (fun W => ‖y - designApply X (enumerationBranch k X y W)‖) h1
      obtain ⟨h2, h3⟩ := mem_filter.mp hW
      exact ⟨_, Or.inl ⟨W, h2, h3, rfl, fun W' h4 h5 => hmin W' (mem_filter.mpr ⟨h4, h5⟩)⟩⟩
    · rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h1
      exact ⟨0, Or.inr ⟨fun W hW => h1 hW, rfl⟩⟩

/-! ### Binary vectors of weight `k` -/

theorem weight_indicator (T : Finset (Fin p)) : weight (regressionIndicator T) = T.card := by
  unfold weight regressionIndicator
  congr 1; ext j; by_cases h : j ∈ T <;> simp [h]

theorem binary_eq_indicator {u : Fin p → ℝ} (hu : IsBinary u) : ∃ T, u = regressionIndicator T := by
  classical
  refine ⟨univ.filter fun j => u j ≠ 0, ?_⟩
  funext j
  rcases hu j with h | h <;> simp [regressionIndicator, h]

theorem isBinary_branch (hp : 2 ≤ p) (k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (W : Finset (Fin p)) :
    IsBinary (enumerationBranch k X y W) := by
  have h : cleanupSteps p ≠ 0 := by
    intro h0
    have := lt_two_pow_cleanupSteps hp
    rw [h0] at this; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h
  unfold enumerationBranch
  rw [hm, Function.iterate_succ_apply']
  exact isBinary_cleanupStep _ _ _

/-! ### Counting null events -/

/-- Markov's inequality for the number of events that occur. -/
theorem count_markov {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [DecidableEq ι]
    (J : Finset ι) (E : ι → Set Ω) (hE : ∀ j, MeasurableSet (E j)) {q B : ℝ} (hB : 0 < B)
    (hq : ∀ j ∈ J, μ.real (E j) ≤ q) (N : Ω → ℕ)
    (hN : ∀ ω, (N ω : ℝ) ≤ ∑ j ∈ J, (E j).indicator (fun _ => (1:ℝ)) ω) :
    μ.real {ω | B < N ω} ≤ J.card * q / B := by
  let g : Ω → ℝ := fun ω => ∑ j ∈ J, (E j).indicator (fun _ => (1:ℝ)) ω
  have hi (j) : Integrable ((E j).indicator fun _ => (1:ℝ)) μ := (integrable_const 1).indicator (hE j)
  have hg0 (ω) : 0 ≤ g ω := sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := g) (Eventually.of_forall hg0)
    (integrable_finsetSum _ fun j _ => hi j) B
  have h2 : ∫ ω, g ω ∂μ ≤ J.card * q := by
    simp only [g]
    rw [integral_finsetSum _ fun j _ => hi j, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun j hj => ?_
    rw [integral_indicator (hE j), setIntegral_const, smul_eq_mul, mul_one]
    exact hq j hj
  have h3 : μ.real {ω | B < N ω} ≤ μ.real {ω | B ≤ g ω} :=
    measureReal_mono (fun ω hω => (le_of_lt hω).trans (hN ω)) (measure_ne_top _ _)
  rw [le_div_iff₀ hB, mul_comm]
  exact (mul_le_mul_of_nonneg_left h3 hB.le).trans (h1.trans h2)

/-- The event that the null column `j` passes level `t` against the direction `f`. -/
def passEvent (f : Sample n p → Obs n) (t : ℝ) (j : Fin p) : Set (Sample n p) :=
  {ω | f ω ≠ 0 ∧ t * ‖f ω‖ ≤ columnScore ω.1 (f ω) j}

theorem measurableSet_passEvent {f : Sample n p → Obs n} (hf : Measurable f) (t : ℝ) (j : Fin p) :
    MeasurableSet (passEvent f t j) := by
  have h0 : MeasurableSet {ω : Sample n p | f ω = 0} := hf (measurableSet_singleton 0)
  exact h0.compl.inter (measurableSet_le ((measurable_norm.comp hf).const_mul t) (measurable_score_of hf j))

/-- A direction that does not depend on the null columns is passed by few of them. -/
theorem null_pass_count (σ : ℝ) {S : Finset (Fin p)} {f : Sample n p → Obs n} (hf : Measurable f)
    (hind : ∀ j ∉ S, ∀ X x z, f (replaceColumn j X x, z) = f (X, z)) {t B : ℝ} (ht : 0 ≤ t) (hB : 0 < B)
    (N : Sample n p → ℕ) (hN : ∀ ω, ∀ T : Finset (Fin p), (∀ j, j ∈ T ↔ j ∉ S ∧ ω ∈ passEvent f t j) → N ω ≤ T.card) :
    (regressionMeasure n p σ).real {ω | B < N ω} ≤ p * exp (-t^2/2) / B := by
  classical
  have h1 := count_markov (μ := regressionMeasure n p σ) Sᶜ (passEvent f t) (measurableSet_passEvent hf t)
    (q := exp (-t^2/2)) hB (fun j hj => null_column_test σ j f hf (hind j (mem_compl.mp hj)) ht) N fun ω => by
      have h2 := hN ω (Sᶜ.filter fun j => ω ∈ passEvent f t j) fun j => by simp
      have h3 : ((Sᶜ.filter fun j => ω ∈ passEvent f t j).card : ℝ) =
          ∑ j ∈ Sᶜ, (passEvent f t j).indicator (fun _ => (1:ℝ)) ω := by
        rw [card_filter]; push_cast
        exact sum_congr rfl fun j _ => by by_cases h : ω ∈ passEvent f t j <;> simp [h]
      rw [← h3]; exact_mod_cast h2
  refine h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) hB.le)
  exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin p)

/-! ### The witness subset -/

/-- A fixed choice of `s` elements from a finite set that has at least `s` elements. -/
def pickSubset (s : ℕ) (T : Finset (Fin p)) : Finset (Fin p) := by
  classical
  exact if h : s ≤ T.card then (exists_subset_card_eq h).choose else ∅

theorem pickSubset_subset (s : ℕ) (T : Finset (Fin p)) : pickSubset s T ⊆ T := by
  unfold pickSubset
  split_ifs with h
  · exact (exists_subset_card_eq h).choose_spec.1
  · exact empty_subset _

theorem pickSubset_card {s : ℕ} {T : Finset (Fin p)} (h : s ≤ T.card) : (pickSubset s T).card = s := by
  unfold pickSubset
  rw [dif_pos h]
  exact (exists_subset_card_eq h).choose_spec.2

/-- The true part of the candidate list; it is a function of `(X_S, z)`. -/
def trueList (k : ℕ) (S : Finset (Fin p)) (ω : Sample n p) : Finset (Fin p) :=
  candidateList k ω.1 (observation S ω) ∩ S

/-- The witness subset `W* ⊆ 𝓛 ∩ S`. -/
def witness (k : ℕ) (S : Finset (Fin p)) (ω : Sample n p) : Finset (Fin p) :=
  pickSubset (enumerationSize k) (trueList k S ω)

theorem witness_subset (k : ℕ) (S : Finset (Fin p)) (ω : Sample n p) : witness k S ω ⊆ S :=
  (pickSubset_subset _ _).trans inter_subset_right

theorem trueList_replaceColumn (k : ℕ) {S : Finset (Fin p)} {j : Fin p} (hj : j ∉ S)
    (X : Matrix (Fin n) (Fin p) ℝ) (x : Fin n → ℝ) (z : Obs n) :
    trueList k S (replaceColumn j X x, z) = trueList k S (X, z) := by
  unfold trueList
  rw [observation_replaceColumn hj]
  ext m
  simp only [candidateList, Finset.mem_inter, mem_filter, mem_univ, true_and]
  refine and_congr_left fun hm => ?_
  have hmj : m ≠ j := fun h => hj (by rw [← h]; exact hm)
  rw [columnScore_replaceColumn hmj]

theorem measurableSet_trueList (k : ℕ) (S A : Finset (Fin p)) :
    MeasurableSet {ω : Sample n p | trueList k S ω = A} := by
  refine measurableSet_finset_eq _ (fun j => ?_) A
  have hy := measurable_observation (n := n) S
  have h1 : MeasurableSet {ω : Sample n p |
      (parB p k - 2 * parV p k) * ‖observation S ω‖ ≤ columnScore ω.1 (observation S ω) j} :=
    measurableSet_le ((measurable_norm.comp hy).const_mul _) (measurable_score_of hy j)
  have he : {ω : Sample n p | j ∈ trueList k S ω} = {ω : Sample n p |
      (parB p k - 2 * parV p k) * ‖observation S ω‖ ≤ columnScore ω.1 (observation S ω) j} ∩ {_ω | j ∈ S} := by
    ext ω; simp [trueList, candidateList]
  rw [he]
  exact h1.inter (MeasurableSet.const _)

/-- The residual of the witness branch. -/
def witnessResidual (k : ℕ) (S : Finset (Fin p)) (ω : Sample n p) : Obs n :=
  screeningResidual ω.1 (observation S ω) (witness k S ω)

theorem measurable_witnessResidual (k : ℕ) (S : Finset (Fin p)) :
    Measurable (witnessResidual (n := n) k S) :=
  measurable_select (fun ω : Sample n p => trueList k S ω) (measurableSet_trueList k S)
    (fun A ω => screeningResidual ω.1 (observation S ω) (pickSubset (enumerationSize k) A))
    (fun A => measurable_screeningResidual S _)

theorem witnessResidual_replaceColumn (k : ℕ) {S : Finset (Fin p)} {j : Fin p} (hj : j ∉ S)
    (X : Matrix (Fin n) (Fin p) ℝ) (x : Fin n → ℝ) (z : Obs n) :
    witnessResidual k S (replaceColumn j X x, z) = witnessResidual k S (X, z) := by
  unfold witnessResidual witness
  rw [trueList_replaceColumn k hj, observation_replaceColumn hj]
  exact screeningResidual_replaceColumn (fun h => hj (witness_subset k S (X, z) h)) _ _ _

/-- The active set of the witness branch. -/
def witnessActive (k : ℕ) (S : Finset (Fin p)) (ω : Sample n p) : Finset (Fin p) :=
  screeningStep ω.1 (observation S ω) (parT p k) univ (witness k S ω)

/-- The witness branch makes more than `k L⁻³` false selections with probability at most `L⁻³`. -/
theorem witness_false_tail (σ : ℝ) {k : ℕ} (hk : 0 < k) (S : Finset (Fin p)) (hL : 1 < parL p k) :
    (regressionMeasure n p σ).real {ω | (k:ℝ)/parL p k^3 < ((witnessActive k S ω \ S).card : ℝ)} ≤
      1/parL p k^3 := by
  have hL0 : 0 < parL p k := by linarith
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hB : 0 < (k:ℝ)/parL p k^3 := by positivity
  have h := null_pass_count σ (measurable_witnessResidual (n := n) k S)
    (fun j hj X x z => witnessResidual_replaceColumn k hj X x z) (parT_nonneg hL) hB
    (fun ω => (witnessActive k S ω \ S).card) fun ω T hT => by
      refine card_le_card fun j hj => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hj
      refine (hT j).mpr ⟨h2, ?_⟩
      rcases mem_screeningStep.mp h1 with h3 | h3
      · exact absurd (witness_subset k S ω h3) h2
      · exact ⟨h3.1, h3.2.2.2⟩
  refine h.trans ?_
  have ht := (threshold_tail (p := p) hk hL).le
  have hp0 : (0:ℝ) < p := by
    rcases (Nat.cast_nonneg (α := ℝ) p).eq_or_lt with h | h
    · unfold parL at hL; rw [← h] at hL; simp at hL; linarith
    · exact h
  rw [div_le_iff₀ hB]
  calc (p:ℝ) * exp (-parT p k^2/2) ≤ p * ((k:ℝ)/p/parL p k^6) := mul_le_mul_of_nonneg_left ht hp0.le
    _ = _ := by field_simp

/-- The null part of the list exceeds `k e^{3L/√k}` with probability at most `e^{-L/(10√k)}`. -/
theorem list_tail (σ : ℝ) {k : ℕ} (hk : 0 < k) (S : Finset (Fin p)) (hL : 1 < parL p k)
    (hbv : 0 ≤ parB p k - 2 * parV p k) :
    (regressionMeasure n p σ).real {ω | observation S ω ≠ 0 ∧ k * exp (3 * (parL p k / √(k:ℝ))) <
      ((candidateList k ω.1 (observation S ω) \ S).card : ℝ)} ≤ exp (-(parL p k / √(k:ℝ))/10) := by
  classical
  have hL0 : 0 < parL p k := by linarith
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hsk : 0 < √(k:ℝ) := sqrt_pos.mpr hkR
  set x := parL p k / √(k:ℝ) with hx
  have hx0 : 0 < x := by positivity
  have hB : 0 < (k:ℝ) * exp (3*x) := by positivity
  let N : Sample n p → ℕ := fun ω =>
    if observation S ω = 0 then 0 else (candidateList k ω.1 (observation S ω) \ S).card
  have h := null_pass_count σ (measurable_observation (n := n) S)
    (fun j hj X x z => observation_replaceColumn hj X x z) hbv hB N fun ω T hT => by
      by_cases h0 : observation S ω = 0
      · simp [N, h0]
      · simp only [N, if_neg h0]
        refine card_le_card fun j hj => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hj
        exact (hT j).mpr ⟨h2, h0, (mem_filter.mp h1).2⟩
  have hsub : {ω : Sample n p | observation S ω ≠ 0 ∧ k * exp (3 * x) <
      ((candidateList k ω.1 (observation S ω) \ S).card : ℝ)} ⊆ {ω | k * exp (3*x) < N ω} := by
    rintro ω ⟨h0, h1⟩
    simp only [Set.mem_setOf_eq, N, if_neg h0]; exact h1
  refine (measureReal_mono hsub).trans (h.trans ?_)
  have hp0 : (0:ℝ) < p := by
    rcases (Nat.cast_nonneg (α := ℝ) p).eq_or_lt with h | h
    · unfold parL at hL; rw [← h] at hL; simp at hL; linarith
    · exact h
  -- `(b-2v)²/2 ≥ L - 2√2 L/√k`
  have hbveq : parB p k * parV p k = √2 * x := by
    unfold parB parV
    rw [hx, sqrt_div hL0.le, sqrt_mul two_pos.le]
    calc _ = √2 * ((√(parL p k) * √(parL p k)) / √(k:ℝ)) := by ring
      _ = _ := by rw [mul_self_sqrt hL0.le]
  have hb2 : parB p k^2 = 2 * parL p k := sq_sqrt (by positivity)
  have hs2 : √2 ≤ 1.42 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have hexp : -(parB p k - 2*parV p k)^2/2 ≤ -(parL p k) + 2.84 * x := by
    have h1 : √2 * x ≤ 1.42 * x := mul_le_mul_of_nonneg_right hs2 hx0.le
    nlinarith [sq_nonneg (parV p k)]
  have hkp : exp (-(parL p k)) = (k:ℝ)/p := by
    unfold parL; rw [exp_neg, exp_log (by positivity), inv_div]
  rw [div_le_iff₀ hB]
  calc (p:ℝ) * exp (-(parB p k - 2*parV p k)^2/2) ≤ p * exp (-(parL p k) + 2.84*x) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp) hp0.le
    _ = k * exp (2.84 * x) := by rw [exp_add, hkp]; field_simp
    _ ≤ k * exp (-x/10 + 3*x) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hkR.le
    _ = _ := by rw [exp_add]; ring

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
