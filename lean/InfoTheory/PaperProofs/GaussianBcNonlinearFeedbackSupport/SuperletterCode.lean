import InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport.BinaryScheme
import InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport.SuperletterWlln

/-!
# Lemma 3 (Superletter Coding with a Binary Mismatched Metric)

Proves Lemma 3 (`lem:coding`) of *Nonlinear Feedback Beats Linear Feedback on the Gaussian
Broadcast Channel at Low SNR* directly against the operational model `IsBcFbAchievable` of
`InfoTheory.Problems.GaussianBcFeedbackSumCapacity`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport

open InfoTheory InfoTheory.Problems.GaussianBcFeedbackSumCapacity
open InfoTheory.Known.Certificates.GaussianBcFeedbackSumCapacity

private lemma lintegral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq, lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-! ### Superletter mismatched score and deterministic code -/

section SuperletterCode

variable {n N ℓ M₁ M₂ : ℕ}

/-- Receiver's mismatched log-likelihood-ratio score `Λ(m, y)` on `N` superletters. -/
noncomputable def mismatchedScore (F : (Fin n → ℝ) → ℝ) (s : ℝ) (hNn : N * n ≤ ℓ)
    (u : Fin N → Bool) (y : Fin ℓ → ℝ) : ℝ :=
  ∑ j : Fin N, (bsign (u j) * (s * F (sliceVec hNn j y)) -
    Real.log (Real.cosh (s * F (sliceVec hNn j y))))

lemma measurable_mismatchedScore {F : (Fin n → ℝ) → ℝ} (hF : Measurable F) (s : ℝ)
    (hNn : N * n ≤ ℓ) (u : Fin N → Bool) :
    Measurable (mismatchedScore F s hNn u) := by
  unfold mismatchedScore
  refine Finset.measurable_sum Finset.univ fun j _ => ?_
  have hm : Measurable (fun y : Fin ℓ → ℝ => s * F (sliceVec hNn j y)) :=
    measurable_const.mul (hF.comp (measurable_sliceVec hNn j))
  exact (measurable_const.mul hm).sub
    (Real.measurable_log.comp (Real.continuous_cosh.measurable.comp hm))

/-- Threshold decoder: returns the smallest message `m` with `score > N * θ`, or `0` if none. -/
noncomputable def thresholdDecoder {M : ℕ} (hM : 0 < M) (F : (Fin n → ℝ) → ℝ) (s θ : ℝ)
    (hNn : N * n ≤ ℓ) (c : Fin M → Fin N → Bool) (y : Fin ℓ → ℝ) : Fin M :=
  let good := Finset.univ.filter (fun m : Fin M => (N : ℝ) * θ < mismatchedScore F s hNn (c m) y)
  if h : good.Nonempty then good.min' h else ⟨0, hM⟩

lemma measurable_thresholdDecoder {M : ℕ} (hM : 0 < M) {F : (Fin n → ℝ) → ℝ} (hF : Measurable F)
    (s θ : ℝ) (hNn : N * n ≤ ℓ) (c : Fin M → Fin N → Bool) :
    Measurable (thresholdDecoder hM F s θ hNn c) := by
  refine measurable_to_countable' fun m => ?_
  have hmeas_lt : ∀ m' : Fin M,
      MeasurableSet {y : Fin ℓ → ℝ | (N : ℝ) * θ < mismatchedScore F s hNn (c m') y} := fun m' =>
    measurableSet_lt measurable_const (measurable_mismatchedScore hF s hNn (c m'))
  have hmeas_le : ∀ m' : Fin M,
      MeasurableSet {y : Fin ℓ → ℝ | mismatchedScore F s hNn (c m') y ≤ (N : ℝ) * θ} := fun m' =>
    measurableSet_le (measurable_mismatchedScore hF s hNn (c m')) measurable_const
  by_cases hm0 : m = ⟨0, hM⟩
  · subst hm0
    have heq : thresholdDecoder hM F s θ hNn c ⁻¹' {⟨0, hM⟩} =
        {y | (N : ℝ) * θ < mismatchedScore F s hNn (c ⟨0, hM⟩) y} ∪
        ⋂ m' : Fin M, {y | mismatchedScore F s hNn (c m') y ≤ (N : ℝ) * θ} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_iInter, thresholdDecoder]
      split_ifs with hne
      · constructor
        · intro hmin
          left
          have hmem : (⟨0, hM⟩ : Fin M) ∈ Finset.univ.filter
              (fun m' : Fin M => (N : ℝ) * θ < mismatchedScore F s hNn (c m') y) := by
            rw [← hmin]; exact Finset.min'_mem _ hne
          simpa using hmem
        · rintro (h0 | hall)
          · apply le_antisymm
            · exact Finset.min'_le _ (⟨0, hM⟩ : Fin M) (by simpa using h0)
            · exact Nat.zero_le _
          · exfalso
            obtain ⟨m', hm'⟩ := hne
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm'
            linarith [hall m']
      · constructor
        · intro _
          right
          intro m'
          by_contra hlt
          push Not at hlt
          exact hne ⟨m', by simpa using hlt⟩
        · intro _; rfl
    rw [heq]
    exact (hmeas_lt ⟨0, hM⟩).union (MeasurableSet.iInter hmeas_le)
  · have heq : thresholdDecoder hM F s θ hNn c ⁻¹' {m} =
        {y | (N : ℝ) * θ < mismatchedScore F s hNn (c m) y} ∩
        ⋂ (m' : Fin M) (_ : m' < m), {y | mismatchedScore F s hNn (c m') y ≤ (N : ℝ) * θ} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iInter, thresholdDecoder]
      split_ifs with hne
      · constructor
        · intro hmin
          refine ⟨?_, fun m' hm' => ?_⟩
          · have hmem : m ∈ Finset.univ.filter
                (fun m' : Fin M => (N : ℝ) * θ < mismatchedScore F s hNn (c m') y) := by
              rw [← hmin]; exact Finset.min'_mem _ hne
            simpa using hmem
          · by_contra hlt
            push Not at hlt
            have hle : m ≤ m' := by
              rw [← hmin]; exact Finset.min'_le _ m' (by simpa using hlt)
            exact absurd hle (not_le_of_gt hm')
        · rintro ⟨hm, hprev⟩
          apply le_antisymm
          · exact Finset.min'_le _ m (by simpa using hm)
          · by_contra hlt
            push Not at hlt
            have hmem := Finset.min'_mem _ hne
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            linarith [hprev _ hlt]
      · constructor
        · intro h; exact absurd h.symm hm0
        · rintro ⟨hm, _⟩
          exact absurd ⟨m, by simpa using hm⟩ hne
    rw [heq]
    exact (hmeas_lt m).inter (MeasurableSet.iInter fun m' => MeasurableSet.iInter fun _ => hmeas_le m')

lemma thresholdDecoder_ne_imp {M : ℕ} (hM : 0 < M) (F : (Fin n → ℝ) → ℝ) (s θ : ℝ)
    (hNn : N * n ≤ ℓ) (c : Fin M → Fin N → Bool) (m : Fin M) (y : Fin ℓ → ℝ)
    (hne : thresholdDecoder hM F s θ hNn c y ≠ m) :
    mismatchedScore F s hNn (c m) y ≤ (N : ℝ) * θ ∨
      ∃ m' : Fin M, m' ≠ m ∧ (N : ℝ) * θ < mismatchedScore F s hNn (c m') y := by
  by_contra h
  push Not at h
  obtain ⟨hm, hother⟩ := h
  apply hne
  unfold thresholdDecoder
  have hmem : m ∈ Finset.univ.filter
      (fun m' : Fin M => (N : ℝ) * θ < mismatchedScore F s hNn (c m') y) := by
    simpa using hm
  have hne' : (Finset.univ.filter
      (fun m' : Fin M => (N : ℝ) * θ < mismatchedScore F s hNn (c m') y)).Nonempty := ⟨m, hmem⟩
  rw [dif_pos hne']
  apply le_antisymm
  · exact Finset.min'_le _ m hmem
  · have hmin_mem := Finset.min'_mem _ hne'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmin_mem
    by_contra hlt
    push Not at hlt
    have hneq : (Finset.univ.filter
        (fun m' : Fin M => (N : ℝ) * θ < mismatchedScore F s hNn (c m') y)).min' hne' ≠ m :=
      ne_of_lt hlt
    linarith [hother _ hneq]

/-- The deterministic `BcFeedbackCode ℓ M₁ M₂` built by repeating `S` on `N` disjoint blocks
    of length `n` (and sending `0` on the remaining `ℓ - N * n` letters) with codebook `(c₁, c₂)`. -/
noncomputable def superletterCode (S : BinaryFeedbackScheme n) (hn : 0 < n)
    (hNn : N * n ≤ ℓ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (F₁ F₂ : (Fin n → ℝ) → ℝ) (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (s₁ s₂ θ₁ θ₂ : ℝ) (c₁ : Fin M₁ → Fin N → Bool) (c₂ : Fin M₂ → Fin N → Bool) :
    BcFeedbackCode ℓ M₁ M₂ where
  enc t m₁ m₂ y :=
    if ht : t.val < N * n then
      let j : Fin N := ⟨t.val / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩
      let r : Fin n := ⟨t.val % n, Nat.mod_lt t.val hn⟩
      S.enc r (c₁ m₁ j) (c₂ m₂ j) (sliceBlock hNn j y)
    else 0
  causal t m₁ m₂ y y' h := by
    dsimp only
    split_ifs with ht
    · refine S.causal _ _ _ _ _ fun s hs => ?_
      have hidx : blockIdx hNn ⟨t.val / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩ s < t := by
        simp only [Fin.lt_def, blockIdx]
        have hdiv := Nat.div_add_mod t.val n
        have hs' : s.val < t.val % n := Fin.lt_def.mp hs
        rw [mul_comm]
        omega
      exact h _ hidx
    · rfl
  measurable_enc t m₁ m₂ := by
    dsimp only
    split_ifs with ht
    · exact (S.measurable_enc _ _ _).comp (measurable_sliceBlock hNn _)
    · exact measurable_const
  dec₁ := thresholdDecoder hM₁ F₁ s₁ θ₁ hNn c₁
  dec₂ := thresholdDecoder hM₂ F₂ s₂ θ₂ hNn c₂
  measurable_dec₁ := measurable_thresholdDecoder hM₁ hF₁ s₁ θ₁ hNn c₁
  measurable_dec₂ := measurable_thresholdDecoder hM₂ hF₂ s₂ θ₂ hNn c₂

/-- On block `j < N`, the realized output of `superletterCode` equals `S.output` on slice `j`. -/
lemma sliceBlock_superletterCode_output (S : BinaryFeedbackScheme n) (hn : 0 < n)
    (hNn : N * n ≤ ℓ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (F₁ F₂ : (Fin n → ℝ) → ℝ) (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (s₁ s₂ θ₁ θ₂ h₁ h₂ : ℝ) (c₁ : Fin M₁ → Fin N → Bool) (c₂ : Fin M₂ → Fin N → Bool)
    (m₁ : Fin M₁) (m₂ : Fin M₂) (z : BcBlock ℓ) (j : Fin N) :
    sliceBlock hNn j
      ((superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ c₁ c₂).output h₁ h₂ m₁ m₂ z) =
    S.output h₁ h₂ (c₁ m₁ j) (c₂ m₂ j) (sliceBlock hNn j z) := by
  set C := superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ c₁ c₂
  refine S.eq_output_of_fixed h₁ h₂ (c₁ m₁ j) (c₂ m₂ j) (sliceBlock hNn j z) _ ?_
  have hfix := output_fixed C h₁ h₂ m₁ m₂ z
  have hlt : ∀ r : Fin n, (blockIdx hNn j r).val < N * n := fun r => by
    simp only [blockIdx]
    have h1 : (j.val + 1) * n ≤ N * n := Nat.mul_le_mul_right n j.isLt
    have h2 : j.val * n + r.val < (j.val + 1) * n := by rw [Nat.add_mul, one_mul]; omega
    omega
  have hdiv : ∀ r : Fin n, (blockIdx hNn j r).val / n = j.val := fun r => by
    simp only [blockIdx]
    rw [mul_comm j.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt r.isLt, add_zero]
  have hmod : ∀ r : Fin n, (blockIdx hNn j r).val % n = r.val := fun r => by
    simp only [blockIdx]
    rw [mul_comm j.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
  · have h1 := congrFun (congrArg Prod.fst hfix) (blockIdx hNn j r)
    simp only [BcFeedbackCode.step, sliceBlock, sliceVec, BinaryFeedbackScheme.step] at h1 ⊢
    rw [← h1]
    simp only [C, superletterCode, dif_pos (hlt r)]
    have hj : (⟨(blockIdx hNn j r).val / n, (Nat.div_lt_iff_lt_mul hn).mpr (hlt r)⟩ : Fin N) = j :=
      Fin.ext (hdiv r)
    have hr : (⟨(blockIdx hNn j r).val % n, Nat.mod_lt _ hn⟩ : Fin n) = r :=
      Fin.ext (hmod r)
    rw [hj, hr]; rfl
  · have h2 := congrFun (congrArg Prod.snd hfix) (blockIdx hNn j r)
    simp only [BcFeedbackCode.step, sliceBlock, sliceVec, BinaryFeedbackScheme.step] at h2 ⊢
    rw [← h2]
    simp only [C, superletterCode, dif_pos (hlt r)]
    have hj : (⟨(blockIdx hNn j r).val / n, (Nat.div_lt_iff_lt_mul hn).mpr (hlt r)⟩ : Fin N) = j :=
      Fin.ext (hdiv r)
    have hr : (⟨(blockIdx hNn j r).val % n, Nat.mod_lt _ hn⟩ : Fin n) = r :=
      Fin.ext (hmod r)
    rw [hj, hr]; rfl

/-- Every codebook satisfies `SatisfiesPower h₁ h₂ P` whenever `e(u) ≡ E` and `N * E ≤ ℓ * P`. -/
lemma superletterCode_satisfiesPower (S : BinaryFeedbackScheme n) (hn : 0 < n)
    (hNn : N * n ≤ ℓ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (F₁ F₂ : (Fin n → ℝ) → ℝ) (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (s₁ s₂ θ₁ θ₂ h₁ h₂ E P : ℝ)
    (heq : ∀ u₁ u₂ : Bool, S.condEnergy h₁ h₂ u₁ u₂ = ENNReal.ofReal E)
    (hNE : (N : ℝ) * E ≤ (ℓ : ℝ) * P)
    (c₁ : Fin M₁ → Fin N → Bool) (c₂ : Fin M₂ → Fin N → Bool) :
    (superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ c₁ c₂).SatisfiesPower h₁ h₂ P := by
  set C := superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ c₁ c₂
  unfold BcFeedbackCode.SatisfiesPower BcFeedbackCode.expectedEnergy
  have hpt : ∀ m₁ : Fin M₁, ∀ m₂ : Fin M₂,
      ∫⁻ z, ENNReal.ofReal (∑ t : Fin ℓ, (C.input h₁ h₂ m₁ m₂ z t) ^ 2) ∂BcFeedbackCode.noise ℓ ≤
        ENNReal.ofReal ((ℓ : ℝ) * P) := by
    intro m₁ m₂
    have hsum_eq : ∀ z : BcBlock ℓ,
        ∑ t : Fin ℓ, (C.input h₁ h₂ m₁ m₂ z t) ^ 2 =
        ∑ j : Fin N, ∑ r : Fin n,
          (S.input h₁ h₂ (c₁ m₁ j) (c₂ m₂ j) (sliceBlock hNn j z) r) ^ 2 := by
      intro z
      have hsplit : ∑ t : Fin ℓ, (C.input h₁ h₂ m₁ m₂ z t) ^ 2 =
          ∑ t ∈ Finset.univ.image (fun p : Fin N × Fin n => blockIdx hNn p.1 p.2),
            (C.input h₁ h₂ m₁ m₂ z t) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
        have hge : ¬ t.val < N * n := by
          intro hlt
          apply ht
          refine Finset.mem_image.mpr ⟨(⟨t.val / n, (Nat.div_lt_iff_lt_mul hn).mpr hlt⟩,
            ⟨t.val % n, Nat.mod_lt _ hn⟩), Finset.mem_univ _, ?_⟩
          apply Fin.ext
          simp only [blockIdx]
          have := Nat.div_add_mod t.val n
          rw [mul_comm]; omega
        simp [BcFeedbackCode.input, C, superletterCode, dif_neg hge]
      rw [hsplit, Finset.sum_image (fun a _ b _ h => blockIdx_injective hNn h),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
      have hlt : (blockIdx hNn j r).val < N * n := by
        simp only [blockIdx]
        have h1 : (j.val + 1) * n ≤ N * n := Nat.mul_le_mul_right n j.isLt
        have h2 : j.val * n + r.val < (j.val + 1) * n := by rw [Nat.add_mul, one_mul]; omega
        omega
      have hdiv : (blockIdx hNn j r).val / n = j.val := by
        simp only [blockIdx]; rw [mul_comm j.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt r.isLt, add_zero]
      have hmod : (blockIdx hNn j r).val % n = r.val := by
        simp only [blockIdx]; rw [mul_comm j.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hj : (⟨(blockIdx hNn j r).val / n, (Nat.div_lt_iff_lt_mul hn).mpr hlt⟩ : Fin N) = j :=
        Fin.ext hdiv
      have hr : (⟨(blockIdx hNn j r).val % n, Nat.mod_lt _ hn⟩ : Fin n) = r :=
        Fin.ext hmod
      simp only [BcFeedbackCode.input]
      change (if h : (blockIdx hNn j r).val < N * n then
        S.enc ⟨(blockIdx hNn j r).val % n, Nat.mod_lt _ hn⟩
          (c₁ m₁ ⟨(blockIdx hNn j r).val / n, (Nat.div_lt_iff_lt_mul hn).mpr h⟩)
          (c₂ m₂ ⟨(blockIdx hNn j r).val / n, (Nat.div_lt_iff_lt_mul hn).mpr h⟩)
          (sliceBlock hNn ⟨(blockIdx hNn j r).val / n, (Nat.div_lt_iff_lt_mul hn).mpr h⟩
            (C.output h₁ h₂ m₁ m₂ z))
        else 0) ^ 2 = S.input h₁ h₂ (c₁ m₁ j) (c₂ m₂ j) (sliceBlock hNn j z) r ^ 2
      rw [dif_pos hlt, hj, hr, sliceBlock_superletterCode_output]
      rfl
    have hlint : ∫⁻ z, ENNReal.ofReal (∑ t : Fin ℓ, (C.input h₁ h₂ m₁ m₂ z t) ^ 2)
        ∂BcFeedbackCode.noise ℓ = ∑ j : Fin N, ENNReal.ofReal E := by
      have hrewrite : (fun z => ENNReal.ofReal (∑ t : Fin ℓ, (C.input h₁ h₂ m₁ m₂ z t) ^ 2)) =
          fun z => ∑ j : Fin N, ENNReal.ofReal (∑ r : Fin n,
            (S.input h₁ h₂ (c₁ m₁ j) (c₂ m₂ j) (sliceBlock hNn j z) r) ^ 2) := by
        funext z
        rw [hsum_eq z, ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg fun r _ => sq_nonneg _)]
      rw [hrewrite, lintegral_finset_sum']
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hmeas : Measurable (fun w : BcBlock n => ENNReal.ofReal (∑ r : Fin n,
            (S.input h₁ h₂ (c₁ m₁ j) (c₂ m₂ j) w r) ^ 2)) :=
          ENNReal.measurable_ofReal.comp (Finset.measurable_sum Finset.univ fun r _ =>
            ((S.measurable_enc r _ _).comp (S.measurable_output h₁ h₂ _ _)).pow_const 2)
        rw [(measurePreserving_sliceBlock hNn j).lintegral_comp hmeas]
        exact heq (c₁ m₁ j) (c₂ m₂ j)
      · intro j _
        exact ENNReal.measurable_ofReal.comp (Finset.measurable_sum Finset.univ fun r _ =>
          (((S.measurable_enc r _ _).comp (S.measurable_output h₁ h₂ _ _)).comp
            (measurable_sliceBlock hNn j)).pow_const 2)
    rw [hlint]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    exact ENNReal.ofReal_le_ofReal hNE
  have hsum : ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
      ∫⁻ z, ENNReal.ofReal (∑ t : Fin ℓ, (C.input h₁ h₂ m₁ m₂ z t) ^ 2) ∂BcFeedbackCode.noise ℓ ≤
      ((M₁ * M₂ : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((ℓ : ℝ) * P) := by
    have h1 : ∀ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
        ∫⁻ z, ENNReal.ofReal (∑ t : Fin ℓ, (C.input h₁ h₂ m₁ m₂ z t) ^ 2) ∂BcFeedbackCode.noise ℓ ≤
        (M₂ : ℝ≥0∞) * ENNReal.ofReal ((ℓ : ℝ) * P) := fun m₁ => by
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin M₂)) _ _
        (fun m₂ _ => hpt m₁ m₂)
    calc ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, _
        ≤ ∑ _m₁ : Fin M₁, ((M₂ : ℝ≥0∞) * ENNReal.ofReal ((ℓ : ℝ) * P)) :=
          Finset.sum_le_sum fun m₁ _ => h1 m₁
      _ = ((M₁ * M₂ : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((ℓ : ℝ) * P) := by
          simp [nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  have hM0 : ((M₁ * M₂ : ℕ) : ℝ≥0∞) ≠ 0 := by
    simp only [ne_eq, Nat.cast_eq_zero, mul_eq_zero, not_or]; omega
  calc ((M₁ * M₂ : ℕ) : ℝ≥0∞)⁻¹ * _
      ≤ ((M₁ * M₂ : ℕ) : ℝ≥0∞)⁻¹ * (((M₁ * M₂ : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((ℓ : ℝ) * P)) := by
        gcongr
    _ = ENNReal.ofReal ((ℓ : ℝ) * P) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hM0 (ENNReal.natCast_ne_top _), one_mul]

end SuperletterCode

/-! ### Finite-sum false-alarm identity, pigeonhole, and uniform Bool² helpers -/

/-- Exact MGF identity for binary mismatched decoding:
    `∑_{b : Bool} exp(bsign b * t - log cosh t) = 2`. -/
lemma sum_bool_exp_sub_log_cosh (t : ℝ) :
    ∑ b : Bool, Real.exp (bsign b * t - Real.log (Real.cosh t)) = 2 := by
  have hpos : 0 < Real.cosh t := Real.cosh_pos t
  simp only [Fintype.sum_bool, bsign_true, bsign_false, one_mul, neg_one_mul]
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hpos, ← add_div, Real.cosh_eq]
  field_simp

/-- Finite-sum Markov bound for a single wrong codeword. -/
lemma card_false_alarm_le {N : ℕ} (T : Fin N → ℝ) (θ : ℝ) :
    (∑ u : Fin N → Bool,
      if (N : ℝ) * θ < ∑ j : Fin N, (bsign (u j) * T j - Real.log (Real.cosh (T j)))
      then (1 : ℝ≥0∞) else 0) ≤
    ((2 ^ N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ)) := by
  have hreal : (∑ u : Fin N → Bool,
      if (N : ℝ) * θ < ∑ j : Fin N, (bsign (u j) * T j - Real.log (Real.cosh (T j)))
      then (1 : ℝ) else 0) ≤
      ((2 ^ N : ℕ) : ℝ) * Real.exp (-(N : ℝ) * θ) := by
    have hpt : ∀ u : Fin N → Bool,
        (if (N : ℝ) * θ < ∑ j : Fin N, (bsign (u j) * T j - Real.log (Real.cosh (T j)))
         then (1 : ℝ) else 0) ≤
        Real.exp (-(N : ℝ) * θ) *
          ∏ j : Fin N, Real.exp (bsign (u j) * T j - Real.log (Real.cosh (T j))) := by
      intro u
      split_ifs with hlt
      · rw [← Real.exp_sum, ← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      · positivity
    calc ∑ u : Fin N → Bool, _
        ≤ ∑ u : Fin N → Bool, Real.exp (-(N : ℝ) * θ) *
            ∏ j : Fin N, Real.exp (bsign (u j) * T j - Real.log (Real.cosh (T j))) :=
          Finset.sum_le_sum fun u _ => hpt u
      _ = Real.exp (-(N : ℝ) * θ) *
            ∑ u : Fin N → Bool,
              ∏ j : Fin N, Real.exp (bsign (u j) * T j - Real.log (Real.cosh (T j))) := by
          rw [← Finset.mul_sum]
      _ = Real.exp (-(N : ℝ) * θ) *
            ∏ j : Fin N, ∑ b : Bool, Real.exp (bsign b * T j - Real.log (Real.cosh (T j))) := by
          congr 1
          exact (Fintype.prod_sum fun j b =>
            Real.exp (bsign b * T j - Real.log (Real.cosh (T j)))).symm
      _ = Real.exp (-(N : ℝ) * θ) * 2 ^ N := by
          simp only [sum_bool_exp_sub_log_cosh, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ((2 ^ N : ℕ) : ℝ) * Real.exp (-(N : ℝ) * θ) := by push_cast; ring
  have hlhs : (∑ u : Fin N → Bool,
      if (N : ℝ) * θ < ∑ j : Fin N, (bsign (u j) * T j - Real.log (Real.cosh (T j)))
      then (1 : ℝ≥0∞) else 0) =
      ENNReal.ofReal (∑ u : Fin N → Bool,
        if (N : ℝ) * θ < ∑ j : Fin N, (bsign (u j) * T j - Real.log (Real.cosh (T j)))
        then (1 : ℝ) else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => by split_ifs <;> norm_num)]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> simp
  rw [hlhs]
  calc ENNReal.ofReal _
      ≤ ENNReal.ofReal (((2 ^ N : ℕ) : ℝ) * Real.exp (-(N : ℝ) * θ)) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ((2 ^ N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Finite pigeonhole in `ℝ≥0∞`: if the average over a nonempty finite type is `≤ B`,
    some element has value `≤ B`. -/
lemma exists_le_of_avg_le {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ≥0∞} {B : ℝ≥0∞}
    (havg : (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i : ι, f i ≤ B) :
    ∃ i : ι, f i ≤ B := by
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨i₀, ?_⟩
  have hcard0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by
    simp only [ne_eq, Nat.cast_eq_zero]; exact Fintype.card_ne_zero
  have hcard_top : (Fintype.card ι : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hle_sum : (Fintype.card ι : ℝ≥0∞) * f i₀ ≤ ∑ i : ι, f i := by
    simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum Finset.univ f (f i₀)
      (fun i hi => hmin i hi)
  calc f i₀ = (Fintype.card ι : ℝ≥0∞)⁻¹ * ((Fintype.card ι : ℝ≥0∞) * f i₀) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hcard0 hcard_top, one_mul]
    _ ≤ (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i : ι, f i := mul_le_mul_right hle_sum _
    _ ≤ B := havg

/-- Averaging a function of a single row `c m` over `c : Fin M → α` equals averaging over `α`. -/
lemma avg_row_eq {M : ℕ} {α : Type*} [Fintype α] [Nonempty α] (m : Fin M) (f : α → ℝ≥0∞) :
    (Fintype.card (Fin M → α) : ℝ≥0∞)⁻¹ * ∑ c : Fin M → α, f (c m) =
      (Fintype.card α : ℝ≥0∞)⁻¹ * ∑ a : α, f a := by
  classical
  let e : (Fin M → α) ≃ α × ({k : Fin M // k ≠ m} → α) :=
    { toFun := fun c => (c m, fun k => c k.1)
      invFun := fun p k => if hk : k = m then p.1 else p.2 ⟨k, hk⟩
      left_inv := fun c => by funext k; by_cases hk : k = m <;> simp [hk]
      right_inv := fun ⟨a, g⟩ => Prod.ext (by simp) (funext fun ⟨k, hk⟩ => by simp [hk]) }
  rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv
    (Or.inl (by simp [Fintype.card_ne_zero])) (Or.inl (ENNReal.natCast_ne_top _))]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hinner : ∀ a : α, ∑ _g : {k : Fin M // k ≠ m} → α, f (e.symm (a, _g) m) =
      (Fintype.card ({k : Fin M // k ≠ m} → α) : ℝ≥0∞) * f a := by
    intro a; simp [e, nsmul_eq_mul]
  simp only [hinner, ← Finset.mul_sum]
  have hc0 : (Fintype.card ({k : Fin M // k ≠ m} → α) : ℝ≥0∞) ≠ 0 := by
    simp [Fintype.card_ne_zero]
  have hctop : (Fintype.card ({k : Fin M // k ≠ m} → α) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc (Fintype.card α : ℝ≥0∞)⁻¹ * (Fintype.card ({k : Fin M // k ≠ m} → α) : ℝ≥0∞)⁻¹ *
        ((Fintype.card ({k : Fin M // k ≠ m} → α) : ℝ≥0∞) * ∑ a : α, f a)
      = (Fintype.card α : ℝ≥0∞)⁻¹ *
          (((Fintype.card ({k : Fin M // k ≠ m} → α) : ℝ≥0∞)⁻¹ *
            (Fintype.card ({k : Fin M // k ≠ m} → α) : ℝ≥0∞)) * ∑ a : α, f a) := by ring
    _ = (Fintype.card α : ℝ≥0∞)⁻¹ * ∑ a : α, f a := by
        rw [ENNReal.inv_mul_cancel hc0 hctop, one_mul]

/-- Uniform probability measure on `Bool × Bool` (weight `1/4` on each of the 4 pairs). -/
noncomputable def unifBool2 : Measure (Bool × Bool) :=
  ((4 : ℝ≥0∞)⁻¹) • Measure.count

instance : IsProbabilityMeasure unifBool2 := by
  constructor
  simp [unifBool2, Measure.count_univ, ENNReal.inv_mul_cancel]

lemma integral_unifBool2_prod {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : (Bool × Bool) × α → ℝ}
    (hf_meas : Measurable f)
    (hf : ∀ u₁ u₂ : Bool, Integrable (fun z => f ((u₁, u₂), z)) μ) :
    ∫ x, f x ∂(unifBool2.prod μ) =
      (1 / 4 : ℝ) * ∑ u₁ : Bool, ∑ u₂ : Bool, ∫ z, f ((u₁, u₂), z) ∂μ := by
  have hint : Integrable f (unifBool2.prod μ) := by
    rw [integrable_prod_iff hf_meas.aestronglyMeasurable]
    exact ⟨Filter.Eventually.of_forall fun ⟨u₁, u₂⟩ => hf u₁ u₂, Integrable.of_finite⟩
  rw [integral_prod _ hint]
  simp only [unifBool2, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul, integral_count, tsum_fintype, Fintype.sum_prod_type]
  ring

/-- The product of `N` copies of `unifBool2` is the uniform counting measure on `Fin N → Bool × Bool`. -/
lemma pi_unifBool2_eq (N : ℕ) :
    Measure.pi (fun _ : Fin N => unifBool2) =
      (((4 ^ N : ℕ) : ℝ≥0∞)⁻¹) • (Measure.count : Measure (Fin N → Bool × Bool)) := by
  refine Measure.pi_eq (μ := fun _ : Fin N => unifBool2) fun s _ => ?_
  classical
  simp only [Measure.smul_apply, smul_eq_mul, Measure.count_apply_finite _ (Set.toFinite _), unifBool2]
  have heq : (Set.toFinite (Set.univ.pi s)).toFinset =
      Fintype.piFinset (fun j => (Set.toFinite (s j)).toFinset) := by
    ext x; simp [Fintype.mem_piFinset, Set.mem_pi]
  rw [heq, Fintype.card_piFinset, Nat.cast_prod, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow]
  congr 1
  norm_cast

/-- Finite average over `(u₁, u₂) ∈ (Fin N → Bool)²` of a `Measure.pi (noise n)` event
    equals the `Measure.pi (unifBool2.prod (noise n))` probability of the joint event. -/
lemma avg_bool2_eq_pi_prob {n N : ℕ} {g : (Bool × Bool) × BcBlock n → ℝ}
    (hg : Measurable g) (θ : ℝ) :
    (Fintype.card (Fin N → Bool) : ℝ≥0∞)⁻¹ *
      ∑ u₁ : Fin N → Bool, (Fintype.card (Fin N → Bool) : ℝ≥0∞)⁻¹ *
        ∑ u₂ : Fin N → Bool,
          (Measure.pi (fun _ : Fin N => BcFeedbackCode.noise n))
            {w | ∑ j : Fin N, g ((u₁ j, u₂ j), w j) ≤ (N : ℝ) * θ} =
    (Measure.pi (fun _ : Fin N => unifBool2.prod (BcFeedbackCode.noise n)))
      {ω : Fin N → (Bool × Bool) × BcBlock n | ∑ j : Fin N, g (ω j) ≤ (N : ℝ) * θ} := by
  have := noise_isProb n
  have hmp := measurePreserving_prod_pi (N := N) (μ := unifBool2) (ν := BcFeedbackCode.noise n)
  have hmeas_set : MeasurableSet
      {ω : Fin N → (Bool × Bool) × BcBlock n | ∑ j : Fin N, g (ω j) ≤ (N : ℝ) * θ} :=
    measurableSet_le (Finset.measurable_sum Finset.univ fun j _ =>
      hg.comp (measurable_pi_apply j)) measurable_const
  rw [← hmp.measure_preimage hmeas_set.nullMeasurableSet, Measure.prod_apply (hmp.measurable hmeas_set),
    pi_unifBool2_eq, lintegral_smul_measure, lintegral_count, tsum_fintype]
  let eU : (Fin N → Bool × Bool) ≃ (Fin N → Bool) × (Fin N → Bool) :=
    { toFun := fun f => (fun j => (f j).1, fun j => (f j).2)
      invFun := fun p j => (p.1 j, p.2 j)
      left_inv := fun f => by funext j; exact Prod.eta (f j)
      right_inv := fun ⟨a, b⟩ => rfl }
  rw [← Equiv.sum_comp eU.symm, Fintype.sum_prod_type]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
  have h4 : ((4 ^ N : ℕ) : ℝ≥0∞)⁻¹ = ((2 ^ N : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ N : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    congr 1; norm_cast; rw [← mul_pow]; norm_num
  rw [h4, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  rfl

/-- Average over `Ω = (Fin M₁ → Fin N → Bool) × (Fin M₂ → Fin N → Bool)` of a function depending
    only on `(c₁ m₁, c₂ m₂)` reduces to averaging over `(u₁, u₂) ∈ (Fin N → Bool)²`. -/
lemma avg_pair_row_eq {N M₁ M₂ : ℕ} (m₁ : Fin M₁) (m₂ : Fin M₂)
    (f : (Fin N → Bool) → (Fin N → Bool) → ℝ≥0∞) :
    (Fintype.card ((Fin M₁ → Fin N → Bool) × (Fin M₂ → Fin N → Bool)) : ℝ≥0∞)⁻¹ *
      ∑ c : (Fin M₁ → Fin N → Bool) × (Fin M₂ → Fin N → Bool), f (c.1 m₁) (c.2 m₂) =
    (Fintype.card (Fin N → Bool) : ℝ≥0∞)⁻¹ *
      ∑ u₁ : Fin N → Bool, (Fintype.card (Fin N → Bool) : ℝ≥0∞)⁻¹ *
        ∑ u₂ : Fin N → Bool, f u₁ u₂ := by
  rw [Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (ENNReal.natCast_ne_top _)),
    Fintype.sum_prod_type]
  rw [show (Fintype.card (Fin M₁ → Fin N → Bool) : ℝ≥0∞)⁻¹ *
        (Fintype.card (Fin M₂ → Fin N → Bool) : ℝ≥0∞)⁻¹ *
        ∑ c₁ : Fin M₁ → Fin N → Bool, ∑ c₂ : Fin M₂ → Fin N → Bool, f (c₁ m₁) (c₂ m₂) =
        (Fintype.card (Fin M₁ → Fin N → Bool) : ℝ≥0∞)⁻¹ *
          ∑ c₁ : Fin M₁ → Fin N → Bool,
            ((Fintype.card (Fin M₂ → Fin N → Bool) : ℝ≥0∞)⁻¹ *
              ∑ c₂ : Fin M₂ → Fin N → Bool, f (c₁ m₁) (c₂ m₂)) by
    simp only [← Finset.mul_sum, mul_assoc]]
  simp only [avg_row_eq m₂]
  exact avg_row_eq m₁ (fun u₁ => (Fintype.card (Fin N → Bool) : ℝ≥0∞)⁻¹ * ∑ u₂, f u₁ u₂)

end InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport
