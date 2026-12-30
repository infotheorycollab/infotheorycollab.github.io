import InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport.SuperletterCode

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

private abbrev Codebook (M₁ M₂ N : ℕ) := (Fin M₁ → Fin N → Bool) × (Fin M₂ → Fin N → Bool)

private lemma lintegral_finset_sum_sc {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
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

/-- Ensemble average of Receiver 1's missed-detection probability equals the `Measure.pi`
    lower-tail probability. -/
private lemma avg_miss1_eq {n N ℓ M₁ M₂ : ℕ} (S : BinaryFeedbackScheme n) (hn : 0 < n)
    (hNn : N * n ≤ ℓ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {F₁ F₂ : (Fin n → ℝ) → ℝ} (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (s₁ s₂ θ₁ θ₂ h₁ h₂ : ℝ) (m₁ : Fin M₁) (m₂ : Fin M₂)
    (g₁ : (Bool × Bool) × BcBlock n → ℝ)
    (hg₁_def : ∀ x, g₁ x = bsign x.1.1 * (s₁ * F₁ (S.output h₁ h₂ x.1.1 x.1.2 x.2).1) -
      Real.log (Real.cosh (s₁ * F₁ (S.output h₁ h₂ x.1.1 x.1.2 x.2).1)))
    (hg₁_meas : Measurable g₁) :
    (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ *
      ∑ c : Codebook M₁ M₂ N, BcFeedbackCode.noise ℓ
        {z | mismatchedScore F₁ s₁ hNn (c.1 m₁)
          ((superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ c.1 c.2).output h₁ h₂ m₁ m₂ z).1 ≤
          (N : ℝ) * θ₁} =
    (Measure.pi (fun _ : Fin N => unifBool2.prod (BcFeedbackCode.noise n)))
      {ω : Fin N → (Bool × Bool) × BcBlock n | ∑ j : Fin N, g₁ (ω j) ≤ (N : ℝ) * θ₁} := by
  let f1 : (Fin N → Bool) → (Fin N → Bool) → ℝ≥0∞ := fun u₁ u₂ =>
    (Measure.pi (fun _ : Fin N => BcFeedbackCode.noise n))
      {w | ∑ j : Fin N, g₁ ((u₁ j, u₂ j), w j) ≤ (N : ℝ) * θ₁}
  have heq : ∀ c : Codebook M₁ M₂ N,
      BcFeedbackCode.noise ℓ
        {z | mismatchedScore F₁ s₁ hNn (c.1 m₁)
          ((superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ c.1 c.2).output h₁ h₂ m₁ m₂ z).1 ≤
          (N : ℝ) * θ₁} = f1 (c.1 m₁) (c.2 m₂) := by
    intro c
    have hmp := measurePreserving_allSlices hNn
    have hmeas_set : MeasurableSet
        {w : Fin N → BcBlock n | ∑ j : Fin N, g₁ ((c.1 m₁ j, c.2 m₂ j), w j) ≤ (N : ℝ) * θ₁} :=
      measurableSet_le (Finset.measurable_sum Finset.univ fun j _ =>
        (hg₁_meas.comp (measurable_const.prodMk measurable_id)).comp (measurable_pi_apply j))
        measurable_const
    have hpre := hmp.measure_preimage hmeas_set.nullMeasurableSet
    dsimp only [f1]
    rw [← hpre]
    apply congrArg (BcFeedbackCode.noise ℓ)
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mismatchedScore, allSlices, hg₁_def]
    have hslice : ∀ j : Fin N,
        sliceVec hNn j
          ((superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ c.1 c.2).output h₁ h₂ m₁ m₂ z).1 =
        (S.output h₁ h₂ (c.1 m₁ j) (c.2 m₂ j) (sliceBlock hNn j z)).1 := fun j =>
      congrArg Prod.fst (sliceBlock_superletterCode_output S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂
        s₁ s₂ θ₁ θ₂ h₁ h₂ c.1 c.2 m₁ m₂ z j)
    simp only [hslice]
  simp only [heq]
  rw [avg_pair_row_eq m₁ m₂ f1, avg_bool2_eq_pi_prob hg₁_meas θ₁]

/-- Ensemble average of Receiver 2's missed-detection probability equals the `Measure.pi`
    lower-tail probability. -/
private lemma avg_miss2_eq {n N ℓ M₁ M₂ : ℕ} (S : BinaryFeedbackScheme n) (hn : 0 < n)
    (hNn : N * n ≤ ℓ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {F₁ F₂ : (Fin n → ℝ) → ℝ} (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (s₁ s₂ θ₁ θ₂ h₁ h₂ : ℝ) (m₁ : Fin M₁) (m₂ : Fin M₂)
    (g₂ : (Bool × Bool) × BcBlock n → ℝ)
    (hg₂_def : ∀ x, g₂ x = bsign x.1.2 * (s₂ * F₂ (S.output h₁ h₂ x.1.1 x.1.2 x.2).2) -
      Real.log (Real.cosh (s₂ * F₂ (S.output h₁ h₂ x.1.1 x.1.2 x.2).2)))
    (hg₂_meas : Measurable g₂) :
    (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ *
      ∑ c : Codebook M₁ M₂ N, BcFeedbackCode.noise ℓ
        {z | mismatchedScore F₂ s₂ hNn (c.2 m₂)
          ((superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ c.1 c.2).output h₁ h₂ m₁ m₂ z).2 ≤
          (N : ℝ) * θ₂} =
    (Measure.pi (fun _ : Fin N => unifBool2.prod (BcFeedbackCode.noise n)))
      {ω : Fin N → (Bool × Bool) × BcBlock n | ∑ j : Fin N, g₂ (ω j) ≤ (N : ℝ) * θ₂} := by
  let f2 : (Fin N → Bool) → (Fin N → Bool) → ℝ≥0∞ := fun u₁ u₂ =>
    (Measure.pi (fun _ : Fin N => BcFeedbackCode.noise n))
      {w | ∑ j : Fin N, g₂ ((u₁ j, u₂ j), w j) ≤ (N : ℝ) * θ₂}
  have heq : ∀ c : Codebook M₁ M₂ N,
      BcFeedbackCode.noise ℓ
        {z | mismatchedScore F₂ s₂ hNn (c.2 m₂)
          ((superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ c.1 c.2).output h₁ h₂ m₁ m₂ z).2 ≤
          (N : ℝ) * θ₂} = f2 (c.1 m₁) (c.2 m₂) := by
    intro c
    have hmp := measurePreserving_allSlices hNn
    have hmeas_set : MeasurableSet
        {w : Fin N → BcBlock n | ∑ j : Fin N, g₂ ((c.1 m₁ j, c.2 m₂ j), w j) ≤ (N : ℝ) * θ₂} :=
      measurableSet_le (Finset.measurable_sum Finset.univ fun j _ =>
        (hg₂_meas.comp (measurable_const.prodMk measurable_id)).comp (measurable_pi_apply j))
        measurable_const
    have hpre := hmp.measure_preimage hmeas_set.nullMeasurableSet
    dsimp only [f2]
    rw [← hpre]
    apply congrArg (BcFeedbackCode.noise ℓ)
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mismatchedScore, allSlices, hg₂_def]
    have hslice : ∀ j : Fin N,
        sliceVec hNn j
          ((superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ c.1 c.2).output h₁ h₂ m₁ m₂ z).2 =
        (S.output h₁ h₂ (c.1 m₁ j) (c.2 m₂ j) (sliceBlock hNn j z)).2 := fun j =>
      congrArg Prod.snd (sliceBlock_superletterCode_output S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂
        s₁ s₂ θ₁ θ₂ h₁ h₂ c.1 c.2 m₁ m₂ z j)
    simp only [hslice]
  simp only [heq]
  rw [avg_pair_row_eq m₁ m₂ f2, avg_bool2_eq_pi_prob hg₂_meas θ₂]

/-- Ensemble average of a single Receiver 1 false-alarm event (`m' ≠ m₁`) is at most `exp(-N θ₁)`. -/
private lemma avg_fa1_single_le {n N ℓ M₁ M₂ : ℕ} (S : BinaryFeedbackScheme n) (hn : 0 < n)
    (hNn : N * n ≤ ℓ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {F₁ F₂ : (Fin n → ℝ) → ℝ} (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (s₁ s₂ θ₁ θ₂ h₁ h₂ : ℝ) (m₁ : Fin M₁) (m₂ : Fin M₂) (m' : Fin M₁) (hm' : m' ≠ m₁) :
    (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ *
      ∑ c : Codebook M₁ M₂ N, BcFeedbackCode.noise ℓ
        {z | (N : ℝ) * θ₁ < mismatchedScore F₁ s₁ hNn (c.1 m')
          ((superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ c.1 c.2).output h₁ h₂ m₁ m₂ z).1} ≤
    ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₁)) := by
  classical
  let fa1 (c : Codebook M₁ M₂ N) : ℝ≥0∞ := BcFeedbackCode.noise ℓ
    {z | (N : ℝ) * θ₁ < mismatchedScore F₁ s₁ hNn (c.1 m')
      ((superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ c.1 c.2).output h₁ h₂ m₁ m₂ z).1}
  let e1 : (Fin M₁ → Fin N → Bool) ≃ (Fin N → Bool) × ({k : Fin M₁ // k ≠ m'} → Fin N → Bool) :=
    { toFun := fun c => (c m', fun k => c k.1)
      invFun := fun p k => if hk : k = m' then p.1 else p.2 ⟨k, hk⟩
      left_inv := fun c => by funext k; by_cases hk : k = m' <;> simp [hk]
      right_inv := fun ⟨a, g⟩ => Prod.ext (by simp) (funext fun ⟨k, hk⟩ => by simp [hk]) }
  have hfa_indep : ∀ (g : {k : Fin M₁ // k ≠ m'} → Fin N → Bool) (c₂ : Fin M₂ → Fin N → Bool),
      ∑ u : Fin N → Bool, fa1 (e1.symm (u, g), c₂) ≤
        ((2 ^ N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₁)) := by
    intro g c₂
    let T : BcBlock ℓ → Fin N → ℝ := fun z j =>
      s₁ * F₁ (S.output h₁ h₂ (g ⟨m₁, hm'.symm⟩ j) (c₂ m₂ j) (sliceBlock hNn j z)).1
    have hT_meas : ∀ j : Fin N, Measurable (fun z => T z j) := fun j =>
      (hF₁.comp (measurable_fst.comp
        ((S.measurable_output h₁ h₂ _ _).comp (measurable_sliceBlock hNn j)))).const_mul s₁
    have hmeas_u : ∀ u : Fin N → Bool, MeasurableSet {z : BcBlock ℓ | (N : ℝ) * θ₁ <
        ∑ j : Fin N, (bsign (u j) * T z j - Real.log (Real.cosh (T z j)))} := fun u =>
      measurableSet_lt measurable_const (Finset.measurable_sum Finset.univ fun j _ =>
        ((hT_meas j).const_mul (bsign (u j))).sub
          (Real.measurable_log.comp (Real.continuous_cosh.measurable.comp (hT_meas j))))
    have hfa_eq : ∀ u : Fin N → Bool,
        fa1 (e1.symm (u, g), c₂) =
        ∫⁻ z, (if (N : ℝ) * θ₁ < ∑ j : Fin N,
          (bsign (u j) * T z j - Real.log (Real.cosh (T z j)))
          then (1 : ℝ≥0∞) else 0) ∂BcFeedbackCode.noise ℓ := by
      intro u
      have hset_eq : {z : BcBlock ℓ | (N : ℝ) * θ₁ <
          mismatchedScore F₁ s₁ hNn (e1.symm (u, g) m')
            ((superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ (e1.symm (u, g)) c₂).output
              h₁ h₂ m₁ m₂ z).1} =
          {z : BcBlock ℓ | (N : ℝ) * θ₁ <
            ∑ j : Fin N, (bsign (u j) * T z j - Real.log (Real.cosh (T z j)))} := by
        ext z
        simp only [Set.mem_ofPred_eq, mismatchedScore]
        have hsum :
            ∑ j : Fin N, (bsign (e1.symm (u, g) m' j) * (s₁ * F₁ (sliceVec hNn j
              ((superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ (e1.symm (u, g)) c₂).output
                h₁ h₂ m₁ m₂ z).1)) - Real.log (Real.cosh (s₁ * F₁ (sliceVec hNn j
              ((superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ (e1.symm (u, g)) c₂).output
                h₁ h₂ m₁ m₂ z).1)))) =
            ∑ j : Fin N, (bsign (u j) * T z j - Real.log (Real.cosh (T z j))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hs := congrArg Prod.fst (sliceBlock_superletterCode_output S hn hNn hM₁ hM₂
            F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ h₁ h₂ (e1.symm (u, g)) c₂ m₁ m₂ z j)
          dsimp only [sliceBlock] at hs
          have h1 : e1.symm (u, g) m' = u := by simp [e1]
          have h2 : e1.symm (u, g) m₁ = g ⟨m₁, hm'.symm⟩ := by simp [e1, hm'.symm]
          rw [hs, h1, h2]; rfl
        rw [hsum]
      dsimp only [fa1]
      rw [hset_eq, ← lintegral_indicator_one (hmeas_u u)]; rfl
    simp only [hfa_eq]
    rw [← lintegral_finset_sum_sc _ (fun u _ => measurable_const.ite (hmeas_u u) measurable_const)]
    have := noise_isProb ℓ
    calc ∫⁻ z, ∑ u : Fin N → Bool, _ ∂BcFeedbackCode.noise ℓ
        ≤ ∫⁻ _z, (((2 ^ N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₁)))
            ∂BcFeedbackCode.noise ℓ :=
          lintegral_mono fun z => card_false_alarm_le (T z) θ₁
      _ = ((2 ^ N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₁)) := by simp
  have htot : ∑ c : Codebook M₁ M₂ N, fa1 c ≤
      (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₁)) := by
    simp only [Codebook, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hinner : ∀ c₂ : Fin M₂ → Fin N → Bool,
        ∑ c₁ : Fin M₁ → Fin N → Bool, fa1 (c₁, c₂) ≤
        (Fintype.card (Fin M₁ → Fin N → Bool) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₁)) := by
      intro c₂
      rw [← Equiv.sum_comp e1.symm, Fintype.sum_prod_type, Finset.sum_comm]
      calc ∑ g : {k : Fin M₁ // k ≠ m'} → Fin N → Bool, ∑ u : Fin N → Bool,
            fa1 (e1.symm (u, g), c₂)
          ≤ ∑ _g : {k : Fin M₁ // k ≠ m'} → Fin N → Bool,
              (((2 ^ N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₁))) :=
            Finset.sum_le_sum fun g _ => hfa_indep g c₂
        _ = (Fintype.card (Fin M₁ → Fin N → Bool) : ℝ≥0∞) *
              ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₁)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
            congr 1
            rw [Fintype.card_congr e1, Fintype.card_prod, Nat.cast_mul, mul_comm]
            simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc ∑ c₂ : Fin M₂ → Fin N → Bool, ∑ c₁ : Fin M₁ → Fin N → Bool, fa1 (c₁, c₂)
        ≤ ∑ _c₂ : Fin M₂ → Fin N → Bool,
            ((Fintype.card (Fin M₁ → Fin N → Bool) : ℝ≥0∞) *
              ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₁))) :=
          Finset.sum_le_sum fun c₂ _ => hinner c₂
      _ = (Fintype.card ((Fin M₁ → Fin N → Bool) × (Fin M₂ → Fin N → Bool)) : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₁)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card (Fin M₁ → Fin N → Bool) : ℝ≥0∞)]
  have hc0 : (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hctop : (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ * ∑ c : Codebook M₁ M₂ N, fa1 c
      ≤ (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ *
          ((Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₁))) := by
        gcongr
    _ = ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₁)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

/-- Ensemble average of a single Receiver 2 false-alarm event (`m' ≠ m₂`) is at most `exp(-N θ₂)`. -/
private lemma avg_fa2_single_le {n N ℓ M₁ M₂ : ℕ} (S : BinaryFeedbackScheme n) (hn : 0 < n)
    (hNn : N * n ≤ ℓ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {F₁ F₂ : (Fin n → ℝ) → ℝ} (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (s₁ s₂ θ₁ θ₂ h₁ h₂ : ℝ) (m₁ : Fin M₁) (m₂ : Fin M₂) (m' : Fin M₂) (hm' : m' ≠ m₂) :
    (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ *
      ∑ c : Codebook M₁ M₂ N, BcFeedbackCode.noise ℓ
        {z | (N : ℝ) * θ₂ < mismatchedScore F₂ s₂ hNn (c.2 m')
          ((superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ c.1 c.2).output h₁ h₂ m₁ m₂ z).2} ≤
    ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₂)) := by
  classical
  let fa2 (c : Codebook M₁ M₂ N) : ℝ≥0∞ := BcFeedbackCode.noise ℓ
    {z | (N : ℝ) * θ₂ < mismatchedScore F₂ s₂ hNn (c.2 m')
      ((superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ c.1 c.2).output h₁ h₂ m₁ m₂ z).2}
  let e2 : (Fin M₂ → Fin N → Bool) ≃ (Fin N → Bool) × ({k : Fin M₂ // k ≠ m'} → Fin N → Bool) :=
    { toFun := fun c => (c m', fun k => c k.1)
      invFun := fun p k => if hk : k = m' then p.1 else p.2 ⟨k, hk⟩
      left_inv := fun c => by funext k; by_cases hk : k = m' <;> simp [hk]
      right_inv := fun ⟨a, g⟩ => Prod.ext (by simp) (funext fun ⟨k, hk⟩ => by simp [hk]) }
  have hfa_indep : ∀ (c₁ : Fin M₁ → Fin N → Bool) (g : {k : Fin M₂ // k ≠ m'} → Fin N → Bool),
      ∑ u : Fin N → Bool, fa2 (c₁, e2.symm (u, g)) ≤
        ((2 ^ N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₂)) := by
    intro c₁ g
    let T : BcBlock ℓ → Fin N → ℝ := fun z j =>
      s₂ * F₂ (S.output h₁ h₂ (c₁ m₁ j) (g ⟨m₂, hm'.symm⟩ j) (sliceBlock hNn j z)).2
    have hT_meas : ∀ j : Fin N, Measurable (fun z => T z j) := fun j =>
      (hF₂.comp (measurable_snd.comp
        ((S.measurable_output h₁ h₂ _ _).comp (measurable_sliceBlock hNn j)))).const_mul s₂
    have hmeas_u : ∀ u : Fin N → Bool, MeasurableSet {z : BcBlock ℓ | (N : ℝ) * θ₂ <
        ∑ j : Fin N, (bsign (u j) * T z j - Real.log (Real.cosh (T z j)))} := fun u =>
      measurableSet_lt measurable_const (Finset.measurable_sum Finset.univ fun j _ =>
        ((hT_meas j).const_mul (bsign (u j))).sub
          (Real.measurable_log.comp (Real.continuous_cosh.measurable.comp (hT_meas j))))
    have hfa_eq : ∀ u : Fin N → Bool,
        fa2 (c₁, e2.symm (u, g)) =
        ∫⁻ z, (if (N : ℝ) * θ₂ < ∑ j : Fin N,
          (bsign (u j) * T z j - Real.log (Real.cosh (T z j)))
          then (1 : ℝ≥0∞) else 0) ∂BcFeedbackCode.noise ℓ := by
      intro u
      have hset_eq : {z : BcBlock ℓ | (N : ℝ) * θ₂ <
          mismatchedScore F₂ s₂ hNn (e2.symm (u, g) m')
            ((superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ c₁ (e2.symm (u, g))).output
              h₁ h₂ m₁ m₂ z).2} =
          {z : BcBlock ℓ | (N : ℝ) * θ₂ <
            ∑ j : Fin N, (bsign (u j) * T z j - Real.log (Real.cosh (T z j)))} := by
        ext z
        simp only [Set.mem_ofPred_eq, mismatchedScore]
        have hsum :
            ∑ j : Fin N, (bsign (e2.symm (u, g) m' j) * (s₂ * F₂ (sliceVec hNn j
              ((superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ c₁ (e2.symm (u, g))).output
                h₁ h₂ m₁ m₂ z).2)) - Real.log (Real.cosh (s₂ * F₂ (sliceVec hNn j
              ((superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ c₁ (e2.symm (u, g))).output
                h₁ h₂ m₁ m₂ z).2)))) =
            ∑ j : Fin N, (bsign (u j) * T z j - Real.log (Real.cosh (T z j))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hs := congrArg Prod.snd (sliceBlock_superletterCode_output S hn hNn hM₁ hM₂
            F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ h₁ h₂ c₁ (e2.symm (u, g)) m₁ m₂ z j)
          dsimp only [sliceBlock] at hs
          have h1 : e2.symm (u, g) m' = u := by simp [e2]
          have h2 : e2.symm (u, g) m₂ = g ⟨m₂, hm'.symm⟩ := by simp [e2, hm'.symm]
          rw [hs, h1, h2]; rfl
        rw [hsum]
      dsimp only [fa2]
      rw [hset_eq, ← lintegral_indicator_one (hmeas_u u)]; rfl
    simp only [hfa_eq]
    rw [← lintegral_finset_sum_sc _ (fun u _ => measurable_const.ite (hmeas_u u) measurable_const)]
    have := noise_isProb ℓ
    calc ∫⁻ z, ∑ u : Fin N → Bool, _ ∂BcFeedbackCode.noise ℓ
        ≤ ∫⁻ _z, (((2 ^ N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₂)))
            ∂BcFeedbackCode.noise ℓ :=
          lintegral_mono fun z => card_false_alarm_le (T z) θ₂
      _ = ((2 ^ N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₂)) := by simp
  have htot : ∑ c : Codebook M₁ M₂ N, fa2 c ≤
      (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₂)) := by
    simp only [Codebook, Fintype.sum_prod_type]
    have hinner : ∀ c₁ : Fin M₁ → Fin N → Bool,
        ∑ c₂ : Fin M₂ → Fin N → Bool, fa2 (c₁, c₂) ≤
        (Fintype.card (Fin M₂ → Fin N → Bool) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₂)) := by
      intro c₁
      rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type, Finset.sum_comm]
      calc ∑ g : {k : Fin M₂ // k ≠ m'} → Fin N → Bool, ∑ u : Fin N → Bool,
            fa2 (c₁, e2.symm (u, g))
          ≤ ∑ _g : {k : Fin M₂ // k ≠ m'} → Fin N → Bool,
              (((2 ^ N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₂))) :=
            Finset.sum_le_sum fun g _ => hfa_indep c₁ g
        _ = (Fintype.card (Fin M₂ → Fin N → Bool) : ℝ≥0∞) *
              ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₂)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
            congr 1
            rw [Fintype.card_congr e2, Fintype.card_prod, Nat.cast_mul, mul_comm]
            simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc ∑ c₁ : Fin M₁ → Fin N → Bool, ∑ c₂ : Fin M₂ → Fin N → Bool, fa2 (c₁, c₂)
        ≤ ∑ _c₁ : Fin M₁ → Fin N → Bool,
            ((Fintype.card (Fin M₂ → Fin N → Bool) : ℝ≥0∞) *
              ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₂))) :=
          Finset.sum_le_sum fun c₁ _ => hinner c₁
      _ = (Fintype.card ((Fin M₁ → Fin N → Bool) × (Fin M₂ → Fin N → Bool)) : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₂)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            Fintype.card_prod, Nat.cast_mul]
  have hc0 : (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hctop : (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ * ∑ c : Codebook M₁ M₂ N, fa2 c
      ≤ (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ *
          ((Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₂))) := by
        gcongr
    _ = ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₂)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

/-! ### Main Theorem: Lemma 3 (`lem:coding`) -/

/-- **Lemma 3 (`lem:coding`).** Superletter coding with a binary mismatched metric. -/
theorem isBcFbAchievable_of_mismatched {n : ℕ} (hn : 0 < n) (S : BinaryFeedbackScheme n)
    {h₁ h₂ E : ℝ} (hE : 0 < E)
    (heq : ∀ u₁ u₂ : Bool, S.condEnergy h₁ h₂ u₁ u₂ = ENNReal.ofReal E)
    {F₁ F₂ : (Fin n → ℝ) → ℝ} (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (hInt₁ : ∀ u₁ u₂ : Bool,
      Integrable (fun z => F₁ (S.output h₁ h₂ u₁ u₂ z).1) (BcFeedbackCode.noise n))
    (hInt₂ : ∀ u₁ u₂ : Bool,
      Integrable (fun z => F₂ (S.output h₁ h₂ u₁ u₂ z).2) (BcFeedbackCode.noise n))
    {s₁ s₂ : ℝ} (hμ₁ : 0 < S.mu1 h₁ h₂ F₁ s₁) (hμ₂ : 0 < S.mu2 h₁ h₂ F₂ s₂)
    {P R₁ R₂ : ℝ} (hP : 0 < P) (hP_le : P ≤ E / (n : ℝ))
    (hR₁0 : 0 ≤ R₁) (hR₂0 : 0 ≤ R₂)
    (hR₁ : R₁ < P * S.mu1 h₁ h₂ F₁ s₁ / (E * Real.log 2))
    (hR₂ : R₂ < P * S.mu2 h₁ h₂ F₂ s₂ / (E * Real.log 2)) :
    IsBcFbAchievable h₁ h₂ P R₁ R₂ := by
  have := noise_isProb n
  refine ⟨hR₁0, hR₂0, fun δ hδ => ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set lam : ℝ := (n : ℝ) * P / E with hlam_def
  have hlam_pos : 0 < lam := by positivity
  have hlam_le : lam ≤ 1 := by
    rw [hlam_def, div_le_one hE]
    have h1 := (le_div_iff₀ hnR).mp hP_le; linarith
  have hth1_lt : (n : ℝ) * R₁ * Real.log 2 / lam < S.mu1 h₁ h₂ F₁ s₁ := by
    rw [hlam_def, div_div_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) * P)]
    have h1 := (lt_div_iff₀ (by positivity : 0 < E * Real.log 2)).mp hR₁; nlinarith
  have hth2_lt : (n : ℝ) * R₂ * Real.log 2 / lam < S.mu2 h₁ h₂ F₂ s₂ := by
    rw [hlam_def, div_div_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) * P)]
    have h2 := (lt_div_iff₀ (by positivity : 0 < E * Real.log 2)).mp hR₂; nlinarith
  let θ₁ : ℝ := ((n : ℝ) * R₁ * Real.log 2 / lam + S.mu1 h₁ h₂ F₁ s₁) / 2
  let θ₂ : ℝ := ((n : ℝ) * R₂ * Real.log 2 / lam + S.mu2 h₁ h₂ F₂ s₂) / 2
  have hθ₁_pos : 0 < θ₁ := by
    have : 0 ≤ (n : ℝ) * R₁ * Real.log 2 / lam := by positivity
    dsimp only [θ₁]; linarith
  have hθ₂_pos : 0 < θ₂ := by
    have : 0 ≤ (n : ℝ) * R₂ * Real.log 2 / lam := by positivity
    dsimp only [θ₂]; linarith
  have hθ₁_lt : θ₁ < S.mu1 h₁ h₂ F₁ s₁ := by dsimp only [θ₁]; linarith
  have hθ₂_lt : θ₂ < S.mu2 h₁ h₂ F₂ s₂ := by dsimp only [θ₂]; linarith
  have hgap₁ : 0 < lam * θ₁ / (n : ℝ) - R₁ * Real.log 2 := by
    have h1 : (n : ℝ) * R₁ * Real.log 2 / lam < θ₁ := by dsimp only [θ₁]; linarith
    have h2 : (n : ℝ) * R₁ * Real.log 2 < lam * θ₁ := by
      have := (div_lt_iff₀ hlam_pos).mp h1; linarith
    have h3 : R₁ * Real.log 2 < lam * θ₁ / (n : ℝ) := by rw [lt_div_iff₀ hnR]; linarith
    linarith
  have hgap₂ : 0 < lam * θ₂ / (n : ℝ) - R₂ * Real.log 2 := by
    have h1 : (n : ℝ) * R₂ * Real.log 2 / lam < θ₂ := by dsimp only [θ₂]; linarith
    have h2 : (n : ℝ) * R₂ * Real.log 2 < lam * θ₂ := by
      have := (div_lt_iff₀ hlam_pos).mp h1; linarith
    have h3 : R₂ * Real.log 2 < lam * θ₂ / (n : ℝ) := by rw [lt_div_iff₀ hnR]; linarith
    linarith
  set ν := unifBool2.prod (BcFeedbackCode.noise n)
  let g₁ : (Bool × Bool) × BcBlock n → ℝ := fun x =>
    bsign x.1.1 * (s₁ * F₁ (S.output h₁ h₂ x.1.1 x.1.2 x.2).1) -
      Real.log (Real.cosh (s₁ * F₁ (S.output h₁ h₂ x.1.1 x.1.2 x.2).1))
  let g₂ : (Bool × Bool) × BcBlock n → ℝ := fun x =>
    bsign x.1.2 * (s₂ * F₂ (S.output h₁ h₂ x.1.1 x.1.2 x.2).2) -
      Real.log (Real.cosh (s₂ * F₂ (S.output h₁ h₂ x.1.1 x.1.2 x.2).2))
  have hg₁_meas : Measurable g₁ := by
    refine measurable_from_prod_countable_right fun ⟨u₁, u₂⟩ => ?_
    have hm : Measurable (fun z => s₁ * F₁ (S.output h₁ h₂ u₁ u₂ z).1) :=
      (hF₁.comp (measurable_fst.comp (S.measurable_output h₁ h₂ u₁ u₂))).const_mul s₁
    exact (hm.const_mul (bsign u₁)).sub
      (Real.measurable_log.comp (Real.continuous_cosh.measurable.comp hm))
  have hg₂_meas : Measurable g₂ := by
    refine measurable_from_prod_countable_right fun ⟨u₁, u₂⟩ => ?_
    have hm : Measurable (fun z => s₂ * F₂ (S.output h₁ h₂ u₁ u₂ z).2) :=
      (hF₂.comp (measurable_snd.comp (S.measurable_output h₁ h₂ u₁ u₂))).const_mul s₂
    exact (hm.const_mul (bsign u₂)).sub
      (Real.measurable_log.comp (Real.continuous_cosh.measurable.comp hm))
  have hg₁_int_u : ∀ u₁ u₂ : Bool, Integrable (fun z => g₁ ((u₁, u₂), z)) (BcFeedbackCode.noise n) := by
    intro u₁ u₂
    have hm : Measurable (fun z => s₁ * F₁ (S.output h₁ h₂ u₁ u₂ z).1) :=
      (hF₁.comp (measurable_fst.comp (S.measurable_output h₁ h₂ u₁ u₂))).const_mul s₁
    have hmeas : Measurable (fun z => g₁ ((u₁, u₂), z)) :=
      (hm.const_mul (bsign u₁)).sub
        (Real.measurable_log.comp (Real.continuous_cosh.measurable.comp hm))
    refine ((hInt₁ u₁ u₂).abs.const_mul (2 * |s₁|)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    calc |g₁ ((u₁, u₂), z)| ≤ 2 * |s₁ * F₁ (S.output h₁ h₂ u₁ u₂ z).1| :=
          abs_mul_sub_log_cosh_le (by rw [abs_bsign])
      _ = 2 * |s₁| * |F₁ (S.output h₁ h₂ u₁ u₂ z).1| := by rw [abs_mul]; ring
  have hg₂_int_u : ∀ u₁ u₂ : Bool, Integrable (fun z => g₂ ((u₁, u₂), z)) (BcFeedbackCode.noise n) := by
    intro u₁ u₂
    have hm : Measurable (fun z => s₂ * F₂ (S.output h₁ h₂ u₁ u₂ z).2) :=
      (hF₂.comp (measurable_snd.comp (S.measurable_output h₁ h₂ u₁ u₂))).const_mul s₂
    have hmeas : Measurable (fun z => g₂ ((u₁, u₂), z)) :=
      (hm.const_mul (bsign u₂)).sub
        (Real.measurable_log.comp (Real.continuous_cosh.measurable.comp hm))
    refine ((hInt₂ u₁ u₂).abs.const_mul (2 * |s₂|)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    calc |g₂ ((u₁, u₂), z)| ≤ 2 * |s₂ * F₂ (S.output h₁ h₂ u₁ u₂ z).2| :=
          abs_mul_sub_log_cosh_le (by rw [abs_bsign])
      _ = 2 * |s₂| * |F₂ (S.output h₁ h₂ u₁ u₂ z).2| := by rw [abs_mul]; ring
  have hg₁_int : Integrable g₁ ν := by
    rw [integrable_prod_iff hg₁_meas.aestronglyMeasurable]
    exact ⟨Filter.Eventually.of_forall fun ⟨u₁, u₂⟩ => hg₁_int_u u₁ u₂, Integrable.of_finite⟩
  have hg₂_int : Integrable g₂ ν := by
    rw [integrable_prod_iff hg₂_meas.aestronglyMeasurable]
    exact ⟨Filter.Eventually.of_forall fun ⟨u₁, u₂⟩ => hg₂_int_u u₁ u₂, Integrable.of_finite⟩
  have hg₁_mean : ∫ x, g₁ x ∂ν = S.mu1 h₁ h₂ F₁ s₁ :=
    integral_unifBool2_prod hg₁_meas hg₁_int_u
  have hg₂_mean : ∫ x, g₂ x ∂ν = S.mu2 h₁ h₂ F₂ s₂ :=
    integral_unifBool2_prod hg₂_meas hg₂_int_u
  obtain ⟨N₁, hN₁⟩ := wlln_pi_lower_tail hg₁_meas hg₁_int (θ := θ₁) (by rw [hg₁_mean]; exact hθ₁_lt)
    (δ / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := wlln_pi_lower_tail hg₂_meas hg₂_int (θ := θ₂) (by rw [hg₂_mean]; exact hθ₂_lt)
    (δ / 4) (by positivity)
  obtain ⟨L_wlln, hL_wlln⟩ := exists_nat_gt (((max N₁ N₂ : ℝ) + 1) * (n : ℝ) / lam)
  obtain ⟨L_fa1, hL_fa1⟩ := exists_nat_gt ((Real.log (4 / δ) + θ₁) / (lam * θ₁ / (n : ℝ) - R₁ * Real.log 2))
  obtain ⟨L_fa2, hL_fa2⟩ := exists_nat_gt ((Real.log (4 / δ) + θ₂) / (lam * θ₂ / (n : ℝ) - R₂ * Real.log 2))
  refine ⟨max L_wlln (max L_fa1 L_fa2), fun ℓ hℓ => ?_⟩
  set N : ℕ := ⌊lam * (ℓ : ℝ) / (n : ℝ)⌋₊
  set M₁ : ℕ := max 1 ⌊(2 : ℝ) ^ ((ℓ : ℝ) * R₁)⌋₊
  set M₂ : ℕ := max 1 ⌊(2 : ℝ) ^ ((ℓ : ℝ) * R₂)⌋₊
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (by positivity)
  have hM₂ : 0 < M₂ := Nat.pos_of_ne_zero (by positivity)
  have hN_le_real : (N : ℝ) ≤ lam * (ℓ : ℝ) / (n : ℝ) := Nat.floor_le (by positivity)
  have hN_gt_real : lam * (ℓ : ℝ) / (n : ℝ) - 1 < (N : ℝ) := by
    have := Nat.lt_floor_add_one (lam * (ℓ : ℝ) / (n : ℝ)); linarith
  have hNn : N * n ≤ ℓ := by
    have h1 : (N : ℝ) * (n : ℝ) ≤ (ℓ : ℝ) := by
      calc (N : ℝ) * (n : ℝ) ≤ (lam * (ℓ : ℝ) / (n : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hN_le_real hnR.le
        _ = lam * (ℓ : ℝ) := by field_simp
        _ ≤ 1 * (ℓ : ℝ) := mul_le_mul_of_nonneg_right hlam_le (Nat.cast_nonneg ℓ)
        _ = (ℓ : ℝ) := one_mul _
    exact_mod_cast h1
  have hNE : (N : ℝ) * E ≤ (ℓ : ℝ) * P := by
    calc (N : ℝ) * E ≤ (lam * (ℓ : ℝ) / (n : ℝ)) * E := mul_le_mul_of_nonneg_right hN_le_real hE.le
      _ = (ℓ : ℝ) * P := by rw [hlam_def]; field_simp
  have hN_ge_max : max N₁ N₂ ≤ N := by
    have hℓ_gt : ((max N₁ N₂ : ℝ) + 1) * (n : ℝ) / lam < (ℓ : ℝ) :=
      lt_of_lt_of_le hL_wlln (Nat.cast_le.mpr (le_trans (le_max_left _ _) hℓ))
    have h1 : (max N₁ N₂ : ℝ) + 1 < lam * (ℓ : ℝ) / (n : ℝ) := by
      rw [div_lt_iff₀ hlam_pos] at hℓ_gt; rw [lt_div_iff₀ hnR]; linarith
    have h2 : ((max N₁ N₂ : ℕ) : ℝ) < (N : ℝ) := by rw [Nat.cast_max]; linarith
    exact Nat.le_of_lt (Nat.cast_lt.mp h2)
  have hfa_bound_aux : ∀ (R θ : ℝ) (M : ℕ), 0 ≤ R → 0 < θ →
      0 < lam * θ / (n : ℝ) - R * Real.log 2 →
      (M : ℝ) ≤ Real.exp ((ℓ : ℝ) * R * Real.log 2) →
      (Real.log (4 / δ) + θ) / (lam * θ / (n : ℝ) - R * Real.log 2) < (ℓ : ℝ) →
      (M : ℝ) * Real.exp (-(N : ℝ) * θ) ≤ δ / 4 := by
    intro R θ M _ hθp hgap hMle hℓgt
    have hexp_le : (ℓ : ℝ) * R * Real.log 2 + (-(N : ℝ) * θ) ≤ -Real.log (4 / δ) := by
      have h1 : Real.log (4 / δ) + θ < (ℓ : ℝ) * (lam * θ / (n : ℝ) - R * Real.log 2) := by
        have := (div_lt_iff₀ hgap).mp hℓgt; linarith
      have h2 : (lam * (ℓ : ℝ) / (n : ℝ) - 1) * θ < (N : ℝ) * θ :=
        mul_lt_mul_of_pos_right hN_gt_real hθp
      have h3 : (lam * (ℓ : ℝ) / (n : ℝ)) * θ = (ℓ : ℝ) * (lam * θ / (n : ℝ)) := by ring
      linarith
    calc (M : ℝ) * Real.exp (-(N : ℝ) * θ)
        ≤ Real.exp ((ℓ : ℝ) * R * Real.log 2) * Real.exp (-(N : ℝ) * θ) :=
          mul_le_mul_of_nonneg_right hMle (Real.exp_pos _).le
      _ = Real.exp ((ℓ : ℝ) * R * Real.log 2 + (-(N : ℝ) * θ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-Real.log (4 / δ)) := Real.exp_le_exp.mpr hexp_le
      _ = δ / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hM_le_exp : ∀ (R : ℝ), 0 ≤ R →
      ((max 1 ⌊(2 : ℝ) ^ ((ℓ : ℝ) * R)⌋₊ : ℕ) : ℝ) ≤ Real.exp ((ℓ : ℝ) * R * Real.log 2) := by
    intro R hR0
    have hpow : (2 : ℝ) ^ ((ℓ : ℝ) * R) = Real.exp ((ℓ : ℝ) * R * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    simp only [Nat.cast_max, Nat.cast_one]
    exact max_le (Real.one_le_exp (by positivity)) ((Nat.floor_le (by positivity)).trans_eq hpow)
  have hfa1_bound : (M₁ : ℝ) * Real.exp (-(N : ℝ) * θ₁) ≤ δ / 4 :=
    hfa_bound_aux R₁ θ₁ M₁ hR₁0 hθ₁_pos hgap₁ (hM_le_exp R₁ hR₁0)
      (lt_of_lt_of_le hL_fa1 (Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓ)))
  have hfa2_bound : (M₂ : ℝ) * Real.exp (-(N : ℝ) * θ₂) ≤ δ / 4 :=
    hfa_bound_aux R₂ θ₂ M₂ hR₂0 hθ₂_pos hgap₂ (hM_le_exp R₂ hR₂0)
      (lt_of_lt_of_le hL_fa2 (Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hℓ)))
  let mkCode : Codebook M₁ M₂ N → BcFeedbackCode ℓ M₁ M₂ := fun c =>
    superletterCode S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ c.1 c.2
  have havg_per_msg : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂),
      (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ *
        ∑ c : Codebook M₁ M₂ N, (mkCode c).errorProb h₁ h₂ m₁ m₂ ≤ ENNReal.ofReal δ := by
    intro m₁ m₂
    let miss1 (c : Codebook M₁ M₂ N) : ℝ≥0∞ := BcFeedbackCode.noise ℓ
      {z | mismatchedScore F₁ s₁ hNn (c.1 m₁) ((mkCode c).output h₁ h₂ m₁ m₂ z).1 ≤ (N : ℝ) * θ₁}
    let miss2 (c : Codebook M₁ M₂ N) : ℝ≥0∞ := BcFeedbackCode.noise ℓ
      {z | mismatchedScore F₂ s₂ hNn (c.2 m₂) ((mkCode c).output h₁ h₂ m₁ m₂ z).2 ≤ (N : ℝ) * θ₂}
    let fa1 (c : Codebook M₁ M₂ N) (m' : Fin M₁) : ℝ≥0∞ := BcFeedbackCode.noise ℓ
      {z | (N : ℝ) * θ₁ < mismatchedScore F₁ s₁ hNn (c.1 m') ((mkCode c).output h₁ h₂ m₁ m₂ z).1}
    let fa2 (c : Codebook M₁ M₂ N) (m' : Fin M₂) : ℝ≥0∞ := BcFeedbackCode.noise ℓ
      {z | (N : ℝ) * θ₂ < mismatchedScore F₂ s₂ hNn (c.2 m') ((mkCode c).output h₁ h₂ m₁ m₂ z).2}
    have herr_le : ∀ c : Codebook M₁ M₂ N,
        (mkCode c).errorProb h₁ h₂ m₁ m₂ ≤
          miss1 c + (∑ m' ∈ Finset.univ.erase m₁, fa1 c m') +
          miss2 c + (∑ m' ∈ Finset.univ.erase m₂, fa2 c m') := by
      intro c
      unfold BcFeedbackCode.errorProb
      have hsub : {z : BcBlock ℓ | (mkCode c).dec₁ ((mkCode c).output h₁ h₂ m₁ m₂ z).1 ≠ m₁ ∨
          (mkCode c).dec₂ ((mkCode c).output h₁ h₂ m₁ m₂ z).2 ≠ m₂} ⊆
          ({z | mismatchedScore F₁ s₁ hNn (c.1 m₁) ((mkCode c).output h₁ h₂ m₁ m₂ z).1 ≤ (N : ℝ) * θ₁} ∪
           ⋃ m' ∈ Finset.univ.erase m₁,
             {z | (N : ℝ) * θ₁ < mismatchedScore F₁ s₁ hNn (c.1 m') ((mkCode c).output h₁ h₂ m₁ m₂ z).1}) ∪
          ({z | mismatchedScore F₂ s₂ hNn (c.2 m₂) ((mkCode c).output h₁ h₂ m₁ m₂ z).2 ≤ (N : ℝ) * θ₂} ∪
           ⋃ m' ∈ Finset.univ.erase m₂,
             {z | (N : ℝ) * θ₂ < mismatchedScore F₂ s₂ hNn (c.2 m') ((mkCode c).output h₁ h₂ m₁ m₂ z).2}) := by
        intro z hz
        rcases hz with h1 | h2
        · left
          rcases thresholdDecoder_ne_imp hM₁ F₁ s₁ θ₁ hNn c.1 m₁ _ h1 with hm | ⟨m', hne, hlt⟩
          · exact Or.inl hm
          · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m'⟩) hlt)
        · right
          rcases thresholdDecoder_ne_imp hM₂ F₂ s₂ θ₂ hNn c.2 m₂ _ h2 with hm | ⟨m', hne, hlt⟩
          · exact Or.inl hm
          · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m'⟩) hlt)
      calc BcFeedbackCode.noise ℓ _
          ≤ BcFeedbackCode.noise ℓ _ := measure_mono hsub
        _ ≤ (miss1 c + BcFeedbackCode.noise ℓ (⋃ m' ∈ Finset.univ.erase m₁, _)) +
            (miss2 c + BcFeedbackCode.noise ℓ (⋃ m' ∈ Finset.univ.erase m₂, _)) :=
            le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) (measure_union_le _ _))
        _ ≤ (miss1 c + ∑ m' ∈ Finset.univ.erase m₁, fa1 c m') +
            (miss2 c + ∑ m' ∈ Finset.univ.erase m₂, fa2 c m') :=
            add_le_add (add_le_add_right (measure_biUnion_finset_le _ _) _)
              (add_le_add_right (measure_biUnion_finset_le _ _) _)
        _ = miss1 c + (∑ m' ∈ Finset.univ.erase m₁, fa1 c m') +
            miss2 c + (∑ m' ∈ Finset.univ.erase m₂, fa2 c m') := by ring
    have hmiss1_avg : (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ *
        ∑ c : Codebook M₁ M₂ N, miss1 c ≤ ENNReal.ofReal (δ / 4) := by
      rw [avg_miss1_eq S hn hNn hM₁ hM₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ h₁ h₂ m₁ m₂ g₁ (fun _ => rfl) hg₁_meas]
      exact hN₁ N (le_trans (le_max_left _ _) hN_ge_max)
    have hmiss2_avg : (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ *
        ∑ c : Codebook M₁ M₂ N, miss2 c ≤ ENNReal.ofReal (δ / 4) := by
      rw [avg_miss2_eq S hn hNn hM₁ hM₂ hF₁ hF₂ s₁ s₂ θ₁ θ₂ h₁ h₂ m₁ m₂ g₂ (fun _ => rfl) hg₂_meas]
      exact hN₂ N (le_trans (le_max_right _ _) hN_ge_max)
    have hfa1_sum : (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ *
        ∑ c : Codebook M₁ M₂ N, ∑ m' ∈ Finset.univ.erase m₁, fa1 c m' ≤ ENNReal.ofReal (δ / 4) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      calc ∑ m' ∈ Finset.univ.erase m₁, (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ *
            ∑ c : Codebook M₁ M₂ N, fa1 c m'
          ≤ ∑ _m' ∈ Finset.univ.erase m₁, ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₁)) :=
            Finset.sum_le_sum fun m' hm' => avg_fa1_single_le S hn hNn hM₁ hM₂ hF₁ hF₂
              s₁ s₂ θ₁ θ₂ h₁ h₂ m₁ m₂ m' (Finset.mem_erase.mp hm').1
        _ = ((Finset.univ.erase m₁).card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₁)) := by
            simp [nsmul_eq_mul]
        _ ≤ (M₁ : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₁)) := by
            gcongr; exact le_trans Finset.card_erase_le (by simp)
        _ = ENNReal.ofReal ((M₁ : ℝ) * Real.exp (-(N : ℝ) * θ₁)) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg M₁), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (δ / 4) := ENNReal.ofReal_le_ofReal hfa1_bound
    have hfa2_sum : (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ *
        ∑ c : Codebook M₁ M₂ N, ∑ m' ∈ Finset.univ.erase m₂, fa2 c m' ≤ ENNReal.ofReal (δ / 4) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      calc ∑ m' ∈ Finset.univ.erase m₂, (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ *
            ∑ c : Codebook M₁ M₂ N, fa2 c m'
          ≤ ∑ _m' ∈ Finset.univ.erase m₂, ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₂)) :=
            Finset.sum_le_sum fun m' hm' => avg_fa2_single_le S hn hNn hM₁ hM₂ hF₁ hF₂
              s₁ s₂ θ₁ θ₂ h₁ h₂ m₁ m₂ m' (Finset.mem_erase.mp hm').1
        _ = ((Finset.univ.erase m₂).card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₂)) := by
            simp [nsmul_eq_mul]
        _ ≤ (M₂ : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(N : ℝ) * θ₂)) := by
            gcongr; exact le_trans Finset.card_erase_le (by simp)
        _ = ENNReal.ofReal ((M₂ : ℝ) * Real.exp (-(N : ℝ) * θ₂)) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg M₂), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (δ / 4) := ENNReal.ofReal_le_ofReal hfa2_bound
    calc (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ *
          ∑ c : Codebook M₁ M₂ N, (mkCode c).errorProb h₁ h₂ m₁ m₂
        ≤ (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ * ∑ c : Codebook M₁ M₂ N,
            (miss1 c + (∑ m' ∈ Finset.univ.erase m₁, fa1 c m') +
             miss2 c + (∑ m' ∈ Finset.univ.erase m₂, fa2 c m')) :=
          mul_le_mul_right (Finset.sum_le_sum fun c _ => herr_le c) _
      _ = (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ * ∑ c : Codebook M₁ M₂ N, miss1 c +
          (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ *
            ∑ c : Codebook M₁ M₂ N, ∑ m' ∈ Finset.univ.erase m₁, fa1 c m' +
          (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ * ∑ c : Codebook M₁ M₂ N, miss2 c +
          (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ *
            ∑ c : Codebook M₁ M₂ N, ∑ m' ∈ Finset.univ.erase m₂, fa2 c m' := by
          simp only [Finset.sum_add_distrib, mul_add]
      _ ≤ ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) +
          ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) := by gcongr
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  have havg_all : (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ *
      ∑ c : Codebook M₁ M₂ N, (mkCode c).avgErrorProb h₁ h₂ ≤ ENNReal.ofReal δ := by
    unfold BcFeedbackCode.avgErrorProb
    have hcomm : (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ *
        ∑ c : Codebook M₁ M₂ N, ((M₁ * M₂ : ℕ) : ℝ≥0∞)⁻¹ * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
          (mkCode c).errorProb h₁ h₂ m₁ m₂ =
        ((M₁ * M₂ : ℕ) : ℝ≥0∞)⁻¹ * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
          ((Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹ *
            ∑ c : Codebook M₁ M₂ N, (mkCode c).errorProb h₁ h₂ m₁ m₂) := by
      simp only [← Finset.mul_sum]
      rw [← mul_assoc, mul_comm (Fintype.card (Codebook M₁ M₂ N) : ℝ≥0∞)⁻¹, mul_assoc]
      congr 1; congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m₁ _ => Finset.sum_comm
    rw [hcomm]
    have hM0 : ((M₁ * M₂ : ℕ) : ℝ≥0∞) ≠ 0 := by
      simp only [ne_eq, Nat.cast_eq_zero, mul_eq_zero, not_or]; omega
    calc ((M₁ * M₂ : ℕ) : ℝ≥0∞)⁻¹ * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, _
        ≤ ((M₁ * M₂ : ℕ) : ℝ≥0∞)⁻¹ * ∑ _m₁ : Fin M₁, ∑ _m₂ : Fin M₂, ENNReal.ofReal δ := by
          gcongr with m₁ _ m₂ _
          exact havg_per_msg m₁ m₂
      _ = ((M₁ * M₂ : ℕ) : ℝ≥0∞)⁻¹ * (((M₁ * M₂ : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ) := by
          simp [nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      _ = ENNReal.ofReal δ := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hM0 (ENNReal.natCast_ne_top _), one_mul]
  obtain ⟨c, hc⟩ := exists_le_of_avg_le havg_all
  exact ⟨mkCode c, superletterCode_satisfiesPower S hn hNn hM₁ hM₂ F₁ F₂ hF₁ hF₂
    s₁ s₂ θ₁ θ₂ h₁ h₂ E P heq hNE c.1 c.2, hc⟩

end InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport
