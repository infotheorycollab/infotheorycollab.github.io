import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.CitedFinite
import Mathlib.Analysis.Convex.Combination

/-! # Time sharing

A test on the first letters and a test on the next letters are run side by side. The set of
achievable pairs of rate and exponent is therefore convex, and the exponent is continuous from the
right at every positive rate. -/

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem DetAchievable.of_forall_exp {P Q : Measure (X × Y)} {R E : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → DetAchievable P Q R (E - δ)) : DetAchievable P Q R E := by
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨M, T, h1, h2, h3⟩ := hN n hn
  exact ⟨M, T, h1, by linarith, by rwa [show E - ε = E - ε / 2 - ε / 2 by ring]⟩

/-- The three groups of letters: those of the first test, those of the second, and the rest. -/
def groupEquiv {n a b : ℕ} (h : a + b ≤ n) : (Fin a ⊕ Fin b) ⊕ Fin (n - (a + b)) ≃ Fin n :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h)))

/-- Two disjoint groups of letters are independent blocks. -/
theorem map_groups {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    {n a b : ℕ} (h : a + b ≤ n) :
    (Measure.pi fun _ : Fin n => P).map (fun z => (fun i => z (groupEquiv h (.inl (.inl i))),
      fun i => z (groupEquiv h (.inl (.inr i))))) =
      (Measure.pi fun _ : Fin a => P).prod (Measure.pi fun _ : Fin b => P) := by
  have h1 := measurePreserving_piCongrLeft (fun _ : Fin n => P) (groupEquiv h)
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : (Fin a ⊕ Fin b) ⊕ Fin (n - (a + b)) => P)
  have h3 := measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => P)
  have h4 := h3.comp (measurePreserving_fst.comp (h2.comp h1.symm))
  rw [← h4.map_eq]
  rfl

/-- Run two tests on disjoint groups of letters. -/
def DetTest.share {n a b M₁ M₂ : ℕ} (h : a + b ≤ n) (T₁ : DetTest X Y a M₁)
    (T₂ : DetTest X Y b M₂) : DetTest X Y n (M₁ * M₂) where
  enc x := finProdFinEquiv (T₁.enc fun i => x (groupEquiv h (.inl (.inl i))),
    T₂.enc fun i => x (groupEquiv h (.inl (.inr i))))
  measurable_enc := (measurable_of_finite _).comp
    ((T₁.measurable_enc.comp (by fun_prop)).prodMk (T₂.measurable_enc.comp (by fun_prop)))
  region := {q | ((finProdFinEquiv.symm q.1).1, fun i => q.2 (groupEquiv h (.inl (.inl i)))) ∈
      T₁.region ∧ ((finProdFinEquiv.symm q.1).2, fun i => q.2 (groupEquiv h (.inl (.inr i)))) ∈
      T₂.region}
  measurableSet_region := by
    have h1 : Measurable fun q : Fin (M₁ * M₂) × (Fin n → Y) => (finProdFinEquiv.symm q.1).1 :=
      (measurable_of_finite fun m : Fin (M₁ * M₂) => (finProdFinEquiv.symm m).1).comp measurable_fst
    have h2 : Measurable fun q : Fin (M₁ * M₂) × (Fin n → Y) => (finProdFinEquiv.symm q.1).2 :=
      (measurable_of_finite fun m : Fin (M₁ * M₂) => (finProdFinEquiv.symm m).2).comp measurable_fst
    exact ((h1.prodMk (by fun_prop)) T₁.measurableSet_region).inter
      ((h2.prodMk (by fun_prop)) T₂.measurableSet_region)

/-- The pairs of blocks that a test accepts. -/
def DetTest.accSet {n M : ℕ} (T : DetTest X Y n M) : Set (Fin n → X × Y) :=
  {w | (T.enc fun i => (w i).1, fun i => (w i).2) ∈ T.region}

theorem DetTest.measurableSet_pair {n M : ℕ} (T : DetTest X Y n M) :
    MeasurableSet {z : (Fin n → X) × (Fin n → Y) | (T.enc z.1, z.2) ∈ T.region} :=
  ((T.measurable_enc.comp measurable_fst).prodMk measurable_snd) T.measurableSet_region

theorem DetTest.measurableSet_accSet {n M : ℕ} (T : DetTest X Y n M) : MeasurableSet T.accSet :=
  measurable_unzip n T.measurableSet_pair

theorem DetTest.accept_eq {n M : ℕ} (T : DetTest X Y n M) (P : Measure (X × Y)) :
    T.accept P = (Measure.pi fun _ : Fin n => P).real T.accSet := by
  rw [DetTest.accept, blockLaw, map_measureReal_apply (measurable_unzip n) T.measurableSet_pair]
  rfl

theorem DetTest.accept_share {n a b M₁ M₂ : ℕ} (h : a + b ≤ n) (T₁ : DetTest X Y a M₁)
    (T₂ : DetTest X Y b M₂) (P : Measure (X × Y)) [IsProbabilityMeasure P] :
    (T₁.share h T₂).accept P = T₁.accept P * T₂.accept P := by
  have hm : Measurable fun z : Fin n → X × Y => (fun i => z (groupEquiv h (.inl (.inl i))),
      fun i => z (groupEquiv h (.inl (.inr i)))) := by fun_prop
  have hs : (T₁.share h T₂).accSet = (fun z : Fin n → X × Y =>
      (fun i => z (groupEquiv h (.inl (.inl i))), fun i => z (groupEquiv h (.inl (.inr i))))) ⁻¹'
      (T₁.accSet ×ˢ T₂.accSet) := by
    ext z
    simp only [DetTest.accSet, DetTest.share, Set.mem_setOf_eq, Equiv.symm_apply_apply,
      Set.mem_preimage, Set.mem_prod]
  rw [DetTest.accept_eq, DetTest.accept_eq, DetTest.accept_eq, hs,
    ← map_measureReal_apply hm (T₁.measurableSet_accSet.prod T₂.measurableSet_accSet), map_groups,
    measureReal_prod_prod]

theorem floor_mul_ge {w c : ℝ} (hw : 0 ≤ w) (n : ℕ) :
    n * (w * c) - |c| ≤ (⌊w * n⌋₊ : ℝ) * c := by
  have h1 := Nat.floor_le (mul_nonneg hw (Nat.cast_nonneg (α := ℝ) n))
  have h2 := (Nat.lt_floor_add_one (w * n)).le
  have h3 : |((⌊w * n⌋₊ : ℝ) - w * n) * c| ≤ 1 * |c| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg c)
  have h4 := (abs_le.mp h3).1
  linarith

/-- **Time sharing.** -/
theorem DetAchievable.share {P Q : Measure (X × Y)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {r₁ r₂ E₁ E₂ s t : ℝ} (h₁ : DetAchievable P Q r₁ E₁)
    (h₂ : DetAchievable P Q r₂ E₂) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hs : 0 < s) (ht : 0 < t)
    (hst : s + t = 1) : DetAchievable P Q (s * r₁ + t * r₂) (s * E₁ + t * E₂) := by
  intro ε hε
  let δ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hε) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδ2 : 2 * δ ≤ ε := by have := min_le_left (ε / 2) 1; simp only [δ]; linarith
  obtain ⟨N₁, hN₁⟩ := h₁ δ hδ
  obtain ⟨N₂, hN₂⟩ := h₂ δ hδ
  let C := |E₁ - δ| + |E₂ - δ|
  let N := max (max ⌈((N₁ : ℝ) + 1) / s⌉₊ ⌈((N₂ : ℝ) + 1) / t⌉₊) ⌈C / δ⌉₊
  refine ⟨N, fun n hn => ?_⟩
  have hbig {w : ℝ} (hw : 0 < w) {N' : ℕ} (h : ⌈((N' : ℝ) + 1) / w⌉₊ ≤ n) : N' ≤ ⌊w * n⌋₊ := by
    refine Nat.le_floor ?_
    have h1 := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr h)
    rw [div_le_iff₀ hw] at h1
    linarith
  have hn₁ : N₁ ≤ ⌊s * n⌋₊ := hbig hs (((le_max_left _ _).trans (le_max_left _ _)).trans hn)
  have hn₂ : N₂ ≤ ⌊t * n⌋₊ := hbig ht (((le_max_right _ _).trans (le_max_left _ _)).trans hn)
  have hC : C ≤ n * δ := by
    have h1 := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr ((le_max_right _ _).trans hn))
    rwa [div_le_iff₀ hδ] at h1
  have fs := Nat.floor_le (mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) n))
  have ft := Nat.floor_le (mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) n))
  have hab : ⌊s * n⌋₊ + ⌊t * n⌋₊ ≤ n := by
    have : ((⌊s * n⌋₊ + ⌊t * n⌋₊ : ℕ) : ℝ) ≤ n := by
      push_cast
      calc _ ≤ s * n + t * n := add_le_add fs ft
        _ = n := by rw [← add_mul, hst, one_mul]
    exact_mod_cast this
  obtain ⟨M₁, T₁, a1, a2, a3⟩ := hN₁ _ hn₁
  obtain ⟨M₂, T₂, b1, b2, b3⟩ := hN₂ _ hn₂
  refine ⟨M₁ * M₂, T₁.share hab T₂, ?_, ?_, ?_⟩
  · push_cast
    refine (mul_le_mul a1 b1 (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_right fs hr₁
    have h2 := mul_le_mul_of_nonneg_right ft hr₂
    linarith
  · rw [DetTest.accept_share]
    have h1 := mul_le_mul a2 b2 (by linarith) (measureReal_nonneg)
    nlinarith
  · rw [DetTest.accept_share]
    refine (mul_le_mul a3 b3 measureReal_nonneg (exp_pos _).le).trans ?_
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have h1 := floor_mul_ge (c := E₁ - δ) hs.le n
    have h2 := floor_mul_ge (c := E₂ - δ) ht.le n
    have h3 : (n : ℝ) * (s * (E₁ - δ)) + n * (t * (E₂ - δ)) = n * (s * E₁ + t * E₂) - n * δ := by
      linear_combination (-(n : ℝ) * δ) * hst
    have h4 := mul_le_mul_of_nonneg_left hδ2 (Nat.cast_nonneg (α := ℝ) n)
    change |E₁ - δ| + |E₂ - δ| ≤ n * δ at hC
    linarith

/-- The achievable pairs of rate and exponent form a convex set. -/
theorem convex_achievable (P Q : Measure (X × Y)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    Convex ℝ {z : ℝ × ℝ | 0 ≤ z.1 ∧ DetAchievable P Q z.1 z.2} := by
  intro z hz w hw s t hs ht hst
  refine ⟨add_nonneg (mul_nonneg hs hz.1) (mul_nonneg ht hw.1), ?_⟩
  rcases hs.eq_or_lt with h | hs'
  · obtain rfl : t = 1 := by linarith
    simpa [← h] using hw.2
  rcases ht.eq_or_lt with h | ht'
  · obtain rfl : s = 1 := by linarith
    simpa [← h] using hz.2
  exact hz.2.share hw.2 hz.1 hw.1 hs' ht' hst

/-- **Continuity from the right.** A nonnegative number that is an achievable exponent at every
larger rate is achievable at the rate itself, if this rate is positive. -/
theorem DetAchievable.of_forall_rate {P Q : Measure (X × Y)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {R E : ℝ} (hR : 0 < R)
    (h : ∀ R', R < R' → DetAchievable P Q R' E) : DetAchievable P Q R E := by
  refine DetAchievable.of_forall_exp fun δ hδ => ?_
  let η := min (1 / 2) (δ / (|E| + 1))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η * E ≤ δ := by
    calc η * E ≤ η * |E| := mul_le_mul_of_nonneg_left (le_abs_self E) hη.le
      _ ≤ δ / (|E| + 1) * |E| := mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg E)
      _ ≤ δ := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg E]
  have h1 : 0 < 1 - η := by linarith
  have h2 : R < R / (1 - η) := by rw [lt_div_iff₀ h1]; nlinarith
  have h3 := (h _ h2).share (detAchievable_zero P Q le_rfl) (hR.trans h2).le le_rfl h1 hη (by ring)
  rw [mul_div_cancel₀ _ h1.ne', mul_zero, add_zero, add_zero] at h3
  exact h3.mono_exp (by linarith)

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
