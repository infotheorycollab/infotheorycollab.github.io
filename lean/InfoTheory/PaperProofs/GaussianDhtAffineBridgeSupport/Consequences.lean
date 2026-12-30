import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.ScalarHan

/-! # Consequences for parallel Gaussian sources -/

open MeasureTheory ProbabilityTheory InformationTheory Set Real
open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- **Nonasymptotic converse.** Every test, at every blocklength, with a randomized encoder and
decision, obeys `(1 - α) log (1/β) ≤ n E*(r) + log 2`. -/
theorem parallel_finite_block_converse {d : ℕ} {a b : Fin d → ℝ} (ha : ∀ k, a k ^ 2 < 1)
    (hb : ∀ k, b k ^ 2 < 1) (hab : ∀ k, a k * b k ≤ 0) {r : ℝ} (hr : 0 ≤ r) {n M : ℕ}
    (T : RandTest (Fin d → ℝ) (Fin d → ℝ) n M) (hM : (M : ℝ) ≤ exp (n * r))
    (hq : 0 < T.accept (parallelGauss b)) :
    T.accept (parallelGauss a) * log (1 / T.accept (parallelGauss b)) ≤
      n * parallelExponent a b r + log 2 := by
  have h := klDiv_message_le ha hb hab hr T.enc hM
  have h2 := accept_mul_log_le T (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h) hq
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n)
    (parallelExponent_nonneg ha hb hr))] at h3
  linarith

/-- **Testing against dependence: water-filling.** For independent null components and
alternative correlations in `(0,1)`, a unique water level exhausts the rate, and the exponent is
the closed-form sum at that level. -/
theorem tad_exponent (hHan : HanLowerBound) {d : ℕ} [Nonempty (Fin d)] {b : Fin d → ℝ}
    (hb : ∀ k, 0 < b k) (hb₁ : ∀ k, b k < 1) {r : ℝ} (hr : 0 < r) :
    (∃! level : ℝ, 0 < level ∧ ∑ k, tadWaterRate (b k) level = r) ∧
      ∀ level : ℝ, 0 < level → ∑ k, tadWaterRate (b k) level = r →
        IsGreatest {E | DetAchievable (parallelGauss fun _ => 0) (parallelGauss b) r E}
          (∑ k, gaussianHanValue 0 (b k) (tadWaterParam (b k) level)) := by
  have hu := existsUnique_tadWaterLevel b hb hb₁ hr
  refine ⟨hu, fun level hl hs => ?_⟩
  obtain ⟨level', ⟨h1, h2⟩, -⟩ := gaussianTad_waterFilling b hb hb₁ hr
  obtain rfl : level' = level := hu.unique h1 ⟨hl, hs⟩
  have hb2 (k : Fin d) : b k ^ 2 < 1 := by nlinarith [hb k, hb₁ k]
  have h0 (k : Fin d) : (fun _ : Fin d => (0 : ℝ)) k ^ 2 < 1 := by norm_num
  have he : parallelExponent (fun _ => 0) b r =
      ∑ k, gaussianHanValue 0 (b k) (tadWaterParam (b k) level') := by
    obtain ⟨x, hx, hval, hmax⟩ := exists_optimal_allocation h0 hb2 hr.le
    refine le_antisymm ?_ ?_
    · rw [← hval]; exact h2.2 ⟨x, hx.1, hx.2, rfl⟩
    · obtain ⟨q, hq0, hq, hv⟩ := h2.1
      rw [hv]; exact allocValue_le_parallelExponent h0 hb2 hr.le ⟨hq0, hq⟩
  rw [← he]
  exact (parallel_exponent hHan h0 hb2 (fun _ => by simp) hr.le).1

/-- Reversed correlations have an elementary exponent. -/
theorem reversed_exponent (hHan : HanLowerBound) {a r : ℝ} (ha : a ^ 2 < 1) (hr : 0 ≤ r) :
    IsGreatest {E | DetAchievable (parallelGauss fun _ : Fin 1 => a)
        (parallelGauss fun _ => -a) r E} (2 * a ^ 2 / (1 - a ^ 2) * (1 - exp (-2 * r))) := by
  have hb : (-a) ^ 2 < 1 := by rwa [neg_sq]
  have h := (parallel_exponent hHan (d := 1) (a := fun _ => a) (b := fun _ => -a) (fun _ => ha)
    (fun _ => hb) (fun _ => by nlinarith [sq_nonneg a]) hr).1
  have hanti : ∀ x y : ℝ, x ≤ y → 2 * a ^ 2 / (1 - a ^ 2) * (1 - exp (-2 * x)) ≤
      2 * a ^ 2 / (1 - a ^ 2) * (1 - exp (-2 * y)) := fun x y hxy => by
    have h1 : exp (-2 * y) ≤ exp (-2 * x) := exp_le_exp.mpr (by linarith)
    have h2 : 0 < 1 - a ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hv (x : Fin 1 → ℝ) : allocValue (fun _ => a) (fun _ => -a) x =
      2 * a ^ 2 / (1 - a ^ 2) * (1 - exp (-2 * x 0)) := by
    simp [allocValue, gaussianHanValue_antidiagonal ha (exp_pos _)]
  have he : parallelExponent (fun _ : Fin 1 => a) (fun _ => -a) r =
      2 * a ^ 2 / (1 - a ^ 2) * (1 - exp (-2 * r)) := by
    obtain ⟨x, hx, hval, hmax⟩ := exists_optimal_allocation (d := 1) (a := fun _ => a)
      (b := fun _ => -a) (fun _ => ha) (fun _ => hb) hr
    refine le_antisymm ?_ ?_
    · rw [← hval, hv]; exact hanti _ _ (by simpa using hx.2)
    · rw [← hval, ← hv fun _ => r]
      exact hmax _ ⟨fun _ => hr, by simp⟩
  rwa [he] at h

/-- Local processing can be absorbed into the test. -/
theorem DetAchievable.of_map {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y'] {g : X → X'} {h : Y → Y'} (hg : Measurable g)
    (hh : Measurable h) {P Q : Measure (X × Y)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {r E : ℝ} (H : DetAchievable (P.map (Prod.map g h)) (Q.map (Prod.map g h)) r E) :
    DetAchievable P Q r E := by
  intro ε hε
  obtain ⟨N, hN⟩ := H ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨M, T, h1, h2, h3⟩ := hN n hn
  let T' : DetTest X Y n M :=
    { enc := fun x => T.enc fun i => g (x i)
      measurable_enc := T.measurable_enc.comp (by fun_prop)
      region := (fun q : Fin M × (Fin n → Y) => (q.1, fun i => h (q.2 i))) ⁻¹' T.region
      measurableSet_region := (show Measurable fun q : Fin M × (Fin n → Y) =>
        (q.1, fun i => h (q.2 i)) by fun_prop) T.measurableSet_region }
  have hacc (R : Measure (X × Y)) [IsProbabilityMeasure R] :
      T'.accept R = T.accept (R.map (Prod.map g h)) := by
    have hgh : Measurable (Prod.map g h) := hg.prodMap hh
    have hmp : MeasurePreserving (fun (z : Fin n → X × Y) (i : Fin n) => Prod.map g h (z i))
        (Measure.pi fun _ : Fin n => R) (Measure.pi fun _ : Fin n => R.map (Prod.map g h)) :=
      have := (Measure.isProbabilityMeasure_map_iff (μ := R) hgh.aemeasurable).mpr inferInstance
      measurePreserving_pi _ _ fun _ => ⟨hgh, rfl⟩
    have hS : MeasurableSet {z : (Fin n → X') × (Fin n → Y') | (T.enc z.1, z.2) ∈ T.region} :=
      ((T.measurable_enc.comp measurable_fst).prodMk measurable_snd) T.measurableSet_region
    have hS' : MeasurableSet {z : (Fin n → X) × (Fin n → Y) | (T'.enc z.1, z.2) ∈ T'.region} :=
      ((T'.measurable_enc.comp measurable_fst).prodMk measurable_snd) T'.measurableSet_region
    rw [DetTest.accept, DetTest.accept, blockLaw, blockLaw, ← hmp.map_eq,
      Measure.map_map (measurable_unzip n) hmp.measurable,
      map_measureReal_apply (measurable_unzip n) hS',
      map_measureReal_apply ((measurable_unzip n).comp hmp.measurable) hS]
    rfl
  exact ⟨M, T', h1, by rwa [hacc], by rwa [hacc]⟩

/-- Invertible processing at each terminal does not change the achievable exponents. -/
theorem DetAchievable.map_equiv {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y'] (e : X ≃ᵐ X') (f : Y ≃ᵐ Y')
    {P Q : Measure (X × Y)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {r E : ℝ} :
    DetAchievable (P.map (Prod.map e f)) (Q.map (Prod.map e f)) r E ↔ DetAchievable P Q r E := by
  have hef : Measurable (Prod.map e f) := e.measurable.prodMap f.measurable
  refine ⟨DetAchievable.of_map e.measurable f.measurable, fun H => ?_⟩
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hef.aemeasurable).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := Q) hef.aemeasurable).mpr inferInstance
  refine DetAchievable.of_map e.symm.measurable f.symm.measurable ?_
  have hback (R : Measure (X × Y)) :
      (R.map (Prod.map e f)).map (Prod.map e.symm f.symm) = R := by
    rw [Measure.map_map (e.symm.measurable.prodMap f.symm.measurable) hef]
    have : Prod.map e.symm f.symm ∘ Prod.map e f = id := by ext p <;> simp
    rw [this, Measure.map_id]
  rwa [hback, hback]

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
