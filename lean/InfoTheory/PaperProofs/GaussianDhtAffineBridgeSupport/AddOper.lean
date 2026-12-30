import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.AddSingle
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.TestProduct

/-! # Tests on finite alphabets and finite sums -/

open MeasureTheory ProbabilityTheory InformationTheory Real Finset
open scoped ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- The measure with point masses `f`. -/
def pmfLaw {Z : Type} [Fintype Z] [MeasurableSpace Z] (f : Z → ℝ) : Measure Z :=
  Measure.sum fun z => ENNReal.ofReal (f z) • Measure.dirac z

section Finite

variable {Z : Type} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]

theorem pmfLaw_singleton (f : Z → ℝ) (z : Z) : pmfLaw f {z} = ENNReal.ofReal (f z) := by
  classical
  rw [pmfLaw, Measure.sum_apply _ (measurableSet_singleton z), tsum_fintype]
  simp [Set.indicator_apply]

theorem isProbabilityMeasure_pmfLaw {f : Z → ℝ} (h0 : ∀ z, 0 ≤ f z) (h1 : ∑ z, f z = 1) :
    IsProbabilityMeasure (pmfLaw f) := by
  constructor
  rw [pmfLaw, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp [← ENNReal.ofReal_sum_of_nonneg fun z _ => h0 z, h1]

/-- Divergence of two laws on a finite set as a finite sum. -/
theorem klDiv_finite (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ z, ν.real {z} = 0 → μ.real {z} = 0) :
    klDiv μ ν = ENNReal.ofReal (∑ z, rl (μ.real {z}) (ν.real {z})) := by
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    rw [← Set.biUnion_of_singleton s, measure_biUnion_null_iff s.toFinite.countable]
    intro z hz
    have h1 : ν {z} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hz) hs
    have h2 := h z (by simp [Measure.real, h1])
    rwa [measureReal_eq_zero_iff] at h2
  have hfin : klDiv μ ν ≠ ∞ := klDiv_ne_top hac Integrable.of_finite
  rw [← ENNReal.ofReal_toReal hfin, toReal_klDiv_of_measure_eq hac (by simp),
    integral_fintype Integrable.of_finite]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [smul_eq_mul, rl]
  rcases eq_or_ne (μ {z}) 0 with h0 | h0
  · simp [Measure.real, h0]
  · have hν0 : ν {z} ≠ 0 := fun h' => h0 (hac h')
    have h2 : μ.rnDeriv ν z * ν {z} = μ {z} := by
      have := Measure.setLIntegral_rnDeriv hac {z}
      simpa [mul_comm] using this
    congr 1
    rw [llr_def]
    congr 1
    rw [Measure.real, Measure.real, ← ENNReal.toReal_div, ← h2,
      ENNReal.mul_div_cancel_right hν0 (measure_ne_top _ _)]

end Finite

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y] {d : ℕ}

theorem blockLaw_singleton (μ : Measure (X × Y)) [IsProbabilityMeasure μ] {n : ℕ} (x : Fin n → X)
    (y : Fin n → Y) : blockLaw μ n {(x, y)} = ∏ i, μ {(x i, y i)} := by
  rw [blockLaw, Measure.map_apply (measurable_unzip n) (measurableSet_singleton _)]
  have : (fun z : Fin n → X × Y => (fun i => (z i).1, fun i => (z i).2)) ⁻¹' {(x, y)} =
      {fun i => (x i, y i)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, funext_iff, Prod.ext_iff]
    exact forall_and.symm
  rw [this, Measure.pi_singleton]

theorem prodSource_singleton (P : Fin d → Measure (X × Y)) [∀ k, IsProbabilityMeasure (P k)]
    (x : Fin d → X) (y : Fin d → Y) : prodSource P {(x, y)} = ∏ k, P k {(x k, y k)} := by
  rw [prodSource, Measure.map_apply (measurable_unzip d) (measurableSet_singleton _)]
  have : (fun z : Fin d → X × Y => (fun i => (z i).1, fun i => (z i).2)) ⁻¹' {(x, y)} =
      {fun i => (x i, y i)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, funext_iff, Prod.ext_iff]
    exact forall_and.symm
  rw [this, Measure.pi_singleton]

theorem degrade_singleton {A W : Type} [Fintype A] [Fintype W] [MeasurableSpace A]
    [MeasurableSpace W] [MeasurableSingletonClass A] [MeasurableSingletonClass W] {M : ℕ}
    (κ : Kernel A (Fin M)) [IsMarkovKernel κ] (J : Measure (A × W)) (m : Fin M) (w : W) :
    degrade κ J {(m, w)} = ∑ a, κ a {m} * J {(a, w)} := by
  classical
  rw [← lintegral_indicator_one (measurableSet_singleton _),
    lintegral_degrade _ _ (measurable_one.indicator (measurableSet_singleton _)), lintegral_fintype,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have h (w' : W) : ∫⁻ b, ({(m, w)} : Set (Fin M × W)).indicator (1 : Fin M × W → ℝ≥0∞) (b, w') ∂κ a =
      if w' = w then κ a {m} else 0 := by
    split_ifs with hw
    · subst hw
      rw [← lintegral_indicator_one (measurableSet_singleton m)]
      refine lintegral_congr fun b => ?_
      simp [Set.indicator_apply]
    · simp [Set.indicator_apply, hw]
  rw [sum_congr rfl fun w' _ => by rw [h w']]
  simp

/-- The joint law with input law `p` and channel `W`. -/
def srcLaw (p : X → ℝ) (W : X → Y → ℝ) : Measure (X × Y) := pmfLaw fun z => p z.1 * W z.1 z.2

theorem isProbabilityMeasure_srcLaw {p : X → ℝ} (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1)
    {W : X → Y → ℝ} (hW : IsChan W) : IsProbabilityMeasure (srcLaw p W) :=
  isProbabilityMeasure_pmfLaw (fun z => mul_nonneg (hp _).le (hW.pos _ _).le) (by
    rw [Fintype.sum_prod_type]; simp [← mul_sum, hW.sum, hp1])

namespace Sys

variable {B : Fin d → Type} [∀ j, Fintype (B j)] (𝒮 : Sys (Fin d) X Y B)

/-- The encoder of a test as a table. -/
def encOf {n M : ℕ} (T : RandTest (Fin d → X) (Fin d → Y) n M) (x : Fin n × Fin d → X)
    (m : Fin M) : ℝ := (T.enc fun i k => x (i, k)).real {m}

theorem isEnc_encOf {n M : ℕ} (T : RandTest (Fin d → X) (Fin d → Y) n M) : IsEnc (encOf T) :=
  ⟨fun _ _ => measureReal_nonneg, fun x => by simp [encOf]⟩

theorem real_received {n M : ℕ} (T : RandTest (Fin d → X) (Fin d → Y) n M) {V : Fin d → X → Y → ℝ}
    (hV : ∀ k, IsChan (V k)) (m : Fin M) (y : Fin n → Fin d → Y) :
    (degrade T.enc (blockLaw (prodSource fun k => srcLaw (𝒮.p k) (V k)) n)).real {(m, y)} =
      lw (V := fun j : Fin n × Fin d => X ⊕ Y ⊕ B j.2) (encOf T)
        (fun j => tY (𝒮.p j.2) (V j.2)) m fun j => .inr (.inl (y j.1 j.2)) := by
  have (k : Fin d) : IsProbabilityMeasure (srcLaw (𝒮.p k) (V k)) :=
    isProbabilityMeasure_srcLaw (𝒮.p_pos k) (𝒮.p_sum k) (hV k)
  rw [Measure.real, degrade_singleton, ENNReal.toReal_sum fun a _ =>
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _), lw,
    ← (Equiv.curry (Fin n) (Fin d) X).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  rw [ENNReal.toReal_mul, blockLaw_singleton]
  simp only [prodSource_singleton, ENNReal.toReal_prod]
  simp only [srcLaw, pmfLaw_singleton]
  rw [Fintype.prod_prod_type]
  refine congrArg₂ _ rfl (prod_congr rfl fun i _ => prod_congr rfl fun k _ => ?_)
  rw [ENNReal.toReal_ofReal (mul_nonneg (𝒮.p_pos _ _).le ((hV k).pos _ _).le)]
  rfl

/-- The divergence of the received data of a test, as a finite sum. -/
theorem klDiv_received {n M : ℕ} (T : RandTest (Fin d → X) (Fin d → Y) n M) :
    klDiv (degrade T.enc (blockLaw (prodSource fun k => srcLaw (𝒮.p k) (𝒮.W k)) n))
      (degrade T.enc (blockLaw (prodSource fun k => srcLaw (𝒮.p k) (𝒮.K k)) n)) =
      ENNReal.ofReal ((𝒮.block n).blockDiv (encOf T)) := by
  have (k : Fin d) : IsProbabilityMeasure (srcLaw (𝒮.p k) (𝒮.W k)) :=
    isProbabilityMeasure_srcLaw (𝒮.p_pos k) (𝒮.p_sum k) (𝒮.hW k)
  have (k : Fin d) : IsProbabilityMeasure (srcLaw (𝒮.p k) (𝒮.K k)) :=
    isProbabilityMeasure_srcLaw (𝒮.p_pos k) (𝒮.p_sum k) (𝒮.hK k)
  have hac := fun (m : Fin M) (v : ∀ j : Fin n × Fin d, X ⊕ Y ⊕ B j.2) =>
    lw_ac (enc := encOf T) (τ := fun j => tY (𝒮.p j.2) (𝒮.W j.2))
      (τ' := fun j => tY (𝒮.p j.2) (𝒮.K j.2)) (isEnc_encOf T).nonneg
      (fun j => tY_nonneg (𝒮.p_pos j.2) (𝒮.hK j.2).pos)
      (fun j => tY_ac (𝒮.p_pos j.2) _ (𝒮.hK j.2).pos) m v
  rw [klDiv_finite _ _ fun z hz => by
    obtain ⟨m, y⟩ := z
    rw [real_received 𝒮 T 𝒮.hK] at hz
    rw [real_received 𝒮 T 𝒮.hW]
    exact hac m _ hz]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [blockDiv, klw]
  refine sum_congr rfl fun m _ => ?_
  refine Fintype.sum_of_injective (fun (y : Fin n → Fin d → Y) (j : Fin n × Fin d) =>
      (.inr (.inl (y j.1 j.2)) : X ⊕ Y ⊕ B j.2)) (fun y y' h => ?_) _ _ (fun v hv => ?_)
      fun y => ?_
  · funext i k
    have := congrFun h (i, k)
    simpa using this
  · have h0 : lw (encOf T) (fun j : Fin n × Fin d => tY (B := B j.2) (𝒮.p j.2) (𝒮.W j.2)) m v = 0 := by
      by_contra hne
      obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hne
      have h1 (j : Fin n × Fin d) : ∃ y, v j = .inr (.inl y) := by
        have h2 := prod_ne_zero_iff.mp (right_ne_zero_of_mul hx) j (mem_univ j)
        rcases hv' : v j with x' | y | b
        · rw [hv'] at h2; simp [tY] at h2
        · exact ⟨y, rfl⟩
        · rw [hv'] at h2; simp [tY] at h2
      choose y hy using h1
      exact hv ⟨fun i k => y (i, k), funext fun j => (hy j).symm⟩
    exact (congrArg (fun a => rl a _) h0).trans (rl_zero_left _)
  · rw [real_received 𝒮 T 𝒮.hK, real_received 𝒮 T 𝒮.hW]
    rfl

end Sys

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
