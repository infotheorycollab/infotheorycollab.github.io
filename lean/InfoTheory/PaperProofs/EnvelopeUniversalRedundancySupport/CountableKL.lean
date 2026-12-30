import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Tactic

/-! Relative entropy on countable alphabets: series form, upper bounds from
pointwise domination, mixtures, and superadditivity for product parameters. -/

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.EnvelopeUniversalRedundancy

/-- The nonnegative summand `p log (p/q) + q - p` of the relative entropy. -/
noncomputable def klTerm (p q : ℝ) : ℝ := p * Real.log (p / q) + q - p

theorem klTerm_eq_mul_klFun {p q : ℝ} (hq : 0 < q) : klTerm p q = q * klFun (p / q) := by
  unfold klTerm klFun
  field_simp

theorem klTerm_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : q = 0 → p = 0) :
    0 ≤ klTerm p q := by
  rcases hq.eq_or_lt with h0 | h0
  · simp [klTerm, ← h0, h h0.symm]
  · rw [klTerm_eq_mul_klFun h0]
    exact mul_nonneg hq (klFun_nonneg (by positivity))

section Countable

variable {X : Type*} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]

theorem ac_of_singleton {P Q : Measure X} (h : ∀ x, Q {x} = 0 → P {x} = 0) : P ≪ Q := by
  intro s hs
  have h1 : ∀ x ∈ s, P {x} = 0 := fun x hx =>
    h x (measure_mono_null (Set.singleton_subset_iff.mpr hx) hs)
  have h2 : s = ⋃ x ∈ s, {x} := by simp
  rw [h2]
  exact (measure_biUnion_null_iff s.to_countable).mpr h1

theorem tsum_ofReal_singleton (P : Measure X) [IsProbabilityMeasure P] :
    ∑' x, ENNReal.ofReal (P.real {x}) = 1 := by
  have h := lintegral_countable' (μ := P) (fun _ => (1 : ℝ≥0∞))
  simp only [lintegral_const, measure_univ, mul_one, one_mul] at h
  rw [h]
  exact tsum_congr fun x => ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- Series form of the relative entropy on a countable alphabet. -/
theorem klDiv_eq_tsum_klTerm (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : P ≪ Q) :
    klDiv P Q = ∑' x, ENNReal.ofReal (klTerm (P.real {x}) (Q.real {x})) := by
  rw [klDiv_eq_lintegral_klFun_of_ac h, lintegral_countable']
  refine tsum_congr fun x => ?_
  by_cases hq : Q {x} = 0
  · have hp : P {x} = 0 := h hq
    simp [hq, hp, measureReal_def, klTerm]
  · have hq' : 0 < Q.real {x} := ENNReal.toReal_pos hq (measure_ne_top _ _)
    have hr : P.rnDeriv Q x * Q {x} = P {x} := by
      rw [← Measure.setLIntegral_rnDeriv h {x}, lintegral_singleton]
    have hr' : (P.rnDeriv Q x).toReal = P.real {x} / Q.real {x} := by
      rw [eq_div_iff hq'.ne', measureReal_def, measureReal_def, ← ENNReal.toReal_mul, hr]
    rw [hr', klTerm_eq_mul_klFun hq', ENNReal.ofReal_mul hq'.le, mul_comm, measureReal_def Q,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- A pointwise bound on the likelihood ratio bounds the relative entropy. -/
theorem klDiv_le_of_le_exp (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (g : X → ℝ) (hg : Integrable g P)
    (h : ∀ x, P.real {x} ≤ Real.exp (g x) * Q.real {x}) :
    klDiv P Q ≤ ENNReal.ofReal (∫ x, g x ∂P) := by
  have hz (x : X) (hq : Q.real {x} = 0) : P.real {x} = 0 :=
    le_antisymm (by simpa [hq] using h x) measureReal_nonneg
  have hac : P ≪ Q := ac_of_singleton fun x hq => by
    have := hz x (by simp [measureReal_def, hq])
    simpa [measureReal_def, ENNReal.toReal_eq_zero_iff] using this
  have hterm (x : X) : klTerm (P.real {x}) (Q.real {x}) ≤
      P.real {x} * g x + Q.real {x} - P.real {x} := by
    unfold klTerm
    have hp : 0 ≤ P.real {x} := measureReal_nonneg
    rcases hp.eq_or_lt with h0 | h0
    · simp [← h0]
    · have hq : 0 < Q.real {x} := by
        rcases (measureReal_nonneg (μ := Q) (s := {x})).eq_or_lt with h1 | h1
        · exact absurd (hz x h1.symm) h0.ne'
        · exact h1
      have : Real.log (P.real {x} / Q.real {x}) ≤ g x := by
        rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hq]
        exact h x
      nlinarith [mul_le_mul_of_nonneg_left this hp]
  have hsP : HasSum (fun x => P.real {x}) 1 := by
    have := hasSum_integral_measure (μ := fun x => P {x} • Measure.dirac x) (f := fun _ => (1 : ℝ))
      (by rw [Measure.sum_smul_dirac]; exact integrable_const _)
    rw [Measure.sum_smul_dirac] at this
    simpa [integral_smul_measure, measureReal_def] using this
  have hsQ : HasSum (fun x => Q.real {x}) 1 := by
    have := hasSum_integral_measure (μ := fun x => Q {x} • Measure.dirac x) (f := fun _ => (1 : ℝ))
      (by rw [Measure.sum_smul_dirac]; exact integrable_const _)
    rw [Measure.sum_smul_dirac] at this
    simpa [integral_smul_measure, measureReal_def] using this
  have hsg : HasSum (fun x => P.real {x} * g x) (∫ x, g x ∂P) := by
    have := hasSum_integral_measure (μ := fun x => P {x} • Measure.dirac x) (f := g)
      (by rw [Measure.sum_smul_dirac]; exact hg)
    rw [Measure.sum_smul_dirac] at this
    simpa [integral_smul_measure, measureReal_def] using this
  have hs : HasSum (fun x => P.real {x} * g x + Q.real {x} - P.real {x}) (∫ x, g x ∂P) := by
    simpa using (hsg.add hsQ).sub hsP
  have hnn (x : X) : 0 ≤ P.real {x} * g x + Q.real {x} - P.real {x} :=
    (klTerm_nonneg measureReal_nonneg measureReal_nonneg (hz x)).trans (hterm x)
  rw [klDiv_eq_tsum_klTerm P Q hac, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hs.summable]
  exact tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal (hterm x)

/-- Replacing the coding law by one that dominates `c` times it costs at most `log (1/c)`. -/
theorem klDiv_le_add_log_inv (P Q Q' : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (h : ∀ x, c * Q.real {x} ≤ Q'.real {x}) :
    klDiv P Q' ≤ klDiv P Q + ENNReal.ofReal (Real.log (1 / c)) := by
  by_cases hac : P ≪ Q
  swap
  · simp [klDiv_of_not_ac hac]
  have hlc : 0 ≤ Real.log (1 / c) := Real.log_nonneg (by rw [le_div_iff₀ hc]; linarith)
  have hz (x : X) (hq : Q.real {x} = 0) : P.real {x} = 0 := by
    have : Q {x} = 0 := by simpa [measureReal_def, ENNReal.toReal_eq_zero_iff] using hq
    simp [measureReal_def, hac this]
  have hz' (x : X) (hq : Q'.real {x} = 0) : P.real {x} = 0 := hz x (by
    have := h x
    rw [hq] at this
    exact le_antisymm (by nlinarith [measureReal_nonneg (μ := Q) (s := {x})]) measureReal_nonneg)
  have hac' : P ≪ Q' := ac_of_singleton fun x hq => by
    have := hz' x (by simp [measureReal_def, hq])
    simpa [measureReal_def, ENNReal.toReal_eq_zero_iff] using this
  have hterm (x : X) : klTerm (P.real {x}) (Q'.real {x}) + Q.real {x} ≤
      klTerm (P.real {x}) (Q.real {x}) + Q'.real {x} + Real.log (1 / c) * P.real {x} := by
    unfold klTerm
    have hp : 0 ≤ P.real {x} := measureReal_nonneg
    rcases hp.eq_or_lt with h0 | h0
    · simp [← h0]; linarith
    · have hq : 0 < Q.real {x} := by
        rcases (measureReal_nonneg (μ := Q) (s := {x})).eq_or_lt with h1 | h1
        · exact absurd (hz x h1.symm) h0.ne'
        · exact h1
      have hq' : 0 < Q'.real {x} := lt_of_lt_of_le (by positivity) (h x)
      have : Real.log (P.real {x} / Q'.real {x}) ≤
          Real.log (P.real {x} / Q.real {x}) + Real.log (1 / c) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        apply Real.log_le_log (by positivity)
        rw [div_mul_div_comm, mul_one]
        exact div_le_div_of_nonneg_left hp (by positivity) (by linarith [h x])
      nlinarith [mul_le_mul_of_nonneg_left this hp]
  have hsum : klDiv P Q' + 1 ≤ klDiv P Q + 1 + ENNReal.ofReal (Real.log (1 / c)) := by
    rw [klDiv_eq_tsum_klTerm P Q hac, klDiv_eq_tsum_klTerm P Q' hac', ← tsum_ofReal_singleton Q,
      ← ENNReal.tsum_add, tsum_ofReal_singleton Q, ← tsum_ofReal_singleton Q',
      ← ENNReal.tsum_add]
    conv_rhs => rw [← mul_one (ENNReal.ofReal (Real.log (1 / c))), ← tsum_ofReal_singleton P,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine tsum_le_tsum fun x => ?_
    have k1 := klTerm_nonneg (measureReal_nonneg (μ := P) (s := {x}))
      (measureReal_nonneg (μ := Q) (s := {x})) (hz x)
    have k2 := klTerm_nonneg (measureReal_nonneg (μ := P) (s := {x}))
      (measureReal_nonneg (μ := Q') (s := {x})) (hz' x)
    rw [← ENNReal.ofReal_add k2 measureReal_nonneg, ← ENNReal.ofReal_add k1 measureReal_nonneg,
      ← ENNReal.ofReal_mul hlc, ← ENNReal.ofReal_add (add_nonneg k1 measureReal_nonneg)
        (mul_nonneg hlc measureReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal (hterm x)
  rw [add_right_comm] at hsum
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hsum

private theorem xlogx_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log a + b * Real.log b ≤ (a + b) * Real.log (a + b) := by
  have h1 : a * Real.log a ≤ a * Real.log (a + b) := by
    rcases ha.eq_or_lt with h | h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) ha
  have h2 : b * Real.log b ≤ b * Real.log (a + b) := by
    rcases hb.eq_or_lt with h | h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) hb
  linarith

/-- Convexity of the relative entropy in its first argument, for a two-term mixture. -/
theorem klDiv_mix_le (Z B V Q : Measure X) [IsProbabilityMeasure Z] [IsProbabilityMeasure B]
    [IsProbabilityMeasure V] [IsProbabilityMeasure Q] (hQ : ∀ x, 0 < Q.real {x})
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (h : ∀ x, Z.real {x} = (1 - p) * B.real {x} + p * V.real {x}) :
    klDiv Z Q ≤ ENNReal.ofReal (1 - p) * klDiv B Q + ENNReal.ofReal p * klDiv V Q := by
  have hac (P : Measure X) : P ≪ Q := ac_of_singleton fun x hq => by
    have := hQ x
    simp [measureReal_def, hq] at this
  rw [klDiv_eq_tsum_klTerm Z Q (hac _), klDiv_eq_tsum_klTerm B Q (hac _),
    klDiv_eq_tsum_klTerm V Q (hac _), ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_add]
  refine tsum_le_tsum fun x => ?_
  have hn (P : Measure X) : 0 ≤ klTerm (P.real {x}) (Q.real {x}) :=
    klTerm_nonneg measureReal_nonneg measureReal_nonneg fun h => absurd h (hQ x).ne'
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hp,
    ← ENNReal.ofReal_add (mul_nonneg (by linarith) (hn B)) (mul_nonneg hp (hn V))]
  apply ENNReal.ofReal_le_ofReal
  have hq := hQ x
  have hb : 0 ≤ B.real {x} := measureReal_nonneg
  have hv : 0 ≤ V.real {x} := measureReal_nonneg
  have hc := convexOn_klFun.2 (show B.real {x} / Q.real {x} ∈ Set.Ici 0 from div_nonneg hb hq.le)
    (show V.real {x} / Q.real {x} ∈ Set.Ici 0 from div_nonneg hv hq.le)
    (show 0 ≤ 1 - p by linarith) hp (by ring)
  simp only [smul_eq_mul] at hc
  rw [klTerm_eq_mul_klFun hq, klTerm_eq_mul_klFun hq, klTerm_eq_mul_klFun hq, h x]
  have e : ((1 - p) * B.real {x} + p * V.real {x}) / Q.real {x} =
      (1 - p) * (B.real {x} / Q.real {x}) + p * (V.real {x} / Q.real {x}) := by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hc hq.le]

/-- A mixture component's divergence is controlled by the mixture's, up to the binary
entropy of the mixing weight. -/
theorem klDiv_component_le (Z B V Q : Measure X) [IsProbabilityMeasure Z] [IsProbabilityMeasure B]
    [IsProbabilityMeasure V] [IsProbabilityMeasure Q] (hQ : ∀ x, 0 < Q.real {x})
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (h : ∀ x, Z.real {x} = (1 - p) * B.real {x} + p * V.real {x}) :
    ENNReal.ofReal (1 - p) * klDiv B Q ≤
      klDiv Z Q + ENNReal.ofReal ((1 - p) * Real.log (1 / (1 - p)) + p * Real.log (1 / p)) := by
  have hac (P : Measure X) : P ≪ Q := ac_of_singleton fun x hq => by
    have := hQ x
    simp [measureReal_def, hq] at this
  have hp' : 0 < 1 - p := by linarith
  have l1 : 0 ≤ Real.log (1 / (1 - p)) := Real.log_nonneg (by rw [le_div_iff₀ hp']; linarith)
  have l2 : 0 ≤ Real.log (1 / p) := Real.log_nonneg (by rw [le_div_iff₀ hp]; linarith)
  have hsplit : ENNReal.ofReal ((1 - p) * Real.log (1 / (1 - p)) + p * Real.log (1 / p)) =
      ∑' x, (ENNReal.ofReal ((1 - p) * Real.log (1 / (1 - p))) * ENNReal.ofReal (B.real {x}) +
        ENNReal.ofReal (p * Real.log (1 / p)) * ENNReal.ofReal (V.real {x})) := by
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_ofReal_singleton,
      tsum_ofReal_singleton, mul_one, mul_one, ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [hsplit, klDiv_eq_tsum_klTerm Z Q (hac _), klDiv_eq_tsum_klTerm B Q (hac _),
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_le_tsum fun x => ?_
  have hn (P : Measure X) : 0 ≤ klTerm (P.real {x}) (Q.real {x}) :=
    klTerm_nonneg measureReal_nonneg measureReal_nonneg fun h => absurd h (hQ x).ne'
  have hq := hQ x
  have hb : 0 ≤ B.real {x} := measureReal_nonneg
  have hv : 0 ≤ V.real {x} := measureReal_nonneg
  rw [← ENNReal.ofReal_mul hp'.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (hn Z) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hV := mul_nonneg hp.le (hn V)
  have hlog (y : ℝ) (hy : 0 ≤ y) : y * Real.log (y / Q.real {x}) =
      y * Real.log y - y * Real.log (Q.real {x}) := by
    rcases hy.eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [Real.log_div h0.ne' hq.ne']; ring
  have hmul (c y : ℝ) (hc : 0 < c) (hy : 0 ≤ y) : (c * y) * Real.log (c * y) =
      c * (y * Real.log y) - c * Real.log (1 / c) * y := by
    rcases hy.eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [Real.log_mul hc.ne' h0.ne', one_div, Real.log_inv]; ring
  have hx := xlogx_mix (mul_nonneg hp'.le hb) (mul_nonneg hp.le hv)
  rw [hmul _ _ hp' hb, hmul _ _ hp hv, ← h x] at hx
  unfold klTerm at hV ⊢
  rw [hlog _ hv] at hV
  rw [hlog _ hb, hlog _ measureReal_nonneg]
  have hZ := h x
  have hZQ : Z.real {x} * Real.log (Q.real {x}) = (1 - p) * (B.real {x} * Real.log (Q.real {x})) +
      p * (V.real {x} * Real.log (Q.real {x})) := by rw [hZ]; ring
  linarith

end Countable

/-- Superadditivity of minimax redundancy when the two marginals depend on separate
parameters. The two observations need not be independent. -/
theorem iInf_iSup_klDiv_add_le {X Y Θ Φ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] [Nonempty Θ] [Nonempty Φ]
    (A : Θ → Measure X) (B : Φ → Measure Y) (J : Θ → Φ → Measure (X × Y))
    (hJ : ∀ θ φ, IsProbabilityMeasure (J θ φ))
    (hA : ∀ θ φ, (J θ φ).fst = A θ) (hB : ∀ θ φ, (J θ φ).snd = B φ)
    (Q : Measure (X × Y)) [IsProbabilityMeasure Q] :
    (⨅ Q₁ : {Q₁ : Measure X // IsProbabilityMeasure Q₁}, ⨆ θ, klDiv (A θ) Q₁.val) +
      (⨅ Q₂ : {Q₂ : Measure Y // IsProbabilityMeasure Q₂}, ⨆ φ, klDiv (B φ) Q₂.val) ≤
      ⨆ θ, ⨆ φ, klDiv (J θ φ) Q := by
  obtain ⟨φ₀⟩ := ‹Nonempty Φ›
  have hAp (θ : Θ) : IsProbabilityMeasure (A θ) := by
    rw [← hA θ φ₀]; infer_instance
  have hkey (θ : Θ) (φ : Φ) : klDiv (A θ) Q.fst + klDiv (B φ) (A θ ⊗ₘ Q.condKernel).snd ≤
      klDiv (J θ φ) Q := by
    have h1 : A θ ⊗ₘ (J θ φ).condKernel = J θ φ := by
      rw [← hA θ φ]; exact (J θ φ).disintegrate _
    have h2 : Q.fst ⊗ₘ Q.condKernel = Q := Q.disintegrate _
    have h3 : klDiv (J θ φ) Q = klDiv (A θ) Q.fst + klDiv (J θ φ) (A θ ⊗ₘ Q.condKernel) := by
      conv_lhs => rw [← h1, ← h2, klDiv_compProd_eq_add, h1]
    rw [h3, ← hB θ φ]
    gcongr
    exact klDiv_map_le _ _ measurable_snd
  calc
    _ ≤ (⨆ θ, klDiv (A θ) Q.fst) +
        (⨅ Q₂ : {Q₂ : Measure Y // IsProbabilityMeasure Q₂}, ⨆ φ, klDiv (B φ) Q₂.val) := by
      gcongr
      exact iInf_le (fun Q₁ : {Q₁ : Measure X // IsProbabilityMeasure Q₁} =>
        ⨆ θ, klDiv (A θ) Q₁.val) ⟨Q.fst, inferInstance⟩
    _ = ⨆ θ, (klDiv (A θ) Q.fst +
        (⨅ Q₂ : {Q₂ : Measure Y // IsProbabilityMeasure Q₂}, ⨆ φ, klDiv (B φ) Q₂.val)) :=
      ENNReal.iSup_add _
    _ ≤ _ := by
      refine iSup_mono fun θ => ?_
      have : (⨅ Q₂ : {Q₂ : Measure Y // IsProbabilityMeasure Q₂}, ⨆ φ, klDiv (B φ) Q₂.val) ≤
          ⨆ φ, klDiv (B φ) (A θ ⊗ₘ Q.condKernel).snd :=
        iInf_le (fun Q₂ : {Q₂ : Measure Y // IsProbabilityMeasure Q₂} =>
          ⨆ φ, klDiv (B φ) Q₂.val) ⟨(A θ ⊗ₘ Q.condKernel).snd, inferInstance⟩
      refine (add_le_add_right this _).trans ?_
      rw [ENNReal.add_iSup]
      exact iSup_mono fun φ => hkey θ φ

end InfoTheory.PaperProofs.EnvelopeUniversalRedundancy
