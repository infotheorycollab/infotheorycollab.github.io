import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.VarianceAndFiniteN
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.ParallelComp

/-!
# Gluing Lemmas for $W_2$ Triangle Inequality and Theorem 2 End-to-End Pipeline

This module provides two reusable measure-theoretic gluing results on `Euc n`:

1. `hasW2SqLe_triangle`: the $W_2$ triangle inequality via standard-Borel disintegration
   (`Measure.condKernel`).
2. `rate_bound_of_w2_summands`: the end-to-end Theorem 2(a)–(b) pipeline combining
   single-summand couplings (Theorem 1), independent-summand variance (Lemma 1),
   conditional-kernel gluing (`κ ∥ₖ κ` + `klDiv_compProd_left`), and the binary KL DPI.
-/

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open MeasureTheory MeasureTheory.Measure InformationTheory ProbabilityTheory Real Set Filter
open scoped ENNReal InnerProductSpace ProbabilityTheory

/-! ### 1. $W_2$ Symmetry and Triangle Inequality via Disintegration -/

theorem hasW2SqLe_symm {n : ℕ} {P Q : Measure (Euc n)} {ε : ℝ}
    (h : HasW2SqLe P Q ε) : HasW2SqLe Q P ε := by
  obtain ⟨γ, ⟨hProb, hfst, hsnd⟩, hInt, hLe⟩ := h
  refine ⟨γ.map Prod.swap, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ]; exact measure_univ⟩
  · rw [Measure.map_map measurable_fst measurable_swap]; exact hsnd
  · rw [Measure.map_map measurable_snd measurable_swap]; exact hfst
  · have hcomp : (fun z : Euc n × Euc n => ‖z.1 - z.2‖ ^ 2) ∘ Prod.swap =
        fun z => ‖z.1 - z.2‖ ^ 2 := by ext z; simp [norm_sub_rev]
    exact (integrable_map_measure
      (by fun_prop : Continuous (fun z : Euc n × Euc n => ‖z.1 - z.2‖ ^ 2)).aestronglyMeasurable
      measurable_swap.aemeasurable).mpr (by rwa [hcomp])
  · rw [integral_map measurable_swap.aemeasurable
      (by fun_prop : Continuous (fun z : Euc n × Euc n => ‖z.1 - z.2‖ ^ 2)).aestronglyMeasurable]
    have hcomp : ∀ z : Euc n × Euc n, ‖z.swap.1 - z.swap.2‖ ^ 2 = ‖z.1 - z.2‖ ^ 2 :=
      fun z => by simp [norm_sub_rev]
    simpa only [hcomp] using hLe

theorem hasW2SqLe_mono {n : ℕ} {P Q : Measure (Euc n)} {ε₁ ε₂ : ℝ}
    (h : HasW2SqLe P Q ε₁) (hle : ε₁ ≤ ε₂) : HasW2SqLe P Q ε₂ := by
  obtain ⟨γ, hc, hInt, hLe⟩ := h
  exact ⟨γ, hc, hInt, hLe.trans hle⟩

/-- Cauchy–Schwarz for nonnegative $L^2$ functions on a probability space. -/
theorem integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g : Ω → ℝ)
    (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω)
    (hf2 : Integrable (fun ω => (f ω) ^ 2) μ) (hg2 : Integrable (fun ω => (g ω) ^ 2) μ)
    (hfg : Integrable (fun ω => f ω * g ω) μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hI1 : (∫ ω, (f ω) ^ 2 ∂μ) ≤ a) (hI2 : (∫ ω, (g ω) ^ 2 ∂μ) ≤ b) :
    (∫ ω, f ω * g ω ∂μ) ≤ Real.sqrt a * Real.sqrt b := by
  by_cases h0 : a = 0 ∨ b = 0
  · rcases h0 with rfl | rfl
    · have hzero : (∫ ω, (f ω) ^ 2 ∂μ) = 0 :=
        le_antisymm hI1 (integral_nonneg fun _ => sq_nonneg _)
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf2).mp hzero
      have hzero2 : (∫ ω, f ω * g ω ∂μ) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hae] with ω hω
        simp [sq_eq_zero_iff.mp hω]
      simp [hzero2]
    · have hzero : (∫ ω, (g ω) ^ 2 ∂μ) = 0 :=
        le_antisymm hI2 (integral_nonneg fun _ => sq_nonneg _)
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hg2).mp hzero
      have hzero2 : (∫ ω, f ω * g ω ∂μ) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hae] with ω hω
        simp [sq_eq_zero_iff.mp hω]
      simp [hzero2]
  · push Not at h0
    have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm h0.1)
    have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm h0.2)
    set t : ℝ := Real.sqrt (b / a)
    have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hb_pos ha_pos)
    have hpt : ∀ ω, f ω * g ω ≤ (t / 2) * (f ω) ^ 2 + (1 / (2 * t)) * (g ω) ^ 2 := by
      intro ω
      have h := sq_nonneg (t * f ω - g ω)
      have h1 : 2 * t * (f ω * g ω) ≤ t ^ 2 * (f ω) ^ 2 + (g ω) ^ 2 := by nlinarith
      have h2t : 0 < 2 * t := by positivity
      have hdiv := (le_div_iff₀' h2t).mpr h1
      calc f ω * g ω
          ≤ (t ^ 2 * (f ω) ^ 2 + (g ω) ^ 2) / (2 * t) := hdiv
        _ = (t / 2) * (f ω) ^ 2 + (1 / (2 * t)) * (g ω) ^ 2 := by field_simp [ht.ne']
    have hint := integral_mono hfg ((hf2.const_mul (t / 2)).add (hg2.const_mul (1 / (2 * t)))) hpt
    simp only [Pi.add_apply] at hint
    rw [integral_add (hf2.const_mul _) (hg2.const_mul _),
      integral_const_mul, integral_const_mul] at hint
    have hrhs : (t / 2) * a + (1 / (2 * t)) * b = Real.sqrt a * Real.sqrt b := by
      have hta : t * a = Real.sqrt a * Real.sqrt b := by
        have h1 : t = Real.sqrt b / Real.sqrt a := Real.sqrt_div hb a
        rw [h1]
        have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
        field_simp [hsa.ne']
        exact (Real.sq_sqrt ha).symm
      have htb : b / t = Real.sqrt a * Real.sqrt b := by
        have h1 : t = Real.sqrt b / Real.sqrt a := Real.sqrt_div hb a
        rw [h1]
        have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
        have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
        field_simp [hsa.ne', hsb.ne']
        exact (Real.sq_sqrt hb).symm
      calc (t / 2) * a + (1 / (2 * t)) * b
          = (t * a) / 2 + (b / t) / 2 := by field_simp [ht.ne']
        _ = Real.sqrt a * Real.sqrt b := by rw [hta, htb]; ring
    have hle_sum : (t / 2) * (∫ ω, (f ω) ^ 2 ∂μ) + (1 / (2 * t)) * (∫ ω, (g ω) ^ 2 ∂μ) ≤
        (t / 2) * a + (1 / (2 * t)) * b :=
      add_le_add (mul_le_mul_of_nonneg_left hI1 (by positivity))
        (mul_le_mul_of_nonneg_left hI2 (by positivity))
    linarith

/-- Gluing two couplings `γ₁ ∈ Π(P, Q)` and `γ₂ ∈ Π(Q, R)` via `condKernel` yields the
$W_2$ triangle inequality `HasW2SqLe P R ((√a + √b) ^ 2)`. -/
theorem hasW2SqLe_triangle {n : ℕ} {P Q R : Measure (Euc n)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hPQ : HasW2SqLe P Q a) (hQR : HasW2SqLe Q R b) :
    HasW2SqLe P R ((Real.sqrt a + Real.sqrt b) ^ 2) := by
  obtain ⟨γ₁, ⟨hP₁, hfst₁, hsnd₁⟩, hInt₁, hLe₁⟩ := hPQ
  obtain ⟨γ₂, ⟨hP₂, hfst₂, hsnd₂⟩, hInt₂, hLe₂⟩ := hQR
  have := hP₁; have := hP₂
  let γ₁s : Measure (Euc n × Euc n) := γ₁.map Prod.swap
  have : IsProbabilityMeasure γ₁s :=
    ⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ]; exact measure_univ⟩
  have hγ₁s_fst : γ₁s.fst = Q := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; exact hsnd₁
  have hγ₁s_snd : γ₁s.snd = P := by
    rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]; exact hfst₁
  have hγ₂_fst : γ₂.fst = Q := hfst₂
  have hγ₂_snd : γ₂.snd = R := hsnd₂
  let κ₁ : Kernel (Euc n) (Euc n) := γ₁s.condKernel
  let κ₂ : Kernel (Euc n) (Euc n) := γ₂.condKernel
  have hdis₁ : Q ⊗ₘ κ₁ = γ₁s := by rw [← hγ₁s_fst]; exact Measure.IsCondKernel.disintegrate
  have hdis₂ : Q ⊗ₘ κ₂ = γ₂ := by rw [← hγ₂_fst]; exact Measure.IsCondKernel.disintegrate
  let κ : Kernel (Euc n) (Euc n × Euc n) := κ₁ ×ₖ κ₂
  let μ : Measure (Euc n × (Euc n × Euc n)) := Q ⊗ₘ κ
  have : IsProbabilityMeasure μ := inferInstance
  have hmap_qp : μ.map (fun z => (z.1, z.2.1)) = γ₁s := by
    rw [← hdis₁]
    have : IsProbabilityMeasure (μ.map (fun z => (z.1, z.2.1))) :=
      ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; exact measure_univ⟩
    refine Measure.ext_prod fun {s t} hs ht => ?_
    rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
    have hpre : (fun z : Euc n × (Euc n × Euc n) => (z.1, z.2.1)) ⁻¹' (s ×ˢ t) =
        s ×ˢ (t ×ˢ Set.univ) := by ext z; simp
    rw [hpre, Measure.compProd_apply_prod hs (ht.prod MeasurableSet.univ),
      Measure.compProd_apply_prod hs ht]
    refine setLIntegral_congr_fun hs fun x _ => ?_
    dsimp [κ]
    rw [Kernel.prod_apply, Measure.prod_prod, measure_univ, mul_one]
  have hmap_qr : μ.map (fun z => (z.1, z.2.2)) = γ₂ := by
    rw [← hdis₂]
    have : IsProbabilityMeasure (μ.map (fun z => (z.1, z.2.2))) :=
      ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; exact measure_univ⟩
    refine Measure.ext_prod fun {s t} hs ht => ?_
    rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
    have hpre : (fun z : Euc n × (Euc n × Euc n) => (z.1, z.2.2)) ⁻¹' (s ×ˢ t) =
        s ×ˢ (Set.univ ×ˢ t) := by ext z; simp
    rw [hpre, Measure.compProd_apply_prod hs (MeasurableSet.univ.prod ht),
      Measure.compProd_apply_prod hs ht]
    refine setLIntegral_congr_fun hs fun x _ => ?_
    dsimp [κ]
    rw [Kernel.prod_apply, Measure.prod_prod, measure_univ, one_mul]
  let γPR : Measure (Euc n × Euc n) := μ.map Prod.snd
  have : IsProbabilityMeasure γPR :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ]; exact measure_univ⟩
  have hfstPR : γPR.map Prod.fst = P := by
    dsimp [γPR]
    rw [Measure.map_map measurable_fst measurable_snd]
    have hcomp : Prod.fst ∘ (Prod.snd : Euc n × (Euc n × Euc n) → Euc n × Euc n) =
        Prod.snd ∘ (fun z : Euc n × (Euc n × Euc n) => (z.1, z.2.1)) := rfl
    rw [hcomp, ← Measure.map_map measurable_snd (by fun_prop), hmap_qp]; exact hγ₁s_snd
  have hsndPR : γPR.map Prod.snd = R := by
    dsimp [γPR]
    rw [Measure.map_map measurable_snd measurable_snd]
    have hcomp : Prod.snd ∘ (Prod.snd : Euc n × (Euc n × Euc n) → Euc n × Euc n) =
        Prod.snd ∘ (fun z : Euc n × (Euc n × Euc n) => (z.1, z.2.2)) := rfl
    rw [hcomp, ← Measure.map_map measurable_snd (by fun_prop), hmap_qr]; exact hγ₂_snd
  have hInt_qp : Integrable (fun z : Euc n × (Euc n × Euc n) => ‖z.2.1 - z.1‖ ^ 2) μ := by
    have hInt₁s : Integrable (fun w : Euc n × Euc n => ‖w.2 - w.1‖ ^ 2) γ₁s := by
      exact (integrable_map_measure
        (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.2 - w.1‖ ^ 2)).aestronglyMeasurable
        measurable_swap.aemeasurable).mpr (by simpa [Function.comp_def] using hInt₁)
    exact (integrable_map_measure
      (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.2 - w.1‖ ^ 2)).aestronglyMeasurable
      (by fun_prop : Measurable (fun z : Euc n × (Euc n × Euc n) => (z.1, z.2.1))).aemeasurable).mp
      (by rwa [hmap_qp])
  have hInt_qr : Integrable (fun z : Euc n × (Euc n × Euc n) => ‖z.1 - z.2.2‖ ^ 2) μ := by
    exact (integrable_map_measure
      (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2)).aestronglyMeasurable
      (by fun_prop : Measurable (fun z : Euc n × (Euc n × Euc n) => (z.1, z.2.2))).aemeasurable).mp
      (by rwa [hmap_qr])
  have hInt_pr : Integrable (fun z : Euc n × (Euc n × Euc n) => ‖z.2.1 - z.2.2‖ ^ 2) μ := by
    refine Integrable.mono' ((hInt_qp.const_mul 2).add (hInt_qr.const_mul 2))
      (by fun_prop : Continuous (fun z : Euc n × (Euc n × Euc n) => ‖z.2.1 - z.2.2‖ ^ 2)).aestronglyMeasurable ?_
    filter_upwards with z
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖z.2.1 - z.2.2‖ ≤ ‖z.2.1 - z.1‖ + ‖z.1 - z.2.2‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub z.2.1 z.1 z.2.2
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖z.2.1 - z.1‖ - ‖z.1 - z.2.2‖)]
  have hInt_prod : Integrable (fun z : Euc n × (Euc n × Euc n) => ‖z.2.1 - z.1‖ * ‖z.1 - z.2.2‖) μ := by
    refine Integrable.mono' (hInt_qp.add hInt_qr)
      (by fun_prop : Continuous (fun z : Euc n × (Euc n × Euc n) => ‖z.2.1 - z.1‖ * ‖z.1 - z.2.2‖)).aestronglyMeasurable ?_
    filter_upwards with z
    simp only [Pi.add_apply, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖z.2.1 - z.1‖ - ‖z.1 - z.2.2‖)]
  have hI1 : (∫ z, ‖z.2.1 - z.1‖ ^ 2 ∂μ) ≤ a := by
    have heq : (∫ z, ‖z.2.1 - z.1‖ ^ 2 ∂μ) = ∫ w, ‖w.1 - w.2‖ ^ 2 ∂γ₁ := by
      calc (∫ z, ‖z.2.1 - z.1‖ ^ 2 ∂μ)
          = ∫ w, ‖w.2 - w.1‖ ^ 2 ∂γ₁s := by
              rw [← hmap_qp, integral_map
                (by fun_prop : Measurable (fun z : Euc n × (Euc n × Euc n) => (z.1, z.2.1))).aemeasurable
                (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.2 - w.1‖ ^ 2)).aestronglyMeasurable]
        _ = ∫ w, ‖w.1 - w.2‖ ^ 2 ∂γ₁ := by
              dsimp [γ₁s]
              rw [integral_map measurable_swap.aemeasurable
                (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.2 - w.1‖ ^ 2)).aestronglyMeasurable]
              rfl
    rw [heq]; exact hLe₁
  have hI2 : (∫ z, ‖z.1 - z.2.2‖ ^ 2 ∂μ) ≤ b := by
    have heq : (∫ z, ‖z.1 - z.2.2‖ ^ 2 ∂μ) = ∫ w, ‖w.1 - w.2‖ ^ 2 ∂γ₂ := by
      rw [← hmap_qr, integral_map
        (by fun_prop : Measurable (fun z : Euc n × (Euc n × Euc n) => (z.1, z.2.2))).aemeasurable
        (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2)).aestronglyMeasurable]
    rw [heq]; exact hLe₂
  have hCS := integral_mul_le_sqrt_mul_sqrt μ
    (fun z => ‖z.2.1 - z.1‖) (fun z => ‖z.1 - z.2.2‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    hInt_qp hInt_qr hInt_prod ha hb hI1 hI2
  have hPR_le : (∫ z, ‖z.2.1 - z.2.2‖ ^ 2 ∂μ) ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    have hpt : ∀ z : Euc n × (Euc n × Euc n),
        ‖z.2.1 - z.2.2‖ ^ 2 ≤ ‖z.2.1 - z.1‖ ^ 2 + 2 * (‖z.2.1 - z.1‖ * ‖z.1 - z.2.2‖) + ‖z.1 - z.2.2‖ ^ 2 := by
      intro z
      have htri : ‖z.2.1 - z.2.2‖ ≤ ‖z.2.1 - z.1‖ + ‖z.1 - z.2.2‖ := by
        simpa using norm_sub_le_norm_sub_add_norm_sub z.2.1 z.1 z.2.2
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      linarith
    have h12 : Integrable (fun z : Euc n × (Euc n × Euc n) =>
        ‖z.2.1 - z.1‖ ^ 2 + 2 * (‖z.2.1 - z.1‖ * ‖z.1 - z.2.2‖)) μ :=
      hInt_qp.add (hInt_prod.const_mul 2)
    have hint := integral_mono hInt_pr (h12.add hInt_qr) hpt
    have hsplit : (∫ z, (‖z.2.1 - z.1‖ ^ 2 + 2 * (‖z.2.1 - z.1‖ * ‖z.1 - z.2.2‖)) + ‖z.1 - z.2.2‖ ^ 2 ∂μ) =
        (∫ z, ‖z.2.1 - z.1‖ ^ 2 ∂μ) + 2 * (∫ z, ‖z.2.1 - z.1‖ * ‖z.1 - z.2.2‖ ∂μ) +
          (∫ z, ‖z.1 - z.2.2‖ ^ 2 ∂μ) := by
      rw [integral_add h12 hInt_qr, integral_add hInt_qp (hInt_prod.const_mul 2), integral_const_mul]
    simp only [Pi.add_apply] at hint
    rw [hsplit] at hint
    have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 = a + 2 * (Real.sqrt a * Real.sqrt b) + b := by
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; ring
    linarith
  refine ⟨γPR, ⟨inferInstance, hfstPR, hsndPR⟩, ?_, ?_⟩
  · exact (integrable_map_measure
      (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2)).aestronglyMeasurable
      measurable_snd.aemeasurable).mpr hInt_pr
  · rw [integral_map measurable_snd.aemeasurable
      (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.1 - w.2‖ ^ 2)).aestronglyMeasurable]
    exact hPR_le

/-! ### 2. End-to-End Theorem 2(b) Pipeline from Independent Summands + $W_2$ Coupling -/

/-- Auxiliary lemma: `E‖Z‖² ≥ (1 - √ε)²` whenever `‖X‖ = 1` a.s. and `E‖X - Z‖² = ε ≤ 1`. -/
theorem mean_norm_sq_ge_one_sub_sqrt {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Z : Ω → Euc n)
    (hXm : Measurable X) (hZm : Measurable Z)
    (hX : ∀ᵐ ω ∂μ, ‖X ω‖ = 1)
    (hXZ_int : Integrable (fun ω => ‖X ω - Z ω‖ ^ 2) μ)
    (hZ_int : Integrable (fun ω => ‖Z ω‖ ^ 2) μ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hXZ_eq : (∫ ω, ‖X ω - Z ω‖ ^ 2 ∂μ) = ε) :
    (1 - Real.sqrt ε) ^ 2 ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂μ := by
  set b : ℝ := ∫ ω, ‖Z ω‖ ^ 2 ∂μ
  have hb0 : 0 ≤ b := integral_nonneg fun _ => sq_nonneg _
  suffices h : 1 ≤ Real.sqrt b + Real.sqrt ε by
    have h1 : 1 - Real.sqrt ε ≤ Real.sqrt b := by linarith
    have h2 : 0 ≤ 1 - Real.sqrt ε := sub_nonneg.mpr (Real.sqrt_le_one.mpr hε1)
    have hsq := pow_le_pow_left₀ h2 h1 2
    rwa [Real.sq_sqrt hb0] at hsq
  have hInt_prod : Integrable (fun ω => ‖Z ω‖ * ‖X ω - Z ω‖) μ := by
    refine Integrable.mono' (hZ_int.add hXZ_int)
      ((hZm.norm.mul (hXm.sub hZm).norm).aestronglyMeasurable) ?_
    filter_upwards with ω
    simp only [Pi.add_apply, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖Z ω‖ - ‖X ω - Z ω‖)]
  have hCS := integral_mul_le_sqrt_mul_sqrt μ
    (fun ω => ‖Z ω‖) (fun ω => ‖X ω - Z ω‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    hZ_int hXZ_int hInt_prod hb0 hε0 le_rfl hXZ_eq.le
  have h1_le : (1 : ℝ) ≤ b + 2 * (Real.sqrt b * Real.sqrt ε) + ε := by
    have hae : ∀ᵐ ω ∂μ, (1 : ℝ) ≤ ‖Z ω‖ ^ 2 + 2 * (‖Z ω‖ * ‖X ω - Z ω‖) + ‖X ω - Z ω‖ ^ 2 := by
      filter_upwards [hX] with ω hω
      have htri : (1 : ℝ) ≤ ‖Z ω‖ + ‖X ω - Z ω‖ := by
        rw [← hω]
        have := norm_add_le (Z ω) (X ω - Z ω)
        simpa [add_sub_cancel] using this
      have hsq := pow_le_pow_left₀ (by norm_num) htri 2
      linarith
    have h12 : Integrable (fun ω => ‖Z ω‖ ^ 2 + 2 * (‖Z ω‖ * ‖X ω - Z ω‖)) μ :=
      hZ_int.add (hInt_prod.const_mul 2)
    have hint := integral_mono_ae (integrable_const (1 : ℝ)) (h12.add hXZ_int) hae
    have hsplit : (∫ ω, (‖Z ω‖ ^ 2 + 2 * (‖Z ω‖ * ‖X ω - Z ω‖)) + ‖X ω - Z ω‖ ^ 2 ∂μ) =
        b + 2 * (∫ ω, ‖Z ω‖ * ‖X ω - Z ω‖ ∂μ) + ε := by
      rw [integral_add h12 hXZ_int, integral_add hZ_int (hInt_prod.const_mul 2),
        integral_const_mul, hXZ_eq]
    simp only [Pi.add_apply] at hint
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, hsplit] at hint
    linarith
  have hsq_eq : (Real.sqrt b + Real.sqrt ε) ^ 2 = b + 2 * (Real.sqrt b * Real.sqrt ε) + ε := by
    rw [add_sq, Real.sq_sqrt hb0, Real.sq_sqrt hε0]; ring
  have hsq_ge : (1 : ℝ) ^ 2 ≤ (Real.sqrt b + Real.sqrt ε) ^ 2 := by linarith
  have hnonneg : 0 ≤ Real.sqrt b + Real.sqrt ε := by positivity
  nlinarith

/-- Parallel composition of Markov kernels preserves product marginals:
`((μ.prod ν) ⊗ₘ (κ ∥ₖ η)).map Prod.snd = ((μ ⊗ₘ κ).map Prod.snd).prod ((ν ⊗ₘ η).map Prod.snd)`. -/
theorem snd_compProd_parallelComp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η] :
    ((μ.prod ν) ⊗ₘ (κ ∥ₖ η)).map Prod.snd =
      ((μ ⊗ₘ κ).map Prod.snd).prod ((ν ⊗ₘ η).map Prod.snd) := by
  have : IsProbabilityMeasure (((μ.prod ν) ⊗ₘ (κ ∥ₖ η)).map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ]; exact measure_univ⟩
  have : IsProbabilityMeasure ((μ ⊗ₘ κ).map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ]; exact measure_univ⟩
  have : IsProbabilityMeasure ((ν ⊗ₘ η).map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ]; exact measure_univ⟩
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.map_apply measurable_snd (hs.prod ht)]
  have hpre : Prod.snd ⁻¹' (s ×ˢ t) = (Set.univ : Set (α × α)) ×ˢ (s ×ˢ t) := by ext z; simp
  rw [hpre, Measure.compProd_apply_prod MeasurableSet.univ (hs.prod ht)]
  simp_rw [Kernel.parallelComp_apply_prod s t]
  rw [setLIntegral_univ, lintegral_prod_mul (κ.measurable_coe hs).aemeasurable
    (η.measurable_coe ht).aemeasurable]
  rw [Measure.prod_prod, Measure.map_apply measurable_snd hs, Measure.map_apply measurable_snd ht]
  have hp1 : Prod.snd ⁻¹' s = (Set.univ : Set α) ×ˢ s := by ext z; simp
  have hp2 : Prod.snd ⁻¹' t = (Set.univ : Set α) ×ˢ t := by ext z; simp
  rw [hp1, hp2, Measure.compProd_apply_prod MeasurableSet.univ hs,
    Measure.compProd_apply_prod MeasurableSet.univ ht, setLIntegral_univ, setLIntegral_univ]

/-- First coordinate marginal of `Q ⊗ₘ (κ ∥ₖ κ)` is `(Q.map Prod.fst) ⊗ₘ κ`. -/
theorem fst_fst_compProd_parallelComp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (Q : Measure (α × α)) [IsProbabilityMeasure Q]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    (Q ⊗ₘ (κ ∥ₖ κ)).map (fun z : (α × α) × (β × β) => (z.1.1, z.2.1)) =
      (Q.map Prod.fst) ⊗ₘ κ := by
  have : IsProbabilityMeasure (Q.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; exact measure_univ⟩
  have : IsProbabilityMeasure ((Q ⊗ₘ (κ ∥ₖ κ)).map (fun z => (z.1.1, z.2.1))) :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; exact measure_univ⟩
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
  have hpre : (fun z : (α × α) × (β × β) => (z.1.1, z.2.1)) ⁻¹' (s ×ˢ t) =
      (s ×ˢ Set.univ) ×ˢ (t ×ˢ Set.univ) := by ext z; simp
  rw [hpre, Measure.compProd_apply_prod (hs.prod MeasurableSet.univ) (ht.prod MeasurableSet.univ)]
  simp_rw [Kernel.parallelComp_apply_prod t Set.univ, measure_univ, mul_one]
  rw [Measure.compProd_apply_prod hs ht]
  have h1 : (∫⁻ x in s, κ x t ∂(Q.map Prod.fst)) =
      ∫⁻ p in Prod.fst ⁻¹' s, κ p.1 t ∂Q :=
    setLIntegral_map hs (κ.measurable_coe ht) measurable_fst
  rw [h1]; congr 2; ext p; simp

/-- Second coordinate marginal of `Q ⊗ₘ (κ ∥ₖ κ)` is `(Q.map Prod.snd) ⊗ₘ κ`. -/
theorem snd_snd_compProd_parallelComp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (Q : Measure (α × α)) [IsProbabilityMeasure Q]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    (Q ⊗ₘ (κ ∥ₖ κ)).map (fun z : (α × α) × (β × β) => (z.1.2, z.2.2)) =
      (Q.map Prod.snd) ⊗ₘ κ := by
  have : IsProbabilityMeasure (Q.map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ]; exact measure_univ⟩
  have : IsProbabilityMeasure ((Q ⊗ₘ (κ ∥ₖ κ)).map (fun z => (z.1.2, z.2.2))) :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; exact measure_univ⟩
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
  have hpre : (fun z : (α × α) × (β × β) => (z.1.2, z.2.2)) ⁻¹' (s ×ˢ t) =
      (Set.univ ×ˢ s) ×ˢ (Set.univ ×ˢ t) := by ext z; simp
  rw [hpre, Measure.compProd_apply_prod (MeasurableSet.univ.prod hs) (MeasurableSet.univ.prod ht)]
  simp_rw [Kernel.parallelComp_apply_prod Set.univ t, measure_univ, one_mul]
  rw [Measure.compProd_apply_prod hs ht]
  have h1 : (∫⁻ x in s, κ x t ∂(Q.map Prod.snd)) =
      ∫⁻ p in Prod.snd ⁻¹' s, κ p.2 t ∂Q :=
    setLIntegral_map hs (κ.measurable_coe ht) measurable_snd
  rw [h1]; congr 2; ext p; simp

/-- Elementary Cauchy–Schwarz for finite sums: `(∑ i : Fin k, f i)² ≤ k * ∑ i, (f i)²`. -/
private theorem sq_sum_le_fin_mul_sum_sq {k : ℕ} (f : Fin k → ℝ) :
    (∑ i : Fin k, f i) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i : Fin k, ∑ j : Fin k, (f i - f j) ^ 2 =
      2 * ((k : ℝ) * ∑ i : Fin k, (f i) ^ 2 - (∑ i : Fin k, f i) ^ 2) := by
    have h1 : ∀ i : Fin k, ∑ j : Fin k, (f i - f j) ^ 2 =
        (k : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j : Fin k, f j) + ∑ j : Fin k, (f j) ^ 2 := by
      intro i
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

set_option maxHeartbeats 800000 in
/-- **End-to-End Theorem 2(b) Pipeline:** Given a sphere law `P` on `S^{n-1}`, an independent-summand
approximation `Z = m + ∑ i, U_i` (`μs : Fin k → Measure (Euc n)`) with `HasW2SqLe P (Law Z) ε`,
and for every `r ∈ (0, 1)` single-summand couplings `Q_i` with `klDiv ≤ d_i * I(r)` and
`E⟪U_i, V_i⟫ = r E‖U_i‖²`, the explicit cubic rate bound of Theorem 2(b) holds whenever
`Δ = σ^{2/3} + (12 ε)^{1/3} ≤ (1 - s) / 8`. -/
theorem rate_bound_of_w2_summands {n k : ℕ} (hn : 0 < n)
    {s ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (_hε0 : 0 ≤ ε)
    (P : Measure (Euc n)) [IsProbabilityMeasure P] (hPunit : ∀ᵐ x ∂P, ‖x‖ = 1)
    (m : Euc n) (μs : Fin k → Measure (Euc n)) [∀ i, IsProbabilityMeasure (μs i)]
    (d : Fin k → ℕ)
    (hCentered : ∀ i, (∫ x, x ∂(μs i)) = 0)
    (hFourth : ∀ i, Integrable (fun x : Euc n => ‖x‖ ^ 4) (μs i))
    (hW2 : HasW2SqLe P ((Measure.pi μs).map (fun u : Fin k → Euc n => m + ∑ i : Fin k, u i)) ε)
    (hSummandCoupling : ∀ r : ℝ, 0 < r → r < 1 → ∀ i : Fin k,
      ∃ Q : Measure (Euc n × Euc n),
        IsCoupling (μs i) (μs i) Q ∧
        (∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ∂Q) = r * ∫ x : Euc n, ‖x‖ ^ 2 ∂(μs i) ∧
        klDiv Q ((μs i).prod (μs i)) ≤ ENNReal.ofReal ((d i : ℝ) * gaussianRate r))
    (hΔle : (summandSigmaSq m μs) ^ ((1 : ℝ) / 3) + (12 * ε) ^ ((1 : ℝ) / 3) ≤ (1 - s) / 8) :
    conflictRate n s P ≤
      (((∑ i : Fin k, d i : ℕ) : ℝ) / (n : ℝ)) * gaussianRate s +
      (((∑ i : Fin k, d i : ℕ) : ℝ) / (n : ℝ)) * (2 * gaussianRate s + 8 * rateLipConst s) *
        ((summandSigmaSq m μs) ^ ((1 : ℝ) / 3) + (12 * ε) ^ ((1 : ℝ) / 3)) +
      2 * Real.log 2 / (n : ℝ) := by
  let sumFn : (Fin k → Euc n) → Euc n := fun u => m + ∑ i : Fin k, u i
  have hsm : Measurable sumFn := by dsimp [sumFn]; fun_prop
  let PZ : Measure (Euc n) := (Measure.pi μs).map sumFn
  have : IsProbabilityMeasure PZ :=
    ⟨by rw [Measure.map_apply hsm MeasurableSet.univ]; exact measure_univ⟩
  obtain ⟨γPX, ⟨hProbγ, hγfst, hγsnd⟩, hγInt, hγLe⟩ := hW2
  have := hProbγ
  set ε₀ : ℝ := ∫ w : Euc n × Euc n, ‖w.1 - w.2‖ ^ 2 ∂γPX with hε₀_def
  have hε₀_nonneg : 0 ≤ ε₀ := integral_nonneg fun _ => sq_nonneg _
  have hε₀_le : ε₀ ≤ ε := hγLe
  have hσ_nonneg : 0 ≤ summandSigmaSq m μs := by
    unfold summandSigmaSq
    have h1 : 0 ≤ ∑ i : Fin k, covQuad (μs i) m :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
    have h2 : 0 ≤ ∑ i : Fin k, ∫ x : Euc n, ‖x‖ ^ 4 ∂(μs i) :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun _ => by positivity
    have h3 : 0 ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
        covCrossTrace (μs i) (μs j) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        integral_nonneg fun _ => sq_nonneg _
    linarith
  have hΔ₀_le : (summandSigmaSq m μs) ^ ((1 : ℝ) / 3) + (12 * ε₀) ^ ((1 : ℝ) / 3) ≤
      (summandSigmaSq m μs) ^ ((1 : ℝ) / 3) + (12 * ε) ^ ((1 : ℝ) / 3) := by
    have h := Real.rpow_le_rpow (by positivity) (show 12 * ε₀ ≤ 12 * ε by linarith)
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 3)
    linarith
  have hΔ₀_le8 : (summandSigmaSq m μs) ^ ((1 : ℝ) / 3) + (12 * ε₀) ^ ((1 : ℝ) / 3) ≤ (1 - s) / 8 :=
    hΔ₀_le.trans hΔle
  have hε₀_le1 : ε₀ ≤ 1 := by
    have hv : (12 * ε₀) ^ ((1 : ℝ) / 3) ≤ (1 - s) / 8 := by
      have : 0 ≤ (summandSigmaSq m μs) ^ ((1 : ℝ) / 3) := by positivity
      linarith
    have h3 : 12 * ε₀ ≤ ((1 - s) / 8) ^ 3 := by
      calc 12 * ε₀ = ((12 * ε₀) ^ ((1 : ℝ) / 3)) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ ((1 - s) / 8) ^ 3 := pow_le_pow_left₀ (by positivity) hv 3
    have h8 : (1 - s) / 8 ≤ 1 := by linarith
    have h8_3 : ((1 - s) / 8) ^ 3 ≤ 1 := by
      calc ((1 - s) / 8) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (by linarith) h8 3
        _ = 1 := one_pow 3
    linarith
  -- Disintegrate γPX.map Prod.swap into PZ ⊗ₘ κ
  let γZP : Measure (Euc n × Euc n) := γPX.map Prod.swap
  have : IsProbabilityMeasure γZP :=
    ⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ]; exact measure_univ⟩
  have hγZP_fst : γZP.fst = PZ := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; exact hγsnd
  have hγZP_snd : γZP.snd = P := by
    rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]; exact hγfst
  let κ : Kernel (Euc n) (Euc n) := γZP.condKernel
  have hdis : PZ ⊗ₘ κ = γZP := by rw [← hγZP_fst]; exact Measure.IsCondKernel.disintegrate
  have hPZ_norm2_int : Integrable (fun z : Euc n => ‖z‖ ^ 2) PZ := by
    have hZ2_pi : Integrable (fun u : Fin k → Euc n => ‖sumFn u‖ ^ 2) (Measure.pi μs) := by
      have h4i : ∀ i : Fin k, Integrable (fun u : Fin k → Euc n => ‖u i‖ ^ 2) (Measure.pi μs) := by
        intro i
        have h2i : Integrable (fun x : Euc n => ‖x‖ ^ 2) (μs i) := by
          refine Integrable.mono' ((hFourth i).add (integrable_const (1 : ℝ)))
            ((continuous_norm.pow 2).aestronglyMeasurable) ?_
          filter_upwards with x
          simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)]
        exact (integrable_map_measure
          (continuous_norm.pow 2).aestronglyMeasurable
          (measurable_pi_apply i).aemeasurable).mp (by rwa [(measurePreserving_eval μs i).map_eq])
      have hsum_int : Integrable (fun u : Fin k → Euc n =>
          ((k : ℝ) + 1) * (‖m‖ ^ 2 + ∑ i : Fin k, ‖u i‖ ^ 2)) (Measure.pi μs) :=
        ((integrable_const (‖m‖ ^ 2)).add (integrable_finsetSum _ fun i _ => h4i i)).const_mul _
      have hmeas_sum : Measurable (fun u : Fin k → Euc n => ‖sumFn u‖ ^ 2) :=
        hsm.norm.pow_const 2
      refine Integrable.mono' hsum_int hmeas_sum.aestronglyMeasurable ?_
      filter_upwards with u
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖sumFn u‖ ≤ ‖m‖ + ∑ i : Fin k, ‖u i‖ := by
        dsimp [sumFn]
        exact (norm_add_le m _).trans (add_le_add le_rfl (norm_sum_le Finset.univ u))
      have hcs : (‖m‖ + ∑ i : Fin k, ‖u i‖) ^ 2 ≤
          ((k : ℝ) + 1) * (‖m‖ ^ 2 + ∑ i : Fin k, ‖u i‖ ^ 2) := by
        have hsum_cs : (∑ i : Fin k, ‖u i‖) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, ‖u i‖ ^ 2 :=
          sq_sum_le_fin_mul_sum_sq fun i => ‖u i‖
        have hcross : 2 * ‖m‖ * (∑ i : Fin k, ‖u i‖) ≤
            (k : ℝ) * ‖m‖ ^ 2 + ∑ i : Fin k, ‖u i‖ ^ 2 := by
          have : 0 ≤ ∑ i : Fin k, (‖m‖ - ‖u i‖) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hexp : ∑ i : Fin k, (‖m‖ - ‖u i‖) ^ 2 =
              (k : ℝ) * ‖m‖ ^ 2 - 2 * ‖m‖ * (∑ i : Fin k, ‖u i‖) + ∑ i : Fin k, ‖u i‖ ^ 2 := by
            simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
          linarith
        nlinarith
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    exact (integrable_map_measure
      (by fun_prop : Continuous (fun z : Euc n => ‖z‖ ^ 2)).aestronglyMeasurable
      hsm.aemeasurable).mpr hZ2_pi
  have hEZ2_ge : (1 - Real.sqrt ε₀) ^ 2 ≤ ∫ z : Euc n, ‖z‖ ^ 2 ∂PZ := by
    have hXunit : ∀ᵐ w ∂γPX, ‖w.1‖ = 1 :=
      (⟨measurable_fst, hγfst⟩ : MeasurePreserving Prod.fst γPX P).quasiMeasurePreserving.ae hPunit
    have hZint : Integrable (fun w : Euc n × Euc n => ‖w.2‖ ^ 2) γPX :=
      (integrable_map_measure
        (by fun_prop : Continuous (fun z : Euc n => ‖z‖ ^ 2)).aestronglyMeasurable
        measurable_snd.aemeasurable).mp (by rwa [hγsnd])
    have hge := mean_norm_sq_ge_one_sub_sqrt γPX Prod.fst Prod.snd measurable_fst measurable_snd
      hXunit hγInt hZint hε₀_nonneg hε₀_le1 rfl
    dsimp [PZ]
    rw [← hγsnd, integral_map measurable_snd.aemeasurable
      (by fun_prop : Continuous (fun z : Euc n => ‖z‖ ^ 2)).aestronglyMeasurable]
    exact hge
  -- Also E‖Z‖² = ‖m‖² + ∑ i, E‖U_i‖²
  have hEZ2_eq : (∫ z : Euc n, ‖z‖ ^ 2 ∂PZ) = ‖m‖ ^ 2 + ∑ i : Fin k, ∫ x : Euc n, ‖x‖ ^ 2 ∂(μs i) := by
    let diag : Euc n → Euc n × Euc n := fun x => (x, x)
    let Qd : Fin k → Measure (Euc n × Euc n) := fun i => (μs i).map diag
    have : ∀ i, IsProbabilityMeasure (Qd i) := fun i =>
      ⟨by rw [Measure.map_apply (by dsimp [diag]; fun_prop) MeasurableSet.univ]; exact measure_univ⟩
    have hfst : ∀ i, (Qd i).map Prod.fst = μs i := fun i => by
      dsimp [Qd, diag]; rw [Measure.map_map measurable_fst (by fun_prop)]; exact Measure.map_id
    have hsnd : ∀ i, (Qd i).map Prod.snd = μs i := fun i => by
      dsimp [Qd, diag]; rw [Measure.map_map measurable_snd (by fun_prop)]; exact Measure.map_id
    obtain ⟨hmean, _⟩ := lemma_1_coupled_variance_le m Qd
      (fun i => by rw [hfst i, hsnd i])
      (fun i => by rw [hfst i]; exact hCentered i)
      (fun i => by rw [hfst i]; exact hFourth i)
    have hmapQ : (Measure.pi μs).map (fun u : Fin k → Euc n => fun i => diag (u i)) = Measure.pi Qd :=
      Measure.pi_map_pi (μ := μs) (f := fun _ : Fin k => diag)
        (fun _ => (by dsimp [diag]; fun_prop : Measurable diag).aemeasurable)
    have hLHS : (∫ z : Euc n, ‖z‖ ^ 2 ∂PZ) =
        ∫ ω, ⟪m + ∑ i : Fin k, (ω i).1, m + ∑ i : Fin k, (ω i).2⟫_ℝ ∂(Measure.pi Qd) := by
      dsimp [PZ]
      rw [integral_map hsm.aemeasurable
        (by fun_prop : Continuous (fun z : Euc n => ‖z‖ ^ 2)).aestronglyMeasurable,
        ← hmapQ, integral_map (by dsimp [diag]; fun_prop : Measurable (fun u : Fin k → Euc n => fun i => diag (u i))).aemeasurable
        (by fun_prop : Continuous (fun ω : Fin k → Euc n × Euc n => ⟪m + ∑ i, (ω i).1, m + ∑ i, (ω i).2⟫_ℝ)).aestronglyMeasurable]
      congr 1; ext u; dsimp [sumFn, diag]; rw [real_inner_self_eq_norm_sq]
    rw [hLHS, hmean]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [Qd, diag]
    rw [integral_map (by fun_prop : Measurable (fun x : Euc n => (x, x))).aemeasurable
      (by fun_prop : Continuous (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ)).aestronglyMeasurable]
    congr 1; ext x; exact real_inner_self_eq_norm_sq x
  -- Apply theorem_2b_explicit_cubic_rate at ε₀, then lift ε₀ ≤ ε!
  have h2b_ε₀ : conflictRate n s P ≤
      (((∑ i : Fin k, d i : ℕ) : ℝ) / (n : ℝ)) * gaussianRate s +
      (((∑ i : Fin k, d i : ℕ) : ℝ) / (n : ℝ)) * (2 * gaussianRate s + 8 * rateLipConst s) *
        ((summandSigmaSq m μs) ^ ((1 : ℝ) / 3) + (12 * ε₀) ^ ((1 : ℝ) / 3)) +
      2 * Real.log 2 / (n : ℝ) := by
    refine theorem_2b_explicit_cubic_rate hn hs0 hs1 (Nat.cast_nonneg _) hσ_nonneg hε₀_nonneg
      hΔ₀_le8 P ?_ ?_
    · intro r hsr hr1 hη0 hη1 hΔlt
      have hr0 : 0 < r := hs0.trans hsr
      choose Q hQ using hSummandCoupling r hr0 hr1
      have : ∀ i, IsProbabilityMeasure (Q i) := fun i => (hQ i).1.1
      have hQfst : ∀ i, (Q i).map Prod.fst = μs i := fun i => (hQ i).1.2.1
      have hQsnd : ∀ i, (Q i).map Prod.snd = μs i := fun i => (hQ i).1.2.2
      have hSame : ∀ i, (Q i).map Prod.snd = (Q i).map Prod.fst := fun i => by rw [hQfst i, hQsnd i]
      obtain ⟨hWZ_eq, hZW_mean_eq, hZW_kl, hZW_var⟩ := lemma_1_variance_bound m Q d hSame
        (fun i => by rw [hQfst i]; exact hCentered i)
        (fun i => by rw [hQfst i]; exact hFourth i)
        (fun i => by rw [hQfst i]; exact (hQ i).2.1)
        (fun i => by rw [hQfst i]; exact (hQ i).2.2) hr0.le hr1
      let μQ := Measure.pi Q
      have : IsProbabilityMeasure μQ := Measure.pi.instIsProbabilityMeasure Q
      let Zfn : (Fin k → Euc n × Euc n) → Euc n := fun ω => m + ∑ i : Fin k, (ω i).1
      let Wfn : (Fin k → Euc n × Euc n) → Euc n := fun ω => m + ∑ i : Fin k, (ω i).2
      have hZfnm : Measurable Zfn := by dsimp [Zfn]; fun_prop
      have hWfnm : Measurable Wfn := by dsimp [Wfn]; fun_prop
      have hZWm : Measurable (fun ω => (Zfn ω, Wfn ω)) := hZfnm.prodMk hWfnm
      have hZlaw : μQ.map Zfn = PZ := by
        have hLaw1 : μQ.map (fun ω : Fin k → Euc n × Euc n => fun i => (ω i).1) = Measure.pi μs := by
          have h := Measure.pi_map_pi (μ := Q) (f := fun _ : Fin k => Prod.fst)
            (fun _ => measurable_fst.aemeasurable)
          simpa [hQfst] using h
        dsimp [PZ]; rw [← hLaw1, Measure.map_map hsm (by fun_prop)]; rfl
      let QZW : Measure (Euc n × Euc n) := μQ.map (fun ω => (Zfn ω, Wfn ω))
      have : IsProbabilityMeasure QZW :=
        ⟨by rw [Measure.map_apply hZWm MeasurableSet.univ]; exact measure_univ⟩
      have hQZW_fst : QZW.map Prod.fst = PZ := by
        dsimp [QZW]; rw [Measure.map_map measurable_fst hZWm]; exact hZlaw
      have hQZW_snd : QZW.map Prod.snd = PZ := by
        dsimp [QZW]; rw [Measure.map_map measurable_snd hZWm]
        exact hWZ_eq.trans hZlaw
      -- Glue QZW with κ ∥ₖ κ to get joint law ν on (Z, W, X, Y)
      let ν : Measure ((Euc n × Euc n) × (Euc n × Euc n)) := QZW ⊗ₘ (κ ∥ₖ κ)
      have : IsProbabilityMeasure ν := inferInstance
      let Xv : (Euc n × Euc n) × (Euc n × Euc n) → Euc n := fun w => w.2.1
      let Yv : (Euc n × Euc n) × (Euc n × Euc n) → Euc n := fun w => w.2.2
      let Zv : (Euc n × Euc n) × (Euc n × Euc n) → Euc n := fun w => w.1.1
      let Wv : (Euc n × Euc n) × (Euc n × Euc n) → Euc n := fun w => w.1.2
      have hZX_law : ν.map (fun w => (w.1.1, w.2.1)) = γZP := by
        rw [fst_fst_compProd_parallelComp QZW κ, hQZW_fst, hdis]
      have hWY_law : ν.map (fun w => (w.1.2, w.2.2)) = γZP := by
        rw [snd_snd_compProd_parallelComp QZW κ, hQZW_snd, hdis]
      have hZW_law : ν.map Prod.fst = QZW := Measure.fst_compProd QZW (κ ∥ₖ κ)
      have hXlaw : ν.map Xv = P := by
        have h1 : Xv = Prod.snd ∘ (fun w : (Euc n × Euc n) × (Euc n × Euc n) => (w.1.1, w.2.1)) := rfl
        rw [h1, ← Measure.map_map measurable_snd (by fun_prop), hZX_law]; exact hγZP_snd
      have hYlaw : ν.map Yv = P := by
        have h1 : Yv = Prod.snd ∘ (fun w : (Euc n × Euc n) × (Euc n × Euc n) => (w.1.2, w.2.2)) := rfl
        rw [h1, ← Measure.map_map measurable_snd (by fun_prop), hWY_law]; exact hγZP_snd
      have hInt_γZP : Integrable (fun w : Euc n × Euc n => ‖w.2 - w.1‖ ^ 2) γZP :=
        (integrable_map_measure
          (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.2 - w.1‖ ^ 2)).aestronglyMeasurable
          measurable_swap.aemeasurable).mpr (by simpa [Function.comp_def] using hγInt)
      have hXZ_int : Integrable (fun w => ‖Xv w - Zv w‖ ^ 2) ν :=
        (integrable_map_measure
          (by fun_prop : Continuous (fun p : Euc n × Euc n => ‖p.2 - p.1‖ ^ 2)).aestronglyMeasurable
          (by fun_prop : Measurable (fun w : (Euc n × Euc n) × (Euc n × Euc n) => (w.1.1, w.2.1))).aemeasurable).mp
          (by rwa [hZX_law])
      have hYW_int : Integrable (fun w => ‖Yv w - Wv w‖ ^ 2) ν :=
        (integrable_map_measure
          (by fun_prop : Continuous (fun p : Euc n × Euc n => ‖p.2 - p.1‖ ^ 2)).aestronglyMeasurable
          (by fun_prop : Measurable (fun w : (Euc n × Euc n) × (Euc n × Euc n) => (w.1.2, w.2.2))).aemeasurable).mp
          (by rwa [hWY_law])
      have hXZ_eq : (∫ w, ‖Xv w - Zv w‖ ^ 2 ∂ν) = ε₀ := by
        calc (∫ w, ‖Xv w - Zv w‖ ^ 2 ∂ν)
            = ∫ p, ‖p.2 - p.1‖ ^ 2 ∂γZP := by
                rw [← hZX_law, integral_map
                  (by fun_prop : Measurable (fun w : (Euc n × Euc n) × (Euc n × Euc n) => (w.1.1, w.2.1))).aemeasurable
                  (by fun_prop : Continuous (fun p : Euc n × Euc n => ‖p.2 - p.1‖ ^ 2)).aestronglyMeasurable]
          _ = ε₀ := by
                dsimp [γZP]
                rw [integral_map measurable_swap.aemeasurable
                  (by fun_prop : Continuous (fun p : Euc n × Euc n => ‖p.2 - p.1‖ ^ 2)).aestronglyMeasurable]
                exact hε₀_def.symm
      have hYW_eq : (∫ w, ‖Yv w - Wv w‖ ^ 2 ∂ν) = ε₀ := by
        calc (∫ w, ‖Yv w - Wv w‖ ^ 2 ∂ν)
            = ∫ p, ‖p.2 - p.1‖ ^ 2 ∂γZP := by
                rw [← hWY_law, integral_map
                  (by fun_prop : Measurable (fun w : (Euc n × Euc n) × (Euc n × Euc n) => (w.1.2, w.2.2))).aemeasurable
                  (by fun_prop : Continuous (fun p : Euc n × Euc n => ‖p.2 - p.1‖ ^ 2)).aestronglyMeasurable]
          _ = ε₀ := by
                dsimp [γZP]
                rw [integral_map measurable_swap.aemeasurable
                  (by fun_prop : Continuous (fun p : Euc n × Euc n => ‖p.2 - p.1‖ ^ 2)).aestronglyMeasurable]
                exact hε₀_def.symm
      have hZW_mean_ν : (∫ w, ⟪Zv w, Wv w⟫_ℝ ∂ν) =
          ‖m‖ ^ 2 + r * ∑ i : Fin k, ∫ x, ‖x‖ ^ 2 ∂(μs i) := by
        calc (∫ w, ⟪Zv w, Wv w⟫_ℝ ∂ν)
            = ∫ p, ⟪p.1, p.2⟫_ℝ ∂QZW := by
                rw [← hZW_law, integral_map measurable_fst.aemeasurable
                  (by fun_prop : Continuous (fun p : Euc n × Euc n => ⟪p.1, p.2⟫_ℝ)).aestronglyMeasurable]
          _ = ∫ ω, ⟪Zfn ω, Wfn ω⟫_ℝ ∂μQ := by
                dsimp [QZW]
                rw [integral_map hZWm.aemeasurable
                  (by fun_prop : Continuous (fun p : Euc n × Euc n => ⟪p.1, p.2⟫_ℝ)).aestronglyMeasurable]
          _ = ‖m‖ ^ 2 + r * ∑ i : Fin k, ∫ x, ‖x‖ ^ 2 ∂(μs i) := by
                simpa only [hQfst] using hZW_mean_eq
      have hZW_mean_ge : r * (1 - Real.sqrt ε₀) ^ 2 ≤ ∫ w, ⟪Zv w, Wv w⟫_ℝ ∂ν := by
        rw [hZW_mean_ν]
        have h1 : r * (‖m‖ ^ 2 + ∑ i : Fin k, ∫ x, ‖x‖ ^ 2 ∂(μs i)) ≤
            ‖m‖ ^ 2 + r * ∑ i : Fin k, ∫ x, ‖x‖ ^ 2 ∂(μs i) := by
          have : 0 ≤ (1 - r) * ‖m‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
          linarith
        have h2 : r * (1 - Real.sqrt ε₀) ^ 2 ≤ r * (‖m‖ ^ 2 + ∑ i : Fin k, ∫ x, ‖x‖ ^ 2 ∂(μs i)) := by
          rw [← hEZ2_eq]; exact mul_le_mul_of_nonneg_left hEZ2_ge hr0.le
        linarith
      have hZW_sq_int_μQ : Integrable (fun ω => (⟪Zfn ω, Wfn ω⟫_ℝ - ∫ ω', ⟪Zfn ω', Wfn ω'⟫_ℝ ∂μQ) ^ 2) μQ := by
        have hZ4 : Integrable (fun ω => ‖Zfn ω‖ ^ 4) μQ := by
          have h4i : ∀ i : Fin k, Integrable (fun ω : Fin k → Euc n × Euc n => ‖(ω i).1‖ ^ 4) μQ := by
            intro i
            have h1 : Integrable (fun z : Euc n × Euc n => ‖z.1‖ ^ 4) (Q i) :=
              (integrable_map_measure
                (by fun_prop : Continuous (fun x : Euc n => ‖x‖ ^ 4)).aestronglyMeasurable
                measurable_fst.aemeasurable).mp (by rw [hQfst i]; exact hFourth i)
            exact (integrable_map_measure
              (by fun_prop : Continuous (fun z : Euc n × Euc n => ‖z.1‖ ^ 4)).aestronglyMeasurable
              (measurable_pi_apply i).aemeasurable).mp (by rwa [(measurePreserving_eval Q i).map_eq])
          have hdom : Integrable (fun ω : Fin k → Euc n × Euc n =>
              (((k : ℝ) + 1) ^ 3) * (‖m‖ ^ 4 + ∑ i : Fin k, ‖(ω i).1‖ ^ 4)) μQ :=
            ((integrable_const (‖m‖ ^ 4)).add (integrable_finsetSum _ fun i _ => h4i i)).const_mul _
          refine Integrable.mono' hdom
            (by dsimp [Zfn]; fun_prop : Continuous (fun ω => ‖Zfn ω‖ ^ 4)).aestronglyMeasurable ?_
          filter_upwards with ω
          rw [Real.norm_of_nonneg (by positivity)]
          have htri : ‖Zfn ω‖ ≤ ‖m‖ + ∑ i : Fin k, ‖(ω i).1‖ := by
            dsimp [Zfn]
            exact (norm_add_le m _).trans (add_le_add le_rfl (norm_sum_le Finset.univ fun i => (ω i).1))
          have h1 : (‖m‖ + ∑ i : Fin k, ‖(ω i).1‖) ^ 2 ≤
              ((k : ℝ) + 1) * (‖m‖ ^ 2 + ∑ i : Fin k, ‖(ω i).1‖ ^ 2) := by
            have hsum_cs : (∑ i : Fin k, ‖(ω i).1‖) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, ‖(ω i).1‖ ^ 2 :=
              sq_sum_le_fin_mul_sum_sq fun i => ‖(ω i).1‖
            have hcross : 2 * ‖m‖ * (∑ i : Fin k, ‖(ω i).1‖) ≤
                (k : ℝ) * ‖m‖ ^ 2 + ∑ i : Fin k, ‖(ω i).1‖ ^ 2 := by
              have : 0 ≤ ∑ i : Fin k, (‖m‖ - ‖(ω i).1‖) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
              have hexp : ∑ i : Fin k, (‖m‖ - ‖(ω i).1‖) ^ 2 =
                  (k : ℝ) * ‖m‖ ^ 2 - 2 * ‖m‖ * (∑ i : Fin k, ‖(ω i).1‖) + ∑ i : Fin k, ‖(ω i).1‖ ^ 2 := by
                simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← Finset.mul_sum]
              linarith
            nlinarith
          have h2 : (‖m‖ ^ 2 + ∑ i : Fin k, ‖(ω i).1‖ ^ 2) ^ 2 ≤
              ((k : ℝ) + 1) * (‖m‖ ^ 4 + ∑ i : Fin k, ‖(ω i).1‖ ^ 4) := by
            have hsum_cs : (∑ i : Fin k, ‖(ω i).1‖ ^ 2) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, (‖(ω i).1‖ ^ 2) ^ 2 :=
              sq_sum_le_fin_mul_sum_sq fun i => ‖(ω i).1‖ ^ 2
            have hcross : 2 * ‖m‖ ^ 2 * (∑ i : Fin k, ‖(ω i).1‖ ^ 2) ≤
                (k : ℝ) * ‖m‖ ^ 4 + ∑ i : Fin k, ‖(ω i).1‖ ^ 4 := by
              have : 0 ≤ ∑ i : Fin k, (‖m‖ ^ 2 - ‖(ω i).1‖ ^ 2) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
              have hexp : ∑ i : Fin k, (‖m‖ ^ 2 - ‖(ω i).1‖ ^ 2) ^ 2 =
                  (k : ℝ) * ‖m‖ ^ 4 - 2 * ‖m‖ ^ 2 * (∑ i : Fin k, ‖(ω i).1‖ ^ 2) + ∑ i : Fin k, ‖(ω i).1‖ ^ 4 := by
                have h4p : ∀ i : Fin k, (‖(ω i).1‖ ^ 2) ^ 2 = ‖(ω i).1‖ ^ 4 := fun _ => by ring
                have hm4 : (‖m‖ ^ 2) ^ 2 = ‖m‖ ^ 4 := by ring
                simp_rw [sub_sq, h4p, hm4, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← Finset.mul_sum]
              linarith
            have h4p : ∀ i : Fin k, (‖(ω i).1‖ ^ 2) ^ 2 = ‖(ω i).1‖ ^ 4 := fun _ => by ring
            simp_rw [h4p] at hsum_cs
            nlinarith
          have hpow4 : ‖Zfn ω‖ ^ 4 ≤ (‖m‖ + ∑ i : Fin k, ‖(ω i).1‖) ^ 4 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 4
          have hsq2 : ((‖m‖ + ∑ i : Fin k, ‖(ω i).1‖) ^ 2) ^ 2 ≤
              (((k : ℝ) + 1) * (‖m‖ ^ 2 + ∑ i : Fin k, ‖(ω i).1‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) h1 2
          have hsq4 : (‖m‖ + ∑ i : Fin k, ‖(ω i).1‖) ^ 4 = ((‖m‖ + ∑ i : Fin k, ‖(ω i).1‖) ^ 2) ^ 2 := by ring
          have hk1 : 0 ≤ ((k : ℝ) + 1) ^ 2 := sq_nonneg _
          have hmul := mul_le_mul_of_nonneg_left h2 hk1
          nlinarith [hpow4, hsq2, hsq4, hmul]
        have hW4 : Integrable (fun ω => ‖Wfn ω‖ ^ 4) μQ := by
          have h1 : Integrable (fun z : Euc n => ‖z‖ ^ 4) (μQ.map Zfn) :=
            (integrable_map_measure
              (by fun_prop : Continuous (fun z : Euc n => ‖z‖ ^ 4)).aestronglyMeasurable
              hZfnm.aemeasurable).mpr hZ4
          rw [← hWZ_eq] at h1
          exact (integrable_map_measure
            (by fun_prop : Continuous (fun z : Euc n => ‖z‖ ^ 4)).aestronglyMeasurable
            hWfnm.aemeasurable).mp h1
        set cM := ∫ ω', ⟪Zfn ω', Wfn ω'⟫_ℝ ∂μQ
        refine Integrable.mono' (((hZ4.add hW4).const_mul 2).add (integrable_const (2 * cM ^ 2)))
          (by dsimp [Zfn, Wfn]; fun_prop : Continuous (fun ω => (⟪Zfn ω, Wfn ω⟫_ℝ - cM) ^ 2)).aestronglyMeasurable ?_
        filter_upwards with ω
        simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
        have hcs : ⟪Zfn ω, Wfn ω⟫_ℝ ^ 2 ≤ ‖Zfn ω‖ ^ 2 * ‖Wfn ω‖ ^ 2 := by
          simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (Zfn ω) (Wfn ω)) 2
        have h2ab : 2 * (‖Zfn ω‖ ^ 2 * ‖Wfn ω‖ ^ 2) ≤ ‖Zfn ω‖ ^ 4 + ‖Wfn ω‖ ^ 4 := by
          have h := sq_nonneg (‖Zfn ω‖ ^ 2 - ‖Wfn ω‖ ^ 2)
          have ha : (‖Zfn ω‖ ^ 2) ^ 2 = ‖Zfn ω‖ ^ 4 := by ring
          have hb : (‖Wfn ω‖ ^ 2) ^ 2 = ‖Wfn ω‖ ^ 4 := by ring
          nlinarith
        nlinarith [sq_nonneg (⟪Zfn ω, Wfn ω⟫_ℝ + cM)]
      set cM := ∫ ω', ⟪Zfn ω', Wfn ω'⟫_ℝ ∂μQ
      have hcM_eq : (∫ w, ⟪Zv w, Wv w⟫_ℝ ∂ν) = cM := by
        calc (∫ w, ⟪Zv w, Wv w⟫_ℝ ∂ν)
            = ∫ p, ⟪p.1, p.2⟫_ℝ ∂QZW := by
                rw [← hZW_law, integral_map measurable_fst.aemeasurable
                  (by fun_prop : Continuous (fun p : Euc n × Euc n => ⟪p.1, p.2⟫_ℝ)).aestronglyMeasurable]
          _ = cM := by
                dsimp [QZW, cM]
                rw [integral_map hZWm.aemeasurable
                  (by fun_prop : Continuous (fun p : Euc n × Euc n => ⟪p.1, p.2⟫_ℝ)).aestronglyMeasurable]
      have hZW_sq_int_ν : Integrable (fun w => (⟪Zv w, Wv w⟫_ℝ - ∫ w', ⟪Zv w', Wv w'⟫_ℝ ∂ν) ^ 2) ν := by
        rw [hcM_eq]
        have hQZW_int : Integrable (fun p : Euc n × Euc n => (⟪p.1, p.2⟫_ℝ - cM) ^ 2) QZW :=
          (integrable_map_measure
            (by fun_prop : Continuous (fun p : Euc n × Euc n => (⟪p.1, p.2⟫_ℝ - cM) ^ 2)).aestronglyMeasurable
            hZWm.aemeasurable).mpr hZW_sq_int_μQ
        exact (integrable_map_measure
          (by fun_prop : Continuous (fun p : Euc n × Euc n => (⟪p.1, p.2⟫_ℝ - cM) ^ 2)).aestronglyMeasurable
          measurable_fst.aemeasurable).mp (by rwa [hZW_law])
      have hZW_var_ν : (∫ w, (⟪Zv w, Wv w⟫_ℝ - ∫ w', ⟪Zv w', Wv w'⟫_ℝ ∂ν) ^ 2 ∂ν) ≤ summandSigmaSq m μs := by
        rw [hcM_eq]
        calc (∫ w, (⟪Zv w, Wv w⟫_ℝ - cM) ^ 2 ∂ν)
            = ∫ p, (⟪p.1, p.2⟫_ℝ - cM) ^ 2 ∂QZW := by
                rw [← hZW_law, integral_map measurable_fst.aemeasurable
                  (by fun_prop : Continuous (fun p : Euc n × Euc n => (⟪p.1, p.2⟫_ℝ - cM) ^ 2)).aestronglyMeasurable]
          _ = ∫ ω, (⟪Zfn ω, Wfn ω⟫_ℝ - cM) ^ 2 ∂μQ := by
                dsimp [QZW]
                rw [integral_map hZWm.aemeasurable
                  (by fun_prop : Continuous (fun p : Euc n × Euc n => (⟪p.1, p.2⟫_ℝ - cM) ^ 2)).aestronglyMeasurable]
          _ ≤ summandSigmaSq m μs := by simpa only [hQfst] using hZW_var
      have hKL_XY : klDiv (ν.map (fun w => (Xv w, Yv w))) (P.prod P) ≤
          ENNReal.ofReal (((∑ i : Fin k, d i : ℕ) : ℝ) * gaussianRate r) := by
        have hprod_law : ((PZ.prod PZ) ⊗ₘ (κ ∥ₖ κ)).map Prod.snd = P.prod P := by
          rw [snd_compProd_parallelComp PZ PZ κ κ, hdis]
          exact congrArg₂ Measure.prod hγZP_snd hγZP_snd
        have hdpi := klDiv_map_le (QZW ⊗ₘ (κ ∥ₖ κ)) ((PZ.prod PZ) ⊗ₘ (κ ∥ₖ κ)) measurable_snd
        rw [hprod_law, klDiv_compProd_left QZW (PZ.prod PZ) (κ ∥ₖ κ)] at hdpi
        have hQZW_kl : klDiv QZW (PZ.prod PZ) ≤
            ENNReal.ofReal (((∑ i : Fin k, d i : ℕ) : ℝ) * gaussianRate r) := by
          change klDiv QZW ((μQ.map Zfn).prod (μQ.map Zfn)) ≤ _ at hZW_kl
          rwa [hZlaw] at hZW_kl
        exact hdpi.trans hQZW_kl
      exact theorem_2a_variational_rate_bound hn hs0 hs1 hsr hr1 (Nat.cast_nonneg _)
        hσ_nonneg hε₀_nonneg hε₀_le1 P hPunit ν Xv Yv Zv Wv
        (by dsimp [Xv]; fun_prop) (by dsimp [Yv]; fun_prop) hXlaw hYlaw
        hXZ_int hYW_int hXZ_eq hYW_eq hZW_sq_int_ν hZW_mean_ge hZW_var_ν hKL_XY
        hη0 hη1 hΔlt
    · -- Degenerate case σ² = 0 and ε₀ = 0: X = Z a.s., ‖Z‖² = 1 a.s., Var(‖Z‖²) = 0,
      -- in fact ∑ E‖U_i‖⁴ = 0 implies U_i = 0 a.s. so Z = m a.s. so P = dirac m with ‖m‖ = 1!
      intro hσ0 hε₀z
      have hU0 : ∀ i : Fin k, ∀ᵐ x ∂(μs i), x = 0 := by
        intro i
        have hsum4_0 : ∑ j : Fin k, ∫ x : Euc n, ‖x‖ ^ 4 ∂(μs j) = 0 := by
          unfold summandSigmaSq at hσ0
          have h1 : 0 ≤ ∑ j : Fin k, covQuad (μs j) m :=
            Finset.sum_nonneg fun j _ => integral_nonneg fun _ => sq_nonneg _
          have h2 : 0 ≤ ∑ j : Fin k, ∫ x : Euc n, ‖x‖ ^ 4 ∂(μs j) :=
            Finset.sum_nonneg fun j _ => integral_nonneg fun _ => by positivity
          have h3 : 0 ≤ ∑ j : Fin k, ∑ l ∈ Finset.univ.filter (fun l : Fin k => j < l),
              covCrossTrace (μs j) (μs l) :=
            Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
              integral_nonneg fun _ => sq_nonneg _
          linarith
        have hi0 : (∫ x : Euc n, ‖x‖ ^ 4 ∂(μs i)) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
            integral_nonneg fun _ => by positivity).mp hsum4_0 i (Finset.mem_univ i)
        have hae := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) (hFourth i)).mp hi0
        filter_upwards [hae] with x hx
        exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hx)
      have hZ_eq_m : ∀ᵐ z ∂PZ, z = m := by
        dsimp [PZ]
        have hae_pi : ∀ᵐ u ∂(Measure.pi μs), sumFn u = m := by
          have hall : ∀ i : Fin k, ∀ᵐ u ∂(Measure.pi μs), u i = 0 := fun i =>
            (measurePreserving_eval μs i).quasiMeasurePreserving.ae (hU0 i)
          have hfin : ∀ᵐ u ∂(Measure.pi μs), ∀ i : Fin k, u i = 0 := ae_all_iff.mpr hall
          filter_upwards [hfin] with u hu
          dsimp [sumFn]; simp [hu]
        exact (MeasureTheory.ae_map_iff hsm.aemeasurable (measurableSet_eq_fun measurable_id measurable_const)).mpr hae_pi
      have hXZ_ae : ∀ᵐ w ∂γPX, w.1 = w.2 := by
        have h0 : (∫ w : Euc n × Euc n, ‖w.1 - w.2‖ ^ 2 ∂γPX) = 0 := hε₀z
        have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hγInt).mp h0
        filter_upwards [hae] with w hw
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw))
      have hX_eq_m : ∀ᵐ x ∂P, x = m := by
        have h2 : ∀ᵐ w ∂γPX, w.2 = m :=
          (⟨measurable_snd, hγsnd⟩ : MeasurePreserving Prod.snd γPX PZ).quasiMeasurePreserving.ae hZ_eq_m
        have h1 : ∀ᵐ w ∂γPX, w.1 = m := by
          filter_upwards [hXZ_ae, h2] with w h12 h2m; exact h12.trans h2m
        rw [← hγfst]
        exact (MeasureTheory.ae_map_iff measurable_fst.aemeasurable
          (measurableSet_eq_fun measurable_id measurable_const)).mpr h1
      have hm_norm : ‖m‖ = 1 := by
        have hae : ∀ᵐ x ∂P, ‖x‖ = 1 ∧ x = m := hPunit.and hX_eq_m
        obtain ⟨x, hx1, hxm⟩ := hae.exists
        rwa [← hxm]
      have hconf1 : P.prod P (conflict s) = 1 := by
        have hae : ∀ᵐ z ∂(P.prod P), z ∈ conflict s := by
          have h1 : ∀ᵐ z ∂(P.prod P), z.1 = m :=
            (MeasureTheory.measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae hX_eq_m
          have h2 : ∀ᵐ z ∂(P.prod P), z.2 = m :=
            (MeasureTheory.measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae hX_eq_m
          filter_upwards [h1, h2] with z hz1 hz2
          change s < ⟪z.1, z.2⟫_ℝ
          rw [hz1, hz2, real_inner_self_eq_norm_sq, hm_norm]; norm_num; exact hs1
        rw [← measure_univ (μ := P.prod P)]
        exact measure_congr (ae_eq_univ.mpr hae)
      unfold conflictRate
      rw [hconf1, ENNReal.toReal_one, Real.log_one, neg_zero, zero_div]
  have hIs0 : 0 ≤ gaussianRate s := by
    dsimp [gaussianRate]
    have h1 : 0 < 1 - s ^ 2 := by nlinarith
    have h2 : 1 - s ^ 2 ≤ 1 := by nlinarith
    nlinarith [Real.log_nonpos h1.le h2]
  have hLs0 : 0 ≤ rateLipConst s := by
    dsimp [rateLipConst]
    have : 0 < 1 - s := sub_pos.mpr hs1
    have : 0 < 3 + s := by linarith
    positivity
  have hcoeff : 0 ≤ (((∑ i : Fin k, d i : ℕ) : ℝ) / (n : ℝ)) * (2 * gaussianRate s + 8 * rateLipConst s) := by
    positivity
  linarith [mul_le_mul_of_nonneg_left hΔ₀_le hcoeff]

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

