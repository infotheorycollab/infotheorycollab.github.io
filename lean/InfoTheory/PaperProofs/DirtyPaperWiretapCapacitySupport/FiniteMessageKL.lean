import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OperationalFano
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! Relative entropy bounds for finite message alphabets and arbitrary outputs. -/

open MeasureTheory InformationTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- A probability density bounded by K has KL divergence at most log K. -/
theorem klDiv_le_log_of_domination {A : Type*} [MeasurableSpace A]
    (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {K : ℝ≥0∞} (hK : K ≠ ⊤) (hdom : P ≤ K • Q) :
    klDiv P Q ≤ ENNReal.ofReal (Real.log K.toReal) := by
  have hac : P ≪ Q := fun s hs => le_antisymm
    (by simpa [Measure.smul_apply, hs] using (Measure.le_iff'.mp hdom s)) bot_le
  have hr : P.rnDeriv Q ≤ᵐ[Q] fun _ => K := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (P.measurable_rnDeriv Q)
    intro s hs _
    rw [Measure.setLIntegral_rnDeriv hac, lintegral_const, Measure.restrict_apply_univ]
    exact Measure.le_iff'.mp hdom s
  let r := fun x => (P.rnDeriv Q x).toReal
  let g := fun x => Real.log K.toReal * r x + 1 - r x
  have hi : Integrable r Q := Measure.integrable_toReal_rnDeriv
  have hg : Integrable g Q := ((hi.const_mul _).add (integrable_const _)).sub hi
  have hcap : ∀ᵐ x ∂Q, klFun (r x) ≤ g x := by
    filter_upwards [hr] with x hx
    have hle : r x ≤ K.toReal := ENNReal.toReal_mono hK hx
    rw [klFun_apply]
    by_cases hz : r x = 0
    · simp [g, hz]
    · have hpos : 0 < r x := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
      have hlog := Real.log_le_log hpos hle
      have hmul := mul_le_mul_of_nonneg_right hlog hpos.le
      dsimp only [g]
      nlinarith only [hmul]
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂Q := lintegral_mono_ae
      (hcap.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hg
        (hcap.mono fun _ hx => (klFun_nonneg ENNReal.toReal_nonneg).trans hx)]
      have hnormal : (∫ x, r x ∂Q) = 1 := by
        exact (Measure.integral_toReal_rnDeriv hac).trans (by simp)
      have hi' : Integrable (fun x => Real.log K.toReal * r x + 1) Q :=
        (hi.const_mul _).add (integrable_const _)
      change ENNReal.ofReal (∫ x, (Real.log K.toReal * r x + 1) - r x ∂Q) = _
      rw [integral_sub hi' hi, integral_add (hi.const_mul _) (integrable_const _),
        integral_const_mul, hnormal]
      simp

/-- A finite message joint law has conditional divergence to the uniform
message reference at most log of the alphabet size for any output law. -/
theorem finite_message_kl_uniform_le {M Y : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace Y]
    (J : Measure (M × Y)) [IsProbabilityMeasure J] (U : Measure M) [IsProbabilityMeasure U]
    (hM : 0 < Fintype.card M) (hU : ∀ m : M, U {m} = (Fintype.card M : ℝ≥0∞)⁻¹) :
    klDiv J (U.prod J.snd) ≤ ENNReal.ofReal (Real.log (Fintype.card M : ℝ)) := by
  classical
  let N : ℝ≥0∞ := Fintype.card M
  have hN : N ≠ ⊤ := ENNReal.natCast_ne_top _
  have hN₀ : N ≠ 0 := by
    dsimp [N]
    exact_mod_cast hM.ne'
  have hdom : J ≤ N • (U.prod J.snd) := by
    apply Measure.le_iff.mpr
    intro s hs
    let row (m : M) : Set Y := Prod.mk m ⁻¹' s
    have hr (m : M) : MeasurableSet (row m) := measurable_prodMk_left hs
    have hd : s = ⋃ m : M, ({m} : Set M) ×ˢ row m := by
      ext z
      simp only [mem_iUnion, mem_prod, mem_singleton_iff]
      exact ⟨fun hz => ⟨z.1, rfl, hz⟩, by rintro ⟨m, rfl, hz⟩; exact hz⟩
    calc
      J s ≤ ∑ m : M, J (({m} : Set M) ×ˢ row m) := by
        rw [hd]
        exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
      _ ≤ ∑ m : M, J.snd (row m) := by
        apply Finset.sum_le_sum
        intro m _
        rw [Measure.snd_apply (hr m), ← univ_prod]
        exact measure_mono (prod_mono_left (subset_univ _))
      _ = _ := by
        rw [Measure.smul_apply, Measure.prod_apply hs, lintegral_fintype]
        simp only [hU, smul_eq_mul, Finset.mul_sum, ← mul_assoc, row]
        apply Finset.sum_congr rfl
        intro m _
        rw [mul_right_comm, ENNReal.mul_inv_cancel hN₀ hN, one_mul]
  simpa only [N, ENNReal.toReal_natCast] using klDiv_le_log_of_domination J (U.prod J.snd) hN hdom

open Lean in
run_cmd do
  for result in #[``klDiv_le_log_of_domination, ``finite_message_kl_uniform_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
