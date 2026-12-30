import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.CitedInputs
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.Integration

/-! Transfer a positive-probability event from an i.i.d. coupling at its
relative entropy rate. Only first moments of log likelihoods are required. -/
namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory InformationTheory Real Set
open scoped ENNReal Topology
noncomputable section

variable {α : Type*} [MeasurableSpace α]
def repeats (Q : Measure α) (n : ℕ) := Measure.pi (fun _ : Fin n => Q)
instance (Q : Measure α) [IsProbabilityMeasure Q] (n : ℕ) :
    IsProbabilityMeasure (repeats Q n) := by unfold repeats; infer_instance

theorem iid_average_tail (Q : Measure α) [IsProbabilityMeasure Q] {f : α → ℝ}
    (hf : Measurable f) (hi : Integrable f Q)
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (repeats Q n).real
      {z | ε ≤ |(∑ i, f (z i)) / n - ∫ x, f x ∂Q|} < δ := by
  obtain ⟨Ω,m,P,X,hX,hL,hI,hP⟩ := exists_iid ℕ Q
  let Y := fun i => f ∘ X i
  have hm : ∀ i, Measurable (Y i) := fun i => hf.comp (hX i)
  have hid : ∀ i, IdentDistrib (Y i) (Y 0) P P := by
    intro i
    refine ⟨(hm i).aemeasurable,(hm 0).aemeasurable,?_⟩
    unfold Y
    rw [← Measure.map_map hf (hX i),← Measure.map_map hf (hX 0),(hL i).map_eq,(hL 0).map_eq]
  have hll := strong_law_ae_real Y ((hL 0).integrable_comp hi)
    (fun _ _ hij => (hI.comp (fun _ => f) (fun _ => hf)).indepFun hij) hid
  let A := fun (n : ℕ) (ω : Ω) => (∑ i ∈ Finset.range n, Y i ω) / n
  have hlim : TendstoInMeasure P A atTop (fun _ => ∫ x, f x ∂Q) := by
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      exact ((Finset.measurable_fun_sum _ fun i _ => hm i).div_const _).aestronglyMeasurable
    · rw [← (hL 0).integral_comp hi.aestronglyMeasurable]
      exact hll
  filter_upwards [((tendstoInMeasure_iff_measureReal_norm.mp hlim) ε he).eventually
    (eventually_lt_nhds hd)] with n hn
  let F : Ω → Fin n → α := fun ω i => X i.val ω
  have hmF : Measurable F := Measurable.of_eval fun i => hX i.val
  have hmap : P.map F = repeats Q n := by
    have hii : iIndepFun (fun i : Fin n => X i.val) P := hI.precomp Fin.val_injective
    exact (hii.map_fun_eq_pi_map (fun i => (hX _).aemeasurable)).trans
      (congrArg Measure.pi (funext fun i => (hL _).map_eq))
  have hmeas : MeasurableSet {z : Fin n → α | ε ≤ |(∑ i, f (z i)) / n - ∫ x, f x ∂Q|} := by
    exact measurableSet_le measurable_const (by fun_prop)
  rw [← hmap, measureReal_def,Measure.map_apply hmF hmeas]
  simp only [Real.norm_eq_abs,A,← Fin.sum_univ_eq_sum_range] at hn
  exact hn

private theorem repeats_density (Q R : Measure α) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] (hac : Q ≪ R) (n : ℕ) :
    repeats Q n = (repeats R n).withDensity (fun z => ∏ i, Q.rnDeriv R (z i)) := by
  classical
  apply Measure.pi_eq (μ := fun _ : Fin n => Q)
  intro s hs
  let F := fun i => (s i).indicator (Q.rnDeriv R)
  have hm : ∀ i, Measurable (F i) := fun i => (Measure.measurable_rnDeriv _ _).indicator (hs i)
  have he : (Set.univ.pi s).indicator (fun z : Fin n → α => ∏ i, Q.rnDeriv R (z i)) =
      fun z => ∏ i, F i (z i) := by
    funext z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hz i trivial) _).symm
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_univ_pi] at hz
      push Not at hz
      obtain ⟨i,hi⟩ := hz
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  have hpi := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hpi,← lintegral_indicator hpi,he]
  have hI := iIndepFun_pi (μ := fun _ : Fin n => R) (fun i => (hm i).aemeasurable)
  unfold repeats
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hI
    (fun i => (hm i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← lintegral_map (hm i) (measurable_pi_apply i),(measurePreserving_eval (fun _ : Fin n => R) i).map_eq]
  unfold F
  rw [lintegral_indicator (hs i),← withDensity_apply _ (hs i),Measure.withDensity_rnDeriv_eq _ _ hac]

/-- Uniform in the test function, hence stable under additional randomization. -/
theorem iid_change_of_measure (Q R : Measure α) [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {b d : ℝ} (hd : 0 < d) (hfin : klDiv Q R ≠ ⊤) (hk : (klDiv Q R).toReal < b) :
    ∀ᶠ n : ℕ in atTop, ∀ g : (Fin n → α) → ℝ≥0∞, Measurable g → (∀ z, g z ≤ 1) →
      (∫⁻ z, g z ∂(repeats Q n)) ≤ ENNReal.ofReal (exp (n*b)) *
        (∫⁻ z, g z ∂(repeats R n)) + ENNReal.ofReal d := by
  obtain ⟨hac,hint⟩ := klDiv_ne_top_iff.mp hfin
  rw [toReal_klDiv_of_measure_eq hac (by simp)] at hk
  filter_upwards [iid_average_tail Q (measurable_llr Q R) hint (sub_pos.mpr hk) hd,
    eventually_ge_atTop (1 : ℕ)] with n ht hn g hg hg1
  let A := {z : Fin n → α | ∑ i, llr Q R (z i) ≤ n*b}
  have hA : MeasurableSet A := measurableSet_le
    (Finset.measurable_fun_sum _ fun i _ => (measurable_llr Q R).comp (measurable_pi_apply i))
    measurable_const
  have hbad : repeats Q n Aᶜ ≤ ENNReal.ofReal d := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hd.le).mpr
    refine le_trans (measureReal_mono ?_) ht.le
    intro z hz
    change ¬ (∑ i, llr Q R (z i)) ≤ n*b at hz
    have h : b < (∑ i, llr Q R (z i)) / n := (lt_div_iff₀' (by positivity)).mpr (lt_of_not_ge hz)
    exact le_trans (sub_le_sub h.le le_rfl) (le_abs_self _)
  rw [← lintegral_add_compl g hA]
  apply add_le_add
  · rw [repeats_density Q R hac n,← lintegral_indicator hA,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (hg.indicator hA),
      ← lintegral_const_mul _ hg]
    apply lintegral_mono_ae
    have ha : ∀ᵐ z ∂(repeats R n), ∀ i, Q.rnDeriv R (z i) ≠ ⊤ := by
      rw [ae_all_iff]
      exact fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => R) i).ae
        (Measure.rnDeriv_lt_top Q R |>.mono fun _ h => h.ne)
    filter_upwards [ha] with z hz
    simp only [Pi.mul_apply]
    by_cases he : z ∈ A
    · rw [Set.indicator_of_mem he]
      apply mul_le_mul_of_nonneg_right _ (zero_le)
      change (∑ i, llr Q R (z i)) ≤ n*b at he
      apply le_trans _ (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr he))
      rw [Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
      refine Finset.prod_le_prod fun i _ => ?_
      by_cases hi : Q.rnDeriv R (z i) = 0
      · simp [hi]
      · rw [llr_def,Real.exp_log (ENNReal.toReal_pos hi (hz i)),ENNReal.ofReal_toReal (hz i)]
    · rw [Set.indicator_of_notMem he,mul_zero]; exact zero_le
  · exact (lintegral_mono (μ := (repeats Q n).restrict Aᶜ) hg1).trans
      (by simpa using hbad)

end
open Lean in
run_cmd do
  for name in #[``iid_average_tail, ``iid_change_of_measure] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
