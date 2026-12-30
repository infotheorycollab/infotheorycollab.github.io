import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageDV
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Converting likelihood-ratio tails to logarithmic mixture expectations.
The exponential envelope for the centered log is integrable and needs only
a bounded first moment of the likelihood under the sampling law. -/
open InfoTheory InfoTheory.Bridge Finset Real Filter MeasureTheory
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder
noncomputable section

variable {Z : Type*} [Fintype Z] {μ : ℝ}

def averageTail (P : ProbDist Z) (f : Z → ℝ) (t : ℝ) : ℝ :=
  ∑ z, if t < f z then P.pmf z else 0

theorem averageTail_integral (P : ProbDist Z) (f : Z → ℝ) (hf : ∀ z, 0 ≤ f z) :
    (∫ t in Set.Ioi 0, averageTail P f t) = finiteMean P f := by
  let g (z : Z) := (Set.Iio (f z)).indicator (fun _ => P.pmf z)
  have hi (z : Z) : Integrable (g z) (volume.restrict (Set.Ioi 0)) := by
    rw [show g z = (Set.Iio (f z)).indicator (fun _ => P.pmf z) from rfl,
      integrable_indicator_iff measurableSet_Iio, IntegrableOn, Measure.restrict_restrict measurableSet_Iio,
      show Set.Iio (f z) ∩ Set.Ioi 0 = Set.Ioo 0 (f z) by ext; simp [and_comm]]
    change IntegrableOn (fun _ : ℝ => P.pmf z) (Set.Ioo 0 (f z)) volume
    exact integrableOn_const (by simp [Real.volume_Ioo])
  change (∫ t in Set.Ioi 0, ∑ z, g z t) = _
  rw [integral_finsetSum univ (fun z _ => hi z)]
  refine sum_congr rfl fun z _ => ?_
  unfold g
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    show Set.Iio (f z) ∩ Set.Ioi 0 = Set.Ioo 0 (f z) by ext; simp [and_comm],
    setIntegral_const, Real.volume_real_Ioo_of_le (hf z), sub_zero, smul_eq_mul, mul_comm]

def averageCentered (μ x : ℝ) := log (1-μ+μ*x) - log (1-μ)

def averageThreshold (μ t : ℝ) := ((1-μ)*exp t - (1-μ))/μ

theorem averageCentered_nonneg (hm : μ ∈ Set.Ioo (0:ℝ) 1) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ averageCentered μ x :=
  sub_nonneg.mpr (log_le_log (sub_pos.mpr hm.2)
    (le_add_of_nonneg_right (mul_nonneg hm.1.le hx)))

theorem averageCentered_gt (hm : μ ∈ Set.Ioo (0:ℝ) 1) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    t < averageCentered μ x ↔ averageThreshold μ t < x := by
  have hp := sub_pos.mpr hm.2
  rw [averageCentered, lt_sub_iff_add_lt,
    Real.lt_log_iff_exp_lt (add_pos_of_pos_of_nonneg hp (mul_nonneg hm.1.le hx)),
    exp_add, exp_log hp, averageThreshold, div_lt_iff₀ hm.1]
  constructor <;> intro h <;> linarith

theorem averageCentered_tail_bound (P : ProbDist Z) (f : Z → ℝ)
    (hf : ∀ z, 0 ≤ f z) (hm : μ ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    ‖averageTail P (fun z => averageCentered μ (f z)) t‖ ≤
      ((1-μ+μ*finiteMean P f)/(1-μ)) * exp (-t) := by
  have hp := sub_pos.mpr hm.2
  have ht : 0 ≤ averageTail P (fun z => averageCentered μ (f z)) t :=
    sum_nonneg fun z _ => by split <;> simp [P.nonneg]
  rw [Real.norm_eq_abs, abs_of_nonneg ht, exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (exp_pos _), le_div_iff₀ hp]
  have he : 1 - μ + μ*finiteMean P f = ∑ z, P.pmf z * (1-μ+μ*f z) := by
    simp only [finiteMean, mul_add, mul_left_comm (P.pmf _) μ, sum_add_distrib,
      ← sum_mul, ← mul_sum, P.sum_one, one_mul]
  rw [he, averageTail, sum_mul, sum_mul]
  apply sum_le_sum
  intro z _
  split
  · rename_i hz
    have h := (div_lt_iff₀ hm.1).mp ((averageCentered_gt hm (hf z) t).mp hz)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (P.nonneg z)
  · simp only [zero_mul]
    exact mul_nonneg (P.nonneg _) (add_nonneg hp.le (mul_nonneg hm.1.le (hf z)))

/-- Triangular finite laws, with possibly different alphabets at every n. -/
theorem averageCentered_limit {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (P : ∀ n, ProbDist (Ω n)) (f : ∀ n, Ω n → ℝ)
    (hm : μ ∈ Set.Ioo (0:ℝ) 1) (hf : ∀ n z, 0 ≤ f n z)
    {C : ℝ} (hC : ∀ᶠ n in atTop, finiteMean (P n) (f n) ≤ C)
    (Y : ℝ → ℝ) (hy : ∀ x, 0 ≤ Y x)
    (hi : Integrable (fun x => averageCentered μ (Y x)) nullNormal)
    (hlim : ∀ t : ℝ, 0 < t → Tendsto (fun n => averageTail (P n) (f n) t)
      atTop (𝓝 (nullNormal.real {x | t < Y x}))) :
    Tendsto (fun n => finiteMean (P n) (fun z => averageCentered μ (f n z))) atTop
      (𝓝 (∫ x, averageCentered μ (Y x) ∂nullNormal)) := by
  let F (n : ℕ) := averageTail (P n) (fun z => averageCentered μ (f n z))
  let b := (1-μ+μ*C)/(1-μ)
  have hmeas (n : ℕ) : Measurable (F n) := by
    unfold F averageTail
    apply Finset.measurable_fun_sum
    intro z _
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hp := sub_pos.mpr hm.2
  have he (n : ℕ) := averageTail_integral (P n) (fun z => averageCentered μ (f n z))
    (fun z => averageCentered_nonneg hm (hf n z))
  simp_rw [← he]
  rw [hi.integral_eq_integral_meas_lt (.of_forall fun x => averageCentered_nonneg hm (hy x))]
  refine tendsto_integral_filter_of_dominated_convergence (F := F) (fun t => b * exp (-t))
    (.of_forall fun n => (hmeas n).aestronglyMeasurable) ?_
    ((integrableOn_exp_neg_Ioi 0).const_mul b) ?_
  · filter_upwards [hC] with n hn
    exact .of_forall fun t => (averageCentered_tail_bound (P n) (f n) (hf n) hm t).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (add_le_add_right (mul_le_mul_of_nonneg_left hn hm.1.le) _) hp.le) (exp_pos _).le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < averageThreshold μ t := div_pos
      (sub_pos.mpr (lt_mul_of_one_lt_right hp (one_lt_exp_iff.mpr ht))) hm.1
    have hs : {x | t < averageCentered μ (Y x)} = {x | averageThreshold μ t < Y x} := by
      ext x
      exact averageCentered_gt hm (hy x) t
    rw [hs]
    refine (hlim _ ht').congr fun n => ?_
    unfold F averageTail
    exact sum_congr rfl fun z _ => by simp only [averageCentered_gt hm (hf n z)]

open ProbabilityTheory in
theorem averageLog_limit {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (P : ∀ n, ProbDist (Ω n)) (f : ∀ n, Ω n → ℝ)
    (hm : μ ∈ Set.Ioo (0:ℝ) 1) (hf : ∀ n z, 0 ≤ f n z)
    {C : ℝ} (hC : ∀ᶠ n in atTop, finiteMean (P n) (f n) ≤ C)
    (a b : ℝ)
    (hlim : ∀ t : ℝ, 0 < t → Tendsto (fun n => averageTail (P n) (f n) t)
      atTop (𝓝 (nullNormal.real {x | t < shiftRatio a (x+b)}))) :
    Tendsto (fun n => finiteMean (P n) (fun z => log (1-μ+μ*f n z))) atTop
      (𝓝 (∫ x, log (mixRatio μ a (x+b)) ∂nullNormal)) := by
  have hm' : μ ∈ Set.Ioc (0:ℝ) 1 := ⟨hm.1, hm.2.le⟩
  have hmeas := ((mixRatio_continuous μ a).log fun x => (mixRatio_pos hm' a x).ne').measurable
  have hi : Integrable (fun x => log (mixRatio μ a (x+b))) nullNormal := by
    apply (integrable_map_measure (μ := nullNormal) hmeas.aestronglyMeasurable
      (show Measurable (fun x : ℝ => x+b) by fun_prop).aemeasurable).mp
    unfold nullNormal
    rw [gaussianReal_map_add_const, zero_add]
    exact (logMix_lp hm' a b).integrable (by norm_num)
  have h := averageCentered_limit P f hm hf hC (fun x => shiftRatio a (x+b))
    (fun _ => (exp_pos _).le) (hi.sub (integrable_const (log (1-μ)))) hlim
  have he (n : ℕ) : finiteMean (P n) (fun z => averageCentered μ (f n z)) =
      finiteMean (P n) (fun z => log (1-μ+μ*f n z)) - log (1-μ) := by
    simp only [averageCentered, finiteMean, mul_sub, sum_sub_distrib, ← sum_mul,
      (P n).sum_one, one_mul]
  have hg : (∫ x, averageCentered μ (shiftRatio a (x+b)) ∂nullNormal) =
      (∫ x, log (mixRatio μ a (x+b)) ∂nullNormal) - log (1-μ) := by
    change (∫ x, log (mixRatio μ a (x+b)) - log (1-μ) ∂nullNormal) = _
    rw [integral_sub hi (integrable_const _)]
    simp
  simp_rw [he, hg] at h
  simpa only [sub_add_cancel] using h.add_const (log (1-μ))

theorem average_phi_split (hm : μ ∈ Set.Ioo (0:ℝ) 1) (a : ℝ) :
    phiMu μ a = (1-μ)*(∫ x, log (mixRatio μ a x) ∂nullNormal) +
      μ*(∫ x, log (mixRatio μ a (x+a)) ∂nullNormal) := by
  have hm' : μ ∈ Set.Ioc (0:ℝ) 1 := ⟨hm.1, hm.2.le⟩
  let g (x : ℝ) := log (mixRatio μ a x)
  have hg : Measurable g := ((mixRatio_continuous μ a).log fun x =>
    (mixRatio_pos hm' a x).ne').measurable
  have hi : Integrable g nullNormal := (logMix_lp hm' a).integrable (by norm_num)
  have hj : Integrable (fun x => shiftRatio a x * g x) nullNormal :=
    (shiftRatio_lp a).integrable_mul (logMix_lp hm' a)
  have he (x : ℝ) : mixRatio μ a x * g x = (1-μ)*g x + μ*(shiftRatio a x*g x) := by
    unfold mixRatio; ring
  change (∫ x, mixRatio μ a x * g x ∂nullNormal) = _
  simp_rw [he]
  rw [integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul,
    shift_integral a hg]

end
open Lean in
run_cmd do
  for decl in #[``averageTail_integral, ``averageCentered_nonneg, ``averageCentered_gt,
      ``averageCentered_tail_bound, ``averageCentered_limit, ``averageLog_limit, ``average_phi_split] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
