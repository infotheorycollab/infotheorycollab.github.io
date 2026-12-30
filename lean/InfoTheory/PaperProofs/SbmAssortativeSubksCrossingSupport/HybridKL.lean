import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitMeasure
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.HybridMoment

open MeasureTheory Finset
noncomputable section
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

variable {q : ℕ}

def kTerm (i : Fin q) (p : Posterior q) := p.val i * Real.log (q * p.val i)
def kDiv (p : Posterior q) := ∑ i, kTerm i p
def kInfo (μ : Measure (Posterior q)) := ∫ p, kDiv p ∂μ
def ratio (p r : Posterior q) := (q:ℝ) * overlap p r
def compensation (p r : Posterior q) :=
  ∑ i, (q:ℝ) * (kTerm i p * r.val i + p.val i * kTerm i r)

@[fun_prop] theorem continuous_kTerm (i : Fin q) : Continuous (kTerm i) := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
  have he : kTerm i = fun p : Posterior q =>
      (q * p.val i * Real.log (q * p.val i)) / (q:ℝ) := by
    ext p
    unfold kTerm
    field_simp
  rw [he]
  exact (Real.continuous_mul_log.comp (continuous_const.fun_mul (continuous_coord i))).div_const _

@[fun_prop] theorem continuous_kDiv : Continuous (kDiv (q := q)) :=
  continuous_finsetSum _ fun i _ => continuous_kTerm i

theorem continuous_ratio :
    Continuous (fun z : Posterior q × Posterior q => ratio z.1 z.2) := by
  exact continuous_const.fun_mul (continuous_finsetSum _ fun i _ =>
    ((continuous_coord i).comp continuous_fst).fun_mul ((continuous_coord i).comp continuous_snd))

theorem continuous_compensation :
    Continuous (fun z : Posterior q × Posterior q => compensation z.1 z.2) := by
  exact continuous_finsetSum _ fun i _ => continuous_const.fun_mul
    ((((continuous_kTerm i).comp continuous_fst).fun_mul
      ((continuous_coord i).comp continuous_snd)).fun_add
      (((continuous_coord i).comp continuous_fst).fun_mul ((continuous_kTerm i).comp continuous_snd)))

lemma hybrid_overlap_bounds (p r : Posterior q) : 0 ≤ overlap p r ∧ overlap p r ≤ 1 := by
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (p.property.1 i) (r.property.1 i)), ?_⟩
  apply le_trans _ (le_of_eq p.property.2)
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (p.property.1 i)
    ((single_le_sum (f := r.val) (fun j _ => r.property.1 j) (mem_univ i)).trans r.property.2.le)

lemma hybrid_bayes (p r : Posterior q) (i : Fin q) :
    ratio p r * (jointPost p r).val i = q * (p.val i * r.val i) := by
  rw [ratio, mul_assoc, overlap_jointPost]

lemma hybrid_chain (hq : 2 ≤ q) (p r : Posterior q) :
    ratio p r * kDiv (jointPost p r) =
      compensation p r - ratio p r * Real.log (ratio p r) := by
  have hv : ratio p r * Real.log (ratio p r) =
      ∑ i, ratio p r * (jointPost p r).val i * Real.log (ratio p r) := by
    rw [← sum_mul, ← mul_sum, (jointPost p r).property.2, mul_one]
  rw [hv, compensation, ← sum_sub_distrib, kDiv, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [kTerm, ← mul_assoc, hybrid_bayes]
  by_cases hp : p.val i = 0
  · simp [kTerm, hp]
  by_cases hr : r.val i = 0
  · simp [kTerm, hr]
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have hn := (hybrid_bayes p r i).trans_ne (mul_ne_zero hq' (mul_ne_zero hp hr))
  have he : Real.log (ratio p r) + Real.log (q * (jointPost p r).val i) =
      Real.log (q * p.val i) + Real.log (q * r.val i) := by
    rw [← Real.log_mul (left_ne_zero_of_mul hn) (mul_ne_zero hq' (right_ne_zero_of_mul hn)),
      ← Real.log_mul (mul_ne_zero hq' hp) (mul_ne_zero hq' hr),
      mul_left_comm, hybrid_bayes]
    ring_nf
  unfold kTerm
  rw [show Real.log (q * (jointPost p r).val i) = _ from eq_sub_of_add_eq' he]
  ring

variable {μ ν : Measure (Posterior q)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma compensation_integral (hq : 2 ≤ q) (hm : UniformMean μ) (hn : UniformMean ν) :
    (∫ z, compensation z.1 z.2 ∂μ.prod ν) = kInfo μ + kInfo ν := by
  have hi (i : Fin q) : Integrable (fun z : Posterior q × Posterior q =>
      kTerm i z.1 * z.2.val i) (μ.prod ν) := hybrid_int
    (((continuous_kTerm i).comp continuous_fst).fun_mul ((continuous_coord i).comp continuous_snd))
  have hj (i : Fin q) : Integrable (fun z : Posterior q × Posterior q =>
      z.1.val i * kTerm i z.2) (μ.prod ν) := hybrid_int
    (((continuous_coord i).comp continuous_fst).fun_mul ((continuous_kTerm i).comp continuous_snd))
  unfold compensation kInfo kDiv
  rw [integral_finsetSum (f := fun (i : Fin q) (z : Posterior q × Posterior q) =>
      (q:ℝ) * (kTerm i z.1 * z.2.val i + z.1.val i * kTerm i z.2)) _ (fun i _ => ((hi i).add (hj i)).const_mul (q:ℝ)),
    integral_finsetSum _ (fun i _ => hybrid_int (continuous_kTerm i)),
    integral_finsetSum _ (fun i _ => hybrid_int (continuous_kTerm i)), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_add (hi i) (hj i), integral_prod_mul (kTerm i)
    (fun r : Posterior q => r.val i), integral_prod_mul (fun p : Posterior q => p.val i) (kTerm i), hm, hn]
  have hq' : (q:ℝ) ≠ 0 := by positivity
  field_simp

lemma hybrid_variance (hq : 2 ≤ q) (hs : ColorSymmetric ν) :
    (∫ z, (ratio z.1 z.2 - 1)^2 ∂μ.prod ν) =
      twiceChi μ * twiceChi ν / ((q:ℝ)-1) := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  rw [eq_div_iff (sub_ne_zero.mpr hq'.ne'), mul_comm,
    integral_prod (fun z : Posterior q × Posterior q => (ratio z.1 z.2 - 1)^2) (hybrid_int ((continuous_ratio.sub continuous_const).pow 2)),
    ← integral_const_mul]
  simp only [ratio, overlap_variance hq hs]
  rw [integral_mul_const, integral_sub (hybrid_int (continuous_const.fun_mul continuous_sqNorm))
    (integrable_const _), integral_const_mul, integral_const]
  simp [twiceChi]

theorem hybrid_kl_slack (hq : 2 ≤ q) (hm : UniformMean μ) (hn : UniformMean ν)
    (hs : ColorSymmetric ν) :
    alphaKL q / (q-1) * twiceChi μ * twiceChi ν ≤
      kInfo μ + kInfo ν - kInfo (jointLaw μ ν) := by
  haveI := isProbabilityMeasure_jointLaw (by omega) hm hn
  have hratio : (∫ z, ratio z.1 z.2 ∂μ.prod ν) = 1 := by
    simpa [ratio] using (integral_jointLaw μ ν (fun _ => 1) measurable_const).symm
  have hl : Integrable (fun z => ratio z.1 z.2 * Real.log (ratio z.1 z.2)) (μ.prod ν) :=
    hybrid_int (Real.continuous_mul_log.comp continuous_ratio)
  have hc : kInfo (jointLaw μ ν) =
      kInfo μ + kInfo ν - ∫ z, ratio z.1 z.2 * Real.log (ratio z.1 z.2) ∂μ.prod ν := by
    rw [kInfo, integral_jointLaw μ ν _ continuous_kDiv.measurable]
    change (∫ z, ratio z.1 z.2 * kDiv (jointPost z.1 z.2) ∂μ.prod ν) = _
    simp only [hybrid_chain hq]
    rw [integral_sub (hybrid_int continuous_compensation) hl, compensation_integral hq hm hn]
  have hi : (∫ z, alphaKL q * (ratio z.1 z.2 - 1)^2 ∂μ.prod ν) ≤
      ∫ z, ratio z.1 z.2 * Real.log (ratio z.1 z.2) - ratio z.1 z.2 + 1 ∂μ.prod ν := by
    refine integral_mono (hybrid_int (continuous_const.fun_mul
      ((continuous_ratio.sub continuous_const).pow 2)))
      ((hl.sub (hybrid_int continuous_ratio)).add (integrable_const _)) ?_
    intro z
    exact hybrid_scalar hq (mul_nonneg (Nat.cast_nonneg _) (overlap_nonneg _ _))
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (hybrid_overlap_bounds _ _).2)
  rw [integral_const_mul, hybrid_variance hq hs,
    integral_add (f := fun z : Posterior q × Posterior q => ratio z.1 z.2 * Real.log (ratio z.1 z.2) - ratio z.1 z.2) (hl.sub (hybrid_int continuous_ratio)) (integrable_const _),
    integral_sub hl (hybrid_int continuous_ratio), hratio, integral_const] at hi
  simp only [probReal_univ, one_smul, sub_add_cancel] at hi
  rw [hc, sub_sub_cancel]
  convert hi using 1
  ring


run_cmd do
  for result in #[``hybrid_chain, ``compensation_integral, ``hybrid_variance, ``hybrid_kl_slack] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
