import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitDefs
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Integral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open MeasureTheory Finset
noncomputable section
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

variable {q : ℕ}

theorem hybrid_scalar (hq : 2 ≤ q) {v : ℝ} (hv : 0 ≤ v) (hvq : v ≤ q) :
    alphaKL q * (v-1)^2 ≤ v * Real.log v - v + 1 := by
  have h : 1 < (q : ℝ) := by exact_mod_cast hq
  have hv' : -1 ≤ v-1 := by linarith
  have hq' : -1 < (q : ℝ)-1 := by linarith
  have ha : alphaKL q = remLog (q-1) := by
    rw [alphaKL, div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr h.ne'))]
    rw [rem_identity hq'.le, add_sub_cancel]
    ring
  have hm : remLog (q-1) ≤ remLog (v-1) := by
    refine intervalIntegral.integral_mono_on zero_le_one (weight_int hq'.le) (weight_int hv') ?_
    intro t ht
    rw [weight, ite_eq_right hq'.ne', weight]
    split
    · apply (div_le_iff₀ (denom_pos hq' ht)).mpr
      nlinarith [ht.1]
    · apply div_le_div_of_nonneg_left (sub_nonneg.mpr ht.2)
        (denom_pos (by grind) ht)
      nlinarith [ht.1]
  rw [ha]
  apply (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans
  rw [rem_identity hv', add_sub_cancel]
  exact le_of_eq (by ring)

theorem hybrid_int {α : Type} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    [CompactSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def centered (i : Fin q) (r : Posterior q) := (q:ℝ) * r.val i - 1

@[fun_prop] theorem continuous_centered (i : Fin q) : Continuous (centered i) := by
  unfold centered
  exact (continuous_const.fun_mul ((continuous_apply i).comp continuous_subtype_val)).sub continuous_const

theorem centered_sum (r : Posterior q) : ∑ i, centered i r = 0 := by
  simp [centered, sum_sub_distrib, ← mul_sum, r.property.2]

theorem centered_sq_sum (r : Posterior q) :
    ∑ i, centered i r ^ 2 = q * ((q:ℝ)*sqNorm r-1) := by
  simp only [centered, sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, ← mul_sum, r.property.2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sqNorm]
  ring

variable {ν : Measure (Posterior q)} [IsProbabilityMeasure ν]

def second (ν : Measure (Posterior q)) (i j : Fin q) :=
  ∫ r, centered i r * centered j r ∂ν

omit [IsProbabilityMeasure ν] in
lemma second_perm (hs : ColorSymmetric ν) (π : Equiv.Perm (Fin q)) (i j : Fin q) :
    second ν (π i) (π j) = second ν i j := by
  have hp := hs π
  unfold second
  conv_rhs => rw [← hp.map_eq]
  rw [integral_map hp.measurable.aemeasurable
    ((continuous_centered i).fun_mul (continuous_centered j)).aestronglyMeasurable]
  rfl

def twiceChi (ν : Measure (Posterior q)) := (q:ℝ) * (∫ p, sqNorm p ∂ν) - 1

lemma second_diag (hq : 2 ≤ q) (hs : ColorSymmetric ν) (i : Fin q) :
    second ν i i = twiceChi ν := by
  have he (j : Fin q) : second ν j j = second ν i i := by
    simpa using second_perm hs (Equiv.swap i j) i i
  have ha : ∑ j, second ν j j = (q : ℝ) * twiceChi ν := by
    unfold second
    rw [← integral_finsetSum _ (fun j _ => hybrid_int
      ((continuous_centered j).fun_mul (continuous_centered j)))]
    simp only [← sq, centered_sq_sum, integral_const_mul]
    have hn : Continuous (sqNorm (q := q)) := by
      exact continuous_finsetSum _ fun j _ => ((continuous_apply j).comp continuous_subtype_val).pow 2
    rw [integral_sub (hybrid_int (continuous_const.fun_mul hn)) (integrable_const _),
      integral_const_mul, integral_const]
    simp [twiceChi]
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ha
  exact mul_left_cancel₀ (show (q:ℝ) ≠ 0 by positivity) ha

lemma second_entry (hq : 2 ≤ q) (hs : ColorSymmetric ν) (i j : Fin q) :
    ((q:ℝ)-1) * second ν i j =
      (if j = i then (q:ℝ) * twiceChi ν else 0) - twiceChi ν := by
  by_cases hij : j = i
  · subst j; rw [ite_eq_left rfl, second_diag hq hs]; ring
  have hz : ∑ k, second ν i k = 0 := by
    unfold second
    rw [← integral_finsetSum _ (fun k _ => hybrid_int
      ((continuous_centered i).fun_mul (continuous_centered k)))]
    simp [← mul_sum, centered_sum]
  have hr (k : Fin q) : second ν i k =
      (if k = i then twiceChi ν - second ν i j else 0) + second ν i j := by
    split
    · subst k; rw [second_diag hq hs]; ring
    · rename_i hki
      simpa [Equiv.swap_apply_of_ne_of_ne (Ne.symm hij) (Ne.symm hki)] using
        second_perm hs (Equiv.swap j k) i j
  rw [ite_eq_right hij]
  rw [sum_congr rfl (fun k _ => hr k)] at hz
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hz
  linarith

lemma overlap_variance (hq : 2 ≤ q) (hs : ColorSymmetric ν) (p : Posterior q) :
    ((q:ℝ)-1) * (∫ r, (q * overlap p r - 1)^2 ∂ν) =
      ((q:ℝ) * sqNorm p - 1) * twiceChi ν := by
  have he (r : Posterior q) : (q:ℝ) * overlap p r - 1 =
      ∑ i, p.val i * centered i r := by
    simp only [centered, mul_sub, mul_one, sum_sub_distrib, p.property.2, overlap, mul_sum]
    simp_rw [mul_left_comm (q:ℝ)]
  have hh (i : Fin q) :
      ((q:ℝ)-1) * (∫ r, p.val i * centered i r * (∑ j, p.val j * centered j r) ∂ν) =
        (q * p.val i ^ 2 - p.val i) * twiceChi ν := by
    have ht (r : Posterior q) (j : Fin q) :
        p.val i * centered i r * (p.val j * centered j r) =
          (p.val i * p.val j) * (centered i r * centered j r) := by ring
    simp only [mul_sum, ht]
    rw [integral_finsetSum _ (fun j _ => hybrid_int
      (continuous_const.fun_mul ((continuous_centered i).fun_mul (continuous_centered j))))]
    simp only [integral_const_mul, mul_sum]
    change ∑ j, ((q:ℝ)-1) * (p.val i * p.val j * second ν i j) = _
    simp only [mul_left_comm ((q:ℝ)-1) (p.val i * _), second_entry hq hs,
      mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true,
      ← sum_mul, ← mul_sum, p.property.2]
    ring
  simp only [he, sq, sum_mul]
  rw [integral_finsetSum _ (fun i _ => hybrid_int (by fun_prop))]
  rw [mul_sum]
  simp only [hh, ← sum_mul, sum_sub_distrib, ← mul_sum, p.property.2, sqNorm]

run_cmd do
  for result in #[``hybrid_scalar, ``hybrid_int, ``centered_sum, ``centered_sq_sum, ``second_perm, ``second_diag, ``second_entry, ``overlap_variance] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
