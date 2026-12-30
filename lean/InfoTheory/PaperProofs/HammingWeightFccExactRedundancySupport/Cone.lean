module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Stability
public import Mathlib.Analysis.Convex.Hull

/-! # The closed convex hull of nonnegative-factor autocorrelations -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set Bornology
open scoped Topology
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line

def Kzero : Set (ℝ → ℝ) := convexHull ℝ (acor '' {p | Factor p})

/-- Closure in the sum of the uniform and weighted L¹ norms. Requiring each of the
three summands to be at most ε gives the same closure by taking ε/3. -/
structure Kplus (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  vanishes : Tendsto f (cocompact ℝ) (𝓝 0)
  int : Integrable f
  abs_int : Integrable (fun x => |x| * f x)
  approx : ∀ ε : ℝ, 0 < ε → ∃ g ∈ Kzero, (∀ x, |f x-g x| ≤ ε) ∧
    (∫ x, |f x-g x|) ≤ ε ∧ (∫ x, |x| * |f x-g x|) ≤ ε

def gap (f : ℝ → ℝ) := ∫ x, |f x-acor sine x|

structure Good (f : ℝ → ℝ) : Prop where
  int : Integrable f
  finite : Integrable (fun x => |x| * f x)
  bound : π ≤ cost f
  linear : ∀ t : ℝ, 0 < t → gap f ≤ modulus t + 2/t^2 * (cost f-π)

variable {f g : ℝ → ℝ}

theorem gap_int (hf : Integrable f) : Integrable (fun x => |f x-acor sine x|) :=
  (hf.sub sine_dual.int).abs

theorem Good.convex : Convex ℝ {f | Good f} := by
  intro f hf g hg a b ha hb h
  change Good f at hf
  change Good g at hg
  let k := a • f + b • g
  have hi : Integrable k := (hf.int.const_mul a).add (hg.int.const_mul b)
  have he : (fun x : ℝ => |x| * k x) = fun x => a*(|x| * f x)+b*(|x| * g x) := by
    funext x
    simp only [k,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hc : cost k = a*cost f+b*cost g := by
    unfold cost moment
    rw [he,integral_add (hf.finite.const_mul a) (hg.finite.const_mul b),
      integral_const_mul,integral_const_mul]
    simp only [k,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨hi,?_,?_,?_⟩
  · change Integrable (fun x => |x| * k x)
    rw [he]
    exact (hf.finite.const_mul a).add (hg.finite.const_mul b)
  · change π ≤ cost k
    rw [hc]
    nlinarith only [mul_le_mul_of_nonneg_left hf.bound ha,mul_le_mul_of_nonneg_left hg.bound hb,
      congrArg (fun y => y*π) h]
  intro t ht
  have hl : gap k ≤ ∫ x, a*|f x-acor sine x| + b*|g x-acor sine x| := by
    apply integral_mono (gap_int hi)
      (((gap_int hf.int).const_mul a).add ((gap_int hg.int).const_mul b))
    intro x
    have hm : k x-acor sine x = a*(f x-acor sine x)+b*(g x-acor sine x) := by
      simp only [k,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination acor sine x * h
    change |k x-acor sine x| ≤ a*|f x-acor sine x|+b*|g x-acor sine x|
    rw [hm]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  rw [integral_add ((gap_int hf.int).const_mul a) ((gap_int hg.int).const_mul b),
    integral_const_mul,integral_const_mul] at hl
  change gap k ≤ a*gap f + b*gap g at hl
  change gap k ≤ modulus t + 2/t^2 * (cost k-π)
  rw [hc]
  apply hl.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (hf.linear t ht) ha)
    (mul_le_mul_of_nonneg_left (hg.linear t ht) hb)).trans
  exact le_of_eq (by linear_combination (modulus t - 2/t^2*π) * h)

theorem good_zero (hf : f ∈ Kzero) : Good f := by
  refine (mem_convexHull_iff.mp hf) _ ?_ Good.convex
  rintro _ ⟨p,hp,rfl⟩
  change Factor p at hp
  exact ⟨acor_int hp.int,hp.abs_int,hp.optimal,fun _ ht => hp.linear ht⟩

theorem Kplus.cost_bound (hf : Kplus f) (hg : Good g) {ε : ℝ}
    (h₁ : ∀ x, |f x-g x| ≤ ε) (h₂ : (∫ x, |x| * |f x-g x|) ≤ ε) :
    cost g ≤ cost f + 6*ε := by
  have hm : |moment f - moment g| ≤ ε := by
    rw [moment,moment,← integral_sub hf.abs_int hg.finite]
    apply abs_integral_le_integral_abs.trans
    simp_rw [← mul_sub,abs_mul,abs_abs]
    exact h₂
  unfold cost
  linarith [(abs_le.mp (h₁ 0)).1,(abs_le.mp hm).1]

theorem Kplus.gap_bound (hf : Kplus f) (hg : Good g) {ε : ℝ}
    (hh : (∫ x, |f x-g x|) ≤ ε) : gap f ≤ ε+gap g := by
  apply le_trans _ (add_le_add_left hh (gap g))
  unfold gap
  have h : Integrable (fun x => |f x-g x|) := (hf.int.sub hg.int).abs
  rw [← integral_add h (gap_int hg.int)]
  exact integral_mono (gap_int hf.int) (h.add (gap_int hg.int))
    (fun x => abs_sub_le (f x) (g x) (acor sine x))

theorem Kplus.good (hf : Kplus f) : Good f := by
  refine ⟨hf.int,hf.abs_int,?_,?_⟩
  · have ht : Tendsto (fun ε : ℝ => cost f + 6*ε) (𝓝[>] 0) (𝓝 (cost f)) := by
      simpa using (show Continuous (fun ε : ℝ => cost f + 6*ε) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨g,hg,ha,_,hb⟩ := hf.approx ε hε
    exact (good_zero hg).bound.trans (hf.cost_bound (good_zero hg) ha hb)
  intro t ht
  have hc : Continuous (fun ε : ℝ => ε+(modulus t + 2/t^2*(cost f+6*ε-π))) := by fun_prop
  have hm := hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  simp only [mul_zero,add_zero,zero_add] at hm
  apply ge_of_tendsto hm
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨g,hg,ha,hb,hc'⟩ := hf.approx ε hε
  apply (hf.gap_bound (good_zero hg) hb).trans
  exact add_le_add_right (((good_zero hg).linear t ht).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hf.cost_bound (good_zero hg) ha hc') π) (by positivity : 0 ≤ 2/t^2)) _)) _

theorem Kplus.unique (hf : Kplus f) (he : cost f = π) : f = acor sine := by
  have hc : Continuous modulus := by unfold modulus; fun_prop
  have ht := hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  rw [show modulus 0 = 0 by simp [modulus]] at ht
  have hz : gap f ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t h
    simpa [he] using hf.good.linear t h
  have heq : gap f = 0 := le_antisymm hz (integral_nonneg fun _ => abs_nonneg _)
  have h := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (gap_int hf.int)).mp heq
  refine Measure.eq_of_ae_eq (μ := volume) ?_ hf.cont sine_dual.cont
  filter_upwards [h] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

theorem sine_plus : Kplus (acor sine) where
  cont := sine_dual.cont
  vanishes := sine_dual.vanish
  int := sine_dual.int
  abs_int := sine_dual.finite
  approx := by
    intro ε hε
    refine ⟨acor sine,subset_convexHull ℝ _ ⟨sine,sine_factor,rfl⟩,?_⟩
    simp [hε.le]

/-- Theorem 2(a), including uniqueness after weighted uniform closure. -/
theorem sine_unique :
    Kplus (acor sine) ∧ cost (acor sine) = π ∧
    ∀ f, Kplus f → π ≤ cost f ∧ (cost f = π → f = acor sine) :=
  ⟨sine_plus,sine_cost,fun _ hf => ⟨hf.good.bound,hf.unique⟩⟩

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
