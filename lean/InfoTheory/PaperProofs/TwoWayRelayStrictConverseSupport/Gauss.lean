import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Basic

/-! Isotropic Gaussian densities on `ℝⁿ`. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

/-- Real blocks of length `n`. -/
abbrev V (n : ℕ) := Fin n → ℝ

/-- Squared Euclidean norm. -/
def nsq {n : ℕ} (x : V n) : ℝ := ∑ i, x i ^ 2

/-- Euclidean inner product. -/
def dot {n : ℕ} (x y : V n) : ℝ := ∑ i, x i * y i

/-- Density of `N(0, v I_n)`. -/
noncomputable def gd {n : ℕ} (v : ℝ) (x : V n) : ℝ :=
  (1 / √(2 * π * v)) ^ n * Real.exp (-(nsq x) / (2 * v))

/-- The law `N(0, v I_n)`. -/
noncomputable def gam (n : ℕ) (v : ℝ) : Measure (V n) :=
  Measure.pi fun _ : Fin n => gaussianReal 0 v.toNNReal

instance (n : ℕ) (v : ℝ) : IsProbabilityMeasure (gam n v) := by unfold gam; infer_instance

variable {n : ℕ}

lemma gam_eq_awgn (v : ℝ) : gam n v = awgnNoise n v := rfl

lemma nsq_nonneg (x : V n) : 0 ≤ nsq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

@[fun_prop] lemma measurable_nsq : Measurable (nsq : V n → ℝ) := by unfold nsq; fun_prop
@[fun_prop] lemma continuous_nsq : Continuous (nsq : V n → ℝ) := by unfold nsq; fun_prop
@[fun_prop] lemma measurable_gd (v : ℝ) : Measurable (gd v : V n → ℝ) := by unfold gd; fun_prop
@[fun_prop] lemma continuous_gd (v : ℝ) : Continuous (gd v : V n → ℝ) := by unfold gd; fun_prop

lemma nsq_add (x y : V n) : nsq (x + y) = nsq x + 2 * dot x y + nsq y := by
  simp only [nsq, dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma nsq_smul (a : ℝ) (x : V n) : nsq (a • x) = a ^ 2 * nsq x := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_pow]

lemma nsq_neg (x : V n) : nsq (-x) = nsq x := by simp [nsq]
lemma nsq_zero : nsq (0 : V n) = 0 := by simp [nsq]
lemma dot_comm (x y : V n) : dot x y = dot y x := by simp [dot, mul_comm]
lemma dot_add_left (x y z : V n) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]
lemma dot_add_right (x y z : V n) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]
lemma dot_smul_left (a : ℝ) (x y : V n) : dot (a • x) y = a * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]
lemma dot_smul_right (a : ℝ) (x y : V n) : dot x (a • y) = a * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]
lemma dot_neg_right (x y : V n) : dot x (-y) = -dot x y := by simp [dot]
lemma dot_self (x : V n) : dot x x = nsq x := by simp [dot, nsq, sq]
lemma nsq_sub (x y : V n) : nsq (x - y) = nsq x - 2 * dot x y + nsq y := by
  rw [sub_eq_add_neg, nsq_add, dot_neg_right, nsq_neg]; ring

lemma abs_dot_le (x y : V n) : |dot x y| ≤ (nsq x + nsq y) / 2 := by
  have h1 := nsq_nonneg (x - y)
  have h2 := nsq_nonneg (x + y)
  rw [nsq_sub] at h1; rw [nsq_add] at h2
  rw [abs_le]; constructor <;> linarith

lemma nsq_add_le (x y : V n) : nsq (x + y) ≤ 2 * nsq x + 2 * nsq y := by
  have := nsq_nonneg (x - y); rw [nsq_sub] at this; rw [nsq_add]; linarith

lemma nsq_sub_le (x y : V n) : nsq (x - y) ≤ 2 * nsq x + 2 * nsq y := by
  have := nsq_nonneg (x + y); rw [nsq_add] at this; rw [nsq_sub]; linarith

lemma gd_pos {v : ℝ} (hv : 0 < v) (x : V n) : 0 < gd v x := by unfold gd; positivity

lemma gd_nonneg {v : ℝ} (hv : 0 < v) (x : V n) : 0 ≤ gd v x := (gd_pos hv x).le

/-- Normalizing exponent. -/
noncomputable def lz (n : ℕ) (v : ℝ) : ℝ := (n : ℝ) / 2 * Real.log (2 * π * v)

lemma log_gd {v : ℝ} (hv : 0 < v) (x : V n) :
    Real.log (gd v x) = -lz n v - nsq x / (2 * v) := by
  have h2 : 0 < 2 * π * v := by positivity
  unfold gd lz
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow, one_div,
    Real.log_inv, Real.log_sqrt h2.le]
  ring

lemma gd_le {v : ℝ} (hv : 0 < v) (x : V n) : gd v x ≤ Real.exp (-lz n v) := by
  rw [← Real.log_le_log_iff (gd_pos hv x) (Real.exp_pos _), Real.log_exp, log_gd hv]
  have : 0 ≤ nsq x / (2 * v) := div_nonneg (nsq_nonneg x) (by positivity)
  linarith

lemma gd_eq_prod (v : ℝ) (x : V n) : gd v x = ∏ i, gaussianPdf1D v (x i) := by
  unfold gd gaussianPdf1D nsq
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 2
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma gam_eq_withDensity {v : ℝ} (hv : 0 < v) :
    gam n v = volume.withDensity fun x => ENNReal.ofReal (gd v x) := by
  rw [gam_eq_awgn, Bridge.awgnNoise_eq_withDensity_gaussianPdf1D hv]
  congr 1
  funext x
  rw [gd_eq_prod]

lemma lintegral_gam {v : ℝ} (hv : 0 < v) {h : V n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂(gam n v) = ∫⁻ x, h x * ENNReal.ofReal (gd v x) := by
  rw [gam_eq_withDensity hv, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gd v).ennreal_ofReal hh]
  exact lintegral_congr fun x => mul_comm _ _

/-- The shifted density formula. -/
lemma lintegral_gam_shift {v : ℝ} (hv : 0 < v) {h : V n → ℝ≥0∞} (hh : Measurable h) (a : V n) :
    ∫⁻ z, h (a + z) ∂(gam n v) = ∫⁻ x, h x * ENNReal.ofReal (gd v (x - a)) := by
  have hh' : Measurable fun z => h (a + z) := by fun_prop
  rw [lintegral_gam hv hh']
  rw [← lintegral_add_left_eq_self (fun x => h x * ENNReal.ofReal (gd v (x - a))) a]
  simp

lemma lintegral_gd_shift {v : ℝ} (hv : 0 < v) (a : V n) :
    ∫⁻ x, ENNReal.ofReal (gd v (x - a)) = 1 := by
  have h := lintegral_gam_shift hv (h := fun _ => 1) measurable_const a
  simpa using h.symm

lemma integrable_nsq_gam {v : ℝ} : Integrable (nsq : V n → ℝ) (gam n v) :=
  integrable_finsetSum _ fun i _ => Bridge.integrable_sq_coord_awgnNoise v i

lemma integral_nsq_gam {v : ℝ} (hv : 0 ≤ v) : ∫ z, nsq z ∂(gam n v) = n * v := by
  have h1 : ∀ i ∈ Finset.univ, Integrable (fun z : V n => z i ^ 2) (gam n v) := fun i _ =>
    Bridge.integrable_sq_coord_awgnNoise v i
  have h2 : ∀ i, ∫ z : V n, z i ^ 2 ∂(gam n v) = v := fun i =>
    Bridge.integral_sq_coord_awgnNoise hv i
  unfold nsq
  rw [integral_finsetSum _ h1]
  simp [h2]

lemma lintegral_nsq_gam {v : ℝ} (hv : 0 ≤ v) :
    ∫⁻ z, ENNReal.ofReal (nsq z) ∂(gam n v) = ENNReal.ofReal (n * v) := by
  rw [← integral_nsq_gam hv, ofReal_integral_eq_lintegral_ofReal integrable_nsq_gam
    (ae_of_all _ nsq_nonneg)]

/-- `(z + λ n)/√(1+λ²)` is again standard. -/
lemma lintegral_gam_rot (l : ℝ) {h : V n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, ∫⁻ w, h ((√(1 + l ^ 2))⁻¹ • (z + l • w)) ∂(gam n 1) ∂(gam n 1) =
      ∫⁻ z, h z ∂(gam n 1) := by
  have hv : 0 < 1 + l ^ 2 := by positivity
  set c := (√(1 + l ^ 2))⁻¹ with hc
  have hcs : c ^ 2 + (l * c) ^ 2 = 1 := by
    rw [mul_pow, hc, inv_pow, Real.sq_sqrt hv.le]; field_simp
  have hmp := Bridge.measurePreserving_rot2D_awgnNoise (n := n) c (l * c) hcs one_pos
  have h1 : ∫⁻ p, h p.1 ∂((gam n 1).prod (gam n 1)) = ∫⁻ z, h z ∂(gam n 1) := by
    have h0 : Measurable fun p : V n × V n => h p.1 := by fun_prop
    rw [lintegral_prod _ h0.aemeasurable]; simp
  rw [← h1]
  have h2 := hmp.lintegral_comp (f := fun p => h p.1) (hh.comp measurable_fst)
  change _ = ∫⁻ p, h p.1 ∂((awgnNoise n 1).prod (awgnNoise n 1))
  have h3 : Measurable fun p : V n × V n => h (Bridge.rot2DBlock c (l * c) p).1 :=
    (hh.comp measurable_fst).comp hmp.measurable
  rw [← h2, lintegral_prod _ h3.aemeasurable]
  refine lintegral_congr fun z => lintegral_congr fun w => ?_
  congr 1
  funext i
  simp [Bridge.rot2DBlock]
  ring

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
