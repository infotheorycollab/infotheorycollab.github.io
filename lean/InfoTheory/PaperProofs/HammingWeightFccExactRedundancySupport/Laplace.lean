module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Gaussian
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Two-sided exponential atom -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set Bornology
open scoped Topology FourierTransform
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line

def lap (s x : ℝ) := exp (-s * |x|)

variable {s : ℝ}

theorem lap_int (h : 0 < s) : Integrable (lap s) := by
  rw [← integrableOn_univ,← Iic_union_Ioi (a := (0:ℝ)),integrableOn_union]
  constructor
  · apply (integrableOn_exp_mul_Iic h 0).congr_fun _ measurableSet_Iic
    intro x hx
    simp [lap,abs_of_nonpos (show x ≤ 0 from hx)]
  apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos h) 0).congr_fun _ measurableSet_Ioi
  intro x hx
  simp [lap,abs_of_pos (show 0 < x from hx)]

theorem lap_ft (h : 0 < s) (w : ℝ) :
    𝓕 (cm (lap s)) w = 2*s / ((s:ℂ)^2+(ang w:ℂ)^2) := by
  let F (x : ℝ) := Complex.exp (↑(-2 * π * x * w)*Complex.I) • cm (lap s) x
  have hi : Integrable F := by
    apply (cInt (lap_int h)).bdd_mul (c := 1) (by fun_prop)
    exact ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le
  let u : ℂ := (ang w:ℂ)*Complex.I
  have ha : 0 < ((s:ℂ)-u).re := by simpa [u] using h
  have hb : (-(s:ℂ)-u).re < 0 := by simpa [u] using h
  have h₁ : EqOn F (fun x : ℝ => Complex.exp (((s:ℂ)-u)*x)) (Iic 0) := by
    intro x hx
    simp only [F,lap,cm,smul_eq_mul,Complex.ofReal_exp,← Complex.exp_add,abs_of_nonpos
      (show x ≤ 0 from hx)]
    congr 1
    unfold u ang
    push_cast
    ring
  have h₂ : EqOn F (fun x : ℝ => Complex.exp ((-(s:ℂ)-u)*x)) (Ioi 0) := by
    intro x hx
    simp only [F,lap,cm,smul_eq_mul,Complex.ofReal_exp,← Complex.exp_add,
      abs_of_pos (show 0 < x from hx)]
    congr 1
    unfold u ang
    push_cast
    ring
  rw [Real.fourier_real_eq_integral_exp_smul,
    ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn,
    setIntegral_congr_fun measurableSet_Iic h₁,setIntegral_congr_fun measurableSet_Ioi h₂,
    integral_exp_mul_complex_Iic ha,integral_exp_mul_complex_Ioi hb]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  have hx : ((s:ℂ)-u) ≠ 0 := fun hh => by rw [hh] at ha;exact (lt_irrefl _ ha)
  have hy : (-(s:ℂ)-u) ≠ 0 := fun hh => by rw [hh] at hb;exact (lt_irrefl _ hb)
  have hz : (s:ℂ)^2+(ang w:ℂ)^2 ≠ 0 := by
    exact_mod_cast (by positivity : s^2+(ang w)^2 ≠ 0)
  field_simp
  have hu : u^2 = -(ang w:ℂ)^2 := by rw [show u = _ from rfl,mul_pow,Complex.I_sq,mul_neg_one]
  linear_combination -2*(s:ℂ)*hu

theorem lap_pair (h : 0 < s) :
    Pair (fun x => s/2*lap s x) (fun w => s^2/(s^2+(ang w)^2)) where
  cont := by unfold lap;fun_prop
  even := by simp [lap]
  vanish := by
    have ht : Tendsto (fun x : ℝ => |x|) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
    have he : Tendsto (lap s) (cocompact ℝ) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (neg_neg_of_pos h))
    simpa using he.const_mul (s/2)
  int := (lap_int h).const_mul _
  ft := by
    funext w
    rw [raw_scale]
    simp only [lap_ft h,cm]
    push_cast
    ring

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
