module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Kernels
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Autocorrelations of real factors -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Complex Real Set
open scoped Topology FourierTransform Convolution ComplexConjugate
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line

def acor (p : ℝ → ℝ) (x : ℝ) := ∫ y, p y * p (y-x)
def power (p : ℝ → ℝ) (w : ℝ) := ‖𝓕 (cm p) w‖^2

variable {p q : ℝ → ℝ}

theorem acor_conv (p : ℝ → ℝ) :
    acor p = p ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun x => p (-x)) := by
  funext x
  simp [acor,convolution_def]

theorem acor_mass (hp : Integrable p) : (∫ x, acor p x) = (∫ y, p y)^2 := by
  rw [acor_conv,integral_convolution _ hp hp.comp_neg,integral_neg_eq_self]
  simp [sq]

theorem acor_int (hp : Integrable p) : Integrable (acor p) := by
  rw [acor_conv]
  exact hp.integrable_convolution _ hp.comp_neg

theorem acor_positive (hp : ∀ x, 0 ≤ p x) (y : ℝ) : 0 ≤ acor p y :=
  integral_nonneg fun x => mul_nonneg (hp x) (hp _)

theorem acor_even (p : ℝ → ℝ) (x : ℝ) : acor p (-x) = acor p x := by
  unfold acor
  rw [← integral_add_right_eq_self (fun y => p y * p (y-x)) x]
  simp [mul_comm]

theorem acor_zero (p : ℝ → ℝ) : acor p 0 = ∫ y, (p y)^2 := by simp [acor,sq]

theorem acor_translate (p : ℝ → ℝ) (x : ℝ) : acor (fun y => p (y+x)) = acor p := by
  funext z
  unfold acor
  rw [← integral_add_right_eq_self (fun y => p y * p (y-z)) x]
  simp only [add_sub_right_comm]

theorem acor_ft (hp : Integrable p) : 𝓕 (cm (acor p)) = cm (power p) := by
  have hc : cm (acor p) = cm p ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x => cm p (-x)) := by
    funext x
    simp [cm,acor,convolution_def,← integral_complex_ofReal]
  have hrev (y : ℝ) : 𝓕 (fun x => cm p (-x)) y = conj (𝓕 (cm p) y) := by
    rw [← Real.fourierInv_eq_fourier_comp_neg,Real.fourierInv_eq',Real.fourier_eq',← integral_conj]
    simp [cm,smul_eq_mul,← exp_conj,map_ofNat]
  funext y
  rw [hc,Real.fourier_mul_convolution_eq (cInt hp) (cInt hp).comp_neg,hrev,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

theorem acor_compact (hc : HasCompactSupport p) : HasCompactSupport (acor p) := by
  have hh : HasCompactSupport (fun x => p (-x)) := hc.comp_homeomorph (Homeomorph.neg ℝ)
  rw [acor_conv]
  exact hc.convolution _ hh

theorem acor_kernel (hp : Continuous p) (hc : HasCompactSupport p) :
    Kernel (acor p) (power p) := by
  have hi : Integrable p := hp.integrable_of_hasCompactSupport hc
  have hh : HasCompactSupport (fun x => p (-x)) := hc.comp_homeomorph (Homeomorph.neg ℝ)
  have hf : Continuous (acor p) := by
    rw [acor_conv]
    exact hh.continuous_convolution_right _ hi.locallyIntegrable (hp.comp continuous_neg)
  have h : Pair (acor p) (power p) :=
    ⟨hf,vanish_compact (acor_compact hc),acor_even _,acor_int hi,acor_ft hi⟩
  exact ⟨h,acor_compact hc,h.hat_int fun _ => sq_nonneg _⟩

theorem acor_bounded (hp : Integrable (fun x => (p x)^2)) (x : ℝ) :
    acor p x ≤ acor p 0 := by
  by_cases h : Integrable (fun y => p y * p (y-x))
  · have hh := hp.comp_sub_right x
    have he : (∫ y, p y*p (y-x)) ≤ ∫ y, ((p y)^2+(p (y-x))^2)/2 :=
      integral_mono h ((hp.add hh).div_const _) (fun y => by
        dsimp;nlinarith [sq_nonneg (p y-p (y-x))])
    rw [integral_div,integral_add hp hh,integral_sub_right_eq_self (fun y => p y ^ 2)] at he
    rw [acor_zero,acor];linarith
  rw [acor_zero,acor,integral_undef h]
  exact integral_nonneg fun _ => sq_nonneg _

structure Factor (p : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 ≤ p x
  int : Integrable p
  finite : Integrable (fun x => |x| * p x)
  square : Integrable (fun x => (p x)^2)
  mass : (∫ x, p x) = 1

theorem pairing_int (hp : Integrable p) (hq : Integrable q) :
    Integrable (fun z : ℝ × ℝ => p z.2 * q (z.2-z.1)) (volume.prod volume) := by
  simpa only [neg_sub,ContinuousLinearMap.mul_apply'] using!
    hp.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hq.comp_neg

theorem Factor.finite_acor (hp : Factor p) :
    Integrable (fun z : ℝ × ℝ => |z.1| * (p z.2 * p (z.2-z.1))) (volume.prod volume) := by
  apply ((pairing_int hp.finite hp.int).add (pairing_int hp.int hp.finite)).mono'
    ((continuous_fst.abs).aestronglyMeasurable.mul (pairing_int hp.int hp.int).1)
  filter_upwards with z
  dsimp
  rw [abs_of_nonneg
    (mul_nonneg (abs_nonneg _) (mul_nonneg (hp.pos _) (hp.pos _)))]
  have h : |z.1| ≤ |z.2|+|z.2-z.1| :=
    (show |z.1| = |z.2-(z.2-z.1)| by ring_nf).trans_le (abs_sub _ _)
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg (hp.pos z.2) (hp.pos (z.2-z.1)))]

theorem Factor.abs_int (hp : Factor p) : Integrable (fun x => |x| * acor p x) := by
  simpa only [acor,integral_const_mul] using! hp.finite_acor.integral_prod_left

theorem Factor.distance (hp : Factor p) :
    moment (acor p) = ∫ x, ∫ y, |x-y| * (p x * p y) := by
  unfold moment acor
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hp.finite_acor]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_sub_left_eq_self (fun y => |x-y| * (p x*p y)) volume x]
  simp

theorem Factor.distance_int (hp : Factor p) :
    Integrable (fun z : ℝ × ℝ => |z.1-z.2| * (p z.1 * p z.2)) (volume.prod volume) := by
  apply ((hp.finite.mul_prod hp.int).add (hp.int.mul_prod hp.finite)).mono'
    ((continuous_fst.sub continuous_snd).abs.aestronglyMeasurable.mul (hp.int.mul_prod hp.int).1)
  filter_upwards with z
  dsimp
  rw [abs_of_nonneg
    (mul_nonneg (abs_nonneg _) (mul_nonneg (hp.pos _) (hp.pos _)))]
  linarith only [mul_le_mul_of_nonneg_right (abs_sub z.1 z.2)
    (mul_nonneg (hp.pos z.1) (hp.pos z.2))]

theorem pairing_mean (hp : Integrable p) (hq : Integrable q) :
    (∫ x, ∫ y, p y*q (y-x)) = (∫ y, p y)*(∫ y, q y) := by
  rw [integral_integral_swap (pairing_int hp hq)]
  simp_rw [integral_const_mul,integral_sub_left_eq_self q volume,integral_mul_const]

theorem Factor.acor_lipschitz (hp : Factor p) (hq : Factor q) :
    (∫ x, |acor p x-acor q x|) ≤ 2*∫ x, |p x-q x| := by
  let d (x) := |p x-q x|
  have hi : Integrable d := (hp.int.sub hq.int).abs
  have h1 := pairing_int hi hp.int
  have h2 := pairing_int hq.int hi
  have h : (∫ x, |acor p x-acor q x|) ≤
      ∫ x, (∫ y, d y * p (y-x)) + (∫ y, q y * d (y-x)) := by
    apply integral_mono_ae ((acor_int hp.int).sub (acor_int hq.int)).abs
      (h1.integral_prod_left.add h2.integral_prod_left)
    filter_upwards [h1.prod_right_ae,h2.prod_right_ae,
      (pairing_int hp.int hp.int).prod_right_ae,(pairing_int hq.int hq.int).prod_right_ae]
      with x a b c e
    change |acor p x-acor q x| ≤ (∫ y, d y * p (y-x)) + (∫ y, q y * d (y-x))
    unfold acor
    rw [← integral_sub c e,← integral_add a b]
    apply abs_integral_le_integral_abs.trans
    apply integral_mono (c.sub e).abs (a.add b)
    intro y
    change |p y*p (y-x) - q y*q (y-x)| ≤ _
    rw [show p y*p (y-x) - q y*q (y-x) =
      (p y-q y)*p (y-x)+q y*(p (y-x)-q (y-x)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (hp.pos _),abs_of_nonneg (hq.pos _)]
    exact le_rfl
  rw [integral_add h1.integral_prod_left h2.integral_prod_left,
    pairing_mean hi hp.int,pairing_mean hq.int hi,hp.mass,hq.mass,mul_one,one_mul] at h
  rw [two_mul]
  exact h
