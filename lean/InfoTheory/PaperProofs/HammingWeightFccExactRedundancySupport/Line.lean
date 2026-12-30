module
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-!
# Weak duality for the extremal problem on the line

The frequency variable here is in cycles (the manuscript uses angular
frequency). Thus F y is the manuscript transform at 2πy, preserving
integrability, reality and all pointwise bounds.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory Complex Real Bornology
open scoped Topology FourierTransform RealInnerProductSpace Complex
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
def cm (f : ℝ → ℝ) : ℝ → ℂ := fun x => f x

structure Pair (f F : ℝ → ℝ) : Prop where
  cont : Continuous f
  vanish : Tendsto f (cocompact ℝ) (𝓝 0)
  even : ∀ x, f (-x) = f x
  int : Integrable f
  ft : 𝓕 (cm f) = cm F

structure Primal (d : ℝ) (g G : ℝ → ℝ) : Prop extends Pair g G where
  freq : Integrable G
  cap : ∀ x, G x ≤ 1
  minor : ∀ x, d/4 - |x|/2 ≤ g x

def moment (f : ℝ → ℝ) := ∫ x, |x| * f x
def cost (f : ℝ → ℝ) := 4 * f 0 + 2 * moment f
structure Dual (f F : ℝ → ℝ) : Prop extends Pair f F where
  pos : ∀ x, 0 ≤ f x
  freq : ∀ x, 0 ≤ F x
  mass : ∫ x, f x = 1
  finite : Integrable (fun x => |x| * f x)

def primal (d : ℝ) := 0 ≤ d ∧ ∃ g G, Primal d g G
def dual (d : ℝ) := ∃ f F, Dual f F ∧ cost f = d
def primalC (d : ℝ) := 0 ≤ d ∧ ∃ g G, Primal d g G ∧ HasCompactSupport g
def dualC (d : ℝ) := ∃ f F, Dual f F ∧ cost f = d ∧ HasCompactSupport f

variable {f F g G : ℝ → ℝ} {d : ℝ}
theorem cInt (hf : Integrable f) : Integrable (cm f) := hf.ofReal

theorem Pair.bound (hf : Pair f F) (x : ℝ) : ‖F x‖ ≤ ∫ t, ‖f t‖ := by
  have h := Real.norm_fourier_le_integral_norm (cm f) x
  rw [hf.ft] at h
  simpa only [cm,norm_real] using h

theorem Pair.trans_cont (hf : Pair f F) : Continuous F := by
  have h : Continuous (𝓕 (cm f)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (cInt hf.int)
  rw [hf.ft] at h
  exact Complex.continuous_re.comp h

theorem Pair.fubini (hf : Pair f F) (hg : Integrable g) (hgft : 𝓕 (cm g) = cm G) :
    (∫ x, G x * f x) = ∫ x, g x * F x := by
  apply ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  simp only [ofReal_mul]
  change (∫ x, cm G x • cm f x) = (∫ x, cm g x • cm F x)
  rw [← hf.ft,← hgft]
  simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner (cInt hg) (cInt hf.int))

theorem Pair.inv (hf : Pair f F) (hF : Integrable F) : 𝓕 (cm F) = cm f := by
  have h : Continuous (cm f) := Complex.continuous_ofReal.comp hf.cont
  have ih : Integrable (𝓕 (cm f)) := hf.ft.symm ▸ cInt hF
  have he : 𝓕⁻ (cm f) = 𝓕 (cm f) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    simp only [cm,hf.even]
    rfl
  rw [← hf.ft,← he, Real.fourierInv_comm,h.fourierInv_fourier_eq (cInt hf.int) ih]

theorem Pair.gaussian (hf : Pair f F) :
    Tendsto (fun c : ℝ => ∫ w : ℝ, Real.exp (-c⁻¹ * ‖w‖^2) * F w) atTop (𝓝 (f 0)) := by
  suffices H : Tendsto (fun c : ℝ => ∫ w : ℝ, cexp (-c⁻¹ * ‖w‖^2) • 𝓕 (cm f) w)
      atTop (𝓝 (cm f 0)) by
    simp only [hf.ft,cm,smul_eq_mul,← ofReal_pow,← ofReal_neg,← ofReal_mul,← ofReal_exp,
      integral_complex_ofReal] at H
    exact Complex.continuous_re.continuousAt.tendsto.comp H
  have h : Continuous (cm f) := Complex.continuous_ofReal.comp hf.cont
  apply (Real.tendsto_integral_gaussian_smul' (cInt hf.int) (h.continuousAt (x := 0))).congr'
  filter_upwards [Ioi_mem_atTop 0] with c (hc : 0 < c)
  let e := fun w : ℝ => cexp (-c⁻¹ * ‖w‖^2 + 2 * π * I * ⟪(0:ℝ), w⟫)
  have J : Integrable e :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa) _ _
  calc
    _ = ∫ w : ℝ, 𝓕 e w • cm f w := by
      congr with w
      unfold e
      rw [fourier_gaussian_innerProductSpace' (by simpa)]
      congr 2
      · simp
      · simp; ring_nf
    _ = ∫ w : ℝ, e w • 𝓕 (cm f) w := by
      simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner J (cInt hf.int))
    _ = _ := by simp [e]

theorem Pair.hat_int (hf : Pair f F) (hp : ∀ x, 0 ≤ F x) : Integrable F := by
  let u := fun n : ℕ => (n:ℝ) + 1
  have hu : Tendsto u atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  let a := fun (n : ℕ) (x : ℝ) => Real.exp (-(u n)⁻¹ * ‖x‖^2) * F x
  have ha (n : ℕ) : Integrable (a n) := by
    have h : 0 < (u n)⁻¹ := by unfold u; positivity
    simpa only [a,Real.norm_eq_abs,sq_abs] using
      (integrable_exp_neg_mul_sq h).mul_bdd hf.trans_cont.aestronglyMeasurable
        (ae_of_all _ hf.bound)
  apply integrable_of_tendsto (G := a) _ (fun n => (ha n).1)
  · have H := ENNReal.tendsto_ofReal (hf.gaussian.comp hu)
    have hh (n : ℕ) : (∫⁻ x, ‖a n x‖ₑ) = ENNReal.ofReal (∫ x, a n x) := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (ha n)]
      have hpos : ∀ x, 0 ≤ a n x :=
        (show ∀ x, 0 ≤ a n x from fun x => mul_nonneg (Real.exp_pos _).le (hp x))
      simp [Real.norm_eq_abs,abs_of_nonneg,hpos]
    simp_rw [hh]
    exact H.liminf_eq.trans_ne ENNReal.ofReal_ne_top
  · filter_upwards with x
    have h := ((tendsto_inv_atTop_zero.comp hu).neg.mul_const (‖x‖^2)).rexp.mul_const (F x)
    simpa only [Function.comp_def,neg_zero,zero_mul,Real.exp_zero,one_mul] using h

theorem Pair.origin (hf : Pair f F) : ∫ x, f x = F 0 := by
  apply ofReal_injective
  have h := congrFun hf.ft 0
  simpa [Real.fourier_eq,cm,integral_complex_ofReal] using h

theorem Pair.dual_origin (hf : Pair f F) (hF : Integrable F) : ∫ x, F x = f 0 := by
  apply ofReal_injective
  have h := congrFun (hf.inv hF) 0
  simpa [Real.fourier_eq,cm,integral_complex_ofReal] using h

theorem weak (hg : Primal d g G) (hf : Dual f F) : d ≤ cost f := by
  have hi := hf.hat_int hf.freq
  have hgf : Integrable (fun x => g x * f x) := by
    have hi' : ∀ x, ‖g x‖ ≤ ∫ t, ‖G t‖ := by
      intro x
      have h := Real.norm_fourier_le_integral_norm (cm G) x
      rw [hg.inv hg.freq] at h
      simpa only [cm,norm_real] using h
    exact hf.int.bdd_mul hg.cont.aestronglyMeasurable (ae_of_all _ hi')
  have hGF : Integrable (fun x => G x * F x) :=
    hi.bdd_mul hg.trans_cont.aestronglyMeasurable (ae_of_all _ hg.bound)
  have h : d/4 - moment f / 2 ≤ f 0 := calc
    _ = ∫ x, d/4 * f x - |x| * f x / 2 := by
      rw [integral_sub (hf.int.const_mul _) (hf.finite.div_const _),integral_div,integral_const_mul,
        hf.mass,mul_one,moment]
    _ ≤ ∫ x, g x * f x := by
      refine integral_mono ((hf.int.const_mul _).sub (hf.finite.div_const _)) hgf fun x => ?_
      dsimp
      linarith only [mul_le_mul_of_nonneg_right (hg.minor x) (hf.pos x)]
    _ = ∫ x, G x * F x := hf.fubini hg.freq (hg.inv hg.freq)
    _ ≤ ∫ x, F x := integral_mono hGF hi fun x => mul_le_of_le_one_left (hf.freq x) (hg.cap x)
    _ = f 0 := hf.dual_origin hi
  unfold cost
  linarith

theorem zero_primal : primalC 0 := by
  refine ⟨le_rfl,0,0,⟨⟨continuous_const, ?_, fun _ => rfl,integrable_zero _ _ _,?_⟩,
    integrable_zero _ _ _,fun _ => zero_le_one,?_⟩,by simp [HasCompactSupport]⟩
  · exact tendsto_const_nhds
  · ext x
    simp [Real.fourier_eq,cm]
  · intro x
    simp only [Pi.zero_apply,zero_div,zero_sub]
    exact neg_nonpos.mpr (by positivity)

theorem weak_extrema (hne : {d | dual d}.Nonempty) :
    sSup {d | primal d} ≤ sInf {d | dual d} := by
  apply le_csInf hne
  rintro _ ⟨f,F,hf,rfl⟩
  have ⟨h,g,G,hg,_⟩ := zero_primal
  refine csSup_le ⟨0,h,g,G,hg⟩ ?_
  rintro d ⟨_,g,G,hg⟩
  exact weak hg hf
