module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Kernel
public import Mathlib.Analysis.Fourier.LpSpace

/-! Translation formula on the full space L² by Schwartz density. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Real MeasureTheory FourierTransform Filter
open Complex (I)

abbrev Signals := Lp (α := ℝ) ℂ 2

def shiftL2 (t : ℝ) : Signals →ₗᵢ[ℂ] Signals :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_sub_right volume t)

def plane (t x : ℝ) := Complex.exp (-((2*π*x*t : ℝ) : ℂ)*I)

theorem plane_norm (t x : ℝ) : ‖plane t x‖ = 1 := by
  simp [plane,Complex.norm_exp]

theorem plane_mem (t : ℝ) (f : Signals) : MemLp (fun x => plane t x * f x) 2 volume :=
  (Lp.memLp f).mono
    ((show Continuous (plane t) by unfold plane; fun_prop).aestronglyMeasurable.mul
      (Lp.memLp f).aestronglyMeasurable)
    (ae_of_all _ fun x => by simp [plane_norm])

def planeL2 (t : ℝ) (f : Signals) : Signals := (plane_mem t f).toLp _

theorem plane_continuous (t : ℝ) : Continuous (planeL2 t) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (planeL2 t f) (planeL2 t g), Lp.coeFn_sub f g,
    (plane_mem t f).coeFn_toLp,(plane_mem t g).coeFn_toLp] with x h h' hf hg
  rw [h,h',Pi.sub_apply,Pi.sub_apply]
  unfold planeL2
  rw [hf,hg,← mul_sub,norm_mul,plane_norm,one_mul]

theorem schwartz_translate (t : ℝ) (f : SchwartzMap ℝ ℂ) :
    𝓕 (shiftL2 t (f.toLp 2)) = planeL2 t (𝓕 (f.toLp 2)) := by
  have hp := measurePreserving_sub_right volume t
  have hs : shiftL2 t (f.toLp 2) = (f.compSubConstCLM ℂ t).toLp 2 := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving _ hp).trans
      (((f.coeFn_toLp 2).comp_tendsto hp.quasiMeasurePreserving.tendsto_ae).trans
        ((f.compSubConstCLM ℂ t).coeFn_toLp 2).symm)
  rw [hs,SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  apply ((𝓕 (f.compSubConstCLM ℂ t)).coeFn_toLp 2).trans
  refine EventuallyEq.trans ?_ (plane_mem t ((𝓕 f).toLp 2 volume)).coeFn_toLp.symm
  filter_upwards [(𝓕 f).coeFn_toLp 2] with x hx
  rw [hx,SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,
    fourier_real_eq_integral_exp_smul,fourier_real_eq_integral_exp_smul,
    ← integral_const_mul]
  conv_rhs => rw [← integral_sub_right_eq_self _ t]
  apply integral_congr_ae
  filter_upwards with y
  rw [SchwartzMap.compSubConstCLM_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,plane,
    ← Complex.exp_add]
  push_cast
  ring_nf

theorem shift_fourier (t : ℝ) (f : Signals) :
    𝓕 (shiftL2 t f) = planeL2 t (𝓕 f) := by
  have hd : DenseRange (fun f : SchwartzMap ℝ ℂ => f.toLp 2) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hc : Continuous (𝓕 : Signals → Signals) := FourierTransform.continuous_fourier
  exact congrFun (hd.equalizer (hc.comp (shiftL2 t).continuous)
    ((plane_continuous t).comp hc) (funext (schwartz_translate t))) f

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
