module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Line
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! # Scale-invariant dual value and equality condition -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Complex Real
open scoped Topology FourierTransform
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line

def rescale (a : ℝ) (f : ℝ → ℝ) := fun x => a * f (a*x)
def root (f : ℝ → ℝ) := Real.sqrt (f 0 * moment f)
def products (d : ℝ) := ∃ f F, Dual f F ∧ root f = d
variable {f F : ℝ → ℝ} {a : ℝ}

theorem Pair.rescaled (hf : Pair f F) (ha : 0 < a) :
    Pair (rescale a f) (fun y => F (y / a)) where
  cont := continuous_const.mul (hf.cont.comp (continuous_const.mul continuous_id))
  vanish := by
    simpa only [rescale,mul_zero,Function.comp_def] using!
      (hf.vanish.comp (tendsto_cocompact_mul_left₀ ha.ne')).const_mul a
  even := by simp [rescale,hf.even]
  int := (hf.int.comp_mul_left' ha.ne').const_mul a
  ft := by
    funext y
    change _ = cm F (y / a)
    rw [← hf.ft,Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
    let q (x : ℝ) := cexp (↑(-2 * π * x * (y/a)) * I) • cm f x
    change _ = ∫ x, q x
    have eq : (∫ x, a • q (a*x)) = ∫ x, q x := by
      rw [integral_smul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr ha),
        smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    refine Eq.trans ?_ eq
    apply integral_congr_ae
    filter_upwards with x
    unfold q cm rescale
    rw [show -2 * π * (a * x) * (y/a) = -2 * π * x * y by field_simp,
      ofReal_mul a (f (a*x)),Complex.real_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem rescaled_abs (f : ℝ → ℝ) (ha : 0 < a) :
    (fun x => |x| * rescale a f x) = fun x => |a*x| * f (a*x) := by
  funext x
  rw [abs_mul,abs_of_pos ha,rescale]
  ring

theorem Dual.rescaled (hf : Dual f F) (ha : 0 < a) :
    Dual (rescale a f) (fun y => F (y / a)) where
  toPair := hf.toPair.rescaled ha
  pos x := mul_nonneg ha.le (hf.pos _)
  freq x := hf.freq _
  mass := by
    apply (hf.toPair.rescaled ha).origin.trans
    simpa [← hf.origin] using hf.mass
  finite := by
    rw [rescaled_abs f ha]
    exact hf.finite.comp_mul_left' ha.ne'

theorem rescaled_cost (f : ℝ → ℝ) (ha : 0 < a) :
    cost (rescale a f) = 4 * a * f 0 + 2 * moment f / a := by
  have h : moment (rescale a f) = a⁻¹ * moment f := by
    unfold moment
    rw [show (fun x => |x| * rescale a f x) = _ from rescaled_abs f ha]
    simpa only [abs_of_pos (inv_pos.mpr ha), smul_eq_mul] using
      Measure.integral_comp_mul_left (fun x => |x| * f x) a
  rw [cost,h,rescale,mul_zero]
  ring

theorem Dual.pos_zero (hf : Dual f F) : 0 < f 0 := by
  by_contra! hh
  have he := (hf.dual_origin (hf.hat_int hf.freq)).trans (le_antisymm hh (hf.pos 0))
  have hz := (integral_eq_zero_iff_of_nonneg hf.freq (hf.hat_int hf.freq)).mp he
  have hF : F = 0 := Measure.eq_of_ae_eq hz hf.trans_cont continuous_const
  have h := hf.origin.symm.trans hf.mass
  rw [hF,Pi.zero_apply] at h
  exact zero_ne_one h

theorem Dual.pos_moment (hf : Dual f F) : 0 < moment f := by
  have h : 0 ≤ fun x => |x| * f x := fun x => mul_nonneg (abs_nonneg _) (hf.pos _)
  apply lt_of_le_of_ne (integral_nonneg h)
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg h hf.finite).mp he.symm
  have ha : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  have hzero : f =ᵐ[volume] 0 := by
    filter_upwards [hz,ha] with x hx hn
    exact (mul_eq_zero.mp hx).resolve_left (abs_ne_zero.mpr hn)
  have heq := integral_congr_ae hzero
  simp [hf.mass] at heq

theorem Dual.squares (hf : Dual f F) :
    cost f ^ 2 - (4*√2*root f)^2 = (4*f 0-2*moment f)^2 := by
  have h := hf.pos_zero
  have h' := hf.pos_moment
  rw [root,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),cost]
  ring

theorem Dual.amgm (hf : Dual f F) : 4*√2*root f ≤ cost f := by
  have h := hf.pos_zero
  have h' := hf.pos_moment
  have hn : 0 < cost f := by unfold cost; positivity
  nlinarith [hf.squares,sq_nonneg (4*f 0-2*moment f)]

theorem dual_lower : BddBelow {d | dual d} := by
  refine ⟨0,?_⟩
  rintro _ ⟨f,F,hf,rfl⟩
  exact le_trans (by unfold root; positivity) hf.amgm

theorem Dual.scaled_bound (hf : Dual f F) :
    sInf {d | dual d} ≤ 4*√2*root f := by
  have h := hf.pos_zero
  have h' := hf.pos_moment
  let b := √(moment f/(2*f 0))
  have hb : 0 < b := by unfold b; positivity
  have he : b^2 = moment f/(2*f 0) := sq_sqrt (by positivity)
  have he' : moment f = b^2*(2*f 0) := ((eq_div_iff (by positivity)).mp he).symm
  have heq : cost (rescale b f) = 8 * b * f 0 := by
    rw [rescaled_cost _ hb,he']
    field_simp
    ring
  have heq' : 8 * b * f 0 = 4*√2*root f := by
    apply (sq_eq_sq₀ (by positivity) (by unfold root; positivity)).mp
    rw [root,mul_pow (8*b),mul_pow (8:ℝ),mul_pow (4*√2),mul_pow (4:ℝ),sq_sqrt (show 0 ≤ f 0 * moment f by positivity),sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),he']
    ring
  apply csInf_le dual_lower
  exact ⟨_,_,hf.rescaled hb,heq.trans heq'⟩

theorem scale_inv (hne : {d | dual d}.Nonempty) :
    sInf {d | dual d} = 4*√2*sInf {d | products d} := by
  have hp : (0:ℝ) < 4*√2 := by positivity
  have hb : BddBelow {d | products d} := by
    refine ⟨0,?_⟩
    rintro _ ⟨f,F,hf,rfl⟩
    exact sqrt_nonneg _
  apply le_antisymm
  · obtain ⟨_,f,F,hf,rfl⟩ := hne
    rw [mul_comm (4*√2),← div_le_iff₀ hp]
    apply le_csInf (show {d | products d}.Nonempty from ⟨_,f,F,hf,rfl⟩)
    rintro _ ⟨g,G,hg,rfl⟩
    rw [div_le_iff₀ hp,mul_comm (root g)]
    exact hg.scaled_bound
  · apply le_csInf hne
    rintro _ ⟨g,G,hg,rfl⟩
    exact (mul_le_mul_of_nonneg_left (csInf_le hb ⟨g,G,hg,rfl⟩) hp.le).trans hg.amgm

theorem Dual.balance (hf : Dual f F) (ho : cost f = sInf {d | dual d}) :
    2*f 0 = moment f ∧ moment f = sInf {d | dual d}/4 := by
  have h := hf.squares
  rw [le_antisymm hf.amgm (ho.trans_le hf.scaled_bound),sub_self] at h
  have he := sq_eq_zero_iff.mp h.symm
  unfold cost at ho
  constructor <;> linarith
