module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Uniform

/-! Symmetric integral forms on a finite interval. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open MeasureTheory Set

abbrev Fn := ℝ → ℝ
abbrev Ker := ℝ → ℝ → ℝ
abbrev cm (h : ℝ) := volume.restrict (Icc (0:ℝ) h)

theorem cm_eq (h : ℝ) : cm h = law h :=
  Measure.restrict_congr_set Ico_ae_eq_Icc.symm

theorem integral_interval {h : ℝ} (hh : 0 < h) (f : Fn) :
    (∫ x, f x ∂cm h) = ∫ x in (0 : ℝ)..h, f x := by
  rw [intervalIntegral.integral_of_le hh.le]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

def op (h : ℝ) (k : Ker) (f : Fn) (x : ℝ) := ∫ y, f y * k x y ∂cm h
def form (h : ℝ) (k : Ker) (f g : Fn) := ∫ x, f x * op h k g x ∂cm h
def norm2 (h : ℝ) (f : Fn) := ∫ x, f x ^ 2 ∂cm h

structure Kernel (k : Ker) : Prop where
  continuous : Continuous (fun z : ℝ × ℝ => k z.1 z.2)
  symm : ∀ x y, k x y = k y x

structure Admissible (h : ℝ) (f : Fn) : Prop where
  int : Integrable f (cm h)
  sq : Integrable (fun x => f x ^ 2) (cm h)

variable {h : ℝ} {f g : Fn} {k : Ker}

theorem continuous_adm (hf : Continuous f) : Admissible h f :=
  ⟨hf.integrableOn_Icc,(hf.pow 2).integrableOn_Icc⟩

theorem mul_int (hf : Integrable f (cm h)) (hg : ContinuousOn g (Icc 0 h)) :
    Integrable (fun x => f x * g x) (cm h) :=
  IntegrableOn.mul_continuousOn hf hg isCompact_Icc

theorem Admissible.mul (hf : Admissible h f) (hg : Admissible h g) :
    Integrable (fun x => f x * g x) (cm h) := by
  apply (hf.sq.add hg.sq).mono (hf.int.aestronglyMeasurable.mul hg.int.aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.add_apply,Pi.mul_apply,Real.norm_eq_abs,abs_mul]
  apply le_trans _ (le_abs_self _)
  nlinarith [sq_nonneg (|f x|-|g x|),sq_abs (f x),sq_abs (g x),sq_nonneg (f x),sq_nonneg (g x)]

theorem Admissible.combine (hf : Admissible h f) (hg : Admissible h g) (a b : ℝ) :
    Admissible h (fun x => a*f x + b*g x) := by
  refine ⟨(hf.int.const_mul a).add (hg.int.const_mul b),?_⟩
  apply (((hf.sq.const_mul (a^2)).add ((hf.mul hg).const_mul (2*a*b))).add
    (hg.sq.const_mul (b^2))).congr
  exact ae_of_all _ fun x => by simp only [Pi.add_apply];ring

theorem Kernel.int (hk : Kernel k) (hf : Integrable f (cm h)) (x : ℝ) :
    Integrable (fun y => f y * k x y) (cm h) :=
  mul_int hf (hk.continuous.comp (continuous_const.prodMk continuous_id')).continuousOn

theorem Kernel.double (hk : Kernel k) (hf : Integrable f (cm h)) (hg : Integrable g (cm h)) :
    Integrable (fun z : ℝ × ℝ => f z.1 * g z.2 * k z.1 z.2) ((cm h).prod (cm h)) := by
  have hi := hf.mul_prod hg
  unfold cm at *
  rw [Measure.prod_restrict] at hi ⊢
  exact IntegrableOn.mul_continuousOn hi hk.continuous.continuousOn
    (isCompact_Icc.prod isCompact_Icc)

theorem Kernel.form_eq (hk : Kernel k) (hf : Integrable f (cm h)) (hg : Integrable g (cm h)) :
    form h k f g =
      ∫ z : ℝ × ℝ, f z.1 * g z.2 * k z.1 z.2 ∂(cm h).prod (cm h) := by
  rw [integral_prod _ (hk.double hf hg)]
  simp only [mul_assoc,integral_const_mul,form,op]

theorem Kernel.outer (hk : Kernel k) (hf : Integrable f (cm h)) (hg : Integrable g (cm h)) :
    Integrable (fun x => f x * op h k g x) (cm h) := by
  simpa only [mul_assoc,integral_const_mul,op] using (hk.double hf hg).integral_prod_left

theorem Kernel.swap (hk : Kernel k) (hf : Integrable f (cm h)) (hg : Integrable g (cm h)) :
    form h k f g = form h k g f := by
  rw [hk.form_eq hf hg,hk.form_eq hg hf,integral_prod_symm _ (hk.double hf hg),
    integral_prod _ (hk.double hg hf)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [hk.symm,mul_comm (f y)])

theorem Kernel.op_combine (hk : Kernel k) (hf : Integrable f (cm h)) (hg : Integrable g (cm h))
    (a b x : ℝ) : op h k (fun y => a*f y+b*g y) x = a*op h k f x + b*op h k g x := by
  simp only [op,add_mul,mul_assoc]
  rw [integral_add ((hk.int hf x).const_mul _) ((hk.int hg x).const_mul _),
    integral_const_mul,integral_const_mul]

theorem Kernel.schur (hk : Kernel k) (hf : Admissible h f)
    (hg : Continuous g) (hp : ∀ x ∈ Icc 0 h, 0 < g x)
    (hn : ∀ x y, 0 ≤ k x y) {C : ℝ} (hu : ∀ x ∈ Icc 0 h, op h k g x ≤ C*g x) :
    form h k f f ≤ C*norm2 h f := by
  let r := fun x => f x ^ 2 * (g x)⁻¹
  have hr : Integrable r (cm h) := mul_int hf.sq
    (hg.continuousOn.inv₀ fun x hx => (hp x hx).ne')
  have hi := (continuous_adm (h := h) hg).int
  have he : form h k f f + form h k f f ≤ form h k r g + form h k g r := by
    rw [hk.form_eq hf.int hf.int,hk.form_eq hr hi,hk.form_eq hi hr,
      ← integral_add (hk.double hf.int hf.int) (hk.double hf.int hf.int),
      ← integral_add (hk.double hr hi) (hk.double hi hr)]
    apply integral_mono_ae ((hk.double hf.int hf.int).add (hk.double hf.int hf.int))
      ((hk.double hr hi).add (hk.double hi hr))
    unfold cm
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz
    dsimp only [Pi.add_apply]
    rw [← add_mul _ _ (k z.1 z.2),← add_mul _ _ (k z.1 z.2)]
    apply mul_le_mul_of_nonneg_right _ (hn _ _)
    have h₁ := hp z.1 hz.1
    have h₂ := hp z.2 hz.2
    unfold r
    field_simp
    nlinarith [sq_nonneg (f z.1 * g z.2 - f z.2 * g z.1)]
  rw [hk.swap hi hr] at he
  apply le_trans (show form h k f f ≤ form h k r g by linarith)
  rw [form,norm2,← integral_const_mul]
  apply integral_mono_ae (hk.outer hr hi) (hf.sq.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hx' := hp x hx
  have hpos : 0 ≤ r x := by unfold r; positivity
  exact (mul_le_mul_of_nonneg_left (hu x hx) hpos).trans_eq (by unfold r;field_simp)

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
