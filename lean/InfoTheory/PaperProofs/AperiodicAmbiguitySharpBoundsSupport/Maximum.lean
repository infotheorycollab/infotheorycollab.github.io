module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Ground

/-! Completing the square in the mass of a test function. This proves
the top spectral value without compactness or an ODE regularity assumption. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real MeasureTheory Set

variable {h w b d m : ℝ} {f g A : ℝ → ℝ} {k : Ker}

def gap (h : ℝ) (k : Ker) (m : ℝ) (f g : Fn) :=
  ∫ x, f x * (m*g x-op h k g x) ∂cm h

theorem Kernel.gap_int (hk : Kernel k) (hf : Admissible h f) (hg : Admissible h g) (m : ℝ) :
    Integrable (fun x => f x * (m*g x-op h k g x)) (cm h) := by
  apply (((hf.mul hg).const_mul m).sub (hk.outer hf.int hg.int)).congr
  exact ae_of_all _ fun x => by simp only [Pi.sub_apply];ring

theorem Kernel.gap_eq (hk : Kernel k) (hf : Admissible h f) (hg : Admissible h g) (m : ℝ) :
    gap h k m f g = m*(∫ x, f x*g x ∂cm h) - form h k f g := by
  have he (x) : f x*(m*g x-op h k g x) = m*(f x*g x)-f x*op h k g x := by ring
  simp only [gap,he,form]
  rw [integral_sub ((hf.mul hg).const_mul _) (hk.outer hf.int hg.int),integral_const_mul]

theorem Kernel.gap_self (hk : Kernel k) (hf : Admissible h f) (m : ℝ) :
    gap h k m f f = m*norm2 h f - form h k f f := by
  rw [hk.gap_eq hf hf,norm2]
  simp only [sq]

theorem Kernel.gap_swap (hk : Kernel k) (hf : Admissible h f) (hg : Admissible h g) (m : ℝ) :
    gap h k m f g = gap h k m g f := by
  rw [hk.gap_eq hf hg,hk.gap_eq hg hf,hk.swap hf.int hg.int]
  simp only [mul_comm (f _) (g _)]

def Eigen (h : ℝ) (k : Ker) (m : ℝ) (g : Fn) :=
  ∀ x ∈ Icc 0 h, op h k g x = m*g x

def Top (h : ℝ) (k : Ker) (m : ℝ) (g : Fn) :=
  Eigen h k m g ∧ Admissible h g ∧ 0 < norm2 h g ∧
    ∀ f, Admissible h f → form h k f f ≤ m*norm2 h f

theorem Eigen.exact (he : Eigen h k m g) : form h k g g = m*norm2 h g := by
  rw [form,norm2,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [he x hx]
  ring

theorem Eigen.gap_zero (he : Eigen h k m g) (f : Fn) : gap h k m f g = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simp [he x hx]

theorem Top.unique {m' : ℝ} (ht : Top h k m g) (ht' : Top h k m' f) : m = m' := by
  apply le_antisymm
  · exact le_of_mul_le_mul_right (ht.1.exact.symm.le.trans (ht'.2.2.2 _ ht.2.1)) ht.2.2.1
  exact le_of_mul_le_mul_right (ht'.1.exact.symm.le.trans (ht.2.2.2 _ ht'.2.1)) ht'.2.2.1

theorem norm2_pos (hg : Admissible h g) (hm : 0 < ∫ x, g x ∂cm h) : 0 < norm2 h g := by
  by_contra! hh
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (g x)) hg.sq).mp
    (le_antisymm hh (integral_nonneg fun x => sq_nonneg _))
  have he : g =ᵐ[cm h] 0 := by
    filter_upwards [hz] with x hx
    exact sq_eq_zero_iff.mp hx
  exact hm.ne' (integral_eq_zero_of_ae he)

theorem leading (hh : 0 < h) (hw : 0 < w) (hu : w*h < π) (hb : 0 < b) (hd : 0 ≤ d)
    (hA : Continuous A) (hg : Admissible h g) (hm : 0 < ∫ x, g x ∂cm h)
    (he : Eigen h (reduced b d A) (2*b/w^2) g) :
    Top h (reduced b d A) (2*b/w^2) g := by
  refine ⟨he,hg,norm2_pos hg hm,?_⟩
  intro f hf
  let c := -(∫ x, f x ∂cm h)/(∫ x, g x ∂cm h)
  let z := fun x => f x + c*g x
  have hz : Admissible h z := by simpa only [one_mul] using hf.combine hg 1 c
  have hz' : (∫ x, z x ∂cm h) = 0 := by
    unfold z
    rw [integral_add hf.int (hg.int.const_mul _),integral_const_mul]
    unfold c
    field_simp
    ring
  let k := reduced b d A
  let m := 2*b/w^2
  have hk := reduced_kernel b d hA
  have h₁ : gap h k m z z = gap h k m z f := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have ho : op h k z x = op h k f x + c*op h k g x := by
      simpa only [one_mul] using hk.op_combine hf.int hg.int 1 c x
    rw [ho,he x hx]
    unfold m z
    ring
  have h₂ : gap h k m z f = gap h k m f f := by
    rw [hk.gap_swap hz hf]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have ho : op h k z x = op h k f x + c*op h k g x := by
      simpa only [one_mul] using hk.op_combine hf.int hg.int 1 c x
    rw [ho,he x hx]
    unfold m z
    ring
  have h₃ := h₁.trans h₂
  rw [hk.gap_self hz,hk.gap_self hf] at h₃
  exact sub_nonneg.mp (h₃ ▸ sub_nonneg.mpr (zero_mass hh hw hu hb hd hA hz hz'))

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
