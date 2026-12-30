module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Primitive

/-! Subtract the midpoint distance in each variable. On the zero-mass
subspace this leaves two nonnegative Green kernels on half intervals.
A positive cosine majorant proves the required codimension-one bound. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real MeasureTheory Set

variable {h w b d : ℝ} {f g A : ℝ → ℝ}

theorem arch_bound (hh : 0 < h) (hw : 0 < w) (hu : w*h < π) (x : ℝ) (hx : x ∈ Icc 0 h) :
    op h (bridge h) (arch h w) x ≤ 2/w^2 * arch h w x := by
  have he : op h (bridge h) (arch h w) x = 2/w^2*(arch h w x-cos (w*(h/2))) := by
    by_cases hl : x ≤ h/2
    · exact arch_left hh hw ⟨hx.1,hl⟩
    have hr : h-x ∈ Icc 0 (h/2) := ⟨by linarith [hx.2],by linarith⟩
    have hs (y z : ℝ) : |h-y-h/2| = |y-h/2| ∧ |h-y-(h-z)| = |y-z| := by
      rw [show h-y-h/2 = -(y-h/2) by ring,show h-y-(h-z) = -(y-z) by ring,abs_neg,abs_neg]
      exact ⟨rfl,rfl⟩
    have hf : op h (bridge h) (arch h w) (h-x) = op h (bridge h) (arch h w) x := by
      simp only [op,integral_interval hh]
      conv_rhs => rw [← show (∫ y in (0:ℝ)..h, arch h w (h-y) * bridge h x (h-y)) =
        ∫ y in (0:ℝ)..h, arch h w y * bridge h x y by
          rw [intervalIntegral.integral_comp_sub_left (fun y => arch h w y * bridge h x y),
            sub_self,sub_zero]]
      apply intervalIntegral.integral_congr
      intro y _
      simp only [arch,bridge,(hs x y).1,(hs y x).1,show h-x-y = -(x-(h-y)) by ring,abs_neg]
    rw [← hf,arch_left hh hw hr]
    simp only [arch,(hs x x).1]
  have hc : 0 < cos (w*(h/2)) :=
    cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos],by nlinarith⟩
  rw [he]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hc.le) (by positivity)

def reduced (b d : ℝ) (A : Fn) (x y : ℝ) := -b*|x-y| + A x + A y - d*x*y

theorem reduced_kernel (b d : ℝ) (hA : Continuous A) : Kernel (reduced b d A) :=
  ⟨by unfold reduced;fun_prop,fun x y => by unfold reduced;rw [abs_sub_comm x y];ring⟩

theorem zero_mass (hh : 0 < h) (hw : 0 < w) (hu : w*h < π) (hb : 0 < b) (hd : 0 ≤ d)
    (hA : Continuous A) (hf : Admissible h f) (hz : (∫ x, f x ∂cm h) = 0) :
    form h (reduced b d A) f f ≤ 2*b/w^2 * norm2 h f := by
  have hs := (bridge_kernel h).schur hf
    (show Continuous (arch h w) by unfold arch;fun_prop) (fun _ => arch_pos hh hw hu)
    (bridge_nonneg h) (arch_bound hh hw hu)
  let B := fun x => A x - b*|x-h/2|
  have hc : Continuous B := by unfold B;fun_prop
  let J := ∫ y, f y * B y ∂cm h
  let M := ∫ y, f y * y ∂cm h
  have hf' := mul_int hf.int (show ContinuousOn (fun y => y) (Icc 0 h) from continuousOn_id' _)
  have he (x : ℝ) :
      op h (reduced b d A) f x = b*op h (bridge h) f x + J - d*M*x := by
    have hl (y) : f y * reduced b d A x y =
        b*(f y*bridge h x y) + B x*f y + f y*B y - (d*x)*(f y*y) := by
      unfold B bridge reduced;ring
    have h₁ := ((bridge_kernel h).int hf.int x).const_mul b
    have h₂ := hf.int.const_mul (B x)
    have h₃ := mul_int hf.int hc.continuousOn
    simp only [op,hl]
    erw [integral_sub ((h₁.add h₂).add h₃) (hf'.const_mul _),
      integral_add (h₁.add h₂) h₃,integral_add h₁ h₂]
    simp only [integral_const_mul,hz,J,M]
    ring
  have he' : form h (reduced b d A) f f = b*form h (bridge h) f f - d*M^2 := by
    have hl (x) : f x * op h (reduced b d A) f x =
        b*(f x*op h (bridge h) f x) + J*f x - (d*M)*(f x*x) := by rw [he];ring
    have h₁ := ((bridge_kernel h).outer hf.int hf.int).const_mul b
    have h₂ := hf.int.const_mul J
    simp only [form,hl]
    erw [integral_sub (h₁.add h₂) (hf'.const_mul _),integral_add h₁ h₂]
    simp only [integral_const_mul,hz,M]
    ring
  rw [he']
  exact (sub_le_self _ (by positivity)).trans
    ((mul_le_mul_of_nonneg_left hs hb.le).trans_eq (by ring))

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
