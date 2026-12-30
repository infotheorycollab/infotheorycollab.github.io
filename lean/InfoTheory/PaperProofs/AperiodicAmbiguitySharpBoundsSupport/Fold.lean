module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Modes

/-! Orthogonal decomposition about the midpoint, valid for arbitrary L² classes. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real MeasureTheory Set

variable {α b : ℝ} {f : ℝ → ℝ}

def fullK (b x y : ℝ) := (b-2)-b*|x-y|+2*(x-y)^2

theorem full_kernel (b : ℝ) : Kernel (fullK b) :=
  ⟨by unfold fullK;fun_prop,fun x y => by unfold fullK;rw [abs_sub_comm x y];ring⟩

theorem slices (ha : 0 < α) (hf : Integrable f (cm α)) :
    Integrable (fun x => f (α/2+x)) (cm (α/2)) ∧
    Integrable (fun x => f (α/2-x)) (cm (α/2)) ∧
    (∫ x, f x ∂cm α) =
      ∫ x, f (α/2+x) + f (α/2-x) ∂cm (α/2) := by
  have hh : 0 < α/2 := by positivity
  have hm : α/2 ≤ α := by linarith
  have hl : IntervalIntegrable f volume 0 (α/2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hh.le).mpr
      (IntegrableOn.mono_set hf (Icc_subset_Icc_right hm))
  have hr : IntervalIntegrable f volume (α/2) α :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hm).mpr
      (IntegrableOn.mono_set hf (Icc_subset_Icc_left hh.le))
  have h₁ : IntervalIntegrable (fun x => f (α/2+x)) volume 0 (α/2) := by
    simpa only [sub_self,show α-α/2=α/2 by ring] using hr.comp_add_left (α/2)
  have h₂ : IntervalIntegrable (fun x => f (α/2-x)) volume 0 (α/2) := by
    simpa only [sub_zero,sub_self] using (hl.comp_sub_left (α/2)).symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hh.le).mp h₁,
    (intervalIntegrable_iff_integrableOn_Icc_of_le hh.le).mp h₂,?_⟩
  rw [integral_interval ha,integral_interval hh,intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_sub_left,
    sub_self,sub_zero,add_zero,add_halves,add_comm,intervalIntegral.integral_add_adjacent_intervals hl hr]

def plus (α : ℝ) (f : Fn) (x : ℝ) := f (α/2+x)+f (α/2-x)
def minus (α : ℝ) (f : Fn) (x : ℝ) := f (α/2+x)-f (α/2-x)

theorem parity_adm (ha : 0 < α) (hf : Admissible α f) :
    Admissible (α/2) (plus α f) ∧ Admissible (α/2) (minus α f) := by
  obtain ⟨hi,hj,_⟩ := slices ha hf.int
  obtain ⟨hi',hj',_⟩ := slices ha hf.sq
  have hp : Admissible (α/2) (fun x => f (α/2+x)) := ⟨hi,hi'⟩
  have hm : Admissible (α/2) (fun x => f (α/2-x)) := ⟨hj,hj'⟩
  unfold plus minus
  exact ⟨by simpa only [one_mul] using hp.combine hm 1 1,
    by simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using hp.combine hm 1 (-1)⟩

theorem parity_norm (ha : 0 < α) (hf : Admissible α f) :
    norm2 (α/2) (plus α f) + norm2 (α/2) (minus α f) = 2*norm2 α f := by
  obtain ⟨hp,hm⟩ := parity_adm ha hf
  rw [norm2,norm2,norm2,(slices ha hf.sq).2.2,← integral_const_mul,← integral_add hp.sq hm.sq]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [plus,minus];ring)

theorem even_kernel (b : ℝ) : Kernel (evenK b) := reduced_kernel _ _ (by unfold polynomial;fun_prop)
theorem odd_kernel (b : ℝ) : Kernel (oddK b) := reduced_kernel _ _ (by unfold polynomial;fun_prop)

theorem parity_op (ha : 0 < α) (hf : Admissible α f) (b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    op (α/2) (evenK b) (plus α f) x = plus α (op α (fullK b) f) x ∧
    op (α/2) (oddK b) (minus α f) x = minus α (op α (fullK b) f) x := by
  have hi (z) := (full_kernel b).int hf.int z
  have hp (z) := slices ha (hi z)
  unfold plus minus op
  erw [(hp (α/2+x)).2.2,(hp (α/2-x)).2.2,
    ← integral_add ((hp (α/2+x)).1.add (hp (α/2+x)).2.1) ((hp (α/2-x)).1.add (hp (α/2-x)).2.1),
    ← integral_sub ((hp (α/2+x)).1.add (hp (α/2+x)).2.1) ((hp (α/2-x)).1.add (hp (α/2-x)).2.1)]
  constructor <;> apply integral_congr_ae <;>
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy <;>
    simp only [Pi.add_apply,evenK,oddK,reduced,polynomial,fullK,
      show α/2+x-(α/2+y) = x-y by ring,show α/2-x-(α/2-y) = -(x-y) by ring,
      show α/2+x-(α/2-y) = x+y by ring,show α/2-x-(α/2+y) = -(x+y) by ring,
      abs_neg,abs_of_nonneg (add_nonneg hx hy.1)] <;> ring

theorem parity_form (ha : 0 < α) (hf : Admissible α f) (b : ℝ) :
    form (α/2) (evenK b) (plus α f) (plus α f) +
    form (α/2) (oddK b) (minus α f) (minus α f) = 2*form α (fullK b) f f := by
  obtain ⟨hp,hm⟩ := parity_adm ha hf
  unfold form
  rw [(slices ha ((full_kernel b).outer hf.int hf.int)).2.2,← integral_const_mul,
    ← integral_add ((even_kernel b).outer hp.int hp.int) ((odd_kernel b).outer hm.int hm.int)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [(parity_op ha hf b hx.1).1,(parity_op ha hf b hx.1).2]
  unfold plus minus
  ring

theorem full_upper (ha : 0 < α) (hf : Admissible α f) {m n : ℝ} {g p : Fn}
    (he : Top (α/2) (evenK b) m g) (ho : Top (α/2) (oddK b) n p) (hle : n ≤ m) :
    form α (fullK b) f f ≤ m*norm2 α f := by
  obtain ⟨hp,hm⟩ := parity_adm ha hf
  have h₁ := he.2.2.2 _ hp
  have h₂ := (ho.2.2.2 _ hm).trans (mul_le_mul_of_nonneg_right hle
    (show 0 ≤ norm2 (α/2) (minus α f) from integral_nonneg fun x => sq_nonneg _))
  have he' := add_le_add h₁ h₂
  rw [parity_form ha hf,← mul_add,parity_norm ha hf] at he'
  linarith

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
