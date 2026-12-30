import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Forms

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem avg_dot (p : Bias ι) (f : Outcome ι → ι → ℝ) :
    avg p (fun y => dot (X p y) (f y)) =
      avg p (fun y => ∑ i, X p y i * (f y i - f (flip i y) i)/2) := by
  unfold dot
  rw [avg_sum,avg_sum]
  exact Finset.sum_congr rfl fun i _ => flip_identity p i (fun y => f y i)

variable (A : Form ι)
theorem field_product_bound {R : ℝ} (hR : ∀ i, ∑ j, |A.c i j| ≤ R) (v : ι → ℝ) :
    ∑ i, |field A v i| * |v i| ≤ R * ∑ i, v i ^ 2 := by
  let t := fun i j => |A.c i j| * v i^2
  have he : ∑ i, ∑ j, t i j ≤ R * ∑ i, v i^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold t
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hR i) (sq_nonneg _)
  have hh : 2*(∑ i, |field A v i| * |v i|) ≤ ∑ i, ∑ j, (t i j + t j i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs (fun j => A.c i j * v j)
        Finset.univ) (abs_nonneg _)) (by norm_num))
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    unfold t
    rw [abs_mul,A.symm j i]
    have hh : 2*|v j| * |v i| ≤ v i^2 + v j^2 := by
      nlinarith [sq_abs (v i),sq_abs (v j),sq_nonneg (|v i| - |v j|)]
    linarith [mul_le_mul_of_nonneg_left hh (abs_nonneg (A.c i j))]
  simp only [Finset.sum_add_distrib] at hh
  have ht : ∑ i, ∑ j, t j i = ∑ i, ∑ j, t i j := Finset.sum_comm
  rw [ht] at hh
  linarith

noncomputable def row (i : ι) := ∑ j, A.c i j ^ 2

theorem field_twice_flip (p : Bias ι) (i : ι) (y : Outcome ι) :
    field A (field A (X p y)) i - field A (field A (X p (flip i y))) i =
      2 * sign (y i) * row A i := by
  have he (x : ι → ℝ) : field A (field A x) i = dot (field A (A.c i)) x := by
    change dot (A.c i) (field A x) = _
    rw [dot_symm]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [he,he,dot_flip]
  simp only [row,field,dot,sq]

theorem field_twice_dot (x : ι → ℝ) (u : ℝ) :
    dot x (fun i => field A (field A x) i * u) = (∑ i, field A x i^2)*u := by
  rw [show dot x (fun i => field A (field A x) i * u) = dot x (field A (field A x))*u by
    simp only [dot,Finset.sum_mul,mul_assoc]]
  rw [dot_symm]
  simp only [dot,sq]

run_cmd do
  for result in #[``avg_dot, ``field_product_bound, ``field_twice_flip, ``field_twice_dot] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
