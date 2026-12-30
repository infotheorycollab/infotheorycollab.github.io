import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Flips

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

theorem sign_diff (p : Bias ι) (y : Outcome ι) (i : ι) :
    X p y i * sign (y i) - 1 = -p.r i * sign (y i) := by
  unfold X
  cases y i <;> simp [sign] <;> ring

noncomputable def dot (v x : ι → ℝ) := ∑ i, v i * x i

theorem dot_flip (p : Bias ι) (i : ι) (y : Outcome ι) (v : ι → ℝ) :
    dot v (X p y) - dot v (X p (flip i y)) = 2 * sign (y i) * v i := by
  unfold dot
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp only [X,flip,Equiv.coe_fn_mk,↓reduceIte]
    cases y i <;> simp [sign] <;> ring
  · intro j _ hj
    simp [X,flip,hj]
  · simp

theorem dot_second (p : Bias ι) (v : ι → ℝ) :
    avg p (fun y => dot v (X p y)^2) ≤ 2 * ∑ i, v i ^ 2 := by
  have he (y : Outcome ι) : dot v (X p y)^2 =
      ∑ i, X p y i * (v i * dot v (X p y)) := by
    rw [sq]
    conv_lhs => lhs; unfold dot
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [he]
  rw [avg_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [flip_identity]
  apply le_trans _ (avg_const p _).le
  apply avg_mono
  intro y
  rw [← mul_sub,dot_flip]
  have ht : X p y i * sign (y i) ≤ 2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,sign_abs,mul_one]
    exact X_bound _ _ _
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (v i))]

structure Form (ι : Type) where
  c : ι → ι → ℝ
  symm : ∀ i j, c i j = c j i
  diag : ∀ i, c i i = 0

variable (A : Form ι)

noncomputable def energy := ∑ i, ∑ j, A.c i j ^ 2
noncomputable def field (x : ι → ℝ) (i : ι) := dot (A.c i) x
noncomputable def quad (x : ι → ℝ) := dot x (field A x) / 2

theorem dot_symm (x y : ι → ℝ) : dot x (field A y) = dot y (field A x) := by
  simp only [dot,field,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [A.symm]
  ring

theorem field_flip (p : Bias ι) (i : ι) (y : Outcome ι) :
    field A (X p (flip i y)) i = field A (X p y) i := by
  have h := dot_flip p i y (A.c i)
  rw [A.diag,mul_zero] at h
  exact (sub_eq_zero.mp h).symm

theorem quad_flip (p : Bias ι) (i : ι) (y : Outcome ι) :
    quad A (X p y) - quad A (X p (flip i y)) = 2 * sign (y i) * field A (X p y) i := by
  have h (z : ι → ℝ) :
      dot (X p y) (field A z) - dot (X p (flip i y)) (field A z) =
      2 * sign (y i) * field A z i := by
    rw [show ∀ u, dot u (field A z) = dot (field A z) u from fun u =>
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)]
    rw [show dot (X p (flip i y)) (field A z) = dot (field A z) (X p (flip i y)) from
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)]
    exact dot_flip _ _ _ _
  have h1 := h (X p y)
  have h2 := h (X p (flip i y))
  rw [field_flip,dot_symm A (X p y)] at h2
  unfold quad
  linarith

theorem field_bound {R : ℝ} (hR : ∀ i, ∑ j, |A.c i j| ≤ R)
    {B : ℝ} (hb : 0 ≤ B) (x : ι → ℝ) (hx : ∀ j, |x j| ≤ B) (i : ι) :
    |field A x i| ≤ R*B := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (hR i) hb)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by rw [abs_mul]; gcongr; exact hx j

theorem field_energy (p : Bias ι) :
    avg p (fun y => ∑ i, field A (X p y) i ^ 2) ≤ 2 * energy A := by
  rw [avg_sum,energy,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => dot_second p (A.c i)

run_cmd do
  for result in #[``sign_abs, ``sign_diff, ``dot_flip, ``dot_second, ``dot_symm, ``field_flip, ``quad_flip, ``field_bound, ``field_energy] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
