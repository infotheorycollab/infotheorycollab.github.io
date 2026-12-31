module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Modular

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J]
variable {A : Op J} {n : ℕ}
def slotOp (k : Fin n) (A : Op J) : Op (Fin n → J) :=
  Matrix.of fun i j => ∏ l, (if l = k then A else 1) (i l) (j l)

omit [Fintype J] in
theorem slot_entry (k : Fin n) (A : Op J) (i j : Fin n → J) :
    slotOp k A i j = A (i k) (j k) * ∏ l ∈ univ.erase k, (1 : Op J) (i l) (j l) := by
  rw [slotOp,of_apply,← mul_prod_erase _ _ (mem_univ k),ite_eq_left rfl]
  congr 1
  exact prod_congr rfl fun l hl => by rw [ite_eq_right (mem_erase.mp hl).1]

theorem slot_one (k : Fin n) :
    slotOp k (1: Op J) = 1 := by
  simpa [slotOp,tensor] using (tensor_one (J := J) (n := n))

omit [Fintype J] in
theorem slot_mix (s : X → ℝ) (M : X → Op J) (k : Fin n) :
    slotOp k (mixOp s M) = mixOp s (fun x => slotOp k (M x)) := by
  ext i j
  simp only [slot_entry,mixOp,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,sum_mul,mul_assoc]

omit [Fintype J] in
theorem slot_smul (c : ℂ) (A : Op J) (k : Fin n) :
    slotOp k (c • A) = c • slotOp k A := by
  ext i j
  simp [slot_entry,mul_assoc]

theorem slot_mul (A B : Op J) (k : Fin n) :
    slotOp k (A*B) = slotOp k A * slotOp k B := by
  ext i j
  simp only [slotOp,Matrix.mul_apply,of_apply,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => J)
    (fun l x => (if l = k then A else 1) (i l) x * (if l = k then B else 1) x (j l))]
  exact prod_congr rfl fun l _ => by rw [← Matrix.mul_apply]; split <;> simp_all only [one_mul]

theorem slot_pos (hA : A.PosSemidef) (k : Fin n) : (slotOp k A).PosSemidef := by
  have he : slotOp k (CFC.sqrt A)ᴴ = (slotOp k (CFC.sqrt A))ᴴ := by
    ext i j
    simp only [slotOp,of_apply,conjTranspose_apply,star_prod]
    exact prod_congr rfl fun l _ => by split <;> simp [Matrix.one_apply,eq_comm]
  have h : A = (CFC.sqrt A)ᴴ * (CFC.sqrt A) := by
    rw [sqrt_adj,CFC.sqrt_mul_sqrt_self _ hA.nonneg]
  rw [h,slot_mul,he]
  exact posSemidef_conjTranspose_mul_self _

theorem slot_mono {B : Op J} (h : A ≤ B) (k : Fin n) : slotOp k A ≤ slotOp k B := by
  have he : slotOp k B - slotOp k A = slotOp k (B-A) := by
    ext i j
    simp only [slot_entry,Matrix.sub_apply,sub_mul]
  rw [Matrix.le_iff,he]
  exact slot_pos (Matrix.le_iff.mp h) _

theorem slot_intertwine {U : Op J} (he : U * Uᴴ = 1) (k : Fin n) (A : Op J) :
    slotOp k (rotate U A) = rotate (tensor n U) (slotOp k A) := by
  have E (V W B C : Op J) (h : ∀ l : Fin n, V * (if l = k then B else W) =
      (if l = k then V*B else C)) (i j : Fin n → J) :
      (tensor n V * Matrix.of (fun r s : Fin n → J => ∏ l,
        (if l = k then B else W) (r l) (s l))) i j =
      ∏ l, (if l = k then V*B else C) (i l) (j l) := by
    simp only [tensor,Matrix.mul_apply,of_apply,← prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => J)
      (fun l x => V (i l) x * (if l = k then B else W) x (j l))]
    exact prod_congr rfl fun l _ => by rw [← Matrix.mul_apply,h]
  have ht : tensor n U * slotOp k A =
      Matrix.of fun i j : Fin n → J => ∏ l, (if l = k then U*A else U) (i l) (j l) := by
    ext i j
    exact E U 1 A U (by intro l; split <;> simp) i j
  ext i j
  rw [rotate,rotate,ht,← tensor_adjoint]
  simp only [slotOp,tensor,Matrix.mul_apply,of_apply,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => J)
    (fun l x => (if l = k then U*A else U) (i l) x * Uᴴ x (j l))]
  exact prod_congr rfl fun l _ => by rw [← Matrix.mul_apply]; split <;> simp [he]

omit [Fintype J] in
theorem slot_diag (k : Fin n) (f : J → ℝ) :
    slotOp k (diagR f) = diagR fun i => f (i k) := by
  ext i j
  by_cases h : i = j
  · subst j; simp [slot_entry,diagR]
  obtain ⟨l,hl⟩ := Function.ne_iff.mp h
  rw [diagR,diagR,diagonal_apply_ne _ h,slotOp,of_apply]
  exact prod_eq_zero (mem_univ l) (by split <;> simp [hl])

theorem slot_sum (D : Spectral A) (f : J → ℝ) :
    ∑ k : Fin n, slotOp k (D.functional f) = (D.lift n).functional (total f) := by
  simp only [Spectral.functional,slot_intertwine D.right,slot_diag]
  change ∑ k : Fin n, rotate (tensor n D.U) (diagR (fun i => f (i k))) =
    rotate (tensor n D.U) (diagR (total f))
  rw [show (∑ k : Fin n, rotate (tensor n D.U) (diagR (fun i => f (i k)))) =
      rotate (tensor n D.U) (∑ k, diagR (fun i => f (i k))) by
        simp only [rotate,Finset.mul_sum,Finset.sum_mul]]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j; simp [total,diagR,Matrix.sum_apply]
  · simp [diagR,h,Matrix.sum_apply]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
