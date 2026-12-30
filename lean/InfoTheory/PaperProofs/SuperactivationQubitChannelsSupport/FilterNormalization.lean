import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterPolar

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

def root (X : Joint) : ℂ := Real.sqrt X.det.re
def H (X : Joint) := R X + root X • X⁻¹
def M (X : Joint) := trR (H X)

lemma positive_det {I : Type} [Fintype I] [DecidableEq I] {X : Op I}
    (h : X.PosDef) : 0 < X.det :=
  lt_of_le_of_ne h.posSemidef.det_nonneg (isUnit_iff_isUnit_det X |>.mp h.isUnit).ne_zero.symm

lemma root_sq {X : Joint} (h : X.PosDef) : root X ^ 2 = X.det := by
  obtain ⟨hp,hi⟩ := Complex.pos_iff.mp (positive_det h)
  rw [root,← Complex.ofReal_pow,Real.sq_sqrt hp.le]
  exact Complex.ext rfl hi

lemma root_pos {X : Joint} (h : X.PosDef) : 0 < root X :=
  Complex.zero_lt_real.mpr (Real.sqrt_pos.2 (Complex.pos_iff.mp (positive_det h)).1)

lemma marginal_blocks (X : Joint) {i j : Qb} (h : i ≠ j) :
    trR X = block X i i + block X j j := by
  ext a b
  fin_cases i <;> fin_cases j <;> simp_all [trR,block,Fin.sum_univ_two,add_comm]

lemma marginal_pos {X : Joint} (h : X.PosDef) : (trR X).PosDef := by
  rw [marginal_blocks X (show (0:Qb) ≠ 1 by decide)]
  exact (h.submatrix (fun _ _ he => congrArg Prod.fst he)).add
    (h.submatrix (fun _ _ he => congrArg Prod.fst he))

lemma marginal_H (X : Joint) :
    M X = (trR X).adjugate + root X • trR X⁻¹ := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [M,H,R,trR,trL,Matrix.adjugate_fin_two,Matrix.one_apply,Fin.sum_univ_two] <;> ring

lemma adj_eq {A : Single} (ha : IsUnit A.det) : A.adjugate = A.det • A⁻¹ := by
  calc A.adjugate = A.adjugate * A * A⁻¹ := (mul_nonsing_inv_cancel_right A A.adjugate ha).symm
       _ = _ := by rw [adjugate_mul,Matrix.smul_mul,Matrix.one_mul]

theorem M_pos {X : Joint} (h : X.PosDef) : (M X).PosDef := by
  have hm := marginal_pos h
  have hp := positive_det hm
  rw [marginal_H,adj_eq (isUnit_iff_ne_zero.mpr hp.ne')]
  exact (hm.inv.smul hp).add ((marginal_pos h.inv).smul (root_pos h))

lemma diagonal (A D : Single) :
    ((A + D).adjugate * A).trace = (A + D).det + (A.det - D.det) := by
  simp [Matrix.adjugate_fin_two,Matrix.det_fin_two,Matrix.trace,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  ring

lemma crossing (A D B : Single) :
    ((A + D).adjugate * B).trace =
      ((A + B).det - (D - B).det) - (A.det - D.det) := by
  simp [Matrix.adjugate_fin_two,Matrix.det_fin_two,Matrix.trace,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  ring

lemma block_trace (A : Single) (Y : Joint) (i j : Qb) :
    trL ((A ⊗ₖ (1 : Single)) * Y) i j = (A * block Y i j).trace := by
  simp [trL,block,Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

lemma scalar_entry {Y : Joint} {i j : Qb} (h : i ≠ j)
    (h0 : diff Y i j 0 = 0) (h1 : diff Y i j 1 = 0) :
    ((trR Y).adjugate * block Y i i).trace = (trR Y).det ∧
    ((trR Y).adjugate * block Y i j).trace = 0 := by
  simp only [diff,zero_smul,one_smul,add_zero,sub_zero] at h0 h1
  rw [marginal_blocks Y h,diagonal,crossing,h0,h1,add_zero,sub_zero]
  exact ⟨rfl,rfl⟩

/-- The one-sided normalization works off the boundary too. A shear with
parameter one extracts the off-diagonal entry from two determinant differences. -/
theorem normalization {X : Joint} (h : X.PosDef) :
    trL (((M X)⁻¹ ⊗ₖ (1 : Single)) * H X) = 1 := by
  have hx := (isUnit_iff_isUnit_det X).mp h.isUnit
  have hm := (isUnit_iff_isUnit_det (M X)).mp (M_pos h).isUnit
  have c (i j : Qb) (hij : i ≠ j) :
      ((M X)⁻¹ * block (H X) i i).trace = 1 ∧
      ((M X)⁻¹ * block (H X) i j).trace = 0 := by
    have s := scalar_entry (Y := H X) hij
      (diff_zero hx (root_sq h) i j hij 0) (diff_zero hx (root_sq h) i j hij 1)
    change ((M X).adjugate * _).trace = (M X).det ∧
      ((M X).adjugate * _).trace = 0 at s
    rw [adj_eq hm,Matrix.smul_mul,Matrix.smul_mul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul] at s
    exact ⟨mul_left_cancel₀ hm.ne_zero (s.1.trans (mul_one _).symm),
      (mul_eq_zero.mp s.2).resolve_left hm.ne_zero⟩
  have a := c 0 1 (by decide)
  have b := c 1 0 (by decide)
  ext i j
  rw [block_trace,Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [a.1,a.2,b.1,b.2]

open Lean in
run_cmd do
  for n in #[``root_sq, ``marginal_pos, ``M_pos, ``scalar_entry, ``normalization] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
end
