import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.BasisModel

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ.Bases
open Set Matrix Spectral
open scoped Classical Matrix Kronecker ComplexConjugate ComplexOrder
variable {I : Type} {d : ℕ} [Fintype I] [Nonempty I] [NeZero d]
variable (a : Bases I d)

def MUB := ∀ i j, i ≠ j → ∀ x y,
  conj (((a.A i)ᴴ * a.A j) x y) * (((a.A i)ᴴ * a.A j) x y) = (d:ℂ)⁻¹

lemma uniform_pair {D : Type} (f : I × Fin d → Op D) :
    average ProbDist.uniform f =
      ((Fintype.card I:ℂ)*d)⁻¹ • (∑ i, ∑ j, f (i,j)) := by
  simp [average,ProbDist.uniform,Fintype.card_prod,Fintype.sum_prod_type,Finset.smul_sum]

lemma labels :
    (∑ i : I, (pureLabel (Fintype.equivFin I i)).mat) = 1 := by
  rw [← Equiv.sum_comp (Fintype.equivFin I).symm]
  ext x y
  simp [pureLabel,Matrix.sum_apply,Matrix.diagonal_apply,Matrix.one_apply]

lemma sum_tagged :
    (∑ i, ∑ j, (a.aux i j).mat ⊗ₖ (pureLabel (Fintype.equivFin I i)).mat) = 1 := by
  have h (i : I) (P : Op (Fin (Fintype.card I))) :
      (∑ j, (a.aux i j).mat ⊗ₖ P) = (1 : Op (Fin d)) ⊗ₖ P := by
    rw [← a.sum_aux i]
    ext ⟨x,y⟩ ⟨z,w⟩
    simp [Matrix.sum_apply,kronecker_apply,Finset.sum_mul]
  simp_rw [h]
  exact calc
    _ = (1 : Op (Fin d)) ⊗ₖ (∑ i, (pureLabel (Fintype.equivFin I i)).mat) := by
      ext ⟨x,y⟩ ⟨z,w⟩
      simp only [Matrix.sum_apply,kronecker_apply,Finset.mul_sum]
    _ = 1 := by rw [labels,one_kronecker_one]

theorem output :
    S ProbDist.uniform (second a.channel id) = log2 d := by
  rw [entropy_wire]
  change bits (average ProbDist.uniform (fun x : I × Fin d => (a.state x.1 x.2).mat)) = _
  rw [uniform_pair]
  simp only [sum_state,Finset.sum_const,Finset.card_univ]
  have h : ((Fintype.card I:ℂ)*d)⁻¹ • (Fintype.card I • (1 : Op (Fin d))) =
      (Fintype.card (Fin d):ℂ)⁻¹ • (1 : Op (Fin d)) := by
    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,Fintype.card_fin]
    congr 1
    have hc : (Fintype.card I:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  rw [h,mixed_bits,Fintype.card_fin]

lemma tagged :
    S ProbDist.uniform (a.memory.pair (first a.channel id)) =
      log2 (Fintype.card I * d : ℝ) := by
  rw [entropy_pair]
  change bits (average ProbDist.uniform (fun x : I × Fin d =>
    (a.aux x.1 x.2).mat ⊗ₖ (pureLabel (Fintype.equivFin I x.1)).mat)) = _
  rw [uniform_pair,a.sum_tagged]
  simpa [Fintype.card_prod,mul_comm] using
    mixed_bits (Fin d × Fin (Fintype.card I))

lemma mixture :
    S ProbDist.uniform (a.memory.pair (second a.channel id)) =
      bits (((Fintype.card I : ℂ)*d)⁻¹ • ∑ i, Mub.plane (a.A i)) := by
  rw [entropy_pair]
  change bits (average ProbDist.uniform (fun x : I × Fin d =>
    (a.aux x.1 x.2).mat ⊗ₖ (a.state x.1 x.2).mat)) = _
  rw [uniform_pair]
  simp_rw [a.sum_pair]

set_option maxHeartbeats 800000 in
theorem quantum_witness (hm : a.MUB) :
    gap a.channel ProbDist.uniform id a.memory = log2 (Fintype.card I) / d := by
  have hc : (fun x y : Fin d => Classical.propDecidable (x=y)) = instDecidableEqFin d := Subsingleton.elim _ _
  have hb := Mub.entropy a.A (by rw [hc]; exact a.rows) (by rw [hc]; exact a.cols)
    (by simpa only [Fintype.card_fin,MUB] using hm)
  simp only [Fintype.card_fin] at hb
  rw [gap,a.tagged,a.mixture,bits,InfoTheory.log2,InfoTheory.log2,
    Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (NeZero.ne _)),neg_div,sub_neg_eq_add,← add_div]
  rw [div_right_comm (Real.log _) (Real.log _) (d:ℝ)]
  let canonical : DecidableEq (Fin d × Fin d) := inferInstance
  have fixed (i : DecidableEq (Fin d × Fin d)) (M : Op (Fin d × Fin d)) :
      @negS _ _ i M = @negS _ _ canonical M := by
    rw [Subsingleton.elim i canonical]
  rw [fixed] at hb
  exact congrArg (fun x : ℝ => x / Real.log 2) hb

open Lean in
run_cmd do
  for n in #[``output, ``quantum_witness] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ.Bases
end
