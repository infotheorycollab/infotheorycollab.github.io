import Mathlib.Analysis.Matrix.Order
import InfoTheory.Core.Quantum
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
namespace Renyi
open Matrix
open scoped Matrix MatrixOrder ComplexOrder Kronecker Classical
variable {Q D U V : Type} [Fintype Q] [Fintype D] [Fintype U] [Fintype V]
abbrev Op (X : Type) := Matrix X X ℂ

lemma pos {A B : Op Q} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨X,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  have h := (hb.mul_mul_conjTranspose_same X).trace_nonneg
  rw [trace_mul_cycle] at h
  exact (Complex.nonneg_iff.mp h).1

def purity (A : Op Q) : ℝ := (A*A).trace.re

lemma expand (A B : V → Op Q) :
    ((∑ i, A i)*(∑ j, B j)).trace.re = ∑ i, ∑ j, (A i*B j).trace.re := by
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum,Complex.re_sum]
  rw [Finset.sum_comm]

def weight (μ : ℝ) (i j : U) := if i=j then 1 else μ

lemma regroup (A : U → Op Q) (μ : ℝ) :
    (∑ i, ∑ j, weight μ i j * (A i * A j).trace.re) =
    (1-μ)*(∑ i, purity (A i)) + μ*purity (∑ i, A i) := by
  have h (i j : U) : weight μ i j * (A i * A j).trace.re =
      (if i=j then (1-μ)*purity (A i) else 0) + μ*(A i * A j).trace.re := by
    by_cases he : i=j
    · subst j; simp [weight,purity]; ring
    simp [weight,he]
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    ← Finset.mul_sum,purity,expand]

lemma cross (A B : V → Op Q) (P R : V → Op D)
    (ha : ∀ i, (A i).PosSemidef) (hb : ∀ j, (B j).PosSemidef)
    {w : ℝ} (hw : ∀ i j, (P i * R j).trace.re ≤ w) :
    ((∑ i, A i ⊗ₖ P i) * (∑ j, B j ⊗ₖ R j)).trace.re ≤
      w * ((∑ i, A i) * (∑ j, B j)).trace.re := by
  rw [expand,expand]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h : 0 ≤ (A i * B j).trace := by
    obtain ⟨X,hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (ha i).nonneg
    rw [hX,Matrix.star_eq_conjTranspose,← trace_mul_cycle X (B j) Xᴴ]
    exact ((hb j).mul_mul_conjTranspose_same X).trace_nonneg
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp h
  rw [← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,Complex.mul_re,← hi,
    zero_mul,sub_zero,mul_comm]
  exact mul_le_mul_of_nonneg_right (hw i j) hr

theorem renyi (A : U → V → Op Q) (P : U → V → Op D)
    (ha : ∀ i j, (A i j).PosSemidef) {μ : ℝ}
    (hw : ∀ i j v z, (P i v * P j z).trace.re ≤ weight μ i j) :
    purity (∑ i, ∑ j, A i j ⊗ₖ P i j) ≤
      (1-μ)*(∑ i, purity (∑ j, A i j)) + μ*purity (∑ i, ∑ j, A i j) := by
  rw [← regroup (fun i => ∑ j, A i j) μ]
  unfold purity
  rw [expand]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    cross _ _ _ _ (ha i) (ha j) (hw i j)

end Renyi

open Lean in
run_cmd do
  for n in #[``Renyi.renyi] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
