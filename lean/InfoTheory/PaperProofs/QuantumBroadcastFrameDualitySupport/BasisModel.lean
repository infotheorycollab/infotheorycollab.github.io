import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.MubEntropy
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.WordState

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
open Set Matrix Spectral
open scoped Classical Matrix Kronecker ComplexConjugate ComplexOrder
variable {I L : Type} {d e : ℕ} [Fintype I] [Fintype L]

lemma entropy_wire (p : ProbDist L) (w : Wire L) :
    S p w = bits (average p (fun l => (w.atLabel l).mat)) := by
  refine (bits_eq ?_).symm
  exact posSemidef_sum _ fun i _ =>
    (w.atLabel i).posSemidef.smul (Complex.zero_le_real.mpr (p.nonneg _))

lemma entropy_reindex {D : Type} [Fintype D] [DecidableEq D]
    (p : ProbDist L) (w : Wire L) (e : D ≃ Fin w.dim) (M : Op D)
    (h : ∀ i j, (∑ l, (p.pmf l : ℂ) * (w.atLabel l).mat (e i) (e j)) = M i j) :
    S p w = bits M := by
  let A := average p (fun l => (w.atLabel l).mat)
  have he : Matrix.reindex e.symm e.symm A = M := by
    ext i j
    change A (e i) (e j) = _
    simpa [A,average,Matrix.sum_apply] using h i j
  rw [entropy_wire,← he]
  simp only [A,bits,negS,Matrix.charpoly_reindex]

lemma entropy_pair (p : ProbDist L) (a b : Wire L) :
    S p (a.pair b) = bits (average p (fun l =>
      (a.atLabel l).mat ⊗ₖ (b.atLabel l).mat)) := by
  refine entropy_reindex p (a.pair b) finProdFinEquiv _ ?_
  intro i j
  simp only [average,Wire.pair,tensor,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.submatrix_apply,Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  let e : Fin a.dim × Fin b.dim ≃ Fin (a.dim*b.dim) := finProdFinEquiv
  change (p.pmf l:ℂ) * ((a.atLabel l).mat ⊗ₖ (b.atLabel l).mat)
    (e.symm (e i)) (e.symm (e j)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

lemma mixed_bits (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] :
    bits ((Fintype.card D : ℂ)⁻¹ • (1 : Op D)) = log2 (Fintype.card D) := by
  let c := (Fintype.card D : ℝ)⁻¹
  have hc : (Fintype.card D : ℂ)⁻¹ = (c:ℂ) := by simp [c]
  rw [bits,hc,projector Matrix.isHermitian_one (by simp),Matrix.trace_one]
  have he : (Fintype.card D : ℂ).re = Fintype.card D := by simp
  simp [c,Real.log_inv,InfoTheory.log2,he]
  <;> field_simp

structure Bases (I : Type) (d : ℕ) where
  A : I → Mub.Basis (Fin d)
  rows : ∀ i, A i * (A i)ᴴ = 1
  cols : ∀ i, (A i)ᴴ * A i = 1

namespace Bases
variable (a : Bases I d)

def vec (i : I) (j : Fin d) (r : Fin d) := a.A i r j

def state (i : I) (j : Fin d) : DensityMatrix d where
  mat := vecMulVec (a.vec i j) (star (a.vec i j))
  posSemidef := posSemidef_vecMulVec_self_star _
  trace_one := by
    simpa [trace,diag,vecMulVec_apply,vec,Matrix.mul_apply,mul_comm] using congrFun (congrFun (a.cols i) j) j

def aux (i : I) (j : Fin d) : DensityMatrix d where
  mat := vecMulVec (star (a.vec i j)) (a.vec i j)
  posSemidef := posSemidef_vecMulVec_star_self _
  trace_one := by
    simpa [trace,diag,vecMulVec_apply,vec,Matrix.mul_apply] using congrFun (congrFun (a.cols i) j) j

def channel : Channel (I × Fin d) I d := ⟨Prod.fst,fun x => a.state x.1 x.2⟩

def memory : Wire (I × Fin d) := ⟨d,fun x => a.aux x.1 x.2⟩

lemma sum_state (i : I) :
    ∑ j, (a.state i j).mat = 1 := by
  rw [← a.rows i]
  ext x y
  simp [state,vecMulVec_apply,vec,Matrix.sum_apply,Matrix.mul_apply]

lemma sum_aux (i : I) :
    ∑ j, (a.aux i j).mat = 1 := by
  ext x y
  have h := congrFun (congrFun (a.rows i) y) x
  simpa [aux,vecMulVec_apply,vec,Matrix.sum_apply,Matrix.mul_apply,mul_comm,Matrix.one_apply,eq_comm] using h

lemma sum_pair (i : I) :
    ∑ j, (a.aux i j).mat ⊗ₖ (a.state i j).mat = Mub.plane (a.A i) := by
  ext x y
  simp only [Matrix.sum_apply,kroneckerMap_apply,aux,state,vecMulVec_apply,Pi.star_apply,
    vec,Mub.plane,Mub.cols,mul_apply,conjTranspose_apply,of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [star_mul']
  <;> ring

end Bases
open Lean in
run_cmd do
  for n in #[``entropy_wire, ``entropy_pair, ``mixed_bits, ``Bases.sum_state, ``Bases.sum_aux, ``Bases.sum_pair] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
end
