import Mathlib.Analysis.Matrix.Order
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.DisjointSpectrum

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral
open Matrix Unitary
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {U D : Type} [Fintype U] [Fintype D] [DecidableEq D]

/-- Diagonal entries in a unitary basis. -/
def readout (V : unitary (Op D)) (A : Op D) (i : D) : ℝ :=
  ((star V.val * A * V.val) i i).re

lemma readout_nn (V : unitary (Op D)) {A : Op D} (ha : A.PosSemidef) (i : D) :
    0 ≤ readout V A i :=
  (Complex.nonneg_iff.mp ((ha.conjTranspose_mul_mul_same V.val).diag_nonneg (i:=i))).1

lemma readout_sum (V : unitary (Op D)) (A : Op D) :
    ∑ i, readout V A i = A.trace.re := by
  have e : (star V.val*A*V.val).trace = A.trace := by
    rw [trace_mul_cycle,V.property.2,Matrix.one_mul]
  rw [← e]
  simp [Matrix.trace,readout,Matrix.diag]

def transition (V : unitary (Op D)) (i j : D) := Complex.normSq (V.val i j)

lemma transition_row (V : unitary (Op D)) (i : D) : ∑ j, transition V i j = 1 := by
  have h := congrArg (fun A : Op D => (A i i).re) (Unitary.coe_mul_star_self V)
  simpa [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Complex.mul_conj,transition] using h

lemma transition_col (V : unitary (Op D)) (j : D) : ∑ i, transition V i j = 1 := by
  have h := congrArg (fun A : Op D => (A j j).re) (Unitary.coe_star_mul_self V)
  simpa [Matrix.mul_apply,Matrix.star_eq_conjTranspose,mul_comm,Complex.mul_conj,transition] using h

lemma spectral_readout {A : Op D} (ha : A.IsHermitian) :
    readout ha.eigenvectorUnitary A = ha.eigenvalues := by
  have h := ha.conjStarAlgAut_star_eigenvectorUnitary
  rw [conjStarAlgAut_star_apply] at h
  funext i
  simp [readout,h]

lemma transition_eq {A : Op D} (ha : A.IsHermitian) (V : unitary (Op D)) (i : D) :
    readout V A i = ∑ j, transition (star V * ha.eigenvectorUnitary) i j * ha.eigenvalues j := by
  let W := star V * ha.eigenvectorUnitary
  let R : Op D := diagonal (RCLike.ofReal ∘ ha.eigenvalues)
  have he : star V.val * A * V.val = W.val * R * star W.val := by
    conv_lhs => rw [ha.spectral_theorem,conjStarAlgAut_apply]
    simp [R,W,Matrix.mul_assoc]
  rw [readout,he,Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  have hx (a b : ℂ) : a*b*star a = ↑(Complex.normSq a)*b := by
    rw [mul_right_comm,Complex.star_def,Complex.mul_conj]
  change (W.val i j * RCLike.ofReal (ha.eigenvalues j) * star (W.val i j)).re = _
  rw [hx]
  simp [transition,W]

structure Ensemble (U D : Type) [Fintype D] where
  A : U → Op D
  psd : ∀ u, (A u).PosSemidef
  unit : ∀ u, (A u).trace = 1

namespace Ensemble
variable (E : Ensemble U D)

def state (p : U → ℝ) : Op D := ∑ u, (p u : ℂ) • E.A u

lemma ps {p : U → ℝ} (h : ∀ u, 0 ≤ p u) : (E.state p).PosSemidef :=
  posSemidef_sum _ fun u _ => (E.psd u).smul (Complex.zero_le_real.mpr (h u))

lemma hermitian (p : U → ℝ) : (E.state p).IsHermitian := by
  unfold state Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun u _ => by simp [(E.psd u).isHermitian.eq]

def profile (V : unitary (Op D)) (u : U) := readout V (E.A u)
def chosen (p : U → ℝ) := (E.hermitian p).eigenvectorUnitary

lemma profile_sum (V : unitary (Op D)) (u : U) : ∑ i, E.profile V u i = 1 := by
  simp [profile,readout_sum,E.unit]

lemma profile_mix (V : unitary (Op D)) (p : U → ℝ) (i : D) :
    ∑ u, p u * E.profile V u i = readout V (E.state p) i := by
  simp [profile,readout,state,Finset.mul_sum,Finset.sum_mul,Matrix.sum_apply]

end Ensemble

open Lean in
run_cmd do
  for n in #[``readout_nn, ``readout_sum, ``transition_row, ``transition_col, ``spectral_readout,
      ``transition_eq, ``Ensemble.ps, ``Ensemble.hermitian, ``Ensemble.profile_sum, ``Ensemble.profile_mix] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral
end
