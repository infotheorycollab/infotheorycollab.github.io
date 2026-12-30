import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Choi
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Entropy
import InfoTheory.Bridge.Mathlib
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {X A B : Type} [Fintype X] [Fintype A] [Fintype B] [DecidableEq X]

lemma IsState.conj {ρ : Op X} (hρ : IsState ρ)
    {V : Matrix A X ℂ} (h : Vᴴ * V = 1) : IsState (V * ρ * Vᴴ) := by
  refine ⟨hρ.1.mul_mul_conjTranspose_same V, ?_⟩
  rw [trace_mul_cycle,h, Matrix.one_mul,hρ.2]

lemma IsState.left {ρ : Op (A × B)} (hρ : IsState ρ) : IsState (trR ρ) := by
  refine ⟨?_,(trace_trR _).trans hρ.2⟩
  have h : trR ρ = ∑ b : B, ρ.submatrix (fun a => (a,b)) (fun a => (a,b)) := by
    ext i j
    simp [trR,Matrix.sum_apply]
  rw [h]
  exact posSemidef_sum _ fun _ _ => hρ.1.submatrix _

lemma IsState.right {ρ : Op (A × B)} (hρ : IsState ρ) : IsState (trL ρ) := by
  refine ⟨?_,(trace_trL _).trans hρ.2⟩
  have h : trL ρ = ∑ a : A, ρ.submatrix (fun b => (a,b)) (fun b => (a,b)) := by
    ext i j
    simp [trL,Matrix.sum_apply]
  rw [h]
  exact posSemidef_sum _ fun _ _ => hρ.1.submatrix _

lemma Chan.out_state (N : Chan X A B) {ρ : Op X} (hρ : IsState ρ) : IsState (N.out ρ) :=
  (hρ.conj N.iso).left

lemma Chan.env_state (N : Chan X A B) {ρ : Op X} (hρ : IsState ρ) : IsState (N.env ρ) :=
  (hρ.conj N.iso).right

def IsState.spectrum {ρ : Op X} (hρ : IsState ρ) : ProbDist X where
  pmf := hρ.1.isHermitian.eigenvalues
  nonneg := hρ.1.eigenvalues_nonneg
  sum_one := by
    have h := congrArg Complex.re hρ.1.isHermitian.trace_eq_sum_eigenvalues
    simpa [hρ.2] using h.symm

lemma S_eq {ρ : Op X} (hρ : IsState ρ) : S ρ = shannonEntropy hρ.spectrum := by
  rw [S,hρ.1.isHermitian.roots_charpoly_eq_eigenvalues,Multiset.map_map]
  change ∑ i, negPLogP (RCLike.ofReal (hρ.1.isHermitian.eigenvalues i) : ℂ).re = _
  simp [shannonEntropy,IsState.spectrum]

lemma S_nonneg {ρ : Op X} (hρ : IsState ρ) : 0 ≤ S ρ := by
  rw [S_eq hρ]
  exact Bridge.shannonEntropy_nonneg _

lemma S_le {ρ : Op X} (hρ : IsState ρ) : S ρ ≤ log2 (Fintype.card X) := by
  haveI : Nonempty X := by
    by_contra! h
    have := hρ.2
    simp [Matrix.trace] at this
  rw [S_eq hρ]
  exact Bridge.shannonEntropy_le_log2_card _


open Lean in
run_cmd do
  for n in #[``IsState.conj, ``IsState.left, ``IsState.right, ``Chan.out_state, ``Chan.env_state, ``IsState.spectrum, ``S_eq, ``S_nonneg, ``S_le] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
