import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.OrbitGram

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open scoped Classical
namespace Orbit
variable {I : Type}

def Signed.perm (a : Signed I) : Equiv.Perm (Word I) where
  toFun := a.apply
  invFun := (a⁻¹).apply
  left_inv u := by rw [← Signed.product,inv_mul_cancel,Signed.unit]
  right_inv u := by rw [← Signed.product,mul_inv_cancel,Signed.unit]

variable [Fintype I]

def weighted (g : Assignment I) (p : Word I → ℝ) : Matrix (Word I) (Word I) ℝ :=
  Matrix.of fun u v => Real.sqrt (p u) * gram g u v * Real.sqrt (p v)

lemma relabeled (a : Lift I) (g : Assignment I) (p : Word I → ℝ) :
    Matrix.reindex a.base.perm.symm a.base.perm.symm
      (weighted (act a g) (p ∘ a.base.perm.symm)) =
    Matrix.diagonal (sign a g) * weighted g p * Matrix.diagonal (sign a g) := by
  ext u v
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  change Real.sqrt (p (a.base.perm.symm (a.base.perm u))) *
    gram (act a g) (a.base.apply u) (a.base.apply v) *
    Real.sqrt (p (a.base.perm.symm (a.base.perm v))) =
    sign a g u * (Real.sqrt (p u) * gram g u v * Real.sqrt (p v)) * sign a g v
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,gram_act]
  ring

theorem spectrum (a : Lift I) (g : Assignment I) (p : Word I → ℝ) :
    (weighted (act a g) (p ∘ a.base.perm.symm)).charpoly = (weighted g p).charpoly := by
  have hd : Matrix.diagonal (sign a g) * Matrix.diagonal (sign a g) = 1 := by
    ext u v
    rw [Matrix.diagonal_mul]
    by_cases he : u=v
    · subst v
      simpa [pow_two] using sign_sq a g u
    simp [Matrix.diagonal_apply_ne _ he, Matrix.one_apply_ne he]
  rw [← Matrix.charpoly_reindex a.base.perm.symm,relabeled,Matrix.charpoly_mul_comm,
      ← Matrix.mul_assoc,hd,Matrix.one_mul]

def term (x : ℝ) := x * Real.log x / Real.log 2

/-- The nonzero eigenvalues of a pure-state mixture are precisely those of
its weighted Gram matrix, counting multiplicity. A zero root contributes zero. -/
def objective (g : Assignment I) (p : Word I → ℝ) :=
  (((weighted g p).charpoly.roots.map term).sum) - ∑ i, term (p i)

def values (g : Assignment I) := {r | ∃ p : Word I → ℝ, (∀ u, 0 ≤ p u) ∧
  (∑ u, p u) = 1 ∧ objective g p = r}

theorem preserved (a : Lift I) (g : Assignment I) : values g ⊆ values (act a g) := by
  rintro _ ⟨p,hp,hs,rfl⟩
  refine ⟨p ∘ a.base.perm.symm,fun _ => hp _,?_,?_⟩
  · exact (Equiv.sum_comp a.base.perm.symm p).trans hs
  unfold objective
  rw [spectrum]
  exact congrArg (fun x => ((weighted g p).charpoly.roots.map term).sum - x) (Equiv.sum_comp a.base.perm.symm (fun i => term (p i)))

theorem invariant (a : Lift I) (g : Assignment I) :
    sSup (values (act a g)) = sSup (values g) := by
  apply congrArg sSup
  refine Set.Subset.antisymm ?_ (preserved a g)
  have h := preserved a⁻¹ (act a g)
  rw [← act_product,inv_mul_cancel] at h
  have e : act 1 g = g := by
    change flip (fun _ _ => false) (relabel 1 g) = g
    rw [relabel_one]
    funext u i
    simp [flip]
  rwa [e] at h

end Orbit

open Lean in
run_cmd do
  for n in #[``Orbit.spectrum, ``Orbit.preserved, ``Orbit.invariant] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
