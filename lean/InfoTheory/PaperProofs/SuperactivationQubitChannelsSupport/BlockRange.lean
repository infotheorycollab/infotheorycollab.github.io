import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockFaithful
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Matrix Set
open scoped Matrix Kronecker ComplexOrder ComplexConjugate
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
namespace Block
variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : ℕ}
variable {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
variable {R X B E : Type} [Fintype R] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq R] [DecidableEq X] [DecidableEq B] [DecidableEq E]

/-- Diagonalize and discard the zero eigenvalue columns. -/
theorem range_factor {A : Op I} (ha : A.PosSemidef) (hn : A ≠ 0) :
    ∃ (F : Type) (_ : Fintype F) (_ : DecidableEq F) (_ : Nonempty F)
      (V : Matrix I F ℂ) (T : Op F), Vᴴ*V = 1 ∧ T.PosDef ∧ A = V*T*Vᴴ := by
  classical
  let x := ha.isHermitian.eigenvalues
  let U : Op I := ha.isHermitian.eigenvectorUnitary
  let F := {i : I // 0 < x i}
  let V : Matrix I F ℂ := U.submatrix id Subtype.val
  let T : Op F := diagonal (fun i => (x i.val : ℂ))
  have hv : Vᴴ*V = 1 := by
    ext i j
    have hu : Uᴴ*U = 1 := eigenvectorUnitary_mul_left ha.isHermitian
    have h := congrArg (fun M : Op I => M i.val j.val) hu
    simpa [V,Matrix.mul_apply,Matrix.one_apply,Subtype.val_inj] using h
  have ht : T.PosDef := PosDef.diagonal (fun i => Complex.zero_lt_real.mpr i.property)
  have he : A = V*T*Vᴴ := by
    rw [spectral_decomp_mat ha.isHermitian]
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    simp only [mul_diagonal,conjTranspose_apply,T]
    let f (k : I) := U i k * (x k:ℂ) * star (U j k)
    change (∑ k, f k) = ∑ k : F, f k.val
    have hz : ∑ k : {k // ¬ 0 < x k}, f k.val = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hk : x k.val = 0 := le_antisymm (le_of_not_gt k.property)
        (ha.eigenvalues_nonneg _)
      simp [f,hk]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun k => 0 < x k) f,hz,add_zero]
  have hf : Nonempty F := by
    by_contra! hf
    apply hn
    rw [he]
    ext i j
    simp [Matrix.mul_apply]
  exact ⟨F,inferInstance,inferInstance,hf,V,T,hv,ht,he⟩

end Block
open Lean in
run_cmd do
  for n in #[``Block.range_factor] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
