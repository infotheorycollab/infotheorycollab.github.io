import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.SilentOutput
import Mathlib.Logic.Equiv.Fin.Basic

/-! Proposition 1(2). Group the transcript by speaker before applying the affine ratio
identity. The two inputs are fixed across rounds, even in the split experiment. -/

namespace InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers

variable {n K c c₁ c₂ : ℕ}

private def stackRows (M : Fin K → Matrix (Fin c) (Fin n) (ZMod 2)) :
    Matrix (Fin (K * c)) (Fin n) (ZMod 2) :=
  Matrix.of fun i => M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

private theorem rowSpace_stackRows (M : Fin K → Matrix (Fin c) (Fin n) (ZMod 2)) :
    rowSpace (stackRows M) = ⨆ j, rowSpace (M j) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (le_iSup (fun j => rowSpace (M j)) (finProdFinEquiv.symm i).1)
      (Submodule.subset_span ⟨(finProdFinEquiv.symm i).2, rfl⟩)
  · apply iSup_le
    intro j
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    refine ⟨finProdFinEquiv (j, i), ?_⟩
    change M (finProdFinEquiv.symm (finProdFinEquiv (j, i))).1
      (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2 = M j i
    rw [Equiv.symm_apply_apply]

private def bySpeaker (K c₁ c₂ : ℕ) :
    (Fin K → Fin (c₁ + c₂) → Bool) ≃ (Fin (K * c₁ + K * c₂) → Bool) where
  toFun t := Fin.append
    (fun i : Fin (K * c₁) => t (finProdFinEquiv.symm i).1
      (Fin.castAdd c₂ (finProdFinEquiv.symm i).2))
    (fun i : Fin (K * c₂) => t (finProdFinEquiv.symm i).1
      (Fin.natAdd c₁ (finProdFinEquiv.symm i).2))
  invFun s j := Fin.append
    (fun i => s (Fin.castAdd (K * c₂) (finProdFinEquiv (j, i))))
    (fun i => s (Fin.natAdd (K * c₁) (finProdFinEquiv (j, i))))
  left_inv t := by
    funext j i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Equiv.symm_apply_apply]
  right_inv s := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Prod.mk.eta, Equiv.apply_symm_apply]

private theorem regroup {Z S T : Type} [Fintype Z] [Fintype S] [Fintype T]
    (D : ProbDist Z) (f : Z → Z → S) (g : Z → Z → T)
    (e : S ≃ T) (h : ∀ u v, e (f u v) = g u v) :
    secondMoment (sharedRun D f) (splitRun D f) =
      secondMoment (sharedRun D g) (splitRun D g) := by
  classical
  unfold secondMoment
  rw [← Equiv.sum_comp e]
  unfold sharedRun splitRun ProbDist.map
  simp only [← h, Equiv.apply_eq_iff_eq]

/-- The product identity for actual transcripts of simultaneous affine protocols.
Only the combined row spaces at the specified inputs and seeds must be independent. -/
theorem simBinaryLinear_direct_sum (R : Type) [Fintype R] (probR : ProbDist R)
    (M₁ : (Fin n → Bool) → R → Matrix (Fin c₁) (Fin n) (ZMod 2))
    (M₂ : (Fin n → Bool) → R → Matrix (Fin c₂) (Fin n) (ZMod 2))
    (α₁ : (Fin n → Bool) → R → (Fin c₁ → ZMod 2))
    (α₂ : (Fin n → Bool) → R → (Fin c₂ → ZMod 2))
    (decideFn : (Fin n → Bool) → (Fin n → Bool) → R → (Fin (c₁ + c₂) → Bool) → Bool)
    (x y : Fin n → Bool) (rVec : Fin K → R)
    (hdirect : iSupIndep (fun j => rowSpace (M₂ x (rVec j)) ⊔ rowSpace (M₁ y (rVec j)))) :
    let prot := simBinaryLinearProtocol R probR M₁ M₂ α₁ α₂ decideFn
    secondMoment (repeatCoupledLaw prot x y rVec) (repeatDecoupledLaw prot x y rVec) =
      ∏ j, secondMoment (coupledLaw prot x y (rVec j)) (decoupledLaw prot x y (rVec j)) := by
  dsimp only
  let A := fun y' (_ : Unit) => stackRows fun j => M₁ y' (rVec j)
  let B := fun x' (_ : Unit) => stackRows fun j => M₂ x' (rVec j)
  let a := fun y' (_ : Unit) (i : Fin (K * c₁)) =>
    α₁ y' (rVec (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  let b := fun x' (_ : Unit) (i : Fin (K * c₂)) =>
    α₂ x' (rVec (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  let stacked := simBinaryLinearProtocol Unit ProbDist.uniform A B a b (fun _ _ _ _ => false)
  trans secondMoment (coupledLaw stacked x y ()) (decoupledLaw stacked x y ())
  · apply regroup _ _ _ (bySpeaker K c₁ c₂)
    intro u v
    dsimp only [stacked, simBinaryLinearProtocol]
    simp_rw [NOFDetTree.ofSimultaneous_runSplit]
    funext i
    refine Fin.addCases (fun p => ?_) (fun q => ?_) i <;>
      simp only [bySpeaker, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right] <;> rfl
  · unfold stacked
    rw [simBinaryLinear_exact_ratio]
    dsimp only [A, B]
    rw [rowSpace_stackRows, rowSpace_stackRows, amplification_barrier_linear_direct_sum _ _ hdirect]
    exact Finset.prod_congr rfl fun j _ =>
      (simBinaryLinear_exact_ratio R probR M₁ M₂ α₁ α₂ decideFn x y (rVec j)).symm

end InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers
