import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.OneShot

/-!
# Published theorem used as an explicit hypothesis
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

namespace InfoTheory.PaperProofs.QubitLocc

/-- Partial transpose on the second factor. -/
def ptrans {A B : Type} (S : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q => S (p.1, q.2) (q.1, p.2)

/-- **Horodecki, Horodecki and Horodecki** (Phys. Lett. A 223 (1996) 1--8, Theorem 3; arXiv
quant-ph/9605038): for systems `2 × 2` and `2 × 3` a positive semidefinite operator with positive
semidefinite partial transpose is separable. The proposition is stated for the output alphabet `D`;
it is used only for `|D| ≤ 3`, where it is exactly the published theorem. (The published form is
for density operators; the zero operator is trivially separable and the rest follows by scaling.) -/
def PPTSuffices (D : Type) [Fintype D] [DecidableEq D] : Prop :=
  ∀ S : Matrix (Fin 2 × D) (Fin 2 × D) ℂ, S.PosSemidef → (ptrans S).PosSemidef → Separable S

/-- The hypothesis is satisfiable: it holds for a one-dimensional second factor. -/
theorem pptSuffices_unit : PPTSuffices Unit := by
  intro S hS _
  obtain ⟨ψ, hψ⟩ := exists_ensemble hS
  let e := Fintype.equivFin (Fin 2 × Unit)
  refine ⟨_, fun k a => ψ (e.symm k) a (), fun _ _ => 1, ?_⟩
  rw [hψ, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  ext p q; simp [proj, Matrix.vecMulVec_apply]

end InfoTheory.PaperProofs.QubitLocc
