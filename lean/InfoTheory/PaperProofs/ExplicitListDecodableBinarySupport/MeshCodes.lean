import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.MeshBudget

/-! The two random outer choices on one mesh, at the same message count. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
open Real Set Pass Outer

variable {p δ : ℝ} {J m k w N : ℕ}
variable {D : Piece p} (h : Ready D δ J m k w N)

def Piece.Good (D : Piece p) (δ : ℝ) (J m k N : ℕ)
    {A C : Type} [Fintype C] (X : C → Fin N → A) (L : ℕ) :=
  Function.Injective X ∧ ∀ i, admissible X (D.cap m k J δ i) (D.g N i) L

include h

lemma Ready.linear (F : Type) [Field F] [Fintype F] (hF : Fintype.card F = 2^w) :
    ∃ X : Messages F D.rate N →ₗ[F] (Fin N → F),
      D.Good δ J m k N X ((2^w)^(2^w-1)) := by
  have hC : Fintype.card (Messages F D.rate N) = D.total w N := by
    change Fintype.card (Fin ⌊D.rate*N⌋₊ → F) = _
    rw [Fintype.card_fun,Fintype.card_fin,hF,Piece.total]
  have hM : 0 < D.total w N := by unfold Piece.total;positivity
  obtain ⟨X,hX,_,ha⟩ := linear_outer F (Messages F D.rate N) (Fin N) ⌊D.rate/3*N⌋₊
    (D.cap m k J δ) (D.g N) (fun _ => by unfold Piece.cap;positivity)
    (fun i => by rw [hF,hC,Fintype.card_fin];exact h.slack hM (by omega) i)
    (by rw [hF,hC,Fintype.card_fin,Fintype.card_fin];exact h.large.failure)
  rw [hF] at ha
  exact ⟨X,hX,ha⟩

lemma Ready.nonlinear (A : Type) [AddCommGroup A] [Fintype A] (hA : Fintype.card A = 2^w) :
    ∃ X : Fin (D.total w N) → Fin N → A, D.Good δ J m k N X (2^w-1) := by
  have hM : 0 < 2*D.total w N := by unfold Piece.total;positivity
  let : Nonempty (Fin (2*D.total w N)) := ⟨⟨0,hM⟩⟩
  obtain ⟨X,hX,ha⟩ := nonlinear_outer A (Fin (D.total w N)) (Fin (2*D.total w N)) (Fin N)
    (D.cap m k J δ) (D.g N) (by simp) (fun _ => by unfold Piece.cap;positivity)
    (fun i => by rw [hA,Fintype.card_fin,Fintype.card_fin];exact h.slack hM le_rfl i)
    (by rw [hA,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin];exact h.nonlin)
  rw [hA] at ha
  exact ⟨X,hX,ha⟩

open Lean in
run_cmd do
  for n in #[``Piece.Good, ``Ready.linear, ``Ready.nonlinear] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
end
