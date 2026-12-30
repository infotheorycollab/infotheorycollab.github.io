import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.DisjointSpectrum

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral
open Matrix Unitary
open scoped Classical Matrix
variable {D : Type} [Fintype D] [DecidableEq D]

lemma eigenvalue {S : Op D} (hs : S.IsHermitian) {c : ℝ}
    (he : S*S = (c:ℂ) • S) (i : D) :
    hs.eigenvalues i = 0 ∨ hs.eigenvalues i = c := by
  have e := congrArg (conjStarAlgAut ℂ _ (star hs.eigenvectorUnitary)) he
  rw [map_mul,map_smul,hs.conjStarAlgAut_star_eigenvectorUnitary] at e
  have hi := congrArg (fun M : Op D => (M i i).re) e
  simp [Matrix.diagonal_mul] at hi
  exact hi.symm

lemma projector {P : Op D} (hp : P.IsHermitian) (he : P*P=P) (c : ℝ) :
    negS ((c:ℂ) • P) = c * P.trace.re * Real.log c := by
  let S : Op D := (c:ℂ) • P
  have hs : S.IsHermitian := by simp [S,Matrix.IsHermitian,hp.eq]
  have hss : S*S = (c:ℂ) • S := by
    simp only [S,Matrix.smul_mul,Matrix.mul_smul,he]
  have ht : ∑ i, hs.eigenvalues i = c * P.trace.re := by
    have ht' := congrArg Complex.re hs.trace_eq_sum_eigenvalues
    simpa [S,Matrix.trace_smul] using ht'.symm
  rw [negS_eq hs,← ht,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rcases eigenvalue hs hss i with h|h <;> simp [h]

lemma orthogonal_sum {I : Type} (P : I → Op D) (s : Finset I)
    (h : ∀ i j, i ≠ j → P i * P j = 0) :
    negS (∑ i ∈ s, P i) = ∑ i ∈ s, negS (P i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,negS,charpoly_zero,Polynomial.roots_X_pow]
    exact zero_map _ (by simp [entropyTerm]) _
  | @insert i s hi ih =>
    have hz : P i * (∑ j ∈ s, P j) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => h _ _ (by rintro rfl; exact hi hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,negS_add hz,ih]

open Lean in
run_cmd do
  for n in #[``eigenvalue, ``projector, ``orthogonal_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral
end
