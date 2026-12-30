import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Action
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Projector

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
open Set Matrix Spectral
open scoped Classical Matrix Kronecker ComplexOrder
variable {X Y L : Type} {d : ℕ} (N : Channel X Y d)

def inputs (xs : List (Input L X)) (l : L) : Fin xs.length → X := fun i => xs.get i l

lemma product_coordinates (xs : List (Input L X)) :
    ∃ e : (Fin xs.length → Fin d) ≃ Fin (block (second N) xs).dim,
      ∀ l i j, ((block (second N) xs).atLabel l).mat (e i) (e j) =
        word (N:=N) (inputs xs l) i j := by
  induction xs with
  | nil =>
    let e : (Fin 0 → Fin d) ≃ Unit := Equiv.ofUnique _ _
    refine ⟨e.trans (Fintype.equivFin Unit),?_⟩
    intro l i j
    change (pureLabel (Fintype.equivFin Unit ())).mat
        (Fintype.equivFin Unit (e i)) (Fintype.equivFin Unit (e j)) = _
    have hi : e i = () := Subsingleton.elim _ _
    rw [hi]
    simp [pureLabel,word]
    erw [Matrix.diagonal_apply_eq]
    all_goals exact if_pos rfl
  | cons x xs ih =>
    obtain ⟨e,he⟩ := ih
    let f : (Fin (xs.length+1) → Fin d) ≃ Fin d × (Fin xs.length → Fin d) :=
      (Fin.consEquiv (fun _ => Fin d)).symm
    refine ⟨(f.trans (Equiv.prodCongr (Equiv.refl _) e)).trans finProdFinEquiv,?_⟩
    intro l i j
    change ((block (second N) (x::xs)).atLabel l).mat
      (finProdFinEquiv (i 0,e (fun k => i k.succ)))
      (finProdFinEquiv (j 0,e (fun k => j k.succ))) = _
    simp only [block,Wire.pair,tensor,Matrix.submatrix_apply,Equiv.trans_apply,
      Equiv.symm_apply_apply,Matrix.kroneckerMap_apply,Equiv.prodCongr_apply,Equiv.refl_apply,he]
    change _ =
      ∏ k : Fin (xs.length+1), (N.state ((x::xs).get k l)).mat (i k) (j k)
    rw [Fin.prod_univ_succ]
    rfl

variable [Fintype L]
def average {D : Type} (p : ProbDist L) (M : L → Op D) := ∑ l, (p.pmf l : ℂ) • M l

def bits {D : Type} [Fintype D] [DecidableEq D] (A : Op D) := -negS A / Real.log 2

lemma bits_eq {n : ℕ} {A : Op (Fin n)} (h : A.PosSemidef) : bits A = matEntropy A := by
  unfold bits matEntropy
  rw [dif_pos h.isHermitian,negS_eq h.isHermitian,← Finset.sum_neg_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold negPLogP
  rcases (h.eigenvalues_nonneg i).eq_or_lt with hi|hi
  · simp [← hi]
  rw [if_neg (not_le_of_gt hi),InfoTheory.log2]
  ring

lemma block_entropy (xs : List (Input L X)) (p : ProbDist L) :
    S p (block (second N) xs) =
      bits (average p (fun l => word (N:=N) (inputs xs l))) := by
  obtain ⟨e,he⟩ := product_coordinates N xs
  let M := block (second N) xs
  let A := average p (fun l => (M.atLabel l).mat)
  have hp : A.PosSemidef := posSemidef_sum _ fun i _ =>
    (M.atLabel i).posSemidef.smul (Complex.zero_le_real.mpr (p.nonneg _))
  have eq : Matrix.reindex e.symm e.symm A =
      average p (fun l => word (N:=N) (inputs xs l)) := by
    ext i j
    change A (e i) (e j) = _
    simp [A,average,M,Matrix.sum_apply,he]
  change matEntropy A = _
  rw [← bits_eq hp,← eq]
  simp only [bits,negS,Matrix.charpoly_reindex]

open Lean in
run_cmd do
  for n in #[``product_coordinates, ``bits_eq, ``block_entropy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
end
