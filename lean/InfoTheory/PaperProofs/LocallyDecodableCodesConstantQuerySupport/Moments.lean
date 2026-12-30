import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Indices

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

def divKL (A : Finset (Word k)) := Real.log ((2:ℝ)^k / A.card)

def signs (C : Code k n) (x : Word k) (j : Fin n) := bitSign (C x j)

lemma div_nonneg_prior {A : Finset (Word k)} (ha : A.Nonempty) : 0 ≤ divKL A := by
  apply Real.log_nonneg
  rw [one_le_div (Nat.cast_pos.mpr ha.card_pos : (0:ℝ) < A.card)]
  have h : A.card ≤ 2^k := by simpa [Word] using card_le_univ A
  exact_mod_cast h

def corr (A : Finset (Word k)) (Y : Word k → ℝ) (i : Fin k) : ℝ :=
  (∑ x ∈ A, bitSign (x i) * Y x) / (A.card : ℝ)

def badCoords (A : Finset (Word k)) (C : Code k n) (η : ℝ) (i : Fin k) :=
  univ.filter fun j : Fin n => η < |corr A (fun x => signs C x j) i|

def badIndices (A : Finset (Word k)) (C : Code k n) (η : ℝ) :=
  univ.filter fun i => ¬ (|corr A (fun _ => 1) i| ≤ η ∧
    ((badCoords A C η i).card : ℝ) < η * n)

open Lean in
run_cmd do
  for nm in #[``div_nonneg_prior] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
