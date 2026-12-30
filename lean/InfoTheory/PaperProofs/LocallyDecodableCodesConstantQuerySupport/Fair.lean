import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Slices
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Noise

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

def Quiet (A : Finset (Word k)) (C : Code k n) (i : Fin k)
    (J : Finset (Fin n)) (t : ℕ) (η : ℝ) :=
  ∀ U : Finset (Fin n), Disjoint U J → U.card ≤ t →
    |corr A (fun x => monoSign U (C x)) i| ≤ η

variable {t : ℕ} {η : ℝ} {A : Finset (Word k)} {C : Code k n} {i : Fin k} {J : Finset (Fin n)}

lemma Quiet.bias (h : Quiet A C i J t η) : |corr A (fun _ => 1) i| ≤ η := by
  simpa [monoSign] using h ∅ (by simp) (by simp)

lemma Quiet.small (h : Quiet A C i J t η) (H : Balanced A i) :
    Small t η (conditional H C false) (conditional H C true) J := by
  intro U hd hu
  let f := monoSign U
  let p := (conditional H C false).avg f
  let m := (conditional H C true).avg f
  have hb : |(p+m)/2| ≤ 1 := (midpoint (conditional H C false) (conditional H C true)).bound
    (f := f) (fun x => (abs_monoSign U x).le)
  have hs : |corr A (fun _ => 1) i * ((p+m)/2)| ≤ η := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans h.bias
  have he : corr A (fun x => f (C x)) i = (p-m)/2 + corr A (fun _ => 1) i * ((p+m)/2) :=
    fair_bias H C f
  have h' : |corr A (fun x => f (C x)) i| ≤ η := h U hd hu
  change |(p-m)/2| ≤ 2*η
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hs, abs_le.mp h']

lemma Small.symm {P Q : Law (Word n)} (h : Small t η P Q J) : Small t η Q P J := by
  intro U hd hu
  have he := h U hd hu
  simp only [LinearTest.diff,abs_div] at *
  rw [abs_sub_comm]
  exact he

lemma Small.one {P Q : Law (Word n)} (h : Small t η P Q J) (ht : 1 ≤ t)
    {j : Fin n} (hj : j ∉ J) : |(level P j-level Q j)/2| ≤ 2*η := by
  have he := h {j} (by simpa using hj) (by simpa using ht)
  have eq : monoSign {j} = coord j := by funext x; simp [monoSign,coord]
  rw [eq] at he
  exact he

open Lean in
run_cmd do
  for nm in #[``Quiet.bias, ``Quiet.small, ``Small.symm, ``Small.one] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
