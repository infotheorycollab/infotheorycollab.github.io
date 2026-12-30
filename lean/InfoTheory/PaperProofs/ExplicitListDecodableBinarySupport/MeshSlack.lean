import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.MeshPlan
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.OuterRisk

/-! A common rate-gap estimate for Hamming balls and nested inner lists. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
open Real Set

variable {b e R r p δ : ℝ} {q N M m : ℕ}

lemma slack_of_loss (B : Plan p b e r) (ℓ : Fin B.n → ℕ) (hd : 0 ≤ δ)
    (hM : log M ≤ R*m*N*log 2)
    (hm : 2*log 2+1 ≤ (r-R-δ)*m*log 2)
    (hℓ : ∀ j, (min (c (node B.w j.val)) e-b-δ)*m*log 2 ≤ log q-log (ℓ j))
    (hδ : δ ≤ r) (j : Fin B.n) :
    Outer.slack q N M (ℓ j) ⌈B.a j*N⌉₊ := by
  let d := min (c (node B.w j.val)) e-b
  have hp : B.a j*d = r := B.product j
  have ha := B.frac j
  have hd' : 0 ≤ d := nonneg_of_mul_nonneg_right ((hd.trans hδ).trans hp.ge) ha.1
  have hr : r ≤ d := hp.ge.trans (mul_le_of_le_one_left hd' ha.2)
  have hu : r-δ ≤ B.a j*(d-δ) := by
    rw [mul_sub,hp]
    linarith [mul_le_of_le_one_left hd ha.2]
  have hv : 0 ≤ (d-δ)*m*log 2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (hδ.trans hr)) (Nat.cast_nonneg _)) ln2.le
  unfold Outer.slack
  calc
    _ ≤ R*m*N*log 2+N*((r-R-δ)*m*log 2) :=
      add_le_add hM (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))
    _ = (r-δ)*(N*m*log 2) := by ring
    _ ≤ B.a j*(d-δ)*(N*m*log 2) := mul_le_mul_of_nonneg_right hu
      (mul_nonneg (by positivity) ln2.le)
    _ = B.a j*N*((d-δ)*m*log 2) := by ring
    _ ≤ _ := mul_le_mul (Nat.le_ceil _) (hℓ j) hv (Nat.cast_nonneg _)

open Lean in
run_cmd do
  for n in #[``slack_of_loss] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
end
