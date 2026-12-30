import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Basic

/-!
# Cited inputs

The only published result taken as a hypothesis by the paper's Lean development.

* `LowRadiusNormal`: every binary linear code with covering radius `R ≤ 3` (and no identically
  zero coordinate) is normal.  Published statement: G. J. M. van Wee, "More binary covering codes
  are normal," IEEE Trans. Inf. Theory 36(6):1466–1470, 1990, Theorem 3: "Every binary linear
  code C with CR(C) ≤ 3 is normal" (normality as here: some coordinate has norm `≤ 2R + 1`;
  van Wee uses `d(x, ∅) = n`, which never matters for full-support codes).  Its proof is
  completed by X.-D. Hou, "Some results on the norm of codes," IEEE Trans. Inf. Theory
  36(3):683–685, 1990 (`N(C) ≤ 3R - 2` for binary linear codes with `R ≥ 3`, as recorded by
  van Wee); the case `R ≤ 2` is due to G. D. Cohen, A. C. Lobstein, N. J. A. Sloane, IEEE Trans.
  Inf. Theory 32(5):680–694, 1986.  The Lean statement adds full support and `0 < n`, so it is
  no stronger than the published theorem.  It is used only for the two "in particular"
  corollaries of Theorem 4(c).

`lowRadiusNormal_le_one` proves the `R ≤ 1` instance (Graham–Sloane 1985), showing the
hypothesis is satisfiable and of the right shape.
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes

/-- **Cited (van Wee 1990, Thm. 3; CLS86, Hou90).**  Full-support binary linear codes with
`R ≤ 3` are normal. -/
def LowRadiusNormal : Prop :=
  ∀ (n : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2)), 0 < n → (∀ i, ∃ c ∈ C, c i ≠ 0) →
    coveringRadius C ≤ 3 → IsNormal C

/-- The `R ≤ 1` instance of `LowRadiusNormal`, proved. -/
theorem lowRadiusNormal_le_one (n : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hn : 0 < n)
    (hC : ∀ i, ∃ c ∈ C, c i ≠ 0) (hR : coveringRadius C ≤ 1) : IsNormal C :=
  isNormal_of_coveringRadius_le_one hn hC hR

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
