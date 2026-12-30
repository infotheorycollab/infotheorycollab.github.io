import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.Basic

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

/-! ## Proposition 3: 5-Register Swap Channel Obstruction (eqs. (41)–(42)) -/

section Prop3SwapObstruction

/-- Bit-lengths of the five independent uniform registers `(A, B, C, D, E)` in Proposition 3:
    `|A| = 10, |B| = 10, |C| = 1, |D| = 2, |E| = 2`. -/
def swapRegBits : Fin 5 → ℕ
  | ⟨0, _⟩ => 10  -- A_1
  | ⟨1, _⟩ => 10  -- B_1
  | ⟨2, _⟩ => 1   -- C_1
  | ⟨3, _⟩ => 2   -- D_1
  | ⟨4, _⟩ => 2   -- E_1

/-- Entropy (in bits) of a subset `S ⊆ {A_1, B_1, C_1, D_1, E_1}` of independent uniform registers. -/
def regEntropy (S : Finset (Fin 5)) : ℕ := ∑ r ∈ S, swapRegBits r

/-- Conditional entropy `H(S | U) = H(S \ U)` (in bits) for subsets of independent registers. -/
def condRegEntropy (S U : Finset (Fin 5)) : ℕ := regEntropy (S \ U)

/-- Registers contained in each channel output at coordinates 1 and 2 under the swap coupling
    `(A_2, B_2, C_2, D_2, E_2) = (B_1, A_1, C_1, E_1, D_1)`. -/
def regY1_1 : Finset (Fin 5) := {0, 2, 3}   -- {A_1, C_1, D_1}
def regY2_1 : Finset (Fin 5) := {2, 3}      -- {C_1, D_1}
def regZ_1  : Finset (Fin 5) := {1, 4}      -- {B_1, E_1}
def regY1_2 : Finset (Fin 5) := {1, 2, 4}   -- {B_1, C_1, E_1}
def regY2_2 : Finset (Fin 5) := {2, 4}      -- {C_1, E_1}
def regZ_2  : Finset (Fin 5) := {0, 3}      -- {A_1, D_1}

/-- Conditional `g`-value (in `ℤ` bits) at coordinate 1 given register subset `U_1`:
    `E[g(P_{X_1 | U_1})] = H(Y_{1,1} | U_1) + H(Z_1 | U_1) - 2 H(Y_{2,1} | U_1)`. -/
def swapG1 (U1 : Finset (Fin 5)) : ℤ :=
  (condRegEntropy regY1_1 U1 : ℤ) + (condRegEntropy regZ_1 U1 : ℤ) - 2 * (condRegEntropy regY2_1 U1 : ℤ)

/-- Conditional `g`-value (in `ℤ` bits) at coordinate 2 given register subset `U_2`. -/
def swapG2 (U2 : Finset (Fin 5)) : ℤ :=
  (condRegEntropy regY1_2 U2 : ℤ) + (condRegEntropy regZ_2 U2 : ℤ) - 2 * (condRegEntropy regY2_2 U2 : ℤ)

/-- The 8 subsets of `{Y_{1,2}, Y_{2,2}, Z_2}` (encoded as `Fin 3 → Bool`) mapped to their register union. -/
def crossSubset1 (mask : Fin 3 → Bool) : Finset (Fin 5) :=
  (if mask 0 then regY1_2 else ∅) ∪ (if mask 1 then regY2_2 else ∅) ∪ (if mask 2 then regZ_2 else ∅)

/-- The 8 subsets of `{Y_{1,1}, Y_{2,1}, Z_1}` mapped to their register union. -/
def crossSubset2 (mask : Fin 3 → Bool) : Finset (Fin 5) :=
  (if mask 0 then regY1_1 else ∅) ∪ (if mask 1 then regY2_1 else ∅) ∪ (if mask 2 then regZ_1 else ∅)

/-- **Proposition 3 (Obstruction to Cross-Coordinate Output Auxiliaries, eqs. (41)–(42)):**
    1. `g^{(2)}(P_{X_1, X_2}) = H(Y_1^2) + H(Z^2) - 2 H(Y_2^2) = 39` bits.
    2. For every pair of cross-coordinate output subsets `(U_1, U_2)`,
       `E[g(P_{X_1 | U_1})] + E[g(P_{X_2 | U_2})] ≤ 38 < 39`,
       and `≤ 36` whenever both `U_1` and `U_2` are nonempty.
    3. Self-conditioning on `(Y_{2,1}, Y_{2,2})` achieves `22 + 22 = 44 > 39`. -/
theorem prop3_swap_obstruction :
    ((regEntropy (regY1_1 ∪ regY1_2) : ℤ) + (regEntropy (regZ_1 ∪ regZ_2) : ℤ) -
      2 * (regEntropy (regY2_1 ∪ regY2_2) : ℤ) = 39) ∧
    (∀ m1 m2 : Fin 3 → Bool,
      swapG1 (crossSubset1 m1) + swapG2 (crossSubset2 m2) ≤ 38) ∧
    (∀ m1 m2 : Fin 3 → Bool,
      (∃ i, m1 i = true) → (∃ j, m2 j = true) →
      swapG1 (crossSubset1 m1) + swapG2 (crossSubset2 m2) ≤ 36) ∧
    (swapG1 regY2_1 + swapG2 regY2_2 = 44) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end Prop3SwapObstruction

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
