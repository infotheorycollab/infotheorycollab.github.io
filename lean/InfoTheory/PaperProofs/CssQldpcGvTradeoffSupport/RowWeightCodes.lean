import InfoTheory.Problems.QuantumLdpcRateDistance

/-!
# Binary CSS codes with a bound on the check weight only

`ExistsRowWeightCSSCode n k d w` is the notion of "binary CSS code of check weight at most `w`"
used by the converse theorems of the paper: every *row* of both check matrices has weight at
most `w`, and nothing is assumed about the columns, so a qubit may take part in arbitrarily many
checks. It is implied by `ExistsQLDPCCSSCode`, which also bounds the column weights.
-/

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.RowWeightCodes

open InfoTheory.Problems.QuantumLdpcRateDistance

/-- There is a binary CSS code on `n` qubits with logical dimension at least `k`, CSS distance at
least `d`, and all rows of `Hx` and `Hz` of weight at most `w`. There is no condition on the
columns. If the code has no nontrivial logical operator (distance `∞`), every `d` is allowed. -/
def ExistsRowWeightCSSCode (n k d w : ℕ) : Prop :=
  ∃ (mX mZ : ℕ)
    (Hx : Matrix (Fin mX) (Fin n) (ZMod 2))
    (Hz : Matrix (Fin mZ) (Fin n) (ZMod 2)),
    -- CSS commutativity: Hx · Hzᵀ = 0
    (∀ (i : Fin mX) (j : Fin mZ), ∑ t : Fin n, Hx i t * Hz j t = 0) ∧
    -- check (row) weights at most `w`
    (∀ i : Fin mX, binWeight (fun t : Fin n => Hx i t) ≤ w) ∧
    (∀ j : Fin mZ, binWeight (fun t : Fin n => Hz j t) ≤ w) ∧
    -- k ≤ n - rank(Hx) - rank(Hz)
    k + Module.finrank (ZMod 2) (rowSpace Hx) + Module.finrank (ZMod 2) (rowSpace Hz) ≤ n ∧
    -- Z-distance at least `d`
    (∀ v : Fin n → ZMod 2,
      (∀ i : Fin mX, ∑ t : Fin n, Hx i t * v t = 0) →
      v ∉ rowSpace Hz → d ≤ binWeight v) ∧
    -- X-distance at least `d`
    (∀ v : Fin n → ZMod 2,
      (∀ j : Fin mZ, ∑ t : Fin n, Hz j t * v t = 0) →
      v ∉ rowSpace Hx → d ≤ binWeight v)

/-- A code with bounded row *and* column weights is a code with bounded row weights. -/
theorem existsRowWeightCSSCode_of_existsQLDPCCSSCode {n k d w : ℕ}
    (h : ExistsQLDPCCSSCode n k d w) : ExistsRowWeightCSSCode n k d w := by
  obtain ⟨mX, mZ, Hx, Hz, hc, hxr, _, hzr, _, hk, hZ, hX⟩ := h
  exact ⟨mX, mZ, Hx, Hz, hc, hxr, hzr, hk, hZ, hX⟩

theorem ExistsRowWeightCSSCode.mono_weight {n k d w w' : ℕ}
    (h : ExistsRowWeightCSSCode n k d w) (hw : w ≤ w') : ExistsRowWeightCSSCode n k d w' := by
  obtain ⟨mX, mZ, Hx, Hz, hc, hxr, hzr, hk, hZ, hX⟩ := h
  exact ⟨mX, mZ, Hx, Hz, hc, fun i => (hxr i).trans hw, fun j => (hzr j).trans hw, hk, hZ, hX⟩

theorem ExistsRowWeightCSSCode.dim_le {n k d w : ℕ}
    (h : ExistsRowWeightCSSCode n k d w) : k ≤ n := by
  obtain ⟨mX, mZ, Hx, Hz, _, _, _, hk, _, _⟩ := h
  omega

end InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.RowWeightCodes
