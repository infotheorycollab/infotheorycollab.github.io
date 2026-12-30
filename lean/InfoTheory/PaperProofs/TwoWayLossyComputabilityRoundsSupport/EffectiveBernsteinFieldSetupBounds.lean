import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldSetup
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTimePolynomial

/-! # Symbolic width and time certificates for field bank initialization -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank

open BernsteinTiming (Poly)

variable {k l : ℕ} {R : Type}

private def validationLength (L : BernsteinRowContinuation.Layout k l R) : ℕ :=
  max (BernsteinRowValidity.code (L.validation none)).length
    (max (BernsteinRowValidity.code (L.validation (some .left))).length
      (BernsteinRowValidity.code (L.validation (some .right))).length)

/-- An extra column width allowance for the row decoder, the digit
checks in any branch, and the following output initialization. -/
def columnEnvelopeSteps (L : BernsteinRowContinuation.Layout k l R) : ℕ :=
  validationLength L + 6

private theorem fixedHeight_mono {a b B : ℕ} (h : a ≤ b) : listHeight a B ≤ listHeight b B :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

private theorem checkHeight_le {L : BernsteinRowValidity.Layout R} {m K : ℕ}
    (h : (BernsteinRowValidity.code L).length ≤ m) :
    BernsteinRowValidity.validationHeight L K ≤ listHeight (m + 2) K := by
  have ht := fixedHeight_mono (B := K) h
  have pos : 1 ≤ listHeight m K := Nat.mul_pos (by simp) (by omega)
  calc
    _ = 2 * (listHeight (BernsteinRowValidity.code L).length K + 1) := rfl
    _ ≤ 2 * (listHeight m K + 1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right ht 1)
    _ ≤ 4 * listHeight m K := by omega
    _ = _ := by simp [listHeight, pow_add]; ring

theorem rowInitializer_le_columnWidth (L : BernsteinRowContinuation.Layout k l R) (B : ℕ) :
    listHeight 1 (BernsteinRowContinuation.continuationHeight L (unrankWidth B)) ≤
      columnWidth (columnEnvelopeSteps L) B := by
  let m := validationLength L
  let K := unrankWidth B
  let cap := listHeight (m + 2) K
  have h₀ : (BernsteinRowValidity.code (L.validation none)).length ≤ m := le_max_left _ _
  have h₁ : (BernsteinRowValidity.code (L.validation (some .left))).length ≤ m :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : (BernsteinRowValidity.code (L.validation (some .right))).length ≤ m :=
    (le_max_right _ _).trans (le_max_right _ _)
  have he : listHeight 1 K ≤ cap := fixedHeight_mono (by omega)
  have hPos : 1 ≤ cap := Nat.mul_pos (by simp) (by omega)
  have h : BernsteinRowContinuation.continuationHeight L K ≤ 4 * cap := by
    unfold BernsteinRowContinuation.continuationHeight
    have hc₀ := checkHeight_le (K := K) h₀
    have hc₁ := checkHeight_le (K := K) h₁
    have hc₂ := checkHeight_le (K := K) h₂
    change _ ≤ 4 * listHeight (m + 2) K
    change listHeight 1 K ≤ listHeight (m + 2) K at he
    omega
  change listHeight 1 (BernsteinRowContinuation.continuationHeight L K) ≤ listHeight (m + 6) K
  calc
    _ = 2 * (BernsteinRowContinuation.continuationHeight L K + 1) := rfl
    _ ≤ 16 * cap := by omega
    _ = _ := by
      simp [cap, listHeight, show m + 6 = m + 2 + 4 by omega, pow_add]
      ring

theorem dispatchInputWidth_le_columnWidth (steps B : ℕ) :
    dispatchInputWidth B ≤ columnWidth steps B := by
  unfold columnWidth unrankWidth rowWidth BernsteinRowContinuation.routeHeight
    BernsteinRowRegisters.setupHeight BernsteinRowRegisters.finishHeight
  exact (le_listHeight _ _).trans ((le_listHeight _ _).trans ((le_listHeight _ _).trans
    ((le_listHeight _ _).trans ((le_listHeight _ _).trans ((le_listHeight _ _).trans (le_listHeight _ _))))))

private noncomputable def heightPoly (steps : ℕ) (B : Poly) : Poly :=
  MvPolynomial.C (2 ^ steps) * (B + 1)

private theorem heightPoly_eval (inputs : Fin 2 → ℕ) (steps : ℕ) (B : Poly) :
    MvPolynomial.eval inputs (heightPoly steps B) = listHeight steps (MvPolynomial.eval inputs B) := by
  simp [heightPoly, listHeight]

noncomputable def widthPolynomial : List ℕ → Poly → Poly
  | [], B => B
  | head :: tail, B => widthPolynomial tail (heightPoly head B)

theorem widthPolynomial_eval (inputs : Fin 2 → ℕ) (stages : List ℕ) (B : Poly) :
    MvPolynomial.eval inputs (widthPolynomial stages B) = evaluateWidth stages (MvPolynomial.eval inputs B) := by
  induction stages generalizing B with
  | nil => rfl
  | cons head tail ih => simp [widthPolynomial, evaluateWidth, ih, heightPoly_eval]

noncomputable def setupTimePolynomial (solver : KhachiyanBinarySolver) (e : Register k l ↪ R)
    (source : R) (steps : ℕ) (B : Poly) : Poly :=
  let n := (setupCode e source steps).length
  MvPolynomial.C n * BernsteinTiming.step solver (heightPoly n B) + 1

theorem setupTimePolynomial_eval (solver : KhachiyanBinarySolver) (e : Register k l ↪ R) (source : R)
    (inputs : Fin 2 → ℕ) (steps : ℕ) (B : Poly) :
    MvPolynomial.eval inputs (setupTimePolynomial solver e source steps B) =
      setupTime solver e source steps (MvPolynomial.eval inputs B) := by
  simp [setupTimePolynomial, setupTime, BernsteinTiming.step_eval, heightPoly_eval]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank
