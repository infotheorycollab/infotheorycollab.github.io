import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinSetupReady

/-! # The dynamically computed matrix width covers the physical field counter -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (dimension persistent)
open BernsteinFieldBank.Prefix

variable {R : Type} {k l n N J B : ℕ}

private theorem count_le_pow_of_height {n W : ℕ} (h : BernsteinRatHeight (n : ℚ) W) : n ≤ 2 ^ W := by
  simpa only [Rat.num_natCast, Int.natAbs_natCast] using h.1

private theorem counter_width_le (k l terminalSteps columnSteps B S : ℕ) :
    2 * height k l B S + 2 ≤ computedFieldHeight k l terminalSteps 0 columnSteps B S := by
  let W := height k l B S
  have hHeader : W ≤ LPFieldProducer.startMatrixWidth W := by unfold LPFieldProducer.startMatrixWidth; omega
  have hTerm := hHeader.trans (le_listHeight terminalSteps (LPFieldProducer.startMatrixWidth W))
  have before : W ≤ beforeHeightWidth k l terminalSteps B S := by
    change W ≤ BernsteinTerminalPrecision.width (listHeight terminalSteps (LPFieldProducer.startMatrixWidth W))
    unfold BernsteinTerminalPrecision.width BernsteinTerminalPrecision.precisionWidth
      BernsteinTerminalPrecision.prepareWidth
    refine hTerm.trans ((le_listHeight 3 _).trans (le_trans ?_ (le_listHeight 16 _)))
    omega
  have multiplier : 2 * W + 2 ≤ afterMeshCapWidth k l terminalSteps 0 B S := by
    unfold afterMeshCapWidth
    have h := before.trans (le_listHeight 0 (beforeHeightWidth k l terminalSteps B S))
    unfold listHeight
    omega
  exact multiplier.trans (afterMeshCapWidth_le_computed k l terminalSteps 0 columnSteps B S)

/-- The actual header widths already bound both counter values, including the
one extra RHS field per row. No assumption on the coefficient values is needed. -/
theorem counter_capacity_of_header (e : Bank k l ↪ R) (s : RegisterState R) {M : ℚ}
    (header : HeaderWords e s n N J M) (fit : BankFits (height k l B (n + N + J)) s)
    (terminalSteps columnSteps : ℕ) :
    let H := computedFieldHeight k l terminalSteps 0 columnSteps B (n + N + J)
    let V := (n + 1) ^ dimension k l
    let C := paddedBernsteinRowCount k l n N J
    V + 1 ≤ 2 ^ H ∧ V + C * (V + 1) ≤ 2 ^ H := by
  intro H V C
  let W := height k l B (n + N + J)
  have hV : V ≤ 2 ^ W := count_le_pow_of_height (header.columns ▸ fit.values (persistent (core e) .columnCount))
  have hC : C ≤ 2 ^ W := count_le_pow_of_height (header.rows ▸ fit.values (persistent (core e) .constraintCount))
  have width : 2 * W + 2 ≤ H := counter_width_le k l terminalSteps columnSteps B (n + N + J)
  have shift : V + 1 ≤ 2 ^ (W + 1) := by
    rw [pow_succ]
    have hPos : 0 < (2 : ℕ) ^ W := by positivity
    omega
  have doubled : V + C * (V + 1) ≤ 2 ^ (2 * W + 2) := by
    have product := Nat.mul_le_mul hC shift
    rw [← pow_add] at product
    have base : V ≤ 2 ^ (2 * W + 1) := hV.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    rw [show 2 * W + 2 = (2 * W + 1) + 1 by omega, pow_succ]
    have hp : C * (V + 1) ≤ 2 ^ (2 * W + 1) := by simpa only [show W + (W + 1) = 2 * W + 1 by omega] using product
    omega
  exact ⟨shift.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    doubled.trans (Nat.pow_le_pow_right (by decide) width)⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
