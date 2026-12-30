import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinComputedLPGeneration
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceInputTables
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBinaryInputHeight

/-! # The source-to-Bernstein tape procedure on the binary input -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ArithmeticWork

/-- Read the source and distortion tables and interpret the two scalar fields as
penalties. The final scalar is the requested LP tolerance. -/
def binaryBernsteinTapeWork (bits : List Bool) : ArithmeticWork (Option (List Bool)) :=
  let input := sourceInputDecodeWork bits
  match input.result with
  | some (I, []) =>
    if hk : 0 < I.k then
      if hl : 0 < I.l then
        let tape := bernsteinSourceTapeWork hk hl I.p I.d₁ I.d₂ I.D I.tolerance
        ⟨some tape.result, input.steps + tape.steps + 3⟩
      else ⟨none, input.steps + 3⟩
    else ⟨none, input.steps + 2⟩
  | _ => ⟨none, input.steps + 1⟩

theorem binaryBernsteinTapeWork_encoded (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    let tape := bernsteinSourceTapeWork hk hl I.p I.d₁ I.d₂ I.D I.tolerance
    let work := binaryBernsteinTapeWork I.binaryEncoding
    work.result = some tape.result ∧
      work.steps ≤ 3 * I.binaryEncoding.length + 11 * (sourcePayload I).length + 35 + tape.steps := by
  obtain ⟨hvalue, hsteps⟩ := sourceInputDecodeWork_encoded I []
  simp only [List.append_nil] at hvalue hsteps
  simp only [binaryBernsteinTapeWork, hvalue, dif_pos hk, dif_pos hl, true_and]
  omega

/-- The input is the self-delimiting binary encoding of the original rationals.
The output is literally the binary LP serialization accepted by the solver. -/
theorem theorem4_binary_source_tape_operations {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hd : 1 ≤ (k - 1) + (l - 1)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : RationalTwoWayInput) (_hk : I.k = k) (_hl : I.l = l)
      (_hd₁ : ∀ x x', 0 ≤ I.d₁ x x') (_hd₂ : ∀ y y', 0 ≤ I.d₂ y y')
      (_hlam : 0 ≤ I.D) (_hε : 0 < I.tolerance) (_hε1 : I.tolerance ≤ 1)
      (hki : 0 < I.k) (hli : 0 < I.l),
      letI : Nonempty (Fin I.k) := ⟨⟨0, hki⟩⟩
      letI : Nonempty (Fin I.l) := ⟨⟨0, hli⟩⟩
      let M0 : ℚ := Nat.clog 2 (I.k * I.l)
      let D₁ := rationalBernsteinDistortionMax hki I.d₁
      let D₂ := rationalBernsteinDistortionMax hli I.d₂
      let A := A0Const (Fin I.k) (Fin I.l) (D₁ : ℝ) (D₂ : ℝ) ((I.D.1 : ℝ), (I.D.2 : ℝ))
      let Ahat := rationalBernsteinSlope I.k I.l D₁ D₂ I.D
      let mesh := rationalBernsteinMeshes I.k I.l Ahat M0 I.tolerance
      let hn : 2 ≤ mesh.n := le_max_left _ _
      let P := bernsteinComputedMatrix mesh.n mesh.N mesh.J hn M0 I.tolerance I.p I.d₁ I.d₂ I.D
      let Q := C * ((A + 9) / (I.tolerance : ℝ)) ^ 43
      let S := Nat.ceil Q
      let B := I.binaryEncoding.length
      let work := binaryBernsteinTapeWork I.binaryEncoding
      work.result = some P.toEncoded.encode ∧
        work.steps ≤ 3 * B + 11 * (I.k * I.l + I.k * I.k + I.l * I.l + 3) + 35 +
          bernsteinSourceTapeStepCap I.k I.l S B ∧
        (S : ℝ) ≤ Q + 1 := by
  obtain ⟨C, hC, hgen⟩ := theorem4_source_tape_operations hk hl hd
  refine ⟨C, hC, ?_⟩
  intro I hki hli hd₁ hd₂ hlam hε hε1 hki' hli'
  subst k
  subst l
  obtain ⟨hp, hd₁B, hd₂B, hlam₁, hlam₂, hεB⟩ := I.binaryInput_heights
  obtain ⟨htape, hstep, hceil⟩ := hgen I.p hp I.d₁ hd₁B hd₁ I.d₂ hd₂B hd₂ I.D hlam
    hlam₁ hlam₂ I.tolerance hε hε1 hεB
  obtain ⟨hparsed, htotal⟩ := binaryBernsteinTapeWork_encoded I hki' hli'
  exact ⟨hparsed.trans (congrArg some htape),
    htotal.trans (by rw [sourcePayload_length]; exact Nat.add_le_add_left hstep _),
    hceil⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ArithmeticWork
