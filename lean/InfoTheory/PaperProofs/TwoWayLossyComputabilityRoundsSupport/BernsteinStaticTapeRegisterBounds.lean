import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinTapeOperandHeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinMeshIntermediateHeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLikelihoodIntermediateHeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalRewardEvaluation
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBinaryInputHeight

/-! # A common register height for the non-entropy arithmetic of one LP -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open ArithmeticHeightTrace

def bernsteinStaticTapeRegisterHeight (k l S B : ℕ) : ℕ :=
  let d := (k - 1) + (l - 1)
  let L := B + (k + 1) * (2 * S + 1) + (l + 1) * (2 * S + 1)
  let C := bernsteinComputedInputHeight k l S B
  bernsteinMeshRegisterHeight k l B + L +
    matrixTraceWidth d S (3 * S + 1) + tensorTraceWidth d S (k + l) 0 + (2 * C + k + l + 6)

/-- A common height for the mesh, likelihood, matrix, objective, and
right-hand-side arithmetic in the exact generator. -/
theorem bernsteinStaticTapeRegisters_bounded {k l S B : ℕ}
    [Nonempty (Fin k)] [Nonempty (Fin l)] {A M ε : ℚ}
    (hA : BernsteinRatHeight A B) (hM : BernsteinRatHeight M B)
    (hε : 0 < ε) (hεB : BernsteinRatHeight ε B)
    {source : Fin k × Fin l → ℚ} (hp : ∀ xy, BernsteinRatHeight (source xy) B)
    {d₁ : Fin k → Fin k → ℚ} (hd₁ : ∀ x y, BernsteinRatHeight (d₁ x y) B)
    {d₂ : Fin l → Fin l → ℚ} (hd₂ : ∀ x y, BernsteinRatHeight (d₂ x y) B)
    {lam : ℚ × ℚ} (hlam₁ : BernsteinRatHeight lam.1 B) (hlam₂ : BernsteinRatHeight lam.2 B)
    (hMesh : let p := rationalBernsteinMeshes k l A M ε
      p.n ≤ S ∧ p.N ≤ S ∧ 2 * p.J ≤ S) :
    let p := rationalBernsteinMeshes k l A M ε
    let d := (k - 1) + (l - 1)
    let hn : 2 ≤ p.n := le_max_left _ _
    let W := bernsteinStaticTapeRegisterHeight k l S B
    let F := bernsteinComputedReward source d₁ d₂ lam ε
    (∀ q ∈ bernsteinMeshRegisters k l A M ε, BernsteinRatHeight q W) ∧
      (∀ (m : BernsteinSimplexNumerators k l p.N) x y, (affineLikelihood source m x y).bounded W) ∧
      (∀ (r : BernsteinLPRow k l p.n p.N p.J) (c : BernsteinLPColumn d p.n),
        (matrixCoefficient hn r c).bounded W) ∧
      (∀ c : BernsteinLPColumn d p.n, (bernsteinObjectiveTrace c).bounded W) ∧
      (∀ r : BernsteinLPRow k l p.n p.N p.J, (bernsteinRhsTrace M ε F r).bounded W) := by
  let p := rationalBernsteinMeshes k l A M ε
  let d := (k - 1) + (l - 1)
  let C := bernsteinComputedInputHeight k l S B
  let W := bernsteinStaticTapeRegisterHeight k l S B
  obtain ⟨hnS, hNS, hJS⟩ := hMesh
  have hn2 : 2 ≤ p.n := le_max_left _ _
  have hN : p.N ≤ 2 ^ S := hNS.trans Nat.lt_two_pow_self.le
  have hJ : 2 * p.J ≤ 2 ^ S := hJS.trans Nat.lt_two_pow_self.le
  have hC : B ≤ C := by
    dsimp only [C, bernsteinComputedInputHeight]
    omega
  have hF (m : BernsteinSimplexNumerators k l p.N) :
      BernsteinRatHeight (bernsteinComputedReward source d₁ d₂ lam ε m) C :=
    bernsteinComputedReward_height hp hd₁ hd₂ hlam₁ hlam₂ hε hεB hN m
  have hObj : tensorTraceWidth d p.n (k + l) 0 ≤ tensorTraceWidth d S (k + l) 0 := by
    unfold tensorTraceWidth scalarTraceWidth scalarIntegerWidth
    gcongr
  refine ⟨fun q hq => (bernsteinMeshRegisters_bounded k l hA hM hεB q hq).mono ?_,
    fun m x y => (affineLikelihood_bounded hN source hp m x y).mono ?_,
    fun r c => (matrixCoefficient_bounded hn2 hN hJ r c).mono ?_,
    fun c => ((bernsteinObjectiveTrace_bounded c).mono hObj).mono ?_,
    fun r => (bernsteinRhsTrace_bounded (hM.mono hC) (hεB.mono hC) _ hF r).mono ?_⟩
  · dsimp only [W, bernsteinStaticTapeRegisterHeight]
    omega
  · dsimp only [W, bernsteinStaticTapeRegisterHeight]
    omega
  · refine (matrixTraceWidth_mono hnS (le_refl (3 * S + 1))).trans ?_
    dsimp only [W, d, bernsteinStaticTapeRegisterHeight]
    omega
  · dsimp only [W, d, bernsteinStaticTapeRegisterHeight]
    omega
  · dsimp only [W, C, bernsteinStaticTapeRegisterHeight]
    omega

/-- Bounds for the actual dense data and output lists, as well as the column,
row, and output positions used by the emitter. An integer position bounded by
one of these numbers also has at most that many binary digits. -/
theorem bernsteinTapeStorage_bounds {k l n N J S W : ℕ} (P : RationalBernsteinLP k l n N J)
    (hn : n + 1 ≤ S) (hN : N + 1 ≤ S) (hJ : 2 * J + 1 ≤ S)
    (hW : P.toEncoded.maxBitLength ≤ W) :
    let d := (k - 1) + (l - 1)
    let V := S ^ d
    let R := 2 * V + V * (1 + 2 * V)
    let E := V + R * (V + 1)
    let L := 2 * (V + R) + 2 + E * W
    P.toEncoded.entries.length ≤ E ∧ P.toEncoded.encode.length ≤ L ∧
      (∀ i : Fin P.toEncoded.numVariables, i.val ≤ V) ∧
      (∀ i : Fin P.toEncoded.numConstraints, i.val ≤ R) ∧
      (∀ i : Fin P.toEncoded.encode.length, i.val ≤ L) := by
  let d := (k - 1) + (l - 1)
  let V := S ^ d
  let R := 2 * V + V * (1 + 2 * V)
  let E := V + R * (V + 1)
  let L := 2 * (V + R) + 2 + E * W
  have hv : P.toEncoded.numVariables ≤ V := Nat.pow_le_pow_left hn _
  have hr : P.toEncoded.numConstraints ≤ R := paddedBernsteinRowCount_le hn hN hJ
  have he : P.toEncoded.numVariables +
      P.toEncoded.numConstraints * (P.toEncoded.numVariables + 1) ≤ E :=
    Nat.add_le_add hv (Nat.mul_le_mul hr (Nat.add_le_add_right hv _))
  have ht : P.toEncoded.encode.length ≤ L := P.toEncoded.encoded_length_le.trans
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add hv hr)) _)
      (Nat.mul_le_mul he hW))
  have he' : P.toEncoded.entries.length ≤ E := by
    rw [P.toEncoded.entries_length]
    exact he
  exact ⟨he', ht, fun i => i.isLt.le.trans hv, fun i => i.isLt.le.trans hr,
    fun i => i.isLt.le.trans ht⟩


/-- One rational operand height for the exact generator at scale `S` and
common original-data and slope height `B`. -/
def bernsteinTapeRegisterHeight (k l S B : ℕ) : ℕ :=
  let C := B + (k + 1) * (2 * S + 1) + (l + 1) * (2 * S + 1)
  bernsteinStaticTapeRegisterHeight k l S B + rationalRewardTraceHeight k l (C + 6) C

theorem bernsteinStaticTapeRegisterHeight_le (k l S B : ℕ) :
    bernsteinStaticTapeRegisterHeight k l S B ≤ bernsteinTapeRegisterHeight k l S B :=
  Nat.le_add_right _ _

/-- The arithmetic and comparison operands in every executed grid reward fit
the same height as the rest of the source-to-tape procedure. -/
theorem bernsteinTapeRewardRegisters_bounded {k l N S B : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hNS : N ≤ S)
    {ε : ℚ} (hε : 0 < ε) (hεB : BernsteinRatHeight ε B)
    {source : Fin k × Fin l → ℚ} (hsource : ∀ xy, BernsteinRatHeight (source xy) B)
    {d₁ : Fin k → Fin k → ℚ} (hd₁ : ∀ x y, BernsteinRatHeight (d₁ x y) B)
    {d₂ : Fin l → Fin l → ℚ} (hd₂ : ∀ x y, BernsteinRatHeight (d₂ x y) B)
    {lam : ℚ × ℚ} (hlam₁ : BernsteinRatHeight lam.1 B) (hlam₂ : BernsteinRatHeight lam.2 B)
    (m : BernsteinSimplexNumerators k l N) :
    let w := rationalAffineLikelihood source (bernsteinSimplexPoint m)
    let r := rationalRewardEvaluation hk hl (binaryPrecision (ε / 64)) w d₁ d₂ lam
    let H := bernsteinTapeRegisterHeight k l S B
    (∀ op ∈ r.arithmetic, op.InputsFit H) ∧
      (∀ a ∈ r.comparisons, BernsteinRatHeight a.1 H ∧ BernsteinRatHeight a.2 H) := by
  let C := B + (k + 1) * (2 * S + 1) + (l + 1) * (2 * S + 1)
  let H := bernsteinTapeRegisterHeight k l S B
  have hBC : B ≤ C := (Nat.le_add_right B _).trans (Nat.le_add_right _ _)
  have hN : N ≤ 2 ^ S := hNS.trans Nat.lt_two_pow_self.le
  have hHeight : rationalRewardTraceHeight k l (C + 6) C ≤ H := Nat.le_add_left _ _
  obtain ⟨hWork, hComp⟩ := rationalRewardEvaluation_for_inputsFit hk hl ε hε (hεB.mono hBC)
    (rationalAffineLikelihood source (bernsteinSimplexPoint m)) d₁ d₂ lam
    (fun x y => rationalAffineLikelihood_height hsource hN m x y)
    (fun x y => (hd₁ x y).mono hBC) (fun x y => (hd₂ x y).mono hBC)
    (hlam₁.mono hBC) (hlam₂.mono hBC)
  exact ⟨fun op hop => (hWork op hop).mono hHeight,
    fun a ha => ⟨(hComp a ha).1.mono hHeight, (hComp a ha).2.mono hHeight⟩⟩


/-- For the canonical source driver the common height is polynomial in the
mesh scale and the length of the original binary encoding. The extra linear
term accommodates the continuity slope computed from the input. -/
def bernsteinOriginalTapeRegisterHeight (k l S B : ℕ) : ℕ :=
  bernsteinTapeRegisterHeight k l S (k * l + 4 * B + 2)

theorem bernsteinOriginalTapeRegisters_bounded (I : RationalTwoWayInput) {S : ℕ}
    (hk : 0 < I.k) (hl : 0 < I.l) (hε : 0 < I.tolerance)
    (hMesh :
      let M0 : ℚ := Nat.clog 2 (I.k * I.l)
      let A := rationalBernsteinSlope I.k I.l (rationalBernsteinDistortionMax hk I.d₁)
        (rationalBernsteinDistortionMax hl I.d₂) I.D
      let p := rationalBernsteinMeshes I.k I.l A M0 I.tolerance
      p.n ≤ S ∧ p.N ≤ S ∧ 2 * p.J ≤ S) :
    letI : Nonempty (Fin I.k) := ⟨⟨0, hk⟩⟩
    letI : Nonempty (Fin I.l) := ⟨⟨0, hl⟩⟩
    let M0 : ℚ := Nat.clog 2 (I.k * I.l)
    let A := rationalBernsteinSlope I.k I.l (rationalBernsteinDistortionMax hk I.d₁)
      (rationalBernsteinDistortionMax hl I.d₂) I.D
    let p := rationalBernsteinMeshes I.k I.l A M0 I.tolerance
    let d := (I.k - 1) + (I.l - 1)
    let hn : 2 ≤ p.n := le_max_left _ _
    let H := bernsteinOriginalTapeRegisterHeight I.k I.l S I.binaryEncoding.length
    let F := bernsteinComputedReward I.p I.d₁ I.d₂ I.D I.tolerance
    (∀ q ∈ bernsteinMeshRegisters I.k I.l A M0 I.tolerance, BernsteinRatHeight q H) ∧
      (∀ (m : BernsteinSimplexNumerators I.k I.l p.N) x y, (affineLikelihood I.p m x y).bounded H) ∧
      (∀ (r : BernsteinLPRow I.k I.l p.n p.N p.J) (c : BernsteinLPColumn d p.n),
        (matrixCoefficient hn r c).bounded H) ∧
      (∀ c : BernsteinLPColumn d p.n, (bernsteinObjectiveTrace c).bounded H) ∧
      (∀ r : BernsteinLPRow I.k I.l p.n p.N p.J, (bernsteinRhsTrace M0 I.tolerance F r).bounded H) ∧
      (∀ m : BernsteinSimplexNumerators I.k I.l p.N,
        let w := rationalAffineLikelihood I.p (bernsteinSimplexPoint m)
        let r := rationalRewardEvaluation hk hl (binaryPrecision (I.tolerance / 64)) w I.d₁ I.d₂ I.D
        (∀ op ∈ r.arithmetic, op.InputsFit H) ∧
          (∀ a ∈ r.comparisons, BernsteinRatHeight a.1 H ∧ BernsteinRatHeight a.2 H)) := by
  letI : Nonempty (Fin I.k) := ⟨⟨0, hk⟩⟩
  letI : Nonempty (Fin I.l) := ⟨⟨0, hl⟩⟩
  let B := I.binaryEncoding.length
  let M0 : ℚ := Nat.clog 2 (I.k * I.l)
  let A := rationalBernsteinSlope I.k I.l (rationalBernsteinDistortionMax hk I.d₁)
    (rationalBernsteinDistortionMax hl I.d₂) I.D
  let B' := I.k * I.l + 4 * B + 2
  obtain ⟨hp, hd₁, hd₂, hlam₁, hlam₂, hεB⟩ := I.binaryInput_heights
  have hBB : B ≤ B' := by dsimp only [B']; omega
  have hA : BernsteinRatHeight A B' :=
    rationalBernsteinSourceSlope_height hk hl I.d₁ hd₁ I.d₂ hd₂ I.D hlam₁ hlam₂
  have hM0 : BernsteinRatHeight M0 (I.k * I.l) := by
    apply BernsteinRatHeight.natCast
    exact (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := I.k * I.l)).le).trans
      (Nat.lt_two_pow_self (n := I.k * I.l)).le
  have hM : BernsteinRatHeight M0 B' := hM0.mono (by dsimp only [B']; omega)
  have hStatic := bernsteinStaticTapeRegisterHeight_le I.k I.l S B'
  obtain ⟨hMeshReg, hLikelihood, hMatrix, hObj, hRhs⟩ :=
    bernsteinStaticTapeRegisters_bounded hA hM hε (hεB.mono hBB)
      (fun z => (hp z).mono hBB) (fun x y => (hd₁ x y).mono hBB)
      (fun x y => (hd₂ x y).mono hBB) (hlam₁.mono hBB) (hlam₂.mono hBB) hMesh
  exact ⟨fun q hq => (hMeshReg q hq).mono hStatic,
    fun m x y => (hLikelihood m x y).mono hStatic,
    fun r c => (hMatrix r c).mono hStatic, fun c => (hObj c).mono hStatic,
    fun r => (hRhs r).mono hStatic, fun m =>
    bernsteinTapeRewardRegisters_bounded hk hl hMesh.2.1 hε (hεB.mono hBB)
      (fun z => (hp z).mono hBB) (fun x y => (hd₁ x y).mono hBB)
      (fun x y => (hd₂ x y).mono hBB) (hlam₁.mono hBB) (hlam₂.mono hBB) m⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
