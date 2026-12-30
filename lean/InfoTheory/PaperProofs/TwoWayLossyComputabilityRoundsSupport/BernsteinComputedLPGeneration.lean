import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPGeneration
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPComputedCertificate
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinMeshesWork
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalRewardEvaluation

/-! # Construct the Bernstein solver tape from the original rational data -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ArithmeticWork

/-- Per-grid-point work of forming the source likelihoods, choosing precision and
computing the exact rational terminal reward. -/
def bernsteinRewardWork {k l N : ℕ} (hk : 0 < k) (hl : 0 < l)
    (source : Fin k × Fin l → ℚ) (d₁ : Fin k → Fin k → ℚ) (d₂ : Fin l → Fin l → ℚ)
    (lam : ℚ × ℚ) (ε : ℚ) (m : BernsteinSimplexNumerators k l N) : ArithmeticWork ℚ :=
  let bits := binaryPrecision (ε / 64)
  let reward := rationalRewardEvaluation hk hl bits
    (rationalAffineLikelihood source (bernsteinSimplexPoint m)) d₁ d₂ lam
  ⟨reward.value, k * l * (4 * (k + l) + 4) + bits + 8 +
    reward.arithmetic.length + reward.comparisons.length⟩

@[simp] theorem bernsteinRewardWork_result {k l N : ℕ} [Nonempty (Fin k)] [Nonempty (Fin l)]
    (hk : 0 < k) (hl : 0 < l)
    (source : Fin k × Fin l → ℚ) (d₁ : Fin k → Fin k → ℚ) (d₂ : Fin l → Fin l → ℚ)
    (lam : ℚ × ℚ) (ε : ℚ) (m : BernsteinSimplexNumerators k l N) :
    (bernsteinRewardWork hk hl source d₁ d₂ lam ε m).result =
      bernsteinComputedReward source d₁ d₂ lam ε m :=
  rationalRewardEvaluation_for hk hl ε _ d₁ d₂ lam

def bernsteinRewardSteps (k l B : ℕ) : ℕ :=
  k * l * (4 * (k + l) + 4) + (B + 6) + 8 +
    (rationalEntropyArithmeticBudget k l (B + 6) + l * ((k + 1) * (2 * k) + 1) +
      k * ((l + 1) * (2 * l) + 1) + 4) + (l * k + k * l)

theorem bernsteinRewardWork_steps {k l N B : ℕ} [Nonempty (Fin k)] [Nonempty (Fin l)]
    (hk : 0 < k) (hl : 0 < l)
    (source : Fin k × Fin l → ℚ) (d₁ : Fin k → Fin k → ℚ) (d₂ : Fin l → Fin l → ℚ)
    (lam : ℚ × ℚ) {ε : ℚ} (hε : 0 < ε) (hεB : BernsteinRatHeight ε B)
    (m : BernsteinSimplexNumerators k l N) :
    (bernsteinRewardWork hk hl source d₁ d₂ lam ε m).steps ≤ bernsteinRewardSteps k l B := by
  have h64 : BernsteinRatHeight (64 : ℚ) 6 := by unfold BernsteinRatHeight; decide
  have hb : binaryPrecision (ε / 64) ≤ B + 6 :=
    binaryPrecision_bound (by positivity) (hεB.div h64).2
  obtain ⟨ha, hc⟩ := rationalRewardEvaluation_counts hk hl (binaryPrecision (ε / 64))
    (rationalAffineLikelihood source (bernsteinSimplexPoint m)) d₁ d₂ lam
  have hEntropy : rationalEntropyArithmeticBudget k l (binaryPrecision (ε / 64)) ≤
      rationalEntropyArithmeticBudget k l (B + 6) := by
    unfold rationalEntropyArithmeticBudget rationalLog2ArithmeticBudget
    gcongr
  have hWork := ha.trans (show _ ≤ rationalEntropyArithmeticBudget k l (B + 6) +
      l * ((k + 1) * (2 * k) + 1) + k * ((l + 1) * (2 * l) + 1) + 4 by omega)
  unfold bernsteinRewardWork bernsteinRewardSteps
  dsimp only
  omega

/-- Choose the meshes from a supplied rational slope and objective bound, then
evaluate all rows and emit the exact solver tape. -/
def bernsteinTapeFromSlopeWork {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (A M ε : ℚ)
    (source : Fin k × Fin l → ℚ) (d₁ : Fin k → Fin k → ℚ) (d₂ : Fin l → Fin l → ℚ)
    (lam : ℚ × ℚ) : ArithmeticWork (List Bool) :=
  let p := chooseMeshes k l A M ε
  have hn : 2 ≤ p.result.n := by
    dsimp only [p]
    rw [chooseMeshes_result]
    exact le_max_left _ _
  let w := bernsteinTapeWork (N := p.result.N) (J := p.result.J) hn M ε
    (bernsteinRewardWork hk hl source d₁ d₂ lam ε)
  ⟨w.result, p.steps + w.steps⟩

@[simp] theorem bernsteinTapeFromSlopeWork_result {k l : ℕ} [Nonempty (Fin k)] [Nonempty (Fin l)]
    (hk : 0 < k) (hl : 0 < l) (A M ε : ℚ) (source : Fin k × Fin l → ℚ)
    (d₁ : Fin k → Fin k → ℚ) (d₂ : Fin l → Fin l → ℚ) (lam : ℚ × ℚ) :
    let p := rationalBernsteinMeshes k l A M ε
    let hn : 2 ≤ p.n := le_max_left _ _
    (bernsteinTapeFromSlopeWork hk hl A M ε source d₁ d₂ lam).result =
      (bernsteinComputedMatrix p.n p.N p.J hn M ε source d₁ d₂ lam).toEncoded.encode := by
  unfold bernsteinTapeFromSlopeWork
  dsimp only
  rw [bernsteinTapeWork_result]
  simp only [bernsteinRewardWork_result, bernsteinComputedMatrix]
  have hcongr (p q : RationalBernsteinMeshes) (he : p = q) (hp : 2 ≤ p.n) (hq : 2 ≤ q.n) :
      (bernsteinComputedMatrix p.n p.N p.J hp M ε source d₁ d₂ lam).toEncoded.encode =
        (bernsteinComputedMatrix q.n q.N q.J hq M ε source d₁ d₂ lam).toEncoded.encode := by
    subst q
    rfl
  exact hcongr _ _ (chooseMeshes_result k l A M ε) _ _

/-- Compute the source-dependent slope for Theorem 4 and run the common LP
generator using the original rational data. -/
def bernsteinSourceTapeWork {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (source : Fin k × Fin l → ℚ) (d₁ : Fin k → Fin k → ℚ) (d₂ : Fin l → Fin l → ℚ)
    (lam : ℚ × ℚ) (ε : ℚ) : ArithmeticWork (List Bool) :=
  let M0 : ℚ := Nat.clog 2 (k * l)
  let A := rationalBernsteinSlope k l (rationalBernsteinDistortionMax hk d₁)
    (rationalBernsteinDistortionMax hl d₂) lam
  let w := bernsteinTapeFromSlopeWork hk hl A M0 ε source d₁ d₂ lam
  ⟨w.result, k * k + l * l + 8 + w.steps⟩

@[simp] theorem bernsteinSourceTapeWork_result {k l : ℕ} [Nonempty (Fin k)] [Nonempty (Fin l)]
    (hk : 0 < k) (hl : 0 < l) (source : Fin k × Fin l → ℚ)
    (d₁ : Fin k → Fin k → ℚ) (d₂ : Fin l → Fin l → ℚ) (lam : ℚ × ℚ) (ε : ℚ) :
    let M0 : ℚ := Nat.clog 2 (k * l)
    let A := rationalBernsteinSlope k l (rationalBernsteinDistortionMax hk d₁)
      (rationalBernsteinDistortionMax hl d₂) lam
    let p := rationalBernsteinMeshes k l A M0 ε
    let hn : 2 ≤ p.n := le_max_left _ _
    (bernsteinSourceTapeWork hk hl source d₁ d₂ lam ε).result =
      (bernsteinComputedMatrix p.n p.N p.J hn M0 ε source d₁ d₂ lam).toEncoded.encode :=
  bernsteinTapeFromSlopeWork_result hk hl _ _ ε source d₁ d₂ lam

def bernsteinTapeFromSlopeStepCap (k l S B : ℕ) : ℕ :=
  let d := (k - 1) + (l - 1)
  let V := S ^ d
  let R := 2 * V + V * (1 + 2 * V)
  let W := 4 * bernsteinLPHeightPolynomial d
    (k + l + 3 * S + 2 + bernsteinComputedInputHeight k l S B) + 7
  let L := 2 * (V + R) + 2 + (V + R * (V + 1)) * W
  180 + (9 * d + 40 +
    V * (bernsteinColumnIndexSteps d + bernsteinObjectiveSteps d S + 1) +
    R * (bernsteinPaddedRowSteps d S (bernsteinRewardSteps k l B) + 1) + 8 * L)

def bernsteinSourceTapeStepCap (k l S B : ℕ) : ℕ :=
  k * k + l * l + 8 + bernsteinTapeFromSlopeStepCap k l S B

private theorem bernsteinObjectiveSteps_mono (d : ℕ) {n S : ℕ} (hn : n ≤ S) :
    bernsteinObjectiveSteps d n ≤ bernsteinObjectiveSteps d S := by
  unfold bernsteinObjectiveSteps
  gcongr

private theorem bernsteinPaddedRowSteps_mono (d B : ℕ) {n S : ℕ} (hn : n ≤ S) :
    bernsteinPaddedRowSteps d n B ≤ bernsteinPaddedRowSteps d S B := by
  unfold bernsteinPaddedRowSteps matrixEntryOperations
  gcongr

/-- A polynomial operation and output bound for the actual source-to-tape
procedure, in the mesh scale and original input height at any fixed alphabets. -/
theorem bernsteinTapeFromSlopeWork_steps {k l S B : ℕ} [Nonempty (Fin k)] [Nonempty (Fin l)]
    (hk : 0 < k) (hl : 0 < l) (A M0 : ℚ) (hM0 : BernsteinRatHeight M0 (k * l))
    (source : Fin k × Fin l → ℚ) (hsource : ∀ xy, BernsteinRatHeight (source xy) B)
    (d₁ : Fin k → Fin k → ℚ) (hd₁ : ∀ x y, BernsteinRatHeight (d₁ x y) B)
    (d₂ : Fin l → Fin l → ℚ) (hd₂ : ∀ x y, BernsteinRatHeight (d₂ x y) B)
    (lam : ℚ × ℚ) (hlam₁ : BernsteinRatHeight lam.1 B) (hlam₂ : BernsteinRatHeight lam.2 B)
    {ε : ℚ} (hε : 0 < ε) (hεB : BernsteinRatHeight ε B)
    (hMesh : let p := rationalBernsteinMeshes k l A M0 ε
      p.n + 1 ≤ S ∧ p.N + 1 ≤ S ∧ 2 * p.J + 1 ≤ S) :
    (bernsteinTapeFromSlopeWork hk hl A M0 ε source d₁ d₂ lam).steps ≤
      bernsteinTapeFromSlopeStepCap k l S B := by
  let p := (chooseMeshes k l A M0 ε).result
  have hmesh' : p.n + 1 ≤ S ∧ p.N + 1 ≤ S ∧ 2 * p.J + 1 ≤ S := by
    simpa only [p, chooseMeshes_result] using hMesh
  obtain ⟨hn, hN, hJ⟩ := hmesh'
  have hn2 : 2 ≤ p.n := by
    dsimp only [p]
    rw [chooseMeshes_result]
    exact le_max_left _ _
  let P := bernsteinComputedMatrix p.n p.N p.J hn2 M0 ε source d₁ d₂ lam
  let F := bernsteinRewardWork (N := p.N) hk hl source d₁ d₂ lam ε
  let d := (k - 1) + (l - 1)
  let V := S ^ d
  let R := 2 * V + V * (1 + 2 * V)
  let W := 4 * bernsteinLPHeightPolynomial d
    (k + l + 3 * S + 2 + bernsteinComputedInputHeight k l S B) + 7
  let L := 2 * (V + R) + 2 + (V + R * (V + 1)) * W
  have hv : P.toEncoded.numVariables ≤ V := Nat.pow_le_pow_left hn _
  have hr : P.toEncoded.numConstraints ≤ R := paddedBernsteinRowCount_le hn hN hJ
  have hw : P.toEncoded.maxBitLength ≤ W :=
    bernsteinComputedMatrix_width _ hsource hd₁ hd₂ hlam₁ hlam₂ hM0 hε hεB
      (by omega) (by omega) (by omega)
  have hlp : P.toEncoded.encode.length ≤ L := by
    refine P.toEncoded.encoded_length_le.trans ?_
    dsimp only [L]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add hv hr)) _)
      (Nat.mul_le_mul (Nat.add_le_add hv (Nat.mul_le_mul hr (Nat.add_le_add_right hv _))) hw)
  have hwork := bernsteinTapeWork_steps (J := p.J) hn2 M0 ε F
    (fun m => bernsteinRewardWork_steps hk hl source d₁ d₂ lam hε hεB m)
  have hraw : (bernsteinTapeWork (J := p.J) hn2 M0 ε F).steps ≤ 9 * d + 40 +
      P.toEncoded.numVariables * (bernsteinColumnIndexSteps d + bernsteinObjectiveSteps d p.n + 1) +
      P.toEncoded.numConstraints * (bernsteinPaddedRowSteps d p.n (bernsteinRewardSteps k l B) + 1) +
      8 * P.toEncoded.encode.length := by
    simpa only [F, bernsteinRewardWork_result, P, bernsteinComputedMatrix] using hwork
  have hp : (chooseMeshes k l A M0 ε).steps ≤ 180 := chooseMeshes_steps _ _ _ _ _
  have h1 := Nat.mul_le_mul hv (Nat.succ_le_succ
    (Nat.add_le_add_left (bernsteinObjectiveSteps_mono d (by omega : p.n ≤ S)) (bernsteinColumnIndexSteps d)))
  have h2 := Nat.mul_le_mul hr (Nat.succ_le_succ
    (bernsteinPaddedRowSteps_mono d (bernsteinRewardSteps k l B) (by omega : p.n ≤ S)))
  have h3 := Nat.mul_le_mul_left 8 hlp
  change (chooseMeshes k l A M0 ε).steps + (bernsteinTapeWork (J := p.J) hn2 M0 ε F).steps ≤ _
  change _ ≤ 180 + (9 * d + 40 +
    V * (bernsteinColumnIndexSteps d + bernsteinObjectiveSteps d S + 1) +
    R * (bernsteinPaddedRowSteps d S (bernsteinRewardSteps k l B) + 1) + 8 * L)
  exact Nat.add_le_add hp
    (hraw.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h1 _) h2) h3))

theorem bernsteinSourceTapeWork_steps {k l S B : ℕ} [Nonempty (Fin k)] [Nonempty (Fin l)]
    (hk : 0 < k) (hl : 0 < l)
    (source : Fin k × Fin l → ℚ) (hsource : ∀ xy, BernsteinRatHeight (source xy) B)
    (d₁ : Fin k → Fin k → ℚ) (hd₁ : ∀ x y, BernsteinRatHeight (d₁ x y) B)
    (d₂ : Fin l → Fin l → ℚ) (hd₂ : ∀ x y, BernsteinRatHeight (d₂ x y) B)
    (lam : ℚ × ℚ) (hlam₁ : BernsteinRatHeight lam.1 B) (hlam₂ : BernsteinRatHeight lam.2 B)
    {ε : ℚ} (hε : 0 < ε) (hεB : BernsteinRatHeight ε B)
    (hMesh : let M0 : ℚ := Nat.clog 2 (k * l)
      let A := rationalBernsteinSlope k l (rationalBernsteinDistortionMax hk d₁)
        (rationalBernsteinDistortionMax hl d₂) lam
      let p := rationalBernsteinMeshes k l A M0 ε
      p.n + 1 ≤ S ∧ p.N + 1 ≤ S ∧ 2 * p.J + 1 ≤ S) :
    (bernsteinSourceTapeWork hk hl source d₁ d₂ lam ε).steps ≤ bernsteinSourceTapeStepCap k l S B := by
  have hM0 : BernsteinRatHeight (Nat.clog 2 (k * l) : ℚ) (k * l) := by
    apply BernsteinRatHeight.natCast
    exact (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := k * l)).le).trans
      (Nat.lt_two_pow_self (n := k * l)).le
  exact Nat.add_le_add_left
    (bernsteinTapeFromSlopeWork_steps hk hl _ _ hM0 source hsource d₁ hd₁ d₂ hd₂
      lam hlam₁ hlam₂ hε hεB hMesh) _

/-- The mesh bound used by the executable construction follows from the same
polynomial scale as the analytic LP, allowing a rational unit upper rounding of
the slope. -/
theorem bernsteinSourceMeshScale {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hd : 1 ≤ (k - 1) + (l - 1)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : ℝ) (Ahat ε : ℚ)
      (_hAhat : 0 ≤ (Ahat : ℝ)) (_hround : (Ahat : ℝ) ≤ A + 1)
      (_hε : 0 < (ε : ℝ)) (_hε1 : (ε : ℝ) ≤ 1),
      let M0 : ℚ := Nat.clog 2 (k * l)
      let p := rationalBernsteinMeshes k l Ahat M0 ε
      let Q := C * ((A + 9) / (ε : ℝ)) ^ 43
      let S := Nat.ceil Q
      p.n + 1 ≤ S ∧ p.N + 1 ≤ S ∧ 2 * p.J + 1 ≤ S ∧ (S : ℝ) ≤ Q + 1 := by
  let M0 : ℚ := Nat.clog 2 (k * l)
  have hkl : 1 < k * l := by
    by_cases h : 2 ≤ k
    · exact (show 1 < k * 1 by omega).trans_le (Nat.mul_le_mul_left k hl)
    · have hk1 : k = 1 := by omega
      rw [hk1, Nat.one_mul]
      omega
  have hM : 0 < (M0 : ℝ) := by
    dsimp only [M0]
    exact_mod_cast Nat.clog_pos (by decide : 1 < 2) hkl
  obtain ⟨C, hC, hsize⟩ := mkBernsteinLPParams_size_bound hk hl hd (M0 : ℝ) hM
  refine ⟨C, hC, ?_⟩
  intro A Ahat ε hAhat hround hε hε1
  let Q := C * ((A + 9) / (ε : ℝ)) ^ 43
  let S := Nat.ceil Q
  have hQ : 0 ≤ Q := by
    have hA : 0 ≤ A + 9 := by linarith only [hAhat, hround]
    dsimp only [Q]
    positivity
  have hScale : C * (((Ahat : ℝ) + 8) / (ε : ℝ)) ^ 43 ≤ Q :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (by linarith only [hround]) hε.le) _) (zero_le_one.trans hC)
  have hCeil := hScale.trans (Nat.le_ceil Q)
  obtain ⟨_, hn, hN, hJ⟩ := rationalBernsteinMeshes_eq hk hl hd hAhat hM hε hε1
  obtain ⟨hsn, hsN, hsJ, _, _⟩ := hsize hAhat hε hε1
  change (↑(mkBernsteinLPParams hk hl hd hε hε1 hM hAhat).n : ℝ) + 1 ≤ _ at hsn
  change (↑(mkBernsteinLPParams hk hl hd hε hε1 hM hAhat).N : ℝ) + 1 ≤ _ at hsN
  change 2 * (↑(mkBernsteinLPParams hk hl hd hε hε1 hM hAhat).J : ℝ) + 1 ≤ _ at hsJ
  refine ⟨?_, ?_, ?_, (Nat.ceil_lt_add_one hQ).le⟩
  · rw [hn]
    exact_mod_cast hsn.trans hCeil
  · rw [hN]
    exact_mod_cast hsN.trans hCeil
  · rw [hJ]
    exact_mod_cast hsJ.trans hCeil


/-- An exact single-LP solver input tape from the original data, with a uniform
polynomial bound on its finite arithmetic traversal at fixed alphabets. -/
theorem theorem4_source_tape_operations {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hd : 1 ≤ (k - 1) + (l - 1)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {B : ℕ}
      (source : Fin k × Fin l → ℚ) (hsource : ∀ xy, BernsteinRatHeight (source xy) B)
      (d₁ : Fin k → Fin k → ℚ) (hd₁ : ∀ x y, BernsteinRatHeight (d₁ x y) B)
      (_hd₁pos : ∀ x y, 0 ≤ d₁ x y)
      (d₂ : Fin l → Fin l → ℚ) (hd₂ : ∀ x y, BernsteinRatHeight (d₂ x y) B)
      (_hd₂pos : ∀ x y, 0 ≤ d₂ x y)
      (lam : ℚ × ℚ) (_hlam : 0 ≤ lam) (hlam₁ : BernsteinRatHeight lam.1 B)
      (hlam₂ : BernsteinRatHeight lam.2 B)
      (ε : ℚ) (_hε : 0 < ε) (_hε1 : ε ≤ 1) (hεB : BernsteinRatHeight ε B),
      letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
      let M0 : ℚ := Nat.clog 2 (k * l)
      let D₁ := rationalBernsteinDistortionMax hk d₁
      let D₂ := rationalBernsteinDistortionMax hl d₂
      let A := A0Const (Fin k) (Fin l) (D₁ : ℝ) (D₂ : ℝ) ((lam.1 : ℝ), (lam.2 : ℝ))
      let Ahat := rationalBernsteinSlope k l D₁ D₂ lam
      let p := rationalBernsteinMeshes k l Ahat M0 ε
      let hn : 2 ≤ p.n := le_max_left _ _
      let P := bernsteinComputedMatrix p.n p.N p.J hn M0 ε source d₁ d₂ lam
      let Q := C * ((A + 9) / (ε : ℝ)) ^ 43
      let S := Nat.ceil Q
      (bernsteinSourceTapeWork hk hl source d₁ d₂ lam ε).result = P.toEncoded.encode ∧
        (bernsteinSourceTapeWork hk hl source d₁ d₂ lam ε).steps ≤ bernsteinSourceTapeStepCap k l S B ∧
        (S : ℝ) ≤ Q + 1 := by
  obtain ⟨C, hC, hscale⟩ := bernsteinSourceMeshScale hk hl hd
  refine ⟨C, hC, ?_⟩
  intro B source hsource d₁ hd₁ hd₁pos d₂ hd₂ hd₂pos lam hlam hlam₁ hlam₂ ε hε hε1 hεB
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let D₁ := rationalBernsteinDistortionMax hk d₁
  let D₂ := rationalBernsteinDistortionMax hl d₂
  let A := A0Const (Fin k) (Fin l) (D₁ : ℝ) (D₂ : ℝ) ((lam.1 : ℝ), (lam.2 : ℝ))
  let Ahat := rationalBernsteinSlope k l D₁ D₂ lam
  have hD₁ : 0 ≤ (D₁ : ℝ) := by
    exact_mod_cast (hd₁pos ⟨0, hk⟩ ⟨0, hk⟩).trans
      (le_rationalBernsteinDistortionMax hk d₁ ⟨0, hk⟩ ⟨0, hk⟩)
  have hD₂ : 0 ≤ (D₂ : ℝ) := by
    exact_mod_cast (hd₂pos ⟨0, hl⟩ ⟨0, hl⟩).trans
      (le_rationalBernsteinDistortionMax hl d₂ ⟨0, hl⟩ ⟨0, hl⟩)
  have hLam₁ : 0 ≤ (lam.1 : ℝ) := Rat.cast_nonneg.mpr hlam.1
  have hLam₂ : 0 ≤ (lam.2 : ℝ) := Rat.cast_nonneg.mpr hlam.2
  have hLog : 0 ≤ InfoTheory.log2 ((k : ℝ) * (l : ℝ)) := by
    have hkl : 1 ≤ (k : ℝ) * (l : ℝ) := by
      exact_mod_cast (show 1 ≤ k * l from Nat.mul_pos hk hl)
    exact div_nonneg (Real.log_nonneg hkl) (Real.log_nonneg (by norm_num))
  have hA : 0 ≤ A := by
    simpa only [A, A0Const, Fintype.card_fin] using
      add_nonneg (add_nonneg hLog (mul_nonneg hLam₁ hD₁)) (mul_nonneg hLam₂ hD₂)
  obtain ⟨hAh₁, hAh₂⟩ := rationalBernsteinSlope_bounds hk hl D₁ D₂ lam
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hεR1 : (ε : ℝ) ≤ 1 := by exact_mod_cast hε1
  obtain ⟨hnS, hNS, hJS, hceil⟩ := hscale A Ahat ε (hA.trans hAh₁) hAh₂ hεR hεR1
  exact ⟨bernsteinSourceTapeWork_result hk hl source d₁ d₂ lam ε,
    bernsteinSourceTapeWork_steps hk hl source hsource d₁ hd₁ d₂ hd₂ lam hlam₁ hlam₂
      hε hεB ⟨hnS, hNS, hJS⟩, hceil⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ArithmeticWork
