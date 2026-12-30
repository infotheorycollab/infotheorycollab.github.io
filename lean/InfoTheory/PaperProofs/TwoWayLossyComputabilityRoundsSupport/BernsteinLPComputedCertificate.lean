import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPSolverCertificate
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveInputBitBounds
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveProgramSize
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalTerminalBitLength

/-! # Bernstein LP with coefficients computed from the original rational input -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory
open scoped BigOperators

/-- Maximum of an input distortion table with a nonempty alphabet. -/
def rationalBernsteinDistortionMax {k : ℕ} (hk : 1 ≤ k) (d : Fin k → Fin k → ℚ) : ℚ :=
  Finset.univ.sup' ⟨(⟨0, hk⟩, ⟨0, hk⟩), Finset.mem_univ _⟩
    (fun ij : Fin k × Fin k => d ij.1 ij.2)

theorem le_rationalBernsteinDistortionMax {k : ℕ} (hk : 1 ≤ k) (d : Fin k → Fin k → ℚ)
    (x y : Fin k) : d x y ≤ rationalBernsteinDistortionMax hk d :=
  Finset.le_sup' (s := Finset.univ) (fun ij : Fin k × Fin k => d ij.1 ij.2)
    (b := (x, y)) (Finset.mem_univ _)

/-- The right-hand side reward is computed at the actual rational grid point. -/
def bernsteinComputedReward {k l N : ℕ} [Nonempty (Fin k)] [Nonempty (Fin l)]
    (source : Fin k × Fin l → ℚ) (d₁ : Fin k → Fin k → ℚ) (d₂ : Fin l → Fin l → ℚ)
    (lam : ℚ × ℚ) (ε : ℚ) (m : BernsteinSimplexNumerators k l N) : ℚ :=
  terminalRewardUpperFor ε (rationalAffineLikelihood source (bernsteinSimplexPoint m)) d₁ d₂ lam

theorem bernsteinComputedReward_spec {k l N : ℕ} [Nonempty (Fin k)] [Nonempty (Fin l)]
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hN : 0 < N)
    (P : ProbDist (Fin k × Fin l)) (source : Fin k × Fin l → ℚ)
    (hsource : ∀ xy, (source xy : ℝ) = P.pmf xy)
    (d₁ : Fin k → Fin k → ℚ) (d₂ : Fin l → Fin l → ℚ) (lam : ℚ × ℚ)
    {ε : ℚ} (hε : 0 < ε) (m : BernsteinSimplexNumerators k l N) :
    let z := fun i => (bernsteinSimplexPoint m i : ℝ)
    let hz := simplexGrid_subset (bernsteinSimplexPoint_mem hN m)
    let a := probDistOfAffine hk (splitA z) hz.1
    let b := probDistOfAffine hl (splitB z) hz.2
    let F := terminalReward P (fun x y => (d₁ x y : ℝ)) (fun x y => (d₂ x y : ℝ))
      ((lam.1 : ℝ), (lam.2 : ℝ)) a b
    F ≤ (bernsteinComputedReward source d₁ d₂ lam ε m : ℝ) ∧
      (bernsteinComputedReward source d₁ d₂ lam ε m : ℝ) ≤ F + (ε : ℝ) / 16 := by
  exact terminalRewardUpperFor_spec hε
    (rationalAffineLikelihood_cast hk hl P source hsource (bernsteinSimplexPoint m)
      (simplexGrid_subset (bernsteinSimplexPoint_mem hN m))) d₁ d₂ lam

/-- A common bit-height budget for the tolerance, objective bound, and computed reward
values. The likelihood height follows from the original source and the mesh denominator. -/
def bernsteinComputedInputHeight (k l H B : ℕ) : ℕ :=
  let C := B + (k + 1) * (2 * H + 1) + (l + 1) * (2 * H + 1)
  B + k * l + terminalRewardHeight k l (C + 6) C

theorem bernsteinComputedReward_height {k l N H B : ℕ} [Nonempty (Fin k)] [Nonempty (Fin l)]
    {source : Fin k × Fin l → ℚ} (hsource : ∀ xy, BernsteinRatHeight (source xy) B)
    {d₁ : Fin k → Fin k → ℚ} (hd₁ : ∀ x y, BernsteinRatHeight (d₁ x y) B)
    {d₂ : Fin l → Fin l → ℚ} (hd₂ : ∀ x y, BernsteinRatHeight (d₂ x y) B)
    {lam : ℚ × ℚ} (hlam₁ : BernsteinRatHeight lam.1 B) (hlam₂ : BernsteinRatHeight lam.2 B)
    {ε : ℚ} (hε : 0 < ε) (hεB : BernsteinRatHeight ε B)
    (hN : N ≤ 2 ^ H) (m : BernsteinSimplexNumerators k l N) :
    BernsteinRatHeight (bernsteinComputedReward source d₁ d₂ lam ε m)
      (bernsteinComputedInputHeight k l H B) := by
  let C := B + (k + 1) * (2 * H + 1) + (l + 1) * (2 * H + 1)
  have hBC : B ≤ C := by dsimp only [C]; omega
  have hw := rationalAffineLikelihood_height hsource hN m
  have h := terminalRewardUpperFor_height hε hw
    (fun x y => (hd₁ x y).mono hBC) (fun x y => (hd₂ x y).mono hBC)
    (hlam₁.mono hBC) (hlam₂.mono hBC) (hεB.mono hBC)
  simpa only [bernsteinComputedReward, Fintype.card_fin] using
    h.mono (show terminalRewardHeight (Fintype.card (Fin k)) (Fintype.card (Fin l)) (C + 6) C ≤
      bernsteinComputedInputHeight k l H B by
      simp only [bernsteinComputedInputHeight, Fintype.card_fin, C]
      exact Nat.le_add_left _ _)

/-- The computable LP uses the computed reward in every majorant row. -/
def bernsteinComputedMatrix {k l : ℕ} [Nonempty (Fin k)] [Nonempty (Fin l)]
    (n N J : ℕ) (hn : 2 ≤ n) (M0 ε : ℚ)
    (source : Fin k × Fin l → ℚ) (d₁ : Fin k → Fin k → ℚ) (d₂ : Fin l → Fin l → ℚ)
    (lam : ℚ × ℚ) : RationalBernsteinLP k l n N J :=
  mkRationalBernsteinLP k l n N J hn M0 ε (bernsteinComputedReward source d₁ d₂ lam ε)

theorem bernsteinComputedMatrix_congr {k l n n' N N' J J' : ℕ}
    [Nonempty (Fin k)] [Nonempty (Fin l)] (hn : 2 ≤ n) (hn' : 2 ≤ n')
    (he : n = n') (hN : N = N') (hJ : J = J') (M0 ε : ℚ)
    (source : Fin k × Fin l → ℚ) (d₁ : Fin k → Fin k → ℚ) (d₂ : Fin l → Fin l → ℚ)
    (lam : ℚ × ℚ) :
    let P := bernsteinComputedMatrix n N J hn M0 ε source d₁ d₂ lam
    let Q := bernsteinComputedMatrix n' N' J' hn' M0 ε source d₁ d₂ lam
    P.toEncoded = Q.toEncoded ∧ P.value = Q.value := by
  subst n'
  subst N'
  subst J'
  exact ⟨rfl, rfl⟩

theorem rationalBernsteinMeshes_degree (k l : ℕ) (A M0 ε : ℚ) :
    2 ≤ (rationalBernsteinMeshes k l A M0 ε).n :=
  le_max_left _ _

/-- Bound the longest signed binary coefficient in the actual solver input. -/
theorem bernsteinComputedMatrix_width {k l n N J B s : ℕ}
    [Nonempty (Fin k)] [Nonempty (Fin l)] (hn : 2 ≤ n)
    {source : Fin k × Fin l → ℚ} (hsource : ∀ xy, BernsteinRatHeight (source xy) B)
    {d₁ : Fin k → Fin k → ℚ} (hd₁ : ∀ x y, BernsteinRatHeight (d₁ x y) B)
    {d₂ : Fin l → Fin l → ℚ} (hd₂ : ∀ x y, BernsteinRatHeight (d₂ x y) B)
    {lam : ℚ × ℚ} (hlam₁ : BernsteinRatHeight lam.1 B) (hlam₂ : BernsteinRatHeight lam.2 B)
    {M0 ε : ℚ} (hM0 : BernsteinRatHeight M0 (k * l)) (hε : 0 < ε)
    (hεB : BernsteinRatHeight ε B)
    (hns : n ≤ s) (hNs : N ≤ s) (hJs : 2 * J ≤ s) :
    let Q := bernsteinComputedMatrix n N J hn M0 ε source d₁ d₂ lam
    let B' := bernsteinComputedInputHeight k l s B
    Q.toEncoded.maxBitLength ≤
      4 * bernsteinLPHeightPolynomial ((k - 1) + (l - 1)) (k + l + 3 * s + 2 + B') + 7 := by
  let B' := bernsteinComputedInputHeight k l s B
  let Q := bernsteinComputedMatrix n N J hn M0 ε source d₁ d₂ lam
  let H := bernsteinLPCoefficientHeight k l n N J B'
  have hMB : BernsteinRatHeight M0 B' := hM0.mono (by
    dsimp only [B', bernsteinComputedInputHeight]; omega)
  have hεB' : BernsteinRatHeight ε B' := hεB.mono (by
    dsimp only [B', bernsteinComputedInputHeight]; omega)
  have hF (m : BernsteinSimplexNumerators k l N) :
      BernsteinRatHeight (bernsteinComputedReward source d₁ d₂ lam ε m) B' :=
    bernsteinComputedReward_height hsource hd₁ hd₂ hlam₁ hlam₂ hε hεB
      (hNs.trans (Nat.lt_two_pow_self (n := s)).le) m
  obtain ⟨hA, hb, hc⟩ := rationalBernsteinLP_coefficient_height hn hMB hεB'
    (bernsteinComputedReward source d₁ d₂ lam ε) hF
  have hWidth : Q.toEncoded.maxBitLength ≤ 4 * H + 7 :=
    Q.toEncoded_maxBitLength_le (by omega) (fun i j => (hA i j).bitLength_le)
      (fun i => (hb i).bitLength_le) (fun j => (hc j).bitLength_le)
  have hH : H ≤ bernsteinLPHeightPolynomial ((k - 1) + (l - 1)) (k + l + 3 * s + 2 + B') :=
    bernsteinLPCoefficientHeight_le_polynomial (by omega)
  exact hWidth.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hH) _)

/-- The printed Bernstein LP uses a canonical rational mesh and certified computed reward
values. Its encoded matrix and its cited solver's bound are polynomial in the source-data
height, the inverse tolerance, and the actual continuity slope, for fixed alphabets. -/
theorem theorem4_computed_rational_bernstein_lp {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hd : 1 ≤ (k - 1) + (l - 1)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (source : Fin k × Fin l → ℚ)
        (hsource₀ : ∀ xy, 0 ≤ source xy) (hsource₁ : ∑ xy, source xy = 1)
        (d₁ : Fin k → Fin k → ℚ) (d₂ : Fin l → Fin l → ℚ)
        (_hd₁ : ∀ x y, 0 ≤ d₁ x y) (_hd₂ : ∀ x y, 0 ≤ d₂ x y)
        (_hdiag₁ : ∀ x, d₁ x x = 0) (_hdiag₂ : ∀ x, d₂ x x = 0)
        (lam : ℚ × ℚ) (_hlam : 0 ≤ lam) (ε : ℚ) (_hε : 0 < ε) (_hε₁ : ε ≤ 1)
        (B : ℕ) (_hsource : ∀ xy, BernsteinRatHeight (source xy) B)
        (_hd₁B : ∀ x y, BernsteinRatHeight (d₁ x y) B)
        (_hd₂B : ∀ x y, BernsteinRatHeight (d₂ x y) B)
        (_hlam₁B : BernsteinRatHeight lam.1 B) (_hlam₂B : BernsteinRatHeight lam.2 B)
        (_hεB : BernsteinRatHeight ε B) (solver : KhachiyanBinarySolver),
      letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
      let P := probDistOfRationals source hsource₀ hsource₁
      let M0 : ℚ := Nat.clog 2 (k * l)
      let D₁ := rationalBernsteinDistortionMax hk d₁
      let D₂ := rationalBernsteinDistortionMax hl d₂
      let A := A0Const (Fin k) (Fin l) (D₁ : ℝ) (D₂ : ℝ) ((lam.1 : ℝ), (lam.2 : ℝ))
      let Ahat := rationalBernsteinSlope k l D₁ D₂ lam
      let r := rationalBernsteinMeshes k l Ahat M0 ε
      let matrix := bernsteinComputedMatrix r.n r.N r.J (rationalBernsteinMeshes_degree k l Ahat M0 ε)
        M0 ε source d₁ d₂ lam
      let program := matrix.toEncoded
      let L := solver.solve program
      let G := sconc (terminalReward P (fun x y => (d₁ x y : ℝ)) (fun x y => (d₂ x y : ℝ))
        ((lam.1 : ℝ), (lam.2 : ℝ))) ProbDist.uniform ProbDist.uniform
      let d := (k - 1) + (l - 1)
      let S := Nat.ceil (C * ((A + 9) / (ε : ℝ)) ^ 43)
      let V := S ^ d
      let R := 2 * V + V * (1 + 2 * V)
      let W := 4 * bernsteinLPHeightPolynomial d
        (k + l + 3 * S + 2 + bernsteinComputedInputHeight k l S B) + 7
      (L : ℝ) = matrix.value ∧ G ≤ (L : ℝ) ∧ (L : ℝ) ≤ G + (5 / 8 : ℝ) * (ε : ℝ) ∧
      (L : ℝ) < G + (ε : ℝ) ∧
      program.numVariables ≤ V ∧ program.numConstraints ≤ R ∧ program.maxBitLength ≤ W ∧
      (S : ℝ) ≤ C * ((A + 9) / (ε : ℝ)) ^ 43 + 1 ∧
      Nonempty (Turing.TM2OutputsInTime solver.machine.tm
        (program.encode.map solver.machine.inputAlphabet.symm)
        (some ((encodeRational L).map solver.machine.outputAlphabet.symm))
        (solver.prefactor * (V + R + W + 1) ^ solver.degree)) ∧
      (∃ c, program.feasible c) ∧ program.objectiveBoundedBelow ∧
      r.n + 1 ≤ S ∧ r.N + 1 ≤ S ∧ 2 * r.J + 1 ≤ S := by
  let M0 : ℚ := Nat.clog 2 (k * l)
  have hkl : 1 < k * l := by
    by_cases h : 2 ≤ k
    · exact (show 1 < k * 1 by omega).trans_le (Nat.mul_le_mul_left k hl)
    · have hk1 : k = 1 := by omega
      rw [hk1, Nat.one_mul]
      omega
  have hMpos : 0 < (M0 : ℝ) := by
    dsimp only [M0]
    exact_mod_cast Nat.clog_pos (by decide : 1 < 2) hkl
  have hMlog : log2 ((k : ℝ) * (l : ℝ)) ≤ (M0 : ℝ) := by
    simpa only [M0, Rat.cast_natCast, bernsteinM0_eq hk hl] using
      (Nat.le_ceil (log2 ((k : ℝ) * (l : ℝ))))
  have hMheight : BernsteinRatHeight M0 (k * l) := by
    apply BernsteinRatHeight.natCast
    exact (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := k * l)).le).trans
      (Nat.lt_two_pow_self (n := k * l)).le
  obtain ⟨C, hC, hsize⟩ := mkBernsteinLPParams_size_bound hk hl hd (M0 : ℝ) hMpos
  refine ⟨C, hC, ?_⟩
  intro source hsource₀ hsource₁ d₁ d₂ hd₁ hd₂ hdiag₁ hdiag₂ lam hlam ε hε hε₁ B
    hsource hd₁B hd₂B hlam₁B hlam₂B hεB solver
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let P := probDistOfRationals source hsource₀ hsource₁
  let D₁ := rationalBernsteinDistortionMax hk d₁
  let D₂ := rationalBernsteinDistortionMax hl d₂
  let lamReal : ℝ × ℝ := ((lam.1 : ℝ), (lam.2 : ℝ))
  let A := A0Const (Fin k) (Fin l) (D₁ : ℝ) (D₂ : ℝ) lamReal
  let Ahat := rationalBernsteinSlope k l D₁ D₂ lam
  let r := rationalBernsteinMeshes k l Ahat M0 ε
  let matrix := bernsteinComputedMatrix r.n r.N r.J (rationalBernsteinMeshes_degree k l Ahat M0 ε)
    M0 ε source d₁ d₂ lam
  let d := (k - 1) + (l - 1)
  let Sreal := C * ((A + 9) / (ε : ℝ)) ^ 43
  let S := Nat.ceil Sreal
  let V := S ^ d
  let R := 2 * V + V * (1 + 2 * V)
  let B' := bernsteinComputedInputHeight k l S B
  let W := 4 * bernsteinLPHeightPolynomial d (k + l + 3 * S + 2 + B') + 7
  let G := sconc (terminalReward P (fun x y => (d₁ x y : ℝ)) (fun x y => (d₂ x y : ℝ))
    lamReal) ProbDist.uniform ProbDist.uniform
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hεR₁ : (ε : ℝ) ≤ 1 := by exact_mod_cast hε₁
  have hlamReal : 0 ≤ lamReal := by
    constructor
    · change (0 : ℝ) ≤ (lam.1 : ℝ)
      exact Rat.cast_nonneg.mpr hlam.1
    · change (0 : ℝ) ≤ (lam.2 : ℝ)
      exact Rat.cast_nonneg.mpr hlam.2
  have hD₁ : 0 ≤ (D₁ : ℝ) := by
    exact_mod_cast (hd₁ (⟨0, hk⟩ : Fin k) ⟨0, hk⟩).trans
      (le_rationalBernsteinDistortionMax hk d₁ ⟨0, hk⟩ ⟨0, hk⟩)
  have hD₂ : 0 ≤ (D₂ : ℝ) := by
    exact_mod_cast (hd₂ (⟨0, hl⟩ : Fin l) ⟨0, hl⟩).trans
      (le_rationalBernsteinDistortionMax hl d₂ ⟨0, hl⟩ ⟨0, hl⟩)
  have hA : 0 ≤ A := by
    have hprod : (1 : ℝ) ≤ (k : ℝ) * (l : ℝ) := by exact_mod_cast hkl.le
    have hlog : 0 ≤ log2 ((k : ℝ) * (l : ℝ)) :=
      div_nonneg (Real.log_nonneg hprod) (Real.log_nonneg (by norm_num))
    simpa only [A, A0Const, Fintype.card_fin] using
      add_nonneg (add_nonneg hlog (mul_nonneg hlamReal.1 hD₁)) (mul_nonneg hlamReal.2 hD₂)
  have hsl : A ≤ (Ahat : ℝ) ∧ (Ahat : ℝ) ≤ A + 1 :=
    rationalBernsteinSlope_bounds hk hl D₁ D₂ lam
  have hAhat : 0 ≤ (Ahat : ℝ) := hA.trans hsl.1
  let p' := mkBernsteinLPParams hk hl hd hεR hεR₁ hMpos hAhat
  let p := p'.weakenSlope hA hsl.1
  obtain ⟨_, hn, hN, hJ⟩ := rationalBernsteinMeshes_eq hk hl hd hAhat hMpos hεR hεR₁
  change r.n = p.n at hn
  change r.N = p.N at hN
  change r.J = p.J at hJ
  let S₀ := C * (((Ahat : ℝ) + 8) / (ε : ℝ)) ^ 43
  obtain ⟨hns, hNs, hJs, _, _⟩ := hsize hAhat hεR hεR₁
  change (p.n : ℝ) + 1 ≤ S₀ at hns
  change (p.N : ℝ) + 1 ≤ S₀ at hNs
  change 2 * (p.J : ℝ) + 1 ≤ S₀ at hJs
  have hslope : S₀ ≤ Sreal :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (by linarith only [hsl.2]) hεR.le) _) (zero_le_one.trans hC)
  have hSreal : Sreal ≤ (S : ℝ) := Nat.le_ceil _
  have hSS := hslope.trans hSreal
  have hnS : r.n + 1 ≤ S := by rw [hn]; exact_mod_cast hns.trans hSS
  have hNS : r.N + 1 ≤ S := by rw [hN]; exact_mod_cast hNs.trans hSS
  have hJS : 2 * r.J + 1 ≤ S := by rw [hJ]; exact_mod_cast hJs.trans hSS
  have hVars : matrix.toEncoded.numVariables ≤ V := Nat.pow_le_pow_left hnS _
  have hRows : matrix.toEncoded.numConstraints ≤ R := paddedBernsteinRowCount_le hnS hNS hJS
  have hWidth : matrix.toEncoded.maxBitLength ≤ W :=
    bernsteinComputedMatrix_width _ hsource hd₁B hd₂B hlam₁B hlam₂B hMheight hε hεB
      (by omega) (by omega) (by omega)
  have hMheight' : BernsteinRatHeight M0 B' := hMheight.mono (by
    dsimp only [B', bernsteinComputedInputHeight]; omega)
  have hεheight' : BernsteinRatHeight ε B' := hεB.mono (by
    dsimp only [B', bernsteinComputedInputHeight]; omega)
  have hNp : p.N ≤ S := by rw [← hN]; omega
  have hFheight (m : BernsteinSimplexNumerators k l p.N) :
      BernsteinRatHeight (bernsteinComputedReward source d₁ d₂ lam ε m) B' :=
    bernsteinComputedReward_height hsource hd₁B hd₂B hlam₁B hlam₂B hε hεB
      (hNp.trans (Nat.lt_two_pow_self (n := S)).le) m
  have hd₁R (x y : Fin k) : 0 ≤ (d₁ x y : ℝ) ∧ (d₁ x y : ℝ) ≤ (D₁ : ℝ) := by
    exact ⟨by exact_mod_cast hd₁ x y, by exact_mod_cast le_rationalBernsteinDistortionMax hk d₁ x y⟩
  have hd₂R (x y : Fin l) : 0 ≤ (d₂ x y : ℝ) ∧ (d₂ x y : ℝ) ≤ (D₂ : ℝ) := by
    exact ⟨by exact_mod_cast hd₂ x y, by exact_mod_cast le_rationalBernsteinDistortionMax hl d₂ x y⟩
  let otherMatrix := bernsteinComputedMatrix p.n p.N p.J p.hn2 M0 ε source d₁ d₂ lam
  obtain ⟨hProgram, hObjective⟩ := bernsteinComputedMatrix_congr
    (rationalBernsteinMeshes_degree k l Ahat M0 ε) p.hn2 hn hN hJ M0 ε source d₁ d₂ lam
  change matrix.toEncoded = otherMatrix.toEncoded at hProgram
  change matrix.value = otherMatrix.value at hObjective
  have hSolver := theorem4_rational_bernstein_solver hk hl hd P
    (fun x y => (d₁ x y : ℝ)) (fun x y => (d₂ x y : ℝ))
    hd₁R hd₂R (fun x => by exact_mod_cast hdiag₁ x) (fun x => by exact_mod_cast hdiag₂ x)
    hlamReal hMlog p (bernsteinComputedReward source d₁ d₂ lam ε)
    (fun m => bernsteinComputedReward_spec hk hl p.hN1 P source (fun _ => rfl)
      d₁ d₂ lam hε m) hMheight' hεheight' hFheight solver
  change (solver.solve otherMatrix.toEncoded : ℝ) = otherMatrix.value ∧
    G ≤ (solver.solve otherMatrix.toEncoded : ℝ) ∧
    (solver.solve otherMatrix.toEncoded : ℝ) ≤ G + (5 / 8 : ℝ) * (ε : ℝ) ∧
    (solver.solve otherMatrix.toEncoded : ℝ) < G + (ε : ℝ) ∧
    Nonempty (Turing.TM2OutputsInTime solver.machine.tm
      (otherMatrix.toEncoded.encode.map solver.machine.inputAlphabet.symm)
      (some ((encodeRational (solver.solve otherMatrix.toEncoded)).map solver.machine.outputAlphabet.symm))
      (solver.prefactor * (otherMatrix.toEncoded.numVariables + otherMatrix.toEncoded.numConstraints +
        otherMatrix.toEncoded.maxBitLength + 1) ^ solver.degree)) ∧
    (∃ c, otherMatrix.toEncoded.feasible c) ∧ otherMatrix.toEncoded.objectiveBoundedBelow at hSolver
  rw [← hProgram, ← hObjective] at hSolver
  obtain ⟨hValue, hGlo, hGhi, hGstrict, ⟨hTime⟩, hFeasible, hBdd⟩ := hSolver
  have hBudget : solver.prefactor * (matrix.toEncoded.numVariables + matrix.toEncoded.numConstraints +
        matrix.toEncoded.maxBitLength + 1) ^ solver.degree ≤
      solver.prefactor * (V + R + W + 1) ^ solver.degree := by
    have hSum := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hVars hRows) hWidth) 1
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSum _)
  have hCeil : (S : ℝ) ≤ Sreal + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Sreal)).le
  exact ⟨hValue, hGlo, hGhi, hGstrict, hVars, hRows, hWidth, hCeil,
    ⟨⟨hTime.toEvalsTo, hTime.steps_le_m.trans hBudget⟩⟩, hFeasible, hBdd, hnS, hNS, hJS⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
