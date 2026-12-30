import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RoundComplexity

/-! # Explicit round complexity on the zero-distortion face (Corollary 1) -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory

/-- The distortion increment before clipping to the positive thresholds. -/
noncomputable def zeroFaceRepairBudget (K pmin dminPos ε : ℝ) : ℝ :=
  (pmin * dminPos / 2) * (roundLogInverse (16 * K / ε) / K) ^ 2

/-- Use a harmonic combination with the positive thresholds. The reciprocal of a
zero threshold contributes zero, so the same expression also works when both vanish. -/
noncomputable def zeroFaceRoundScale (K pmin dminPos ε : ℝ) (D : ℝ × ℝ) : ℝ :=
  ((zeroFaceRepairBudget K pmin dminPos ε)⁻¹ + D.1⁻¹ + D.2⁻¹)⁻¹

/-- Apply the interior inversion at half tolerance after smoothing, and add three
rounds to repair the zero-distortion constraints. -/
noncomputable def explicitRoundBoundZeroFace (k l : ℕ)
    (Dmax pmin dminPos ε : ℝ) (D : ℝ × ℝ) : ℕ :=
  explicitRoundBoundInteriorSharp k l
    (log2 (k * l : ℝ) * (1 + Dmax / zeroFaceRoundScale (k * l : ℝ) pmin dminPos ε D))
    (ε / 2) + 3

private lemma zeroFaceRepairBudget_pos {K p d ε : ℝ} (hK : 1 ≤ K)
    (hp : 0 < p) (hd : 0 < d) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    0 < zeroFaceRepairBudget K p d ε := by
  have hx : 4 ≤ 16 * K / ε := by rw [le_div_iff₀ hε]; linarith
  have hs := (roundLogInverse_spec hx).1
  have hK₀ : 0 < K := by linarith
  unfold zeroFaceRepairBudget
  positivity

private lemma zeroFaceRoundScale_spec {K p d ε : ℝ} {D : ℝ × ℝ}
    (hK : 1 ≤ K) (hp : 0 < p) (hd : 0 < d) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hD₁ : 0 ≤ D.1) (hD₂ : 0 ≤ D.2) :
    0 < zeroFaceRoundScale K p d ε D ∧
      zeroFaceRoundScale K p d ε D ≤ zeroFaceRepairBudget K p d ε ∧
      (0 < D.1 → zeroFaceRoundScale K p d ε D ≤ D.1) ∧
      (0 < D.2 → zeroFaceRoundScale K p d ε D ≤ D.2) := by
  let u := zeroFaceRepairBudget K p d ε
  have hu : 0 < u := zeroFaceRepairBudget_pos hK hp hd hε hε₁
  have h1 : 0 ≤ D.1⁻¹ := inv_nonneg.mpr hD₁
  have h2 : 0 ≤ D.2⁻¹ := inv_nonneg.mpr hD₂
  change 0 < (u⁻¹ + D.1⁻¹ + D.2⁻¹)⁻¹ ∧
    (u⁻¹ + D.1⁻¹ + D.2⁻¹)⁻¹ ≤ u ∧
    (0 < D.1 → (u⁻¹ + D.1⁻¹ + D.2⁻¹)⁻¹ ≤ D.1) ∧
    (0 < D.2 → (u⁻¹ + D.1⁻¹ + D.2⁻¹)⁻¹ ≤ D.2)
  refine ⟨inv_pos.mpr (by positivity), ?_, ?_, ?_⟩
  · simpa using inv_anti₀ (inv_pos.mpr hu) (show u⁻¹ ≤ u⁻¹ + D.1⁻¹ + D.2⁻¹ by linarith)
  · intro h
    simpa using inv_anti₀ (inv_pos.mpr h) (show D.1⁻¹ ≤ u⁻¹ + D.1⁻¹ + D.2⁻¹ by linarith [inv_pos.mpr hu])
  · intro h
    simpa using inv_anti₀ (inv_pos.mpr h) (show D.2⁻¹ ≤ u⁻¹ + D.1⁻¹ + D.2⁻¹ by linarith [inv_pos.mpr hu])

private lemma log2_le_twice_sub_one_for_round_bound {x : ℝ} (hx : 1 ≤ x) :
    log2 x ≤ 2 * (x - 1) := by
  have hx₀ : 0 < x := by linarith
  unfold log2
  rw [div_le_iff₀ (Real.log_pos (by norm_num))]
  have h := mul_le_mul_of_nonneg_left half_le_log_two_for_round_bound
    (show 0 ≤ 2 * (x - 1) by linarith)
  linarith [Real.log_le_sub_one_of_pos hx₀]

private lemma zeroFaceRepairBudget_error {K p d ε : ℝ} (hK : 1 ≤ K)
    (hp : 0 < p) (hd : 0 < d) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    psiRepair K p d (2 * zeroFaceRepairBudget K p d ε) ≤ ε / 2 := by
  let x := 16 * K / ε
  let w := roundLogInverse x
  let u := zeroFaceRepairBudget K p d ε
  have hK₀ : 0 < K := by linarith
  have hx : 4 ≤ x := by dsimp [x]; rw [le_div_iff₀ hε]; linarith
  have ⟨hw₀, hw₄, hwx, hwlog⟩ := roundLogInverse_spec hx
  change 0 < w at hw₀
  change w ≤ 1 / 4 at hw₄
  change w ≤ 1 / x at hwx
  change w * log2 (Real.exp 1 / w) ≤ 4 / x at hwlog
  have hw₂ : w ≤ 1 / 2 := hw₄.trans (by norm_num)
  have hθ : thetaRepair K p d (2 * u) = w := by
    unfold thetaRepair
    have harg : (2 * u) / (p * d) = (w / K) ^ 2 := by
      change (2 * ((p * d / 2) * (w / K) ^ 2)) / (p * d) = _
      field_simp [hp.ne', hd.ne']
      <;> ring
    rw [harg, Real.sqrt_sq (by positivity)]
    rw [show K * (w / K) = w by field_simp [hK₀.ne']]
    exact min_eq_right (hw₂.trans (by norm_num))
  have hlog : log2 3 + log2 K ≤ 4 * K := by
    linarith [log2_le_twice_sub_one_for_round_bound (by norm_num : (1 : ℝ) ≤ 3),
      log2_le_twice_sub_one_for_round_bound hK]
  have hscaled_log : w * (log2 3 + log2 K) ≤ (1 / x) * (4 * K) :=
    (mul_le_mul_of_nonneg_left hlog hw₀.le).trans
      (mul_le_mul_of_nonneg_right hwx (by positivity))
  change psiRepair K p d (2 * u) ≤ ε / 2
  unfold psiRepair
  rw [hθ]
  dsimp only
  rw [min_eq_left hw₂]
  calc
    min (log2 K) (binaryEntropy w + w * (log2 3 + log2 K)) ≤
        binaryEntropy w + w * (log2 3 + log2 K) := min_le_right _ _
    _ ≤ 4 / x + (1 / x) * (4 * K) :=
      add_le_add ((binaryEntropy_le_mul_log2_exp_div hw₀ (hw₂.trans (by norm_num))).trans hwlog)
        hscaled_log
    _ = (4 + 4 * K) / x := by ring
    _ ≤ (8 * K) / x := div_le_div_of_nonneg_right (by linarith) (by linarith)
    _ = ε / 2 := by
      dsimp [x]
      field_simp [hK₀.ne', hε.ne']
      norm_num

/-- Invoking Theorem 3(b) at this explicit increment spends at most half of the
error budget on zero-distortion repair. -/
theorem zeroFaceRoundScale_repair {K p d ε : ℝ} {D : ℝ × ℝ}
    (hK : 1 ≤ K) (hp : 0 < p) (hd : 0 < d) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hD₁ : 0 ≤ D.1) (hD₂ : 0 ≤ D.2) :
    let t := zeroFaceRoundScale K p d ε D
    let cardJ : ℝ := (if D.1 = 0 then 1 else 0) + (if D.2 = 0 then 1 else 0)
    0 < t ∧ (0 < D.1 → t ≤ D.1) ∧ (0 < D.2 → t ≤ D.2) ∧
      psiRepair K p d (cardJ * t) ≤ ε / 2 := by
  dsimp only
  let t := zeroFaceRoundScale K p d ε D
  let u := zeroFaceRepairBudget K p d ε
  let cardJ : ℝ := (if D.1 = 0 then 1 else 0) + (if D.2 = 0 then 1 else 0)
  obtain ⟨ht₀, htu, ht1, ht2⟩ := zeroFaceRoundScale_spec hK hp hd hε hε₁ hD₁ hD₂
  have hcard : cardJ ≤ 2 := by dsimp [cardJ]; split_ifs <;> norm_num
  have hτ : cardJ * t ≤ 2 * u := by
    calc
      cardJ * t ≤ 2 * t := mul_le_mul_of_nonneg_right hcard ht₀.le
      _ ≤ 2 * u := mul_le_mul_of_nonneg_left htu (by norm_num)
  exact ⟨ht₀, ht1, ht2,
    (psiRepair_mono hK hp hd hτ).trans (zeroFaceRepairBudget_error hK hp hd hε hε₁)⟩

/-- Multiplicative parameter bound for the smoothed interior penalty. Only the
source-mass inverse and the distortion ratios of Corollary 1 enter it. -/
noncomputable def zeroFaceRoundGrowth (K Dmax p d : ℝ) (D : ℝ × ℝ) : ℝ :=
  1 + Dmax / D.1 + Dmax / D.2 + (2 * K ^ 2 * (16 * K) ^ 2) * (Dmax / d / p)

/-- The log factor in the entropy part of the zero-face bound. -/
noncomputable def zeroFaceRepairLog (K ε : ℝ) : ℝ :=
  1 + Real.log (16 * K / ε)

private lemma zeroFaceRoundPenalty_le {K Dmax p d ε : ℝ} {D : ℝ × ℝ}
    (hK : 1 ≤ K) (hDmax : 0 ≤ Dmax) (hp : 0 < p) (hd : 0 < d)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hD₁ : 0 ≤ D.1) (hD₂ : 0 ≤ D.2) :
    1 + Dmax / zeroFaceRoundScale K p d ε D ≤
      zeroFaceRoundGrowth K Dmax p d D * (zeroFaceRepairLog K ε / ε) ^ 2 := by
  let L := zeroFaceRepairLog K ε
  let S := 1 + Dmax / D.1 + Dmax / D.2
  let R := (2 * K ^ 2 * (16 * K) ^ 2) * (Dmax / d / p)
  let B := (L / ε) ^ 2
  have hK₀ : 0 < K := by linarith
  have hL : 1 ≤ L := by
    have hx : 1 ≤ 16 * K / ε := by rw [le_div_iff₀ hε]; linarith
    dsimp [L, zeroFaceRepairLog]
    linarith [Real.log_nonneg hx]
  have hL₀ : 0 < L := by linarith
  have hB : 1 ≤ B := by
    apply one_le_pow₀
    rw [le_div_iff₀ hε]
    linarith
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hrecip : Dmax / zeroFaceRepairBudget K p d ε = R * B := by
    change Dmax / ((p * d / 2) * (((16 * K / ε) * L)⁻¹ / K) ^ 2) = R * B
    dsimp [R, B]
    field_simp [hK₀.ne', hp.ne', hd.ne', hε.ne', hL₀.ne']
  have hA : 1 + Dmax / zeroFaceRoundScale K p d ε D = S + R * B := by
    unfold zeroFaceRoundScale
    rw [div_eq_mul_inv, inv_inv]
    calc
      1 + Dmax * ((zeroFaceRepairBudget K p d ε)⁻¹ + D.1⁻¹ + D.2⁻¹) =
          S + Dmax / zeroFaceRepairBudget K p d ε := by dsimp [S]; simp only [div_eq_mul_inv]; ring
      _ = S + R * B := by rw [hrecip]
  rw [hA]
  change S + R * B ≤ (S + R) * B
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right hS hB) le_rfl

/-- Explicit soft-O bound on the zero face. The exponent of the inverse tolerance
outside the two logarithms is `3 * (k + l) + 1`. -/
theorem explicitRoundBoundZeroFace_size {k l : ℕ} {Dmax p d ε : ℝ} {D : ℝ × ℝ}
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hDmax : 0 ≤ Dmax) (hp : 0 < p) (hd : 0 < d)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hD₁ : 0 ≤ D.1) (hD₂ : 0 ≤ D.2) :
    let K : ℝ := (k * l : ℝ)
    let M := log2 K
    let N := k + l
    let Z := zeroFaceRoundGrowth K Dmax p d D
    let L := zeroFaceRepairLog K ε
    let Abar := M * Z * (L / ε) ^ 2
    let L' := 1 + Real.log (128 * K * Abar / ε)
    (explicitRoundBoundZeroFace k l Dmax p d ε D : ℝ) ≤
      8 + ((kappaConst k l * M / 8) * (M * Z) ^ N *
        (128 * K * L') ^ (N + 1) * L ^ (2 * N)) / ε ^ (3 * N + 1) := by
  dsimp only
  let K : ℝ := (k * l : ℝ)
  let M := log2 K
  let N := k + l
  let t := zeroFaceRoundScale K p d ε D
  let A := M * (1 + Dmax / t)
  let Z := zeroFaceRoundGrowth K Dmax p d D
  let L := zeroFaceRepairLog K ε
  let Abar := M * Z * (L / ε) ^ 2
  let L' := 1 + Real.log (128 * K * Abar / ε)
  let C := interiorRoundFactor k l A (ε / 2)
  let Cbar := (128 * K * L') / ε
  have hK₄ : 4 ≤ K := round_card_product_ge_four hk hl
  have hK : 1 ≤ K := by linarith
  have hM : 1 ≤ M := round_log_card_ge_one hk hl
  have hM₀ : 0 < M := by linarith
  have hκ := kappaConst_pos hk hl
  have ht : 0 < t := (zeroFaceRoundScale_spec hK hp hd hε hε₁ hD₁ hD₂).1
  have hA : 1 ≤ A := hM.trans (le_mul_of_one_le_right hM₀.le
    (by linarith [div_nonneg hDmax ht.le] : 1 ≤ 1 + Dmax / t))
  have hA₀ : 0 < A := by linarith
  have hle : A ≤ Abar := by
    calc
      A ≤ M * (Z * (L / ε) ^ 2) := mul_le_mul_of_nonneg_left
        (zeroFaceRoundPenalty_le hK hDmax hp hd hε hε₁ hD₁ hD₂) hM₀.le
      _ = Abar := by dsimp only [Abar]; ring
  have hpow := pow_le_pow_left₀ hA₀.le hle N
  have hCdef : C = (128 * K * (1 + Real.log (128 * K * A / ε))) / ε := by
    have harg : 64 * (k * l : ℝ) * A / (ε / 2) = 128 * K * A / ε := by dsimp [K]; ring
    unfold C interiorRoundFactor
    rw [harg]
    dsimp only [K]
    ring
  have hC₀ : 0 ≤ C := by
    rw [hCdef]
    have hK₀ : 0 < K := by linarith
    have hx : 1 ≤ 128 * K * A / ε := by
      rw [le_div_iff₀ hε, one_mul]
      nlinarith [mul_nonneg (show 0 ≤ K - 1 by linarith) (show 0 ≤ A - 1 by linarith)]
    have hlog : 0 ≤ 1 + Real.log (128 * K * A / ε) := by linarith [Real.log_nonneg hx]
    positivity
  have hC_le : C ≤ Cbar := by
    rw [hCdef]
    dsimp only [Cbar, L']
    have hlog := Real.log_le_log (by positivity : 0 < 128 * K * A / ε)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ 128 * K)) hε.le)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) (by linarith : 0 ≤ 128 * K)) hε.le
  have hCpow := pow_le_pow_left₀ hC₀ hC_le (N + 1)
  have hcount := explicitRoundBoundInteriorSharp_size hk hl hA (half_pos hε)
    (show ε / 2 ≤ 1 by linarith)
  have hcoef : 0 ≤ kappaConst k l * M / 8 := by positivity
  have hcount' : (explicitRoundBoundZeroFace k l Dmax p d ε D : ℝ) ≤
      8 + (kappaConst k l * M / 8) * Abar ^ N * Cbar ^ (N + 1) := by
    change ((explicitRoundBoundInteriorSharp k l A (ε / 2) + 3 : ℕ) : ℝ) ≤ _
    push_cast
    have hinv := mul_le_mul_of_nonneg_left hpow hcoef
    have hinv' := (mul_le_mul_of_nonneg_right hinv (pow_nonneg hC₀ _)).trans
      (mul_le_mul_of_nonneg_left hCpow
        (mul_nonneg hcoef (pow_nonneg (hA₀.le.trans hle) _)))
    change (explicitRoundBoundInteriorSharp k l A (ε / 2) : ℝ) ≤
      5 + (kappaConst k l * M / 8) * A ^ N * C ^ (N + 1) at hcount
    linarith
  refine hcount'.trans_eq ?_
  change 8 + (kappaConst k l * M / 8) * (M * Z * (L / ε) ^ 2) ^ N *
      ((128 * K * L') / ε) ^ (N + 1) =
    8 + ((kappaConst k l * M / 8) * (M * Z) ^ N *
      (128 * K * L') ^ (N + 1) * L ^ (2 * N)) / ε ^ (3 * N + 1)
  rw [mul_pow (M * Z), ← pow_mul, div_pow, div_pow]
  rw [show 3 * N + 1 = 2 * N + (N + 1) by omega, pow_add]
  field_simp [hε.ne']
  ring

/-- Corollary 1 with an explicit round count and its logarithmic size bound in
both cases. Positive lower bounds on zero-threshold positive distortion
entries suffice, so a zero distortion table imposes no condition. -/
theorem corollary1_round_complexity_bound_sharp {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (hk : 2 ≤ Fintype.card X) (hl : 2 ≤ Fintype.card Y)
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    {Dmax : ℝ} (hd₁ : ∀ x x', 0 ≤ d₁ x x' ∧ d₁ x x' ≤ Dmax)
    (hd₂ : ∀ y y', 0 ≤ d₂ y y' ∧ d₂ y y' ≤ Dmax)
    (hd₁_diag : ∀ x, d₁ x x = 0) (hd₂_diag : ∀ y, d₂ y y = 0)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let k := Fintype.card X
    let l := Fintype.card Y
    let K : ℝ := (k * l : ℝ)
    let M := log2 K
    let N := k + l
    (∀ (D : ℝ × ℝ), 0 < D.1 → 0 < D.2 → ∀ turn : Bool,
      let Δ := 1 + Dmax / min D.1 D.2
      let A := M * Δ
      let Q := explicitRoundBoundInteriorSharp k l A ε
      4 ≤ Q ∧ rSumAlt P d₁ d₂ Q turn D ≤ rSumStar P d₁ d₂ D + ε ∧
      (Q : ℝ) ≤ 5 + (kappaConst k l * M ^ (N + 1) / 8) * Δ ^ N *
        interiorRoundFactor k l A ε ^ (N + 1)) ∧
    (∀ (D : ℝ × ℝ), 0 ≤ D.1 → 0 ≤ D.2 → (D.1 = 0 ∨ D.2 = 0) →
      ∀ {pmin dminPos : ℝ}, 0 < pmin → 0 < dminPos →
      (∀ x y, 0 < P.pmf (x, y) → pmin ≤ P.pmf (x, y)) →
      (∀ x x', D.1 = 0 → 0 < d₁ x x' → dminPos ≤ d₁ x x') →
      (∀ y y', D.2 = 0 → 0 < d₂ y y' → dminPos ≤ d₂ y y') →
      ∀ turn : Bool,
      let Z := zeroFaceRoundGrowth K Dmax pmin dminPos D
      let L := zeroFaceRepairLog K ε
      let Abar := M * Z * (L / ε) ^ 2
      let L' := 1 + Real.log (128 * K * Abar / ε)
      let Q := explicitRoundBoundZeroFace k l Dmax pmin dminPos ε D
      7 ≤ Q ∧ rSumAlt P d₁ d₂ Q turn D ≤ rSumStar P d₁ d₂ D + ε ∧
      (Q : ℝ) ≤ 8 + ((kappaConst k l * M / 8) * (M * Z) ^ N *
        (128 * K * L') ^ (N + 1) * L ^ (2 * N)) / ε ^ (3 * N + 1)) := by
  dsimp only
  let k := Fintype.card X
  let l := Fintype.card Y
  let K : ℝ := (k * l : ℝ)
  let M := log2 K
  let N := k + l
  have hK₄ : 4 ≤ K := round_card_product_ge_four hk hl
  have hK : 1 ≤ K := by linarith
  have hM : 1 ≤ M := round_log_card_ge_one hk hl
  have hDmax : 0 ≤ Dmax := (hd₁ (Classical.arbitrary X) (Classical.arbitrary X)).1.trans
    (hd₁ (Classical.arbitrary X) (Classical.arbitrary X)).2
  have hThm3 := theorem3_operational_convergence_rates hk hl P d₁ d₂ hd₁ hd₂ hd₁_diag hd₂_diag
  constructor
  · intro D hD₁ hD₂ turn
    let Δ := 1 + Dmax / min D.1 D.2
    let A := M * Δ
    let Q := explicitRoundBoundInteriorSharp k l A ε
    have hΔ : 1 ≤ Δ := by dsimp only [Δ]; linarith [div_nonneg hDmax (lt_min hD₁ hD₂).le]
    have hA : 1 ≤ A := hM.trans (le_mul_of_one_le_right (by linarith : 0 ≤ M) hΔ)
    have hQ : 4 ≤ Q := by dsimp [Q, explicitRoundBoundInteriorSharp]; omega
    have hE := explicitRoundBoundInteriorSharp_error hk hl hA hε hε₁
    have hrate := (hThm3.1 D hD₁ hD₂ Q hQ turn).2
    change K * errorRateE (Q - 1) k l A ≤ ε at hE
    change rSumAlt P d₁ d₂ Q turn D - rSumStar P d₁ d₂ D ≤
      K * errorRateE (Q - 1) k l A at hrate
    refine ⟨hQ, by linarith, ?_⟩
    have hsize := explicitRoundBoundInteriorSharp_size hk hl hA hε hε₁
    change (Q : ℝ) ≤ 5 + (kappaConst k l * M ^ (N + 1) / 8) * Δ ^ N *
      interiorRoundFactor k l A ε ^ (N + 1)
    have heq : (kappaConst k l * M ^ (N + 1) / 8) * Δ ^ N =
        (kappaConst k l * M / 8) * A ^ N := by
      rw [show A = M * Δ from rfl, mul_pow, pow_succ M N]
      ring
    rw [heq]
    exact hsize
  · intro D hD₁ hD₂ hJ pmin dminPos hp hd hPmin hd₁min hd₂min turn
    let t := zeroFaceRoundScale K pmin dminPos ε D
    let A := M * (1 + Dmax / t)
    let Q₀ := explicitRoundBoundInteriorSharp k l A (ε / 2)
    let Q := explicitRoundBoundZeroFace k l Dmax pmin dminPos ε D
    let cardJ : ℝ := (if D.1 = 0 then 1 else 0) + (if D.2 = 0 then 1 else 0)
    obtain ⟨ht, ht₁, ht₂, hψ⟩ := zeroFaceRoundScale_repair hK hp hd hε hε₁ hD₁ hD₂
    have hA : 1 ≤ A := hM.trans (le_mul_of_one_le_right (by linarith : 0 ≤ M)
      (by linarith [div_nonneg hDmax ht.le] : 1 ≤ 1 + Dmax / t))
    have hQ₀ : 4 ≤ Q₀ := by dsimp [Q₀, explicitRoundBoundInteriorSharp]; omega
    have hQeq : Q = Q₀ + 3 := rfl
    have hQ : 7 ≤ Q := by omega
    have hsub : Q - 4 = Q₀ - 1 := by omega
    have hE := explicitRoundBoundInteriorSharp_error hk hl hA (half_pos hε)
      (show ε / 2 ≤ 1 by linarith)
    have hrate := (hThm3.2 D hD₁ hD₂ hJ hp hd hPmin hd₁min hd₂min t ht ht₁ ht₂ Q hQ turn).2
    change K * errorRateE (Q₀ - 1) k l A ≤ ε / 2 at hE
    change psiRepair K pmin dminPos (cardJ * t) ≤ ε / 2 at hψ
    change rSumAlt P d₁ d₂ Q turn D - rSumStar P d₁ d₂ D ≤
      K * errorRateE (Q - 4) k l A + psiRepair K pmin dminPos (cardJ * t) at hrate
    rw [hsub] at hrate
    exact ⟨hQ, by linarith,
      explicitRoundBoundZeroFace_size hk hl hDmax hp hd hε hε₁ hD₁ hD₂⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
