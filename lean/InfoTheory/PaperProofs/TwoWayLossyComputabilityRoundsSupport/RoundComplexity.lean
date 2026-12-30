import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.ConvergenceRates
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RoundBoundLog

/-! # Sharp explicit inversion of the operational finite-round estimates (Corollary 1) -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory

/-- The error tolerance contributes one inverse power and one logarithm to each factor. -/
noncomputable def interiorRoundFactor (k l : ℕ) (A ε : ℝ) : ℝ :=
  (64 * (k * l : ℝ) / ε) * (1 + Real.log (64 * (k * l : ℝ) * A / ε))

private noncomputable def interiorRoundMass (k l : ℕ) (A ε : ℝ) : ℝ :=
  (kappaConst k l * log2 (k * l : ℝ) / 8) * A ^ (k + l) *
    interiorRoundFactor k l A ε ^ (k + l + 1)

/-- Distribution-free interior round count with exponents `k + l` in the penalty
bound and `k + l + 1` in the inverse error tolerance, up to logarithms. -/
noncomputable def explicitRoundBoundInteriorSharp (k l : ℕ) (A ε : ℝ) : ℕ :=
  Nat.ceil (interiorRoundMass k l A ε) + 4

lemma round_card_product_ge_four {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    (4 : ℝ) ≤ (k * l : ℝ) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  nlinarith

lemma round_log_card_ge_one {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    1 ≤ log2 (k * l : ℝ) := by
  unfold log2
  rw [le_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
  exact Real.log_le_log (by norm_num) ((by norm_num : (2 : ℝ) ≤ 4).trans
    (round_card_product_ge_four hk hl))

private lemma interiorRoundFactor_pos {k l : ℕ} {A ε : ℝ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hA : 1 ≤ A) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    0 < interiorRoundFactor k l A ε := by
  have hK := round_card_product_ge_four hk hl
  have hx : 1 ≤ 64 * (k * l : ℝ) * A / ε := by
    rw [le_div_iff₀ hε, one_mul]
    nlinarith [mul_nonneg (show 0 ≤ (k * l : ℝ) - 4 by linarith)
      (show 0 ≤ A - 1 by linarith)]
  unfold interiorRoundFactor
  exact mul_pos (div_pos (by linarith) hε) (by linarith [Real.log_nonneg hx])

theorem explicitRoundBoundInteriorSharp_size {k l : ℕ} {A ε : ℝ}
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hA : 1 ≤ A) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    (explicitRoundBoundInteriorSharp k l A ε : ℝ) ≤
      5 + (kappaConst k l * log2 (k * l : ℝ) / 8) * A ^ (k + l) *
        interiorRoundFactor k l A ε ^ (k + l + 1) := by
  have hκ := kappaConst_pos hk hl
  have hM := log2_mul_card_pos hk hl
  have hC := interiorRoundFactor_pos hk hl hA hε hε₁
  have hA₀ : 0 < A := by linarith
  have hB : 0 ≤ interiorRoundMass k l A ε := by unfold interiorRoundMass; positivity
  have hceil := Nat.ceil_lt_add_one hB
  unfold explicitRoundBoundInteriorSharp
  push_cast
  change (Nat.ceil (interiorRoundMass k l A ε) : ℝ) + 4 ≤
    5 + interiorRoundMass k l A ε
  linarith

/-- Invert the exact error function from Theorem 3, retaining its logarithmic factor. -/
theorem explicitRoundBoundInteriorSharp_error {k l : ℕ} {A ε : ℝ}
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hA : 1 ≤ A) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    (k * l : ℝ) * errorRateE (explicitRoundBoundInteriorSharp k l A ε - 1) k l A ≤ ε := by
  let N := k + l
  let K : ℝ := (k * l : ℝ)
  let M := log2 K
  let Q := explicitRoundBoundInteriorSharp k l A ε
  let B := interiorRoundMass k l A ε
  let C := interiorRoundFactor k l A ε
  let x := 64 * K * A / ε
  let s := roundLogInverse x
  let n : ℝ := ((Q - 1 - 2 : ℕ) : ℝ)
  let u : ℝ := 1 / ((N + 1 : ℕ) : ℝ)
  let b := kappaConst k l * M / (2 * n)
  let r := (kappaConst k l * M / (8 * A * n)) ^ u
  have hK₄ : 4 ≤ K := round_card_product_ge_four hk hl
  have hK : 0 < K := by linarith
  have hM : 0 < M := log2_mul_card_pos hk hl
  have hκ := kappaConst_pos hk hl
  have hA₀ : 0 < A := by linarith
  have hC : 0 < C := interiorRoundFactor_pos hk hl hA hε hε₁
  have hx : 4 ≤ x := by
    dsimp [x]
    rw [le_div_iff₀ hε]
    nlinarith [mul_nonneg (show 0 ≤ K - 4 by linarith) (show 0 ≤ A - 1 by linarith)]
  have ⟨hs₀, hs₄, hsx, hslog⟩ := roundLogInverse_spec hx
  change 0 < s at hs₀
  change s ≤ 1 / 4 at hs₄
  change s ≤ 1 / x at hsx
  change s * log2 (Real.exp 1 / s) ≤ 4 / x at hslog
  have hn : 0 < n := by
    change (0 : ℝ) < ((Nat.ceil B + 4 - 1 - 2 : ℕ) : ℝ)
    exact_mod_cast (by omega : 0 < Nat.ceil B + 4 - 1 - 2)
  have hBn : B ≤ n := by
    refine (Nat.le_ceil B).trans ?_
    change (Nat.ceil B : ℝ) ≤ ((Nat.ceil B + 4 - 1 - 2 : ℕ) : ℝ)
    exact_mod_cast (by omega : Nat.ceil B ≤ Nat.ceil B + 4 - 1 - 2)
  have hdenom : x * (1 + Real.log x) = A * C := by
    dsimp [x, C, interiorRoundFactor, K]
    ring
  have hs_inv : s = (A * C)⁻¹ := by unfold s roundLogInverse; rw [hdenom]
  have hs_pow : s ^ (N + 1) * (A * C) ^ (N + 1) = 1 := by
    rw [hs_inv, ← mul_pow, inv_mul_cancel₀ (mul_ne_zero hA₀.ne' hC.ne'), one_pow]
  have hB_form : 8 * A * B = (kappaConst k l * M) * (A * C) ^ (N + 1) := by
    change 8 * A * ((kappaConst k l * M / 8) * A ^ N * C ^ (N + 1)) =
      (kappaConst k l * M) * (A * C) ^ (N + 1)
    rw [mul_pow, pow_succ A N]
    ring
  have hbase : kappaConst k l * M / (8 * A * n) ≤ s ^ (N + 1) := by
    rw [div_le_iff₀ (by positivity)]
    calc
      kappaConst k l * M = s ^ (N + 1) * (8 * A * B) := by
        rw [hB_form, ← mul_left_comm, hs_pow, mul_one]
      _ ≤ s ^ (N + 1) * (8 * A * n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hBn (by positivity)) (by positivity)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hr₀ : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hrs : r ≤ s := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ kappaConst k l * M / (8 * A * n)) hbase hu
    change r ≤ (s ^ (N + 1)) ^ u at h
    have hnu : N + 1 ≠ 0 := by omega
    have hu_eq : u = (((N + 1 : ℕ) : ℝ))⁻¹ := one_div _
    rwa [hu_eq, Real.pow_rpow_inv_natCast hs₀.le hnu] at h
  have hr₄ := hrs.trans hs₄
  have heta : etaStar (Q - 1) k l A = r := min_eq_right hr₄
  have hb₀ : 0 < b := by dsimp [b]; positivity
  have h4A : 0 < 4 * A := by positivity
  have hr_eq : r = b ^ u / (4 * A) ^ u := by
    have heq : kappaConst k l * M / (8 * A * n) = b / (4 * A) := by
      dsimp [b]
      field_simp [hA₀.ne', hn.ne']
      <;> ring
    dsimp only [r]
    rw [heq, Real.div_rpow hb₀.le h4A.le]
  have h4A_pow : (4 * A) ^ ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) * (4 * A) ^ u = 4 * A := by
    rw [← Real.rpow_add h4A]
    have hsum : (N : ℝ) / ((N + 1 : ℕ) : ℝ) + u = 1 := by
      change (N : ℝ) / ((N + 1 : ℕ) : ℝ) + 1 / ((N + 1 : ℕ) : ℝ) = 1
      have hcast : (N : ℝ) + 1 = ((N + 1 : ℕ) : ℝ) := (Nat.cast_succ N).symm
      rw [← add_div, hcast, div_self (by positivity)]
    rw [hsum, Real.rpow_one]
  have hfactor : (4 * A) ^ ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) * b ^ u = 4 * A * r := by
    calc
      (4 * A) ^ ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) * b ^ u =
          ((4 * A) ^ ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) * (4 * A) ^ u) *
            (b ^ u / (4 * A) ^ u) := by
              field_simp [(Real.rpow_pos_of_pos h4A u).ne']
              <;> ring
      _ = 4 * A * r := by rw [h4A_pow, ← hr_eq]
  have hlog_mono : log2 (Real.exp 1 / (2 * r)) ≤ log2 (Real.exp 1 / r) := by
    unfold log2
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    exact Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (Real.exp_pos 1).le hr₀ (by linarith))
  have hrlog : r * log2 (Real.exp 1 / (2 * r)) ≤ 4 / x :=
    ((mul_le_mul_of_nonneg_left hlog_mono hr₀.le).trans
      (mul_log2_exp_div_mono_for_round_bound hr₀ hrs (hs₄.trans (by norm_num)))).trans hslog
  have hE : errorRateE (Q - 1) k l A =
      8 * A * r + 8 * (r * log2 (Real.exp 1 / (2 * r))) := by
    unfold errorRateE
    rw [heta, mul_assoc]
    change (2 + (2 / A) * log2 (Real.exp 1 / (2 * r))) *
      ((4 * A) ^ ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) * b ^ u) = _
    rw [hfactor]
    field_simp [hA₀.ne']
    <;> ring
  have hRat : K * (8 * A * (1 / x) + 8 * (4 / x)) =
      ε * ((8 * A + 32) / (64 * A)) := by
    dsimp [x]
    field_simp [hK.ne', hA₀.ne', hε.ne']
    <;> ring
  have hRat_le : (8 * A + 32) / (64 * A) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  change K * errorRateE (Q - 1) k l A ≤ ε
  rw [hE]
  calc
    K * (8 * A * r + 8 * (r * log2 (Real.exp 1 / (2 * r)))) ≤
        K * (8 * A * (1 / x) + 8 * (4 / x)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (hrs.trans hsx) (by positivity))
          (mul_le_mul_of_nonneg_left hrlog (by norm_num))) hK.le
    _ = ε * ((8 * A + 32) / (64 * A)) := hRat
    _ ≤ ε := by simpa using mul_le_mul_of_nonneg_left hRat_le hε.le

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
