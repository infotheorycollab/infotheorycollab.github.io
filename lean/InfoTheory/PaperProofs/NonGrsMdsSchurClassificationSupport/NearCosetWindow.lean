import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.EllipticSumsetBounds

/-!
# Finite near-coset window of Proposition 2 (`3300 ≤ N < 4200`)

The near-coset branch of Proposition 2 needs the coupling inequality
`2 |H| (1 - (m'/(b+1))^3)^{L'} < 1` for every admissible pair `(a, b) = (|A|, |B|)`, where
`|H| = N/2`, `m' = b - ⌊a/2⌋ + 3` and `L' = ⌊(b - max(N/4, 102) - 1)/3⌋`. For `N ≥ 4200` this is
proved analytically in `EllipticSumsetBounds`. This module proves it on the remaining finite
window `N < 4200` (which forces `3300 ≤ N` for `q ≥ 3415`) by an exact kernel computation.

The reduction to finitely many checks: with `s = ⌊√q⌋` we have `58 ≤ s ≤ 65` and
`q ≥ max(3415, s², N - 2 - 2s)` (Hasse: `N ≤ q + 1 + ⌊2√q⌋ ≤ q + 2 + 2s`). The ratio `m'/(b+1)` decreases in `a` and increases in `b`,
and `L'` increases in `b`, so the worst admissible pair is `a₁ = N/2 + 6N/100` together with
`b₀ = (q_low + 7)/2 - 6N/100`. The kernel checks the integer form of the inequality at this
pair for all `3300 ≤ N < 4200` and `58 ≤ s ≤ 65`.
-/

namespace InfoTheory.PaperProofs.NonGrsMdsSchurClassification

/-- Integer form of `2 ⌊N/2⌋ (1 - (m/(b+1))^3)^L < 1`. -/
def nearCosetNatCheck (N a b : ℕ) : Bool :=
  let m := b - a / 2 + 3
  let L := (b - max (N / 4) 102 - 1) / 3
  2 * (N / 2) * ((b + 1) ^ 3 - m ^ 3) ^ L < (b + 1) ^ (3 * L)

/-- Worst admissible pair for given `N` and `s = ⌊√q⌋`. -/
def nearCosetWindowCase (N s : ℕ) : Bool :=
  let qlow := max 3415 (max (s * s) (N - 2 - 2 * s))
  let a1 := N / 2 + 6 * N / 100
  let b0 := (qlow + 7) / 2 - 6 * N / 100
  !decide ((qlow + 7) / 2 ≤ a1) ||
    (decide (2 ≤ a1 / 2) && decide (a1 / 2 ≤ b0) && nearCosetNatCheck N a1 b0)

/-- All `900 × 8` worst cases. -/
def nearCosetWindowAll : Bool :=
  (List.range 900).all fun i => (List.range 8).all fun j => nearCosetWindowCase (3300 + i) (58 + j)

/-- The finite window, certified by kernel evaluation (exact integer arithmetic). -/
theorem nearCosetWindowAll_eq : nearCosetWindowAll = true := by decide +kernel

theorem nearCosetWindowCase_of {N s : ℕ} (hN1 : 3300 ≤ N) (hN2 : N < 4200)
    (hs1 : 58 ≤ s) (hs2 : s ≤ 65) : nearCosetWindowCase N s = true := by
  have h := nearCosetWindowAll_eq
  simp only [nearCosetWindowAll, List.all_eq_true, List.mem_range] at h
  have := h (N - 3300) (by omega) (s - 58) (by omega)
  rwa [show 3300 + (N - 3300) = N by omega, show 58 + (s - 58) = s by omega] at this

/-- Real form of the integer check. -/
theorem real_of_nearCosetNatCheck {N a b : ℕ} (h2 : 2 ≤ a / 2) (hab : a / 2 ≤ b)
    (hc : nearCosetNatCheck N a b = true) :
    2 * ((N / 2 : ℕ) : ℝ) * (1 - (((b - a / 2 + 3 : ℕ) : ℝ) / ((b : ℝ) + 1)) ^ 3) ^
      ((b - max (N / 4) 102 - 1) / 3) < 1 := by
  set m := b - a / 2 + 3 with hm
  set L := (b - max (N / 4) 102 - 1) / 3 with hL
  have hmle : m ≤ b + 1 := by omega
  have hc' : 2 * (N / 2) * ((b + 1) ^ 3 - m ^ 3) ^ L < (b + 1) ^ (3 * L) := by
    simpa [nearCosetNatCheck, ← hm, ← hL] using hc
  have hm3 : m ^ 3 ≤ (b + 1) ^ 3 := Nat.pow_le_pow_left hmle 3
  have hD : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hcast : ((((b + 1) ^ 3 - m ^ 3 : ℕ)) : ℝ) = ((b : ℝ) + 1) ^ 3 - (m : ℝ) ^ 3 := by
    rw [Nat.cast_sub hm3]; push_cast; ring
  have key : (1 - ((m : ℝ) / ((b : ℝ) + 1)) ^ 3) =
      (((b + 1) ^ 3 - m ^ 3 : ℕ) : ℝ) / ((b : ℝ) + 1) ^ 3 := by
    rw [hcast, div_pow]; field_simp
  rw [key, div_pow, ← pow_mul]
  have hpos : (0 : ℝ) < ((b : ℝ) + 1) ^ (3 * L) := by positivity
  rw [mul_div_assoc', div_lt_one hpos]
  exact_mod_cast hc'

/-- Monotonicity of `(1 - x^3)^L`: smaller base ratio and fewer factors give a larger value. -/
theorem one_sub_cube_pow_le {x x0 : ℝ} {L L0 : ℕ} (hx0 : 0 ≤ x0) (hxx : x0 ≤ x) (hx1 : x ≤ 1)
    (hL : L0 ≤ L) : (1 - x ^ 3) ^ L ≤ (1 - x0 ^ 3) ^ L0 := by
  have h1 : 0 ≤ 1 - x ^ 3 := by
    have : x ^ 3 ≤ 1 := pow_le_one₀ (hx0.trans hxx) hx1
    linarith
  have h2 : 1 - x ^ 3 ≤ 1 - x0 ^ 3 := by
    have : x0 ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hx0 hxx 3
    linarith
  have h3 : 1 - x0 ^ 3 ≤ 1 := by have := pow_nonneg hx0 3; linarith
  calc (1 - x ^ 3) ^ L ≤ (1 - x0 ^ 3) ^ L := pow_le_pow_left₀ h1 h2 L
    _ ≤ (1 - x0 ^ 3) ^ L0 := pow_le_pow_of_le_one (h1.trans h2) h3 hL

/-- **Finite near-coset window for Proposition 2.** For odd `q ≥ 3415` and a group order
`N < 4200` in the Hasse interval of `q`, the near-coset coupling inequality holds for every
admissible pair `(a, b)`. This discharges the finite-window hypothesis of
`smooth_elliptic_inverse_sum`. -/
theorem nearCoset_window {q N : ℕ} (hq : 3415 ≤ q)
    (hHasseLo : q + 1 - Nat.sqrt (4 * q) ≤ N) (hHasseHi : N ≤ q + 1 + Nat.sqrt (4 * q))
    (hN : N < 4200) :
    ∀ (a b : ℕ), (q + 7) / 2 ≤ a → a ≤ N / 2 + 6 * N / 100 →
      a - 6 * N / 100 ≤ b → b ≤ N / 2 →
      let m' := b - a / 2 + 3
      let L' := (b - max (N / 4) 102 - 1) / 3
      2 * ((N / 2 : ℕ) : ℝ) * (1 - ((m' : ℝ) / ((b : ℝ) + 1)) ^ 3) ^ L' < 1 := by
  intro a b ha1 ha2 hb1 hb2
  set s := Nat.sqrt q with hs
  have hss : s * s ≤ q := Nat.sqrt_le q
  have hs58 : 58 ≤ s := Nat.le_sqrt.mpr (by omega)
  have ht := sqrt_four_mul_le q
  have hN1 : 3300 ≤ N := (hasse_lo_ge_3300 hq).trans hHasseLo
  have hs65 : s ≤ 65 := by
    by_contra h
    push Not at h
    have : 66 * s ≤ s * s := Nat.mul_le_mul_right s h
    omega
  have hcase := nearCosetWindowCase_of hN1 hN hs58 hs65
  set qlow := max 3415 (max (s * s) (N - 2 - 2 * s)) with hqlow
  set a1 := N / 2 + 6 * N / 100 with ha1def
  set b0 := (qlow + 7) / 2 - 6 * N / 100 with hb0def
  have hqq : qlow ≤ q := by
    simp only [hqlow, max_le_iff]; omega
  have hfeas : (qlow + 7) / 2 ≤ a1 := by omega
  simp only [nearCosetWindowCase, ← hqlow, ← ha1def, ← hb0def, hfeas, decide_true,
    Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hcase
  obtain ⟨⟨hc2, hcb0⟩, hcheck⟩ := hcase
  have hreal := real_of_nearCosetNatCheck hc2 hcb0 hcheck
  have hbb0 : b0 ≤ b := by omega
  have haa1 : a ≤ a1 := ha2
  -- compare ratios
  set c := a / 2 with hc
  set c1 := a1 / 2 with hc1
  have hcc1 : c ≤ c1 := Nat.div_le_div_right haa1
  have hc2' : 2 ≤ c := by omega
  have hbc : c ≤ b := by omega
  have hm_eq : ((b - c + 3 : ℕ) : ℝ) = (b : ℝ) - c + 3 := by
    rw [Nat.cast_add, Nat.cast_sub hbc]; norm_num
  have hm0_eq : ((b0 - c1 + 3 : ℕ) : ℝ) = (b0 : ℝ) - c1 + 3 := by
    rw [Nat.cast_add, Nat.cast_sub hcb0]; norm_num
  have hB0 : (0 : ℝ) < (b0 : ℝ) + 1 := by positivity
  have hB : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hcR : (c : ℝ) ≤ c1 := by exact_mod_cast hcc1
  have hbR : (b0 : ℝ) ≤ b := by exact_mod_cast hbb0
  have hc2R : (2 : ℝ) ≤ c := by exact_mod_cast hc2'
  have hcbR : (c1 : ℝ) ≤ b0 := by exact_mod_cast hcb0
  have hx0 : 0 ≤ ((b0 - c1 + 3 : ℕ) : ℝ) / ((b0 : ℝ) + 1) := by positivity
  have hxx : ((b0 - c1 + 3 : ℕ) : ℝ) / ((b0 : ℝ) + 1) ≤ ((b - c + 3 : ℕ) : ℝ) / ((b : ℝ) + 1) := by
    rw [hm_eq, hm0_eq, div_le_div_iff₀ hB0 hB]
    nlinarith
  have hx1 : ((b - c + 3 : ℕ) : ℝ) / ((b : ℝ) + 1) ≤ 1 := by
    rw [hm_eq, div_le_one hB]; linarith
  have hLL : (b0 - max (N / 4) 102 - 1) / 3 ≤ (b - max (N / 4) 102 - 1) / 3 :=
    Nat.div_le_div_right (by omega)
  have hmono := one_sub_cube_pow_le hx0 hxx hx1 hLL
  show 2 * ((N / 2 : ℕ) : ℝ) * (1 - (((b - c + 3 : ℕ) : ℝ) / ((b : ℝ) + 1)) ^ 3) ^
      ((b - max (N / 4) 102 - 1) / 3) < 1
  have hpos : (0 : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) := by positivity
  calc 2 * ((N / 2 : ℕ) : ℝ) * (1 - (((b - c + 3 : ℕ) : ℝ) / ((b : ℝ) + 1)) ^ 3) ^
        ((b - max (N / 4) 102 - 1) / 3)
      ≤ 2 * ((N / 2 : ℕ) : ℝ) * (1 - (((b0 - c1 + 3 : ℕ) : ℝ) / ((b0 : ℝ) + 1)) ^ 3) ^
        ((b0 - max (N / 4) 102 - 1) / 3) := mul_le_mul_of_nonneg_left hmono hpos
    _ < 1 := hreal

end InfoTheory.PaperProofs.NonGrsMdsSchurClassification
