import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.Defs

/-!
# Theorem 2: Sharpness in Input Alphabet Size (3×3 Counterexample `W_3`)

Formalizes **Theorem 2** (`thm:3x3_counterexample`):
- Explicit strictly positive symmetric `3 × 3` DMC `W_3` at `ε = 10⁻⁶`.
- Unique `ρ = 1` input maximizer `(1/2, 1/2, 0)` with
  `A_{W_3}(1) = -log₂(1/2 + √(ε(1 - 2ε)) + ε/2)`.
- Certified proof (purely in Lean via exact rational power brackets) that
  `Z^*(1/2) Z^*(3/2) < Z^*(1)^2`, hence
  `(1/2) A_{W_3}(1/2) + (1/2) A_{W_3}(3/2) > A_{W_3}(1)`,
  so `A_{W_3}` admits **no** supporting line at `ρ = 1`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open scoped BigOperators
open InfoTheory Finset Real

/-- Parameter `ε = 10⁻⁶` for Theorem 2. -/
def epsW3 : ℝ := 1 / 1000000

/-- The strictly positive symmetric `3 × 3` DMC `W_3` of Theorem 2. -/
def W3 : DMC (Fin 3) (Fin 3) where
  trans := fun x y =>
    match x.1, y.1 with
    | 0, 0 => 1 - 2 * epsW3
    | 0, 1 => epsW3
    | 0, 2 => epsW3
    | 1, 0 => epsW3
    | 1, 1 => 1 - 2 * epsW3
    | 1, 2 => epsW3
    | 2, 0 => 1 / 4
    | 2, 1 => 1 / 4
    | 2, 2 => 1 / 2
    | _, _ => 0
  nonneg := fun x y => by
    fin_cases x <;> fin_cases y <;> norm_num [epsW3]
  sum_one := fun x => by
    fin_cases x <;> simp [Fin.sum_univ_three, epsW3] <;> norm_num

lemma W3_isPositive : W3.IsPositive := by
  intro x y
  fin_cases x <;> fin_cases y <;> norm_num [W3, epsW3]

/-- Symmetric-slice input distribution `(p₁, p₁, 1 - 2 p₁)` on `Fin 3` for `p₁ ∈ [0, 1/2]`. -/
def Psym (p₁ : ℝ) (hp0 : 0 ≤ p₁) (hp1 : p₁ ≤ 1 / 2) : ProbDist (Fin 3) where
  pmf := fun x => match x.1 with
    | 0 => p₁
    | 1 => p₁
    | _ => 1 - 2 * p₁
  nonneg := fun x => by fin_cases x <;> simp <;> linarith
  sum_one := by simp [Fin.sum_univ_three]; ring

/-- The `ρ = 1` optimal input distribution `(1/2, 1/2, 0)` on `Fin 3`. -/
def PoptW3 : ProbDist (Fin 3) := Psym (1 / 2) (by norm_num) le_rfl

/-- Closed-form `Z^*(1)` value `1/2 + √(ε(1 - 2ε)) + ε/2`. -/
def Zstar1W3 : ℝ := 1 / 2 + Real.sqrt (epsW3 * (1 - 2 * epsW3)) + epsW3 / 2

lemma gallagerZ_W3_Popt : gallagerZ W3 2 PoptW3 = Zstar1W3 := by
  unfold gallagerZ PoptW3 Psym W3 Zstar1W3
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hsq : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ (2 : ℕ) := Real.rpow_two
  simp only [hsq, ← Real.sqrt_eq_rpow]
  have h0 : 0 ≤ epsW3 := by unfold epsW3; norm_num
  have h1 : 0 ≤ 1 - 2 * epsW3 := by unfold epsW3; norm_num
  have hmul : Real.sqrt (1 - 2 * epsW3) * Real.sqrt epsW3 = Real.sqrt (epsW3 * (1 - 2 * epsW3)) := by
    rw [← Real.sqrt_mul h1, mul_comm]
  have ha2 : Real.sqrt (1 - 2 * epsW3) ^ 2 = 1 - 2 * epsW3 := Real.sq_sqrt h1
  have hb2 : Real.sqrt epsW3 ^ 2 = epsW3 := Real.sq_sqrt h0
  nlinarith [hmul, ha2, hb2]

set_option maxHeartbeats 400000 in
/-- **Theorem 2 (Unique `ρ = 1` minimizer):** For every `P : ProbDist (Fin 3)`,
    `Z(2, P; W_3) ≥ Z^*(1)` with strict inequality whenever `P ≠ (1/2, 1/2, 0)`. -/
theorem thm2_W3_unique_minimizer (P : ProbDist (Fin 3)) :
    Zstar1W3 ≤ gallagerZ W3 2 P ∧ (P.pmf 0 ≠ 1 / 2 ∨ P.pmf 1 ≠ 1 / 2 → Zstar1W3 < gallagerZ W3 2 P) := by
  set a0 := Real.sqrt (1 - 2 * epsW3)
  set b0 := Real.sqrt epsW3
  set d0 := Real.sqrt (1 / 2)
  have h0 : 0 ≤ epsW3 := by unfold epsW3; norm_num
  have h1 : 0 ≤ 1 - 2 * epsW3 := by unfold epsW3; norm_num
  have ha0_lo : (9999989 / 10000000 : ℝ) < a0 := by
    rw [Real.lt_sqrt (by norm_num)]; unfold epsW3; norm_num
  have ha0_hi : a0 < (999999 / 1000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; unfold epsW3; norm_num
  have hb0_eq : b0 = 1 / 1000 := by
    unfold b0 epsW3
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hd0_lo : (707 / 1000 : ℝ) < d0 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhalf_sq : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  -- Expand `gallagerZ W3 2 P` in terms of `p0 = P.pmf 0`, `p1 = P.pmf 1`, `p2 = P.pmf 2`
  set p0 := P.pmf 0
  set p1 := P.pmf 1
  set p2 := P.pmf 2
  have hsumP : p0 + p1 + p2 = 1 := by
    have := P.sum_one; rw [Fin.sum_univ_three] at this; exact this
  have hp2 : 0 ≤ p2 := P.nonneg 2
  set q := (p0 + p1) / 2 with hq_def
  set δ := p2 / 2 with hδ_def
  have hδ0 : 0 ≤ δ := by linarith
  have hq_eq : q = 1 / 2 - δ := by linarith
  have hZ_expand : gallagerZ W3 2 P =
      (p0 * a0 + p1 * b0 + p2 * (1 / 2)) ^ 2 +
      (p0 * b0 + p1 * a0 + p2 * (1 / 2)) ^ 2 +
      ((p0 + p1) * b0 + p2 * d0) ^ 2 := by
    unfold gallagerZ W3
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Real.rpow_two, ← Real.sqrt_eq_rpow, hhalf_sq]
    ring
  -- Symmetrization identity: `x² + y² = 2 ((x+y)/2)² + (x-y)² / 2`
  have hsym_id :
      (p0 * a0 + p1 * b0 + p2 * (1 / 2)) ^ 2 + (p0 * b0 + p1 * a0 + p2 * (1 / 2)) ^ 2 =
      2 * (q * (a0 + b0) + δ) ^ 2 + (1 / 2) * (p0 - p1) ^ 2 * (a0 - b0) ^ 2 := by
    have h1' : p0 = q + (p0 - p1) / 2 := by unfold q; ring
    have h2' : p1 = q - (p0 - p1) / 2 := by unfold q; ring
    have h3' : p2 = 2 * δ := by unfold δ; ring
    rw [h1', h2', h3']; ring
  -- Difference from `Zstar1W3`
  have hZstar_eq : Zstar1W3 = 2 * ((a0 + b0) / 2) ^ 2 + b0 ^ 2 := by
    unfold Zstar1W3
    have hmul : a0 * b0 = Real.sqrt (epsW3 * (1 - 2 * epsW3)) := by
      unfold a0 b0; rw [← Real.sqrt_mul h1, mul_comm]
    have ha2 : a0 ^ 2 = 1 - 2 * epsW3 := Real.sq_sqrt h1
    have hb2 : b0 ^ 2 = epsW3 := Real.sq_sqrt h0
    nlinarith [hmul, ha2, hb2]
  have hdiff : gallagerZ W3 2 P - Zstar1W3 =
      (1 / 2) * (p0 - p1) ^ 2 * (a0 - b0) ^ 2 +
      2 * δ * ((a0 + b0) * (1 - a0 - b0) + 2 * b0 * (d0 - b0)) +
      δ ^ 2 * (2 * (1 - a0 - b0) ^ 2 + 4 * (d0 - b0) ^ 2) := by
    rw [hZ_expand, hsym_id, hZstar_eq]
    have h3' : p2 = 2 * δ := by unfold δ; ring
    have h4' : p0 + p1 = 1 - 2 * δ := by linarith
    rw [h3', h4', hq_eq]
    ring
  have hlin_pos : 0 < (a0 + b0) * (1 - a0 - b0) + 2 * b0 * (d0 - b0) := by
    rw [hb0_eq]
    nlinarith [ha0_lo, ha0_hi, hd0_lo]
  have hquad_nonneg : 0 ≤ 2 * (1 - a0 - b0) ^ 2 + 4 * (d0 - b0) ^ 2 := by positivity
  have hab_ne : a0 - b0 ≠ 0 := by rw [hb0_eq]; linarith
  constructor
  · have h1' : 0 ≤ (1 / 2) * (p0 - p1) ^ 2 * (a0 - b0) ^ 2 := by positivity
    have h2' : 0 ≤ 2 * δ * ((a0 + b0) * (1 - a0 - b0) + 2 * b0 * (d0 - b0)) :=
      mul_nonneg (by linarith) hlin_pos.le
    have h3' : 0 ≤ δ ^ 2 * (2 * (1 - a0 - b0) ^ 2 + 4 * (d0 - b0) ^ 2) :=
      mul_nonneg (sq_nonneg δ) hquad_nonneg
    linarith
  · intro hne
    have hpos_or : p0 ≠ p1 ∨ 0 < δ := by
      by_contra h
      push Not at h
      have hδz : δ = 0 := le_antisymm h.2 hδ0
      have hp01 : p0 = p1 := h.1
      have hp0_val : p0 = 1 / 2 := by linarith
      have hp1_val : p1 = 1 / 2 := by linarith
      rcases hne with hne0 | hne1
      · exact hne0 hp0_val
      · exact hne1 hp1_val
    rcases hpos_or with hp01 | hδpos
    · have h1' : 0 < (1 / 2) * (p0 - p1) ^ 2 * (a0 - b0) ^ 2 :=
        mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hp01))) (sq_pos_of_ne_zero hab_ne)
      have h2' : 0 ≤ 2 * δ * ((a0 + b0) * (1 - a0 - b0) + 2 * b0 * (d0 - b0)) :=
        mul_nonneg (by linarith) hlin_pos.le
      have h3' : 0 ≤ δ ^ 2 * (2 * (1 - a0 - b0) ^ 2 + 4 * (d0 - b0) ^ 2) :=
        mul_nonneg (sq_nonneg δ) hquad_nonneg
      linarith
    · have h1' : 0 ≤ (1 / 2) * (p0 - p1) ^ 2 * (a0 - b0) ^ 2 := by positivity
      have h2' : 0 < 2 * δ * ((a0 + b0) * (1 - a0 - b0) + 2 * b0 * (d0 - b0)) :=
        mul_pos (by linarith) hlin_pos
      have h3' : 0 ≤ δ ^ 2 * (2 * (1 - a0 - b0) ^ 2 + 4 * (d0 - b0) ^ 2) :=
        mul_nonneg (sq_nonneg δ) hquad_nonneg
      linarith

lemma AW_W3_one : AW W3 1 = -log2 Zstar1W3 := by
  have hZpos : 0 < Zstar1W3 := by unfold Zstar1W3 epsW3; positivity
  have hupper : ∀ P : ProbDist (Fin 3), gallagerE0 W3 1 P ≤ -log2 Zstar1W3 := by
    intro P
    unfold gallagerE0
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h11]
    have hlog := log2_le_log2 hZpos (thm2_W3_unique_minimizer P).1
    linarith
  unfold AW
  apply le_antisymm
  · refine csSup_le ⟨gallagerE0 W3 1 PoptW3, PoptW3, rfl⟩ ?_
    rintro v ⟨P, rfl⟩; exact hupper P
  · have heq : gallagerE0 W3 1 PoptW3 = -log2 Zstar1W3 := by
      unfold gallagerE0
      have h11 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [h11, gallagerZ_W3_Popt]
    rw [← heq]
    refine le_csSup ⟨-log2 Zstar1W3, ?_⟩ ⟨PoptW3, rfl⟩
    rintro v ⟨P, rfl⟩; exact hupper P

/-- Helper: `gallagerE0 W3 ρ P ≤ AW W3 ρ` for `ρ > 0`. -/
lemma gallagerE0_le_AW_W3 {ρ : ℝ} (hρ : 0 < ρ) (P : ProbDist (Fin 3)) :
    gallagerE0 W3 ρ P ≤ AW W3 ρ := by
  unfold AW
  have hbdd : BddAbove { v : ℝ | ∃ Q : ProbDist (Fin 3), v = gallagerE0 W3 ρ Q } := by
    refine ⟨(1 + ρ) * log2 3, ?_⟩
    rintro v ⟨Q, rfl⟩
    unfold gallagerE0
    have hs : 0 < 1 + ρ := by linarith
    -- Some `x₀ : Fin 3` has `Q.pmf x₀ ≥ 1/3`
    have hsumQ : Q.pmf 0 + Q.pmf 1 + Q.pmf 2 = 1 := by
      have := Q.sum_one; rw [Fin.sum_univ_three] at this; exact this
    have hex : ∃ x₀ : Fin 3, (1 : ℝ) / 3 ≤ Q.pmf x₀ := by
      by_cases h0 : (1 : ℝ) / 3 ≤ Q.pmf 0
      · exact ⟨0, h0⟩
      · by_cases h1 : (1 : ℝ) / 3 ≤ Q.pmf 1
        · exact ⟨1, h1⟩
        · exact ⟨2, by linarith⟩
    obtain ⟨x₀, hx0⟩ := hex
    have hZlb : ((1 : ℝ) / 3) ^ (1 + ρ) ≤ gallagerZ W3 (1 + ρ) Q := by
      unfold gallagerZ
      calc ((1 : ℝ) / 3) ^ (1 + ρ) = ((1 : ℝ) / 3) ^ (1 + ρ) * ∑ y : Fin 3, W3.trans x₀ y := by
              rw [W3.sum_one, mul_one]
        _ = ∑ y : Fin 3, ((1 : ℝ) / 3 * (W3.trans x₀ y) ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (W3.nonneg x₀ y) _),
                  ← Real.rpow_mul (W3.nonneg x₀ y), one_div_mul_cancel (ne_of_gt hs), Real.rpow_one]
        _ ≤ ∑ y : Fin 3, (∑ x : Fin 3, Q.pmf x * (W3.trans x y) ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
              refine Finset.sum_le_sum fun y _ => Real.rpow_le_rpow
                (mul_nonneg (by norm_num) (Real.rpow_nonneg (W3.nonneg x₀ y) _)) ?_ hs.le
              exact (mul_le_mul_of_nonneg_right hx0 (Real.rpow_nonneg (W3.nonneg x₀ y) _)).trans
                (Finset.single_le_sum (fun x _ => mul_nonneg (Q.nonneg x) (Real.rpow_nonneg (W3.nonneg x y) _))
                  (Finset.mem_univ x₀))
    have hlog := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) hZlb
    rw [log2_rpow (by norm_num), one_div, log2_inv] at hlog
    linarith
  exact le_csSup hbdd ⟨P, rfl⟩

/-- **Theorem 2 (No supporting line at `ρ = 1`):**
    Certified rational power bounds prove `Z(3/2, 23/50) * Z(5/2, 1/2) < Z^*(1)^2`,
    hence `(1/2) A_{W_3}(1/2) + (1/2) A_{W_3}(3/2) > A_{W_3}(1)`, so `A_{W_3}` admits
    no supporting line at `ρ = 1`. -/
theorem thm2_W3_no_supporting_line :
    AW W3 1 < (1 / 2) * AW W3 (1 / 2) + (1 / 2) * AW W3 (3 / 2) ∧
    ¬ ∃ m : ℝ, ∀ ρ : ℝ, 0 ≤ ρ → AW W3 ρ ≤ AW W3 1 + (ρ - 1) * m := by
  -- 1. Lower bound `Zstar1W3 > 501 / 1000`, so `Zstar1W3^2 > 251 / 1000`
  have hZstar_lo : (501 / 1000 : ℝ) < Zstar1W3 := by
    unfold Zstar1W3 epsW3
    have hsq : (9999 / 10000000 : ℝ) < Real.sqrt ((1 / 1000000 : ℝ) * (1 - 2 * (1 / 1000000))) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hZstar_sq_lo : (251 / 1000 : ℝ) < Zstar1W3 ^ 2 := by nlinarith
  -- 2. Upper bound `gallagerZ W3 (3/2) (Psym (23/50)) < 702 / 1000`
  set P1 := Psym (23 / 50) (by norm_num) (by norm_num)
  have hZ1_lt : gallagerZ W3 (3 / 2) P1 < (702 / 1000 : ℝ) := by
    unfold gallagerZ P1 Psym W3
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    have hinv : (1 : ℝ) / (3 / 2) = 2 / 3 := by norm_num
    rw [hinv]
    have h1 : (1 - 2 * epsW3) ^ (2 / 3 : ℝ) ≤ 1 := by
      apply Real.rpow_le_one <;> [unfold epsW3; unfold epsW3; skip] <;> norm_num
    have h2 : epsW3 ^ (2 / 3 : ℝ) = 1 / 10000 := by
      unfold epsW3
      apply (Real.rpow_left_inj (by positivity) (by norm_num) (by norm_num : (3 : ℝ) ≠ 0)).mp
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (1 / 4 : ℝ) ^ (2 / 3 : ℝ) < 4 / 10 := by
      rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 3)]
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    have h4 : (1 / 2 : ℝ) ^ (2 / 3 : ℝ) < 63 / 100 := by
      rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 3)]
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    have hb1 : (23 / 50 : ℝ) * (1 - 2 * epsW3) ^ (2 / 3 : ℝ) +
        (23 / 50 : ℝ) * epsW3 ^ (2 / 3 : ℝ) + (1 - 2 * (23 / 50 : ℝ)) * (1 / 4 : ℝ) ^ (2 / 3 : ℝ) <
        4921 / 10000 := by
      rw [h2]; nlinarith
    have hb2 : (23 / 50 : ℝ) * epsW3 ^ (2 / 3 : ℝ) +
        (23 / 50 : ℝ) * (1 - 2 * epsW3) ^ (2 / 3 : ℝ) + (1 - 2 * (23 / 50 : ℝ)) * (1 / 4 : ℝ) ^ (2 / 3 : ℝ) <
        4921 / 10000 := by
      linarith
    have hb3 : (23 / 50 : ℝ) * epsW3 ^ (2 / 3 : ℝ) +
        (23 / 50 : ℝ) * epsW3 ^ (2 / 3 : ℝ) + (1 - 2 * (23 / 50 : ℝ)) * (1 / 2 : ℝ) ^ (2 / 3 : ℝ) <
        505 / 10000 := by
      rw [h2]; nlinarith
    have hp1 : ((4921 / 10000 : ℝ) ^ (3 / 2 : ℝ)) < 3453 / 10000 := by
      rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 2)]
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    have hp3 : ((505 / 10000 : ℝ) ^ (3 / 2 : ℝ)) < 114 / 10000 := by
      rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 2)]
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    have ht1 : ((23 / 50 : ℝ) * (1 - 2 * epsW3) ^ (2 / 3 : ℝ) +
        (23 / 50 : ℝ) * epsW3 ^ (2 / 3 : ℝ) + (1 - 2 * (23 / 50 : ℝ)) * (1 / 4 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) <
        3453 / 10000 :=
      lt_trans (Real.rpow_lt_rpow (by unfold epsW3; positivity) hb1 (by norm_num)) hp1
    have ht2 : ((23 / 50 : ℝ) * epsW3 ^ (2 / 3 : ℝ) +
        (23 / 50 : ℝ) * (1 - 2 * epsW3) ^ (2 / 3 : ℝ) + (1 - 2 * (23 / 50 : ℝ)) * (1 / 4 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) <
        3453 / 10000 :=
      lt_trans (Real.rpow_lt_rpow (by unfold epsW3; positivity) hb2 (by norm_num)) hp1
    have ht3 : ((23 / 50 : ℝ) * epsW3 ^ (2 / 3 : ℝ) +
        (23 / 50 : ℝ) * epsW3 ^ (2 / 3 : ℝ) + (1 - 2 * (23 / 50 : ℝ)) * (1 / 2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) <
        114 / 10000 :=
      lt_trans (Real.rpow_lt_rpow (by unfold epsW3; positivity) hb3 (by norm_num)) hp3
    linarith
  -- 3. Upper bound `gallagerZ W3 (5/2) PoptW3 < 3573 / 10000`
  have hZ2_lt : gallagerZ W3 (5 / 2) PoptW3 < (3573 / 10000 : ℝ) := by
    unfold gallagerZ PoptW3 Psym W3
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    have hinv : (1 : ℝ) / (5 / 2) = 2 / 5 := by norm_num
    rw [hinv]
    have h1 : (1 - 2 * epsW3) ^ (2 / 5 : ℝ) ≤ 1 := by
      apply Real.rpow_le_one <;> [unfold epsW3; unfold epsW3; skip] <;> norm_num
    have h2 : epsW3 ^ (2 / 5 : ℝ) < 4 / 1000 := by
      unfold epsW3
      rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 5)]
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    have hb1 : (1 / 2 : ℝ) * (1 - 2 * epsW3) ^ (2 / 5 : ℝ) +
        (1 / 2 : ℝ) * epsW3 ^ (2 / 5 : ℝ) + (1 - 2 * (1 / 2 : ℝ)) * (1 / 4 : ℝ) ^ (2 / 5 : ℝ) <
        502 / 1000 := by linarith
    have hb2 : (1 / 2 : ℝ) * epsW3 ^ (2 / 5 : ℝ) +
        (1 / 2 : ℝ) * (1 - 2 * epsW3) ^ (2 / 5 : ℝ) + (1 - 2 * (1 / 2 : ℝ)) * (1 / 4 : ℝ) ^ (2 / 5 : ℝ) <
        502 / 1000 := by linarith
    have hb3 : (1 / 2 : ℝ) * epsW3 ^ (2 / 5 : ℝ) +
        (1 / 2 : ℝ) * epsW3 ^ (2 / 5 : ℝ) + (1 - 2 * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (2 / 5 : ℝ) <
        4 / 1000 := by linarith
    have hp1 : ((502 / 1000 : ℝ) ^ (5 / 2 : ℝ)) < 1786 / 10000 := by
      rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 2)]
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    have hp3 : ((4 / 1000 : ℝ) ^ (5 / 2 : ℝ)) < 1 / 100000 := by
      rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 2)]
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    have ht1 : ((1 / 2 : ℝ) * (1 - 2 * epsW3) ^ (2 / 5 : ℝ) +
        (1 / 2 : ℝ) * epsW3 ^ (2 / 5 : ℝ) + (1 - 2 * (1 / 2 : ℝ)) * (1 / 4 : ℝ) ^ (2 / 5 : ℝ)) ^ (5 / 2 : ℝ) <
        1786 / 10000 :=
      lt_trans (Real.rpow_lt_rpow (by unfold epsW3; positivity) hb1 (by norm_num)) hp1
    have ht2 : ((1 / 2 : ℝ) * epsW3 ^ (2 / 5 : ℝ) +
        (1 / 2 : ℝ) * (1 - 2 * epsW3) ^ (2 / 5 : ℝ) + (1 - 2 * (1 / 2 : ℝ)) * (1 / 4 : ℝ) ^ (2 / 5 : ℝ)) ^ (5 / 2 : ℝ) <
        1786 / 10000 :=
      lt_trans (Real.rpow_lt_rpow (by unfold epsW3; positivity) hb2 (by norm_num)) hp1
    have ht3 : ((1 / 2 : ℝ) * epsW3 ^ (2 / 5 : ℝ) +
        (1 / 2 : ℝ) * epsW3 ^ (2 / 5 : ℝ) + (1 - 2 * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (2 / 5 : ℝ)) ^ (5 / 2 : ℝ) <
        1 / 100000 :=
      lt_trans (Real.rpow_lt_rpow (by unfold epsW3; positivity) hb3 (by norm_num)) hp3
    linarith
  -- 4. Combine: `Z1 * Z2 < Zstar1W3^2` ⇒ `AW W3 1 < (1/2) AW W3 (1/2) + (1/2) AW W3 (3/2)`
  have hZ1_pos : 0 < gallagerZ W3 (3 / 2) P1 := by
    unfold gallagerZ P1 Psym W3 epsW3
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    positivity
  have hZ2_pos : 0 < gallagerZ W3 (5 / 2) PoptW3 := by
    unfold gallagerZ PoptW3 Psym W3 epsW3
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    positivity
  have hprod_lt : gallagerZ W3 (3 / 2) P1 * gallagerZ W3 (5 / 2) PoptW3 < Zstar1W3 ^ 2 := by
    have hmul : (702 / 1000 : ℝ) * (3573 / 10000 : ℝ) < 251 / 1000 := by norm_num
    have h1 : gallagerZ W3 (3 / 2) P1 * gallagerZ W3 (5 / 2) PoptW3 <
        (702 / 1000 : ℝ) * (3573 / 10000 : ℝ) :=
      mul_lt_mul'' hZ1_lt hZ2_lt hZ1_pos.le hZ2_pos.le
    linarith
  have hlog_lt := log2_lt_log2 (mul_pos hZ1_pos hZ2_pos) hprod_lt
  rw [log2_mul (ne_of_gt hZ1_pos) (ne_of_gt hZ2_pos), sq,
      log2_mul (by linarith) (by linarith)] at hlog_lt
  have hE1 : gallagerE0 W3 (1 / 2) P1 ≤ AW W3 (1 / 2) := gallagerE0_le_AW_W3 (by norm_num) P1
  have hE2 : gallagerE0 W3 (3 / 2) PoptW3 ≤ AW W3 (3 / 2) := gallagerE0_le_AW_W3 (by norm_num) PoptW3
  have hstrict : AW W3 1 < (1 / 2) * AW W3 (1 / 2) + (1 / 2) * AW W3 (3 / 2) := by
    rw [AW_W3_one]
    unfold gallagerE0 at hE1 hE2
    have h1 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    have h2 : (1 : ℝ) + 3 / 2 = 5 / 2 := by norm_num
    rw [h1] at hE1; rw [h2] at hE2
    linarith
  refine ⟨hstrict, ?_⟩
  rintro ⟨m, hm⟩
  have hlo := hm (1 / 2) (by norm_num)
  have hhi := hm (3 / 2) (by norm_num)
  linarith

end InfoTheory.PaperProofs.DmcLowRateErrorExponent
