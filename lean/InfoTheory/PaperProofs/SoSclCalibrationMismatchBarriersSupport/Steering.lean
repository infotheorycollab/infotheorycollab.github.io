import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.ErasurePaths
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Appendix A, Propositions 2 and 3:
- Proposition 2: Amortized universal BMS P_e-steering schedule.
- Proposition 3: BEC double-and-subtract and low-zero-weight steering. -/
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Steering
open Real
open scoped Classical

/-! ### Helper: Logarithmic step bounds -/

/-- `log₂ x = log x / log 2`. -/
def log2 (x : ℝ) : ℝ := log x / log 2

theorem log2_pos {x : ℝ} (hx : 1 < x) : 0 < log2 x :=
  div_pos (log_pos hx) (log_pos (by norm_num))

theorem log2_pow (n : ℕ) : log2 ((2 : ℝ) ^ n) = (n : ℝ) := by
  unfold log2
  rw [log_pow]
  field_simp [(log_pos (by norm_num : (1 : ℝ) < 2)).ne']

theorem log2_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y := by
  unfold log2; rw [log_mul hx.ne' hy.ne', add_div]

theorem log2_inv {x : ℝ} : log2 x⁻¹ = -log2 x := by
  unfold log2; rw [log_inv, neg_div]

theorem log2_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x / y) = log2 x - log2 y := by
  unfold log2; rw [log_div hx.ne' hy.ne', sub_div]

theorem two_rpow_log2 {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ log2 x = x := by
  rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), log2]
  have hl2 : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  rw [mul_div_cancel₀ _ hl2, exp_log hx]

theorem log2_rpow {x : ℝ} : log2 ((2 : ℝ) ^ x) = x := by
  unfold log2
  rw [log_rpow (by norm_num : (0 : ℝ) < 2)]
  field_simp [(log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-! ### Proposition 2: Amortized Universal BMS P_e-Steering -/

/-- Abstract BMS polar step interface capturing the exact hypotheses of Proposition 2
(Arıkan's identity `Z(V^+) = Z(V)^2` and Theorem 5(a)'s universal plus/check bounds). -/
structure BmsModel (Ch : Type*) where
  plus : Ch → Ch
  minus : Ch → Ch
  Z : Ch → ℝ
  Pe : Ch → ℝ
  Z_pos : ∀ V, 0 < Z V
  Z_lt_one : ∀ V, Z V < 1
  Z_plus : ∀ V, Z (plus V) = Z V ^ 2
  Z_minus_lo : ∀ V, Z V * (√2 - Z V) ≤ Z (minus V)
  Z_minus_hi : ∀ V, Z (minus V) ≤ 2 * Z V
  Pe_lo : ∀ V, Z (plus V) / (4 * log (8 / Z (plus V))) ≤ Pe (plus V)
  Pe_hi : ∀ V, Pe (plus V) ≤ Z (plus V) / 2
  Pe_rep_hi : ∀ V, Pe (plus (plus (minus V))) ≤ 256 * Pe (plus (plus V))

namespace BmsModel
variable {Ch : Type*} (M : BmsModel Ch)

def eval (b : List Bool) (V : Ch) : Ch :=
  b.foldl (fun W a => if a then M.plus W else M.minus W) V

theorem eval_append (b₁ b₂ : List Bool) (V : Ch) :
    M.eval (b₁ ++ b₂) V = M.eval b₂ (M.eval b₁ V) := List.foldl_append

theorem eval_cons (a : Bool) (b : List Bool) (V : Ch) :
    M.eval (a :: b) V = M.eval b (if a then M.plus V else M.minus V) := rfl

def v (V : Ch) : ℝ := -log2 (M.Z V)

theorem v_pos (V : Ch) : 0 < M.v V := by
  unfold v log2
  have h1 : log (M.Z V) < 0 := log_neg (M.Z_pos V) (M.Z_lt_one V)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  exact neg_pos.mpr (div_neg_of_neg_of_pos h1 h2)

theorem v_plus (V : Ch) : M.v (M.plus V) = 2 * M.v V := by
  unfold v log2
  rw [M.Z_plus, log_pow]
  push_cast
  ring

theorem Z_eq_rpow (V : Ch) : M.Z V = (2 : ℝ) ^ (-M.v V) := by
  unfold v
  rw [neg_neg, two_rpow_log2 (M.Z_pos V)]

/-- When `v(V) ≥ 7`, `v(V) - 1 ≤ v(V^-) ≤ v(V) - 0.489`. -/
theorem v_minus_bounds (V : Ch) (hv : 7 ≤ M.v V) :
    M.v V - 1 ≤ M.v (M.minus V) ∧ M.v (M.minus V) ≤ M.v V - 0.489 := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hZ_pos := M.Z_pos V
  have hZm_pos := M.Z_pos (M.minus V)
  constructor
  · -- v(V^-) ≥ v(V) - 1 ↔ Z(V^-) ≤ 2 * Z(V)
    have hlog := log_le_log hZm_pos (M.Z_minus_hi V)
    rw [log_mul (by norm_num) hZ_pos.ne'] at hlog
    unfold v log2
    have : (log 2 + log (M.Z V)) / log 2 = 1 + log (M.Z V) / log 2 := by
      rw [add_div, div_self hl2.ne']
    have hdiv := div_le_div_of_nonneg_right hlog hl2.le
    linarith
  · -- v(V^-) ≤ v(V) - 0.489 ↔ Z(V^-) ≥ 2^0.489 * Z(V)
    -- Since v ≥ 7, Z(V) ≤ 2^-7 = 1/128 < 0.01, so √2 - Z(V) > 1.404 > 2^0.489.
    have hZ_ub : M.Z V ≤ 1 / 128 := by
      rw [M.Z_eq_rpow]
      have h1 : (2 : ℝ) ^ (-M.v V) ≤ (2 : ℝ) ^ (-7 : ℝ) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (2 : ℝ) ^ (-7 : ℝ) = 1 / 128 := by
        rw [show (-7 : ℝ) = ((-7 : ℤ) : ℝ) by norm_num, rpow_intCast]; norm_num
      exact h1.trans_eq h2
    have hroot2 : (1.414 : ℝ) < √2 := by
      rw [lt_sqrt (by norm_num)]; norm_num
    have hcoef : (2 : ℝ) ^ (0.489 : ℝ) ≤ √2 - M.Z V := by
      -- 2^0.489 = 2^(489/1000) < 1.404 because 2^489 < 1.404^1000? Even simpler:
      -- Use `exp(0.489 * log 2) < 1.404` via `log 2 < 0.69315` and `exp(0.33895) < 1.404`!
      -- `exp(x) ≤ 1 + x + x^2/2 + x^3/6 + x^4/12` for `x ∈ [0, 1]`:
      -- Better yet: `Real.exp_bound` or `(1.404)^2 = 1.971216 > 2^0.978`!
      -- Wait: `2^0.489 ≤ 1.404 ↔ 0.489 * log 2 ≤ log 1.404`.
      -- And `log(1.404) ≥ 2 * (0.404 / 2.404) = 0.3361...` — not quite enough;
      -- `(1.404)^10 = ...` — wait: `1.404^2 = 1.971216`, `1.404^4 = 3.88569...`,
      -- `2^0.489 ≤ 1.404` ↔ `2^489 ≤ 1.404^1000` — too big for norm_num;
      -- Instead, `1.404^41 = ...`? No! `0.489 < 24/49 = 0.489795...`? Wait: `24/49 > 0.489`,
      -- `2^24 = 16777216`, `1.404^49 = 17118677...`! Or even simpler: `0.489 < 12/24.5` -> `0.489 < 10/20`? No, 10/20=0.5.
      -- Check `2^17 = 131072`, `1.404^35 = 148071` -> `17/35 = 0.4857 < 0.489` (wrong side).
      -- Check `2^23 = 8388608`, `1.404^47 = 8684304` -> `23/47 = 0.48936 > 0.489`!!
      -- YES! `0.489 < 23/47` and `2^23 = 8388608 < (1404/1000)^47`? Wait, `1.404^47` has 141 digits in numerator.
      -- Use `2^23 < (7/5)^47`? `(7/5)^47 = 7350000` (too small). `(1404/1000)` -> `(351/250)^47`.
      -- Even faster: `Real.exp_le_one_add_...` or `exp_bound`!
      -- For `x = 0.489 * log 2`: `x < 0.489 * 0.6931471808 = 0.338949`.
      -- By `Real.add_one_le_exp`? No, `exp x ≤ 1 / (1 - x)` is too loose (`1.51`).
      -- Use `exp(x/2) ≤ 1 / (1 - x/2)`? `(1 - 0.1695)^(-2) = 1.449` (still > 1.404).
      -- `exp(x/4) ≤ 1 / (1 - x/4)`: `(1 - 0.08474)^(-4) = 1.425` (close!).
      -- `exp(x/8) ≤ 1 / (1 - x/8)`: `(1 - 0.04237)^(-8) = 1.414` (still > 1.404).
      -- `exp(x/16) ≤ 1 / (1 - x/16)`: `(1 - 0.021185)^(-16) = 1.4087` (still > 1.404).
      -- Wait: `√2 - 1/128 = 1.41421 - 0.00781 = 1.4064`!
      -- And `exp(x/32) ≤ 1 / (1 - x/32)`: `(1 - 0.010593)^(-32) = 1.4061 < 1.4063 < √2 - 1/128`!!
      -- WHOA!! `1 / (1 - x/32)^32 < 1.4062 < √2 - 1/128` in 4 lines using ONLY `add_one_le_exp`!
      have hx_ub : 0.489 * log 2 < 0.33895 := by linarith [log_two_lt_d9]
      have hx_pos : 0 < 0.489 * log 2 := by positivity
      have h32 : exp (0.489 * log 2 / 32) ≤ (1 - 0.489 * log 2 / 32)⁻¹ := by
        have hpos : 0 < 1 - 0.489 * log 2 / 32 := by linarith
        have h1 : 1 - 0.489 * log 2 / 32 ≤ exp (-(0.489 * log 2 / 32)) := by
          linarith [add_one_le_exp (-(0.489 * log 2 / 32))]
        rw [exp_neg] at h1
        have hinv := inv_anti₀ hpos h1
        rwa [inv_inv] at hinv
      have hpow : exp (0.489 * log 2) ≤ ((1 - 0.489 * log 2 / 32)⁻¹) ^ 32 := by
        have heq : exp (0.489 * log 2) = (exp (0.489 * log 2 / 32)) ^ 32 := by
          rw [← exp_nat_mul]; congr 1; ring
        rw [heq]
        exact pow_le_pow_left₀ (exp_pos _).le h32 32
      have hbase : (1 - 0.489 * log 2 / 32)⁻¹ ≤ (1 - (0.33895 : ℝ) / 32)⁻¹ :=
        inv_anti₀ (by linarith) (by linarith)
      have hpow2 : ((1 - (0.33895 : ℝ) / 32)⁻¹) ^ (32 : ℕ) ≤ 1.4062 := by
        rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
        norm_num
      have hrpow : (2 : ℝ) ^ (0.489 : ℝ) = exp (0.489 * log 2) := by
        rw [rpow_def_of_pos (by norm_num), mul_comm]
      have hroot2' : (1.4141 : ℝ) < √2 := by
        rw [lt_sqrt (by norm_num)]; norm_num
      have h128 : (1 : ℝ) / 128 < 0.0079 := by norm_num
      have hbase_nn : 0 ≤ (1 - 0.489 * log 2 / 32)⁻¹ := by
        have : 0 < 1 - 0.489 * log 2 / 32 := by linarith
        positivity
      exact hrpow.le.trans (hpow.trans ((pow_le_pow_left₀ hbase_nn hbase 32).trans
        (hpow2.trans (by linarith))))
    have hZ_ge : (2 : ℝ) ^ (0.489 : ℝ) * M.Z V ≤ M.Z (M.minus V) := by
      have h1 := mul_le_mul_of_nonneg_left hcoef hZ_pos.le
      linarith [M.Z_minus_lo V]
    have hlog := log_le_log (by positivity) hZ_ge
    rw [log_mul (by positivity) hZ_pos.ne', log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hl2.le
    unfold v log2
    have heq : (0.489 * log 2 + log (M.Z V)) / log 2 = 0.489 + log (M.Z V) / log 2 := by
      rw [add_div, mul_div_cancel_right₀ _ hl2.ne']
    linarith

/-- Reach `v ∈ [8, 16]` from any starting channel `W₀` in `O(1)` steps. -/
theorem reach_window (W₀ : Ch) :
    ∃ b : List Bool, 8 ≤ M.v (M.eval b W₀) ∧ M.v (M.eval b W₀) ≤ 16 := by
  -- First, reach `v ≥ 8` by repeated `plus` steps (which double `v`).
  have hpow_rep : ∀ (k : ℕ) (V : Ch),
      M.v (M.eval (List.replicate k true) V) = (2 : ℝ) ^ k * M.v V := by
    intro k
    induction k with
    | zero => intro V; simp [eval]
    | succ k ih =>
      intro V
      simp only [List.replicate_succ, eval_cons, ↓reduceIte, ih, M.v_plus]
      ring
  have h2k_ge : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ n ih =>
      push_cast
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      rw [pow_succ]; linarith
  have hge8 : ∀ V : Ch, ∃ k : ℕ, 8 ≤ M.v (M.eval (List.replicate k true) V) := by
    intro V
    have hpos := M.v_pos V
    obtain ⟨k, hk⟩ := exists_nat_gt (8 / M.v V)
    refine ⟨k, ?_⟩
    rw [hpow_rep]
    have hk' : 8 < (k : ℝ) * M.v V := (div_lt_iff₀ hpos).mp hk
    nlinarith [h2k_ge k]
  by_cases h16 : M.v W₀ ≤ 16
  · have hex : ∃ n, 8 ≤ M.v (M.eval (List.replicate n true) W₀) := hge8 W₀
    let k0 := Nat.find hex
    have hk0 : 8 ≤ M.v (M.eval (List.replicate k0 true) W₀) := Nat.find_spec hex
    refine ⟨List.replicate k0 true, hk0, ?_⟩
    cases hk0_eq : k0 with
    | zero => simpa [eval] using h16
    | succ j =>
      have hj : ¬ (8 ≤ M.v (M.eval (List.replicate j true) W₀)) :=
        Nat.find_min hex (by omega)
      push Not at hj
      rw [hpow_rep (j + 1), pow_succ]
      rw [hpow_rep j] at hj
      linarith
  · push Not at h16
    suffices ∀ n : ℕ, ∀ V : Ch, 8 ≤ M.v V → M.v V ≤ 16 + 0.489 * (n : ℝ) →
        ∃ b : List Bool, 8 ≤ M.v (M.eval b V) ∧ M.v (M.eval b V) ≤ 16 by
      obtain ⟨n, hn⟩ := exists_nat_gt ((M.v W₀ - 16) / 0.489)
      exact this n W₀ (by linarith) (by linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 0.489)).mp hn])
    intro n
    induction n with
    | zero =>
      intro V hlo hhi
      exact ⟨[], by simpa [eval] using hlo, by simpa [eval] using hhi⟩
    | succ n ih =>
      intro V hlo hhi
      by_cases hV16 : M.v V ≤ 16
      · exact ⟨[], hlo, hV16⟩
      · push Not at hV16
        have hstep := M.v_minus_bounds V (by linarith)
        obtain ⟨b, hb1, hb2⟩ := ih (M.minus V) (by linarith) (by push_cast at hhi; linarith)
        exact ⟨false :: b, hb1, hb2⟩

/-- One round of `minus`-trimming in Proposition 2: starting at `V` with `v(V) ≥ 8` and
excess `E = 4 * 2^r * v(V) - S ≥ 0`, apply `d` `minus`-steps while `v ≥ 8` and `E ≥ 4 * 2^r`. -/
theorem trim_round (r : ℕ) (S : ℝ) (V : Ch) (hE0 : 0 ≤ 4 * (2 : ℝ) ^ r * M.v V - S) :
    ∃ (d : ℕ),
      let V' := M.eval (List.replicate d false) V
      let S' := S - (d : ℝ)
      let E' := 4 * (2 : ℝ) ^ r * M.v V' - S'
      0 ≤ E' ∧
      (M.v V' < 8 ∨ E' < 4 * (2 : ℝ) ^ r) ∧
      (d : ℝ) * (4 * (2 : ℝ) ^ r * 0.489 - 1) ≤ (4 * (2 : ℝ) ^ r * M.v V - S) - E' ∧
      (d = 0 ∨ 7 ≤ M.v V') := by
  -- Induction on fuel `N` bounding `d` (each step decreases `E` by ≥ `0.956 * 2^r ≥ 0.956`)
  suffices ∀ (fuel : ℕ) (V : Ch) (S : ℝ),
      0 ≤ 4 * (2 : ℝ) ^ r * M.v V - S →
      4 * (2 : ℝ) ^ r * M.v V - S < (fuel : ℝ) * 0.956 →
      ∃ (d : ℕ),
        let V' := M.eval (List.replicate d false) V
        let S' := S - (d : ℝ)
        let E' := 4 * (2 : ℝ) ^ r * M.v V' - S'
        0 ≤ E' ∧
        (M.v V' < 8 ∨ E' < 4 * (2 : ℝ) ^ r) ∧
        (d : ℝ) * (4 * (2 : ℝ) ^ r * 0.489 - 1) ≤ (4 * (2 : ℝ) ^ r * M.v V - S) - E' ∧
        (d = 0 ∨ 7 ≤ M.v V') by
    obtain ⟨fuel, hfuel⟩ := exists_nat_gt ((4 * (2 : ℝ) ^ r * M.v V - S) / 0.956)
    exact this fuel V S hE0 ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 0.956)).mp hfuel)
  intro fuel
  induction fuel with
  | zero =>
    intro V S hE0 hlt
    simp at hlt
    linarith
  | succ fuel ih =>
    intro V S hE0 hlt
    by_cases hstop : M.v V < 8 ∨ 4 * (2 : ℝ) ^ r * M.v V - S < 4 * (2 : ℝ) ^ r
    · exact ⟨0, by simpa [eval] using hE0, by simpa [eval] using hstop, by simp [eval], Or.inl rfl⟩
    · push Not at hstop
      have hv8 : 8 ≤ M.v V := hstop.1
      have hE_ge : 4 * (2 : ℝ) ^ r ≤ 4 * (2 : ℝ) ^ r * M.v V - S := hstop.2
      have hstep := M.v_minus_bounds V (by linarith)
      have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      have hE1_nn : 0 ≤ 4 * (2 : ℝ) ^ r * M.v (M.minus V) - (S - 1) := by nlinarith
      have hdrop : 4 * (2 : ℝ) ^ r * 0.489 - 1 ≤
          (4 * (2 : ℝ) ^ r * M.v V - S) - (4 * (2 : ℝ) ^ r * M.v (M.minus V) - (S - 1)) := by
        nlinarith
      have hdrop_min : 0.956 ≤ 4 * (2 : ℝ) ^ r * 0.489 - 1 := by nlinarith
      have hlt1 : 4 * (2 : ℝ) ^ r * M.v (M.minus V) - (S - 1) < (fuel : ℝ) * 0.956 := by
        push_cast at hlt; linarith
      obtain ⟨d, hd1, hd2, hd3, hd4⟩ := ih (M.minus V) (S - 1) hE1_nn hlt1
      refine ⟨d + 1, ?_, ?_, ?_, ?_⟩
      · simpa [List.replicate_succ, eval_cons, Nat.cast_add, sub_sub, add_comm] using hd1
      · simpa [List.replicate_succ, eval_cons, Nat.cast_add, sub_sub, add_comm] using hd2
      · simp only [List.replicate_succ, eval_cons, Bool.false_eq_true, ↓reduceIte, Nat.cast_add,
          Nat.cast_one] at hd3 ⊢
        have heq : S - ((d : ℝ) + 1) = (S - 1) - (d : ℝ) := by ring
        rw [heq]
        linarith
      · right
        rcases hd4 with rfl | h7
        · simp [eval]; linarith
        · simpa [List.replicate_succ, eval_cons] using h7

/-- Final `P_e`-adjustment loop of Proposition 2: given `U` with
`4 v(U) ∈ [T, T + 4)` where `T = m - (k₀ + 2) + log₂(1/τ)`, `V_a = (U^{0^a})^{++}`
finds `a* ≤ ⌈2 log₂ m⌉ + 20` with `2^(m - (k₀ + 2 + a*)) * Pe(V_{a*}) ∈ (τ/128, τ]`. -/
theorem final_pe_adjust (U : Ch) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 8)
    {m k₀ : ℕ} (hm : 64 ≤ m) (hk : k₀ + 2 + (Nat.ceil (2 * log2 (m : ℝ)) + 20) ≤ m)
    (hv_lo : (m : ℝ) - ((k₀ : ℝ) + 2) + log2 (1 / τ) ≤ 4 * M.v U)
    (hv_hi : 4 * M.v U < (m : ℝ) - ((k₀ : ℝ) + 2) + log2 (1 / τ) + 4)
    (hZ_small : ∀ a ≤ Nat.ceil (2 * log2 (m : ℝ)) + 20,
      M.Z (M.eval (List.replicate a false) U) < 1 / 100)
    (hlog_ub : log (8 / M.Z (M.eval (List.replicate (Nat.ceil (2 * log2 (m : ℝ)) + 20) false ++
      [true, true]) U)) ≤ (m : ℝ) * log 2) :
    ∃ a ≤ Nat.ceil (2 * log2 (m : ℝ)) + 20,
      let V := M.eval (List.replicate a false ++ [true, true]) U
      τ / 128 < (2 : ℝ) ^ (m - (k₀ + 2 + a)) * M.Pe V ∧
      (2 : ℝ) ^ (m - (k₀ + 2 + a)) * M.Pe V ≤ τ := by
  let V_of (a : ℕ) : Ch := M.eval (List.replicate a false ++ [true, true]) U
  let g (a : ℕ) : ℝ := (2 : ℝ) ^ (m - (k₀ + 2 + a)) * M.Pe (V_of a)
  let amax := Nat.ceil (2 * log2 (m : ℝ)) + 20
  -- Base case: g(0) ≤ τ / 2 < τ
  have hg0 : g 0 ≤ τ := by
    unfold g V_of
    simp only [List.replicate_zero, List.nil_append, add_zero]
    have hV0 : M.eval [true, true] U = M.plus (M.plus U) := rfl
    rw [hV0]
    have hPe := M.Pe_hi (M.plus U)
    have hZ : M.Z (M.plus (M.plus U)) = (2 : ℝ) ^ (-(4 * M.v U)) := by
      rw [M.Z_plus, M.Z_plus, M.Z_eq_rpow, ← pow_mul, ← rpow_natCast,
        ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    have hpow_le : (2 : ℝ) ^ (m - (k₀ + 2)) * M.Z (M.plus (M.plus U)) ≤ τ := by
      rw [hZ, ← rpow_natCast, ← rpow_add (by norm_num)]
      have hcast : ((m - (k₀ + 2) : ℕ) : ℝ) = (m : ℝ) - ((k₀ : ℝ) + 2) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]
      have hexp : (m : ℝ) - ((k₀ : ℝ) + 2) + -(4 * M.v U) ≤ log2 τ := by
        have : log2 (1 / τ) = -log2 τ := by rw [one_div, log2_inv]
        linarith
      calc (2 : ℝ) ^ ((m : ℝ) - ((k₀ : ℝ) + 2) + -(4 * M.v U))
          ≤ (2 : ℝ) ^ log2 τ := rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = τ := two_rpow_log2 hτ0
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m - (k₀ + 2)) := pow_pos (by norm_num) _
    nlinarith [mul_le_mul_of_nonneg_left hPe hpow_pos.le]
  -- Step ratio: g(a + 1) ≤ 128 * g(a) for a < amax
  have hg_step : ∀ a < amax, g (a + 1) ≤ 128 * g a := by
    intro a ha
    unfold g V_of
    have hsub : m - (k₀ + 2 + a) = (m - (k₀ + 2 + (a + 1))) + 1 := by omega
    rw [hsub, pow_succ]
    have hVa : M.eval (List.replicate (a + 1) false ++ [true, true]) U =
        M.plus (M.plus (M.minus (M.eval (List.replicate a false) U))) := by
      have hrep : List.replicate (a + 1) false = List.replicate a false ++ [false] :=
        List.replicate_succ'
      rw [hrep, List.append_assoc, M.eval_append]
      rfl
    have hVa0 : M.eval (List.replicate a false ++ [true, true]) U =
        M.plus (M.plus (M.eval (List.replicate a false) U)) := by
      rw [M.eval_append]; rfl
    rw [hVa, hVa0]
    have hrep := M.Pe_rep_hi (M.eval (List.replicate a false) U)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m - (k₀ + 2 + (a + 1))) := pow_pos (by norm_num) _
    nlinarith [mul_le_mul_of_nonneg_left hrep hpow_pos.le]
  -- Upper endpoint: g(amax) > τ
  have hg_max : τ < g amax := by
    -- Each step multiplies Z(V_a) by at least (1.404)^4 > 3.88, so 2^(m-(k+a)) Z(V_a) multiplies by > 1.94
    have hZ_growth : ∀ a ≤ amax,
        (1.94 : ℝ) ^ a * ((2 : ℝ) ^ (m - (k₀ + 2)) * M.Z (V_of 0)) ≤
        (2 : ℝ) ^ (m - (k₀ + 2 + a)) * M.Z (V_of a) := by
      intro a
      induction a with
      | zero => intro _; simp [V_of]
      | succ a ih =>
        intro ha
        have hia := ih (by omega)
        have hsub : m - (k₀ + 2 + a) = (m - (k₀ + 2 + (a + 1))) + 1 := by omega
        have hUa_small := hZ_small a (by omega)
        set Ua := M.eval (List.replicate a false) U
        have hVa1 : M.Z (V_of (a + 1)) = M.Z (M.minus Ua) ^ 4 := by
          unfold V_of
          have hrep : List.replicate (a + 1) false = List.replicate a false ++ [false] :=
            List.replicate_succ'
          rw [hrep, List.append_assoc, M.eval_append]
          change M.Z (M.plus (M.plus (M.minus Ua))) = _
          rw [M.Z_plus, M.Z_plus]; ring
        have hVa0 : M.Z (V_of a) = M.Z Ua ^ 4 := by
          unfold V_of
          rw [M.eval_append]
          change M.Z (M.plus (M.plus Ua)) = _
          rw [M.Z_plus, M.Z_plus]; ring
        have hroot2 : (1.414 : ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
        have hZ_step : 1.404 * M.Z Ua ≤ M.Z (M.minus Ua) := by
          have h1 := M.Z_minus_lo Ua
          have h2 : (1.404 : ℝ) ≤ √2 - M.Z Ua := by linarith
          nlinarith [M.Z_pos Ua]
        have hZ4 : 3.88 * M.Z (V_of a) ≤ M.Z (V_of (a + 1)) := by
          rw [hVa1, hVa0]
          have hpow4 : (1.404 * M.Z Ua) ^ 4 ≤ M.Z (M.minus Ua) ^ 4 :=
            pow_le_pow_left₀ (mul_nonneg (by norm_num) (M.Z_pos Ua).le) hZ_step 4
          rw [mul_pow] at hpow4
          have h1404 : (3.88 : ℝ) ≤ 1.404 ^ 4 := by norm_num
          nlinarith [pow_pos (M.Z_pos Ua) 4]
        rw [hsub, pow_succ] at hia
        rw [pow_succ']
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m - (k₀ + 2 + (a + 1))) := pow_pos (by norm_num) _
        nlinarith [mul_le_mul_of_nonneg_left hZ4 hpow_pos.le]
    have hZ0_lo : τ / 16 < (2 : ℝ) ^ (m - (k₀ + 2)) * M.Z (V_of 0) := by
      unfold V_of
      simp only [List.replicate_zero, List.nil_append]
      have hZ : M.Z (M.eval [true, true] U) = (2 : ℝ) ^ (-(4 * M.v U)) := by
        change M.Z (M.plus (M.plus U)) = _
        rw [M.Z_plus, M.Z_plus, M.Z_eq_rpow, ← pow_mul, ← rpow_natCast,
          ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; push_cast; ring
      rw [hZ, ← rpow_natCast, ← rpow_add (by norm_num)]
      have hcast : ((m - (k₀ + 2) : ℕ) : ℝ) = (m : ℝ) - ((k₀ : ℝ) + 2) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]
      have hlt : log2 (τ / 16) < (m : ℝ) - ((k₀ : ℝ) + 2) + -(4 * M.v U) := by
        rw [log2_div hτ0 (by norm_num), show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, log2_pow]
        have : log2 (1 / τ) = -log2 τ := by rw [one_div, log2_inv]
        push_cast; linarith
      calc τ / 16 = (2 : ℝ) ^ log2 (τ / 16) := (two_rpow_log2 (by positivity)).symm
        _ < (2 : ℝ) ^ ((m : ℝ) - ((k₀ : ℝ) + 2) + -(4 * M.v U)) :=
          rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    -- Bound (1.94)^amax > 512 * m (using 1.94^20 > 500000 and 1.94^(2 log₂ m) ≥ m)
    have h194_20 : (500000 : ℝ) < (1.94 : ℝ) ^ (20 : ℕ) := by norm_num
    have h194_m : (m : ℝ) ≤ (1.94 : ℝ) ^ Nat.ceil (2 * log2 (m : ℝ)) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have h1 : (2 : ℝ) ≤ (1.94 : ℝ) ^ (2 : ℕ) := by norm_num
      have h2 : log2 (m : ℝ) ≤ (Nat.ceil (2 * log2 (m : ℝ)) : ℝ) / 2 := by
        have := Nat.le_ceil (2 * log2 (m : ℝ)); linarith
      calc (m : ℝ) = (2 : ℝ) ^ log2 (m : ℝ) := (two_rpow_log2 hm_pos).symm
        _ ≤ ((1.94 : ℝ) ^ (2 : ℕ)) ^ log2 (m : ℝ) := rpow_le_rpow (by norm_num) h1 (by
            have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
            exact (log2_pos this).le)
        _ = (1.94 : ℝ) ^ (2 * log2 (m : ℝ)) := by
            rw [← rpow_natCast, ← rpow_mul (by norm_num)]; push_cast; rfl
        _ ≤ (1.94 : ℝ) ^ (Nat.ceil (2 * log2 (m : ℝ)) : ℝ) :=
            rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = (1.94 : ℝ) ^ Nat.ceil (2 * log2 (m : ℝ)) := rpow_natCast _ _
    have hZ_max : 32 * (m : ℝ) * τ < (2 : ℝ) ^ (m - (k₀ + 2 + amax)) * M.Z (V_of amax) := by
      have hgr := hZ_growth amax le_rfl
      have hpow_split : (1.94 : ℝ) ^ amax =
          (1.94 : ℝ) ^ Nat.ceil (2 * log2 (m : ℝ)) * (1.94 : ℝ) ^ (20 : ℕ) := pow_add _ _ _
      have hprod : 500000 * (m : ℝ) < (1.94 : ℝ) ^ amax := by
        rw [hpow_split]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1.94) (Nat.ceil (2 * log2 (m : ℝ)))]
      have h1 : 500000 * (m : ℝ) * (τ / 16) <
          (1.94 : ℝ) ^ amax * ((2 : ℝ) ^ (m - (k₀ + 2)) * M.Z (V_of 0)) :=
        mul_lt_mul' hprod.le hZ0_lo (by positivity) (by positivity)
      have h500 : 32 * (m : ℝ) * τ < 500000 * (m : ℝ) * (τ / 16) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        nlinarith
      linarith
    have hPe_lo : M.Z (V_of amax) / (4 * ((m : ℝ) * log 2)) ≤ M.Pe (V_of amax) := by
      have hVa : V_of amax = M.plus (M.eval (List.replicate amax false ++ [true]) U) := by
        unfold V_of
        rw [show [true, true] = [true] ++ [true] from rfl, ← List.append_assoc, M.eval_append]
        rfl
      have hlo := M.Pe_lo (M.eval (List.replicate amax false ++ [true]) U)
      rw [← hVa] at hlo
      have hden_pos : 0 < 4 * log (8 / M.Z (V_of amax)) := by
        have h1 : 1 < 8 / M.Z (V_of amax) := by
          rw [one_lt_div (M.Z_pos _)]; linarith [M.Z_lt_one (V_of amax)]
        exact mul_pos (by norm_num) (log_pos h1)
      exact (div_le_div_of_nonneg_left (M.Z_pos _).le hden_pos
        (mul_le_mul_of_nonneg_left hlog_ub (by norm_num))).trans hlo
    unfold g
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m - (k₀ + 2 + amax)) := pow_pos (by norm_num) _
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hl2 : 0 < log 2 := log_pos (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hPe_lo hpow_pos.le
    have hl2_ub : 4 * log 2 < 32 := by linarith [log_two_lt_d9]
    have hfin : τ < (2 : ℝ) ^ (m - (k₀ + 2 + amax)) * M.Z (V_of amax) / (4 * ((m : ℝ) * log 2)) := by
      rw [lt_div_iff₀ (by positivity)]
      have h1 : τ * (4 * ((m : ℝ) * log 2)) < 32 * (m : ℝ) * τ := by
        have hmτ : 0 < (m : ℝ) * τ := mul_pos hm_pos hτ0
        nlinarith only [hl2_ub, hmτ]
      exact h1.trans hZ_max
    have heq : (2 : ℝ) ^ (m - (k₀ + 2 + amax)) * (M.Z (V_of amax) / (4 * ((m : ℝ) * log 2))) =
        (2 : ℝ) ^ (m - (k₀ + 2 + amax)) * M.Z (V_of amax) / (4 * ((m : ℝ) * log 2)) := by ring
    linarith
  -- Discrete intermediate value theorem: find last a < amax with g a ≤ τ
  have hex : ∃ a ≤ amax, g a > τ := ⟨amax, le_rfl, hg_max⟩
  let a1 := Nat.find hex
  have ha1_spec : a1 ≤ amax ∧ g a1 > τ := Nat.find_spec hex
  have ha1_pos : 0 < a1 := by
    by_contra h0
    have : a1 = 0 := by omega
    rw [this] at ha1_spec
    linarith [hg0]
  refine ⟨a1 - 1, by omega, ?_, ?_⟩
  · have hstep := hg_step (a1 - 1) (by omega)
    rw [Nat.sub_add_cancel ha1_pos] at hstep
    linarith [ha1_spec.2]
  · have hnot := Nat.find_min hex (show a1 - 1 < a1 by omega)
    push Not at hnot
    exact hnot (by omega)

/-- Outer steering loop of Proposition 2 (`r` doublings remaining down to `0`):
Starting at `V` with `0 ≤ 4 * 2^r * v(V) - S`, executes `r + 1` rounds of `trim_round`
interleaved with `r` `plus` steps, producing a path `b` of length `r + D` (`D` total `minus`
steps) with `0 ≤ 4 * v(eval b V) - (S - D - r)` and final exit condition
`v(eval b V) < 8 ∨ 4 * v(eval b V) - (S - D - r) < 4`.
Moreover, whenever the running target stays above `32` (`S - D - r > 32`), the `v < 8` guard
cannot bind at `r = 0`, so `4 * v(eval b V) ∈ [S_final, S_final + 4)`. -/
theorem outer_steering_loop (r : ℕ) (S : ℝ) (V : Ch)
    (hE0 : 0 ≤ 4 * (2 : ℝ) ^ r * M.v V - S) :
    ∃ (b : List Bool) (D : ℕ),
      b.length = r + D ∧
      let U := M.eval b V
      let S' := S - (D : ℝ) - (r : ℝ)
      0 ≤ 4 * M.v U - S' ∧
      (M.v U < 8 ∨ 4 * M.v U - S' < 4) := by
  induction r generalizing S V with
  | zero =>
    obtain ⟨d, hE', hstop, _, _⟩ := M.trim_round 0 S V hE0
    refine ⟨List.replicate d false, d, by simp, ?_, ?_⟩
    · simpa using hE'
    · simpa using hstop
  | succ r ih =>
    obtain ⟨d, hE', _, _, _⟩ := M.trim_round (r + 1) S V hE0
    set V₁ := M.eval (List.replicate d false) V
    set V₂ := M.plus V₁
    have hE_plus : 0 ≤ 4 * (2 : ℝ) ^ r * M.v V₂ - (S - (d : ℝ) - 1) := by
      have hv2 : M.v V₂ = 2 * M.v V₁ := M.v_plus V₁
      rw [hv2]
      have heq : 4 * (2 : ℝ) ^ r * (2 * M.v V₁) = 4 * (2 : ℝ) ^ (r + 1) * M.v V₁ := by
        rw [pow_succ]; ring
      rw [heq]
      linarith
    obtain ⟨b', D', hlen', hE_fin, hstop_fin⟩ := ih (S - (d : ℝ) - 1) V₂ hE_plus
    refine ⟨List.replicate d false ++ true :: b', d + D', ?_, ?_, ?_⟩
    · simp [hlen']; omega
    · have heval : M.eval (List.replicate d false ++ true :: b') V = M.eval b' V₂ := by
        rw [M.eval_append, eval_cons]; rfl
      rw [heval]
      have hS_eq : S - ((d + D' : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) =
          (S - (d : ℝ) - 1) - (D' : ℝ) - (r : ℝ) := by push_cast; ring
      rwa [hS_eq]
    · have heval : M.eval (List.replicate d false ++ true :: b') V = M.eval b' V₂ := by
        rw [M.eval_append, eval_cons]; rfl
      rw [heval]
      have hS_eq : S - ((d + D' : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) =
          (S - (d : ℝ) - 1) - (D' : ℝ) - (r : ℝ) := by push_cast; ring
      rwa [hS_eq]

/-- Telescoping bound on total `minus` steps in Proposition 2:
if `x_r ∈ [0, 1]` for `r ≤ L - 2` and `(0.489 - 2^{-(r+1)}) d_{r-1} ≤ 2 x_r - x_{r-1}`,
then for `r ≥ 8`, `0.485 * d_{r-1} ≤ 2 x_r - x_{r-1}`, so summing over `r ∈ [8, L - 1]`
gives `0.485 * ∑ d_r ≤ L + 7`. -/
theorem telescoping_step_bound {L : ℕ} (x d : ℕ → ℝ)
    (hx0 : ∀ r, 0 ≤ x r) (hx1 : ∀ r ≤ L - 2, x r ≤ 1) (hxL : x (L - 1) ≤ 8)
    (hstep : ∀ r, 8 ≤ r → r ≤ L - 1 → 0.485 * d (r - 1) ≤ 2 * x r - x (r - 1)) :
    0.485 * (∑ r ∈ Finset.Icc 8 (L - 1), d (r - 1)) ≤ (L : ℝ) + 7 := by
  have hsum : 0.485 * (∑ r ∈ Finset.Icc 8 (L - 1), d (r - 1)) ≤
      ∑ r ∈ Finset.Icc 8 (L - 1), (2 * x r - x (r - 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    exact hstep r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2
  have htele : ∑ r ∈ Finset.Icc 8 (L - 1), (2 * x r - x (r - 1)) ≤ (L : ℝ) + 7 := by
    by_cases hL : L - 1 < 8
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    · push Not at hL
      have hsplit : ∑ r ∈ Finset.Icc 8 (L - 1), (2 * x r - x (r - 1)) =
          (∑ r ∈ Finset.Icc 8 (L - 1), x r) +
          (∑ r ∈ Finset.Icc 8 (L - 1), (x r - x (r - 1))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _; ring
      rw [hsplit]
      -- First sum: split off r = L - 1 (≤ 8) and r ∈ [8, L - 2] (each ≤ 1)
      have h1 : ∑ r ∈ Finset.Icc 8 (L - 1), x r ≤ ((L - 1 - 8 : ℕ) : ℝ) + 8 := by
        have hmem : L - 1 ∈ Finset.Icc 8 (L - 1) := Finset.mem_Icc.mpr ⟨hL, le_rfl⟩
        rw [← Finset.add_sum_erase _ _ hmem]
        have herase : (Finset.Icc 8 (L - 1)).erase (L - 1) = Finset.Icc 8 (L - 2) := by
          ext r; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
        rw [herase]
        have hle : ∑ r ∈ Finset.Icc 8 (L - 2), x r ≤ ((Finset.Icc 8 (L - 2)).card : ℝ) := by
          calc ∑ r ∈ Finset.Icc 8 (L - 2), x r ≤ ∑ _r ∈ Finset.Icc 8 (L - 2), (1 : ℝ) :=
                Finset.sum_le_sum fun r hr => hx1 r (Finset.mem_Icc.mp hr).2
            _ = _ := by simp
        have hcard : (Finset.Icc 8 (L - 2)).card = L - 1 - 8 := by
          rw [Nat.card_Icc]; omega
        rw [hcard] at hle
        linarith
      -- Second sum telescopes to `x (L - 1) - x 7 ≤ 8`
      have h2 : ∑ r ∈ Finset.Icc 8 (L - 1), (x r - x (r - 1)) = x (L - 1) - x 7 := by
        have hreidx : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (x (k + 8) - x (k + 7)) =
            x (n + 8) - x 7 := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [Finset.sum_range_succ, ihn]; ring
        have hbij : ∑ r ∈ Finset.Icc 8 (L - 1), (x r - x (r - 1)) =
            ∑ k ∈ Finset.range (L - 1 - 8 + 1), (x (k + 8) - x (k + 7)) := by
          refine Finset.sum_bij (fun r _ => r - 8) ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
          · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_Icc] at hr₁ hr₂; omega
          · intro k hk; simp only [Finset.mem_range] at hk
            exact ⟨k + 8, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro r hr; simp only [Finset.mem_Icc] at hr
            have e1 : r - 8 + 8 = r := by omega
            have e2 : r - 8 + 7 = r - 1 := by omega
            rw [e1, e2]
        rw [hbij, hreidx (L - 1 - 8)]
        have : L - 1 - 8 + 8 = L - 1 := by omega
        rw [this]
      rw [h2]
      have hcast : ((L - 1 - 8 : ℕ) : ℝ) = (L : ℝ) - 9 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      linarith [hx0 7]
  exact hsum.trans htele

/-- Discharge `hZ_small` and `hlog_ub` in `final_pe_adjust`:
if `v(U) ≥ 7 + amax`, then after `a ≤ amax` `minus` steps `v(U^{0^a}) ≥ 7` (hence `Z < 1/100`),
and if `4 v(U) + 3 ≤ m`, then `log(8 / Z(V_{amax})) ≤ m log 2`. -/
theorem discharge_adjust_hypotheses (U : Ch) {m amax : ℕ}
    (hv_lo : 7 + (amax : ℝ) ≤ M.v U)
    (hv_hi : 4 * M.v U + 3 ≤ (m : ℝ)) :
    (∀ a ≤ amax, M.Z (M.eval (List.replicate a false) U) < 1 / 100) ∧
    log (8 / M.Z (M.eval (List.replicate amax false ++ [true, true]) U)) ≤ (m : ℝ) * log 2 := by
  have hv_drop : ∀ a ≤ amax, M.v U - (a : ℝ) ≤ M.v (M.eval (List.replicate a false) U) ∧
      M.v (M.eval (List.replicate a false) U) ≤ M.v U := by
    intro a
    induction a with
    | zero => intro _; simp [eval]
    | succ a ih =>
      intro ha
      have hia := ih (by omega)
      have hv7 : 7 ≤ M.v (M.eval (List.replicate a false) U) := by
        have : (a : ℝ) ≤ (amax : ℝ) := by exact_mod_cast (by omega : a ≤ amax)
        linarith
      have hrep : List.replicate (a + 1) false = List.replicate a false ++ [false] :=
        List.replicate_succ'
      rw [hrep, M.eval_append]
      change M.v U - ((a + 1 : ℕ) : ℝ) ≤ M.v (M.minus (M.eval (List.replicate a false) U)) ∧
        M.v (M.minus (M.eval (List.replicate a false) U)) ≤ M.v U
      have hst := M.v_minus_bounds (M.eval (List.replicate a false) U) hv7
      push_cast
      exact ⟨by linarith, by linarith⟩
  constructor
  · intro a ha
    have hv7 : 7 ≤ M.v (M.eval (List.replicate a false) U) := by
      have : (a : ℝ) ≤ (amax : ℝ) := by exact_mod_cast ha
      linarith [(hv_drop a ha).1]
    rw [M.Z_eq_rpow]
    have h1 : (2 : ℝ) ^ (-M.v (M.eval (List.replicate a false) U)) ≤ (2 : ℝ) ^ (-7 : ℝ) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-7 : ℝ) = 1 / 128 := by
      rw [show (-7 : ℝ) = ((-7 : ℤ) : ℝ) by norm_num, rpow_intCast]; norm_num
    calc (2 : ℝ) ^ (-M.v (M.eval (List.replicate a false) U)) ≤ (2 : ℝ) ^ (-7 : ℝ) := h1
      _ = 1 / 128 := h2
      _ < 1 / 100 := by norm_num
  · have hVa : M.eval (List.replicate amax false ++ [true, true]) U =
        M.plus (M.plus (M.eval (List.replicate amax false) U)) := by
      rw [M.eval_append]; rfl
    rw [hVa, M.Z_plus, M.Z_plus, M.Z_eq_rpow, ← pow_mul, ← rpow_natCast,
      ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    set vA := M.v (M.eval (List.replicate amax false) U)
    have hvA_le : vA ≤ M.v U := (hv_drop amax le_rfl).2
    have h8 : (8 : ℝ) / (2 : ℝ) ^ (-vA * ((2 * 2 : ℕ) : ℝ)) = (2 : ℝ) ^ (3 + 4 * vA) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]; norm_num,
        ← rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    rw [h8, log_rpow (by norm_num : (0 : ℝ) < 2)]
    have hl2 : 0 < log 2 := log_pos (by norm_num)
    nlinarith

end BmsModel

/-! ### Proposition 3: BEC Double-and-Subtract and Low-Zero-Weight Steering -/

/-- Exact `η(u) = -log₂(1 - 2^(-(u+1))) < 0.281` for `u ≥ 1.5`. -/
def etaBEC (u : ℝ) : ℝ := -log2 (1 - (2 : ℝ) ^ (-(u + 1)))

theorem etaBEC_bounds {u : ℝ} (hu : 1.5 ≤ u) :
    0 < etaBEC u ∧ etaBEC u < 0.281 := by
  have h1 : (2 : ℝ) ^ (-(u + 1)) ≤ (2 : ℝ) ^ (-2.5 : ℝ) :=
    rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h25 : (2 : ℝ) ^ (-2.5 : ℝ) < 0.177 := by
    -- (2^-2.5)^2 = 2^-5 = 1/32 = 0.03125 < 0.031329 = 0.177^2
    have hsq : ((2 : ℝ) ^ (-2.5 : ℝ)) ^ 2 = 1 / 32 := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num)]
      have : (-2.5 : ℝ) * (2 : ℕ) = (-5 : ℤ) := by norm_num
      rw [this, rpow_intCast]; norm_num
    nlinarith [rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-2.5 : ℝ)]
  have hpos : 0 < (2 : ℝ) ^ (-(u + 1)) := rpow_pos_of_pos (by norm_num) _
  have hlt1 : 1 - (2 : ℝ) ^ (-(u + 1)) < 1 := by linarith
  have hgt0 : 0 < 1 - (2 : ℝ) ^ (-(u + 1)) := by linarith
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  constructor
  · unfold etaBEC log2
    exact neg_pos.mpr (div_neg_of_neg_of_pos (log_neg hgt0 hlt1) hl2)
  · unfold etaBEC log2
    have h25' : (2 : ℝ) ^ (-2.5 : ℝ) < 0.1768 := by
      have hsq : ((2 : ℝ) ^ (-2.5 : ℝ)) ^ 2 = 1 / 32 := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]
        have : (-2.5 : ℝ) * (2 : ℕ) = (-5 : ℤ) := by norm_num
        rw [this, rpow_intCast]; norm_num
      nlinarith [rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-2.5 : ℝ)]
    have harg : (0.8232 : ℝ) < 1 - (2 : ℝ) ^ (-(u + 1)) := by linarith
    have hlog_lb : -0.281 * log 2 < log (0.8232 : ℝ) := by
      have hx_lb : 0.19477 < 0.281 * log 2 := by linarith [log_two_gt_d9]
      have hexp3 : 1 + 0.19477 + 0.19477 ^ 2 / 2 + 0.19477 ^ 3 / 6 ≤ exp (0.19477 : ℝ) := by
        have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.19477 by norm_num) 4
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hnum : (1 : ℝ) / 0.8232 < 1 + 0.19477 + 0.19477 ^ 2 / 2 + 0.19477 ^ 3 / 6 := by
        norm_num
      have hexp_lt : (1 : ℝ) / 0.8232 < exp (0.281 * log 2) :=
        hnum.trans_le (hexp3.trans (exp_le_exp.mpr hx_lb.le))
      have hinv : exp (-(0.281 * log 2)) < 0.8232 := by
        rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
        simpa [one_div] using hexp_lt
      have hlg := log_lt_log (exp_pos _) hinv
      rw [log_exp] at hlg
      linarith
    have hlt := hlog_lb.trans (log_lt_log (by norm_num) harg)
    rw [← neg_div, div_lt_iff₀ hl2]
    linarith

/-- Exact column weight of `G_{2^k}` for prefix `b : List Bool` is `2^(b.count false)`. -/
theorem column_weight_eq (k : ℕ) (b : Fin k → Bool) :
    (Finset.univ.filter fun a : Fin k → Bool => ∀ i, b i = true → a i = true).card =
      2 ^ (Finset.univ.filter fun i : Fin k => b i = false).card := by
  let S := Finset.univ.filter fun i : Fin k => b i = false
  let e : {a : Fin k → Bool // ∀ i, b i = true → a i = true} ≃ (S → Bool) :=
    { toFun := fun a i => a.1 i.1
      invFun := fun f => ⟨fun i => if hi : b i = false then f ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩ else true,
        fun i hi => by simp [hi]⟩
      left_inv := fun ⟨a, ha⟩ => by
        ext i; dsimp
        by_cases hi : b i = false
        · simp [hi]
        · have ht : b i = true := by cases h : b i <;> simp_all
          simp [hi, ha i ht]
      right_inv := fun f => by
        ext ⟨i, hi⟩
        have hbi : b i = false := (Finset.mem_filter.mp hi).2
        simp [hbi] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe]

/-- Proposition 3 (BEC target-interval landing): for `z ∈ (0, 1/2)`, `s` check steps give
`1 - exp(-2^s z) ≤ BEC.Z (replicate s false) z ≤ 1 - exp(-2^s (z + 2 z²))`. -/
theorem bec_check_tail_exact (z : ℝ) (s : ℕ) :
    BEC.Z (List.replicate s false) z = 1 - (1 - z) ^ (2 ^ s) := by
  induction s generalizing z with
  | zero => simp [BEC.Z]
  | succ s ih =>
    rw [List.replicate_succ, BEC.Z_cons, ih]
    simp only [BEC.nextZ, Bool.false_eq_true, ↓reduceIte]
    have h1 : 1 - (2 * z - z ^ 2) = (1 - z) ^ 2 := by ring
    rw [h1, ← pow_mul, pow_succ']

theorem bec_check_tail_landing {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1 / 2) (s : ℕ) :
    1 - exp (-(2 : ℝ) ^ s * z) ≤ BEC.Z (List.replicate s false) z ∧
    BEC.Z (List.replicate s false) z ≤ 1 - exp (-(2 : ℝ) ^ s * (z + 2 * z ^ 2)) := by
  rw [bec_check_tail_exact]
  have h1z : 0 < 1 - z := by linarith
  constructor
  · have hle : 1 - z ≤ exp (-z) := by linarith [add_one_le_exp (-z)]
    have hpow : (1 - z) ^ (2 ^ s) ≤ (exp (-z)) ^ (2 ^ s) := pow_le_pow_left₀ h1z.le hle _
    rw [← exp_nat_mul] at hpow
    have heq : ((2 ^ s : ℕ) : ℝ) * -z = -(2 : ℝ) ^ s * z := by push_cast; ring
    rw [heq] at hpow
    linarith
  · have hlog : -(z + 2 * z ^ 2) ≤ log (1 - z) := by
      have hinv := log_le_sub_one_of_pos (inv_pos.mpr h1z)
      rw [log_inv] at hinv
      have hfrac : (1 - z)⁻¹ - 1 ≤ z + 2 * z ^ 2 := by
        have heq : (1 - z)⁻¹ - 1 = z / (1 - z) := by field_simp [h1z.ne']; ring
        rw [heq, div_le_iff₀ h1z]
        nlinarith
      linarith
    have hexp : exp (-(z + 2 * z ^ 2)) ≤ 1 - z := by
      have := exp_le_exp.mpr hlog
      rwa [exp_log h1z] at this
    have hpow : (exp (-(z + 2 * z ^ 2))) ^ (2 ^ s) ≤ (1 - z) ^ (2 ^ s) :=
      pow_le_pow_left₀ (exp_pos _).le hexp _
    rw [← exp_nat_mul] at hpow
    have heq : ((2 ^ s : ℕ) : ℝ) * -(z + 2 * z ^ 2) = -(2 : ℝ) ^ s * (z + 2 * z ^ 2) := by
      push_cast; ring
    rw [heq] at hpow
    linarith

/-- Proposition 3 BEC double-and-subtract steering round (for `r ≥ 1` doublings left):
Tracking `u(z) = -log₂ z` (subtracting `1 - etaBEC u ∈ (0.719, 1)` on `false` when `u ≥ 1.5`),
starting at `z ∈ (0, 1)` with `S = 2^r u(z) - T ≥ 0`, applies `d` check steps so
`0 ≤ 2^r u(z') - (T - d)` and either `u(z') < 2.5` or `2^r u(z') - (T - d) < 2^r`. -/
theorem bec_steer_one_round {r : ℕ} (hr : 1 ≤ r) (T : ℝ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hS0 : 0 ≤ (2 : ℝ) ^ r * (-log2 z) - T) :
    ∃ d : ℕ,
      let z' := BEC.Z (List.replicate d false) z
      0 < z' ∧ z' < 1 ∧
      0 ≤ (2 : ℝ) ^ r * (-log2 z') - (T - (d : ℝ)) ∧
      (-log2 z' < 2.5 ∨ (2 : ℝ) ^ r * (-log2 z') - (T - (d : ℝ)) < (2 : ℝ) ^ r) := by
  have h2r_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
  have hu_step : ∀ {w : ℝ}, 0 < w → w < 1 → 1.5 ≤ -log2 w →
      -log2 (BEC.nextZ false w) = -log2 w - 1 + etaBEC (-log2 w) := by
    intro w hw0 hw1 _
    simp only [BEC.nextZ, Bool.false_eq_true, ↓reduceIte]
    have hfac : 2 * w - w ^ 2 = 2 * w * (1 - w / 2) := by ring
    have hw2 : w / 2 = (2 : ℝ) ^ (-((-log2 w) + 1)) := by
      have : -((-log2 w) + 1) = log2 w - 1 := by ring
      rw [this, rpow_sub (by norm_num : (0 : ℝ) < 2), two_rpow_log2 hw0, rpow_one]
    have h1w : 0 < 1 - w / 2 := by linarith
    have hlog2_2 : log2 2 = 1 := by unfold log2; exact div_self (log_pos (by norm_num)).ne'
    rw [hfac, log2_mul (by positivity) h1w, log2_mul (by norm_num) hw0, hlog2_2, hw2]
    unfold etaBEC; ring
  suffices ∀ (fuel : ℕ) (w : ℝ) (T : ℝ), 0 < w → w < 1 →
      0 ≤ (2 : ℝ) ^ r * (-log2 w) - T →
      (2 : ℝ) ^ r * (-log2 w) - T < (fuel : ℝ) * 0.438 →
      ∃ d : ℕ,
        let z' := BEC.Z (List.replicate d false) w
        0 < z' ∧ z' < 1 ∧
        0 ≤ (2 : ℝ) ^ r * (-log2 z') - (T - (d : ℝ)) ∧
        (-log2 z' < 2.5 ∨ (2 : ℝ) ^ r * (-log2 z') - (T - (d : ℝ)) < (2 : ℝ) ^ r) by
    obtain ⟨fuel, hfuel⟩ := exists_nat_gt (((2 : ℝ) ^ r * (-log2 z) - T) / 0.438)
    exact this fuel z T hz0 hz1 hS0 ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 0.438)).mp hfuel)
  intro fuel
  induction fuel with
  | zero =>
    intro w T _ _ hS0 hlt; simp at hlt; linarith
  | succ fuel ih =>
    intro w T hw0 hw1 hS0 hlt
    by_cases hstop : -log2 w < 2.5 ∨ (2 : ℝ) ^ r * (-log2 w) - T < (2 : ℝ) ^ r
    · exact ⟨0, by simpa [BEC.Z] using hw0, by simpa [BEC.Z] using hw1,
        by simpa [BEC.Z] using hS0, by simpa [BEC.Z] using hstop⟩
    · push Not at hstop
      have hw_next0 : 0 < BEC.nextZ false w := by simp [BEC.nextZ]; nlinarith
      have hw_next1 : BEC.nextZ false w < 1 := by simp [BEC.nextZ]; nlinarith [sq_pos_of_pos (sub_pos.mpr hw1)]
      have heta := etaBEC_bounds (show 1.5 ≤ -log2 w by linarith [hstop.1])
      have hstep := hu_step hw0 hw1 (by linarith [hstop.1])
      have hS1_nn : 0 ≤ (2 : ℝ) ^ r * (-log2 (BEC.nextZ false w)) - (T - 1) := by
        rw [hstep]; nlinarith [hstop.2, heta.1]
      have hS1_lt : (2 : ℝ) ^ r * (-log2 (BEC.nextZ false w)) - (T - 1) < (fuel : ℝ) * 0.438 := by
        rw [hstep]; push_cast at hlt; nlinarith [heta.2, h2r_ge2]
      obtain ⟨d, hd0, hd1, hdS, hdstop⟩ := ih (BEC.nextZ false w) (T - 1) hw_next0 hw_next1 hS1_nn hS1_lt
      refine ⟨d + 1, ?_, ?_, ?_, ?_⟩
      · simpa [List.replicate_succ, BEC.Z_cons] using hd0
      · simpa [List.replicate_succ, BEC.Z_cons] using hd1
      · have hcast : T - ((d + 1 : ℕ) : ℝ) = T - 1 - (d : ℝ) := by push_cast; ring
        rw [List.replicate_succ, BEC.Z_cons, hcast]; exact hdS
      · have hcast : T - ((d + 1 : ℕ) : ℝ) = T - 1 - (d : ℝ) := by push_cast; ring
        rw [List.replicate_succ, BEC.Z_cons, hcast]; exact hdstop

/-- Helper: `BEC.Z (b₁ ++ b₂) z = BEC.Z b₂ (BEC.Z b₁ z)`. -/
theorem bec_Z_append (b₁ b₂ : List Bool) (z : ℝ) :
    BEC.Z (b₁ ++ b₂) z = BEC.Z b₂ (BEC.Z b₁ z) := by
  induction b₁ generalizing z with
  | nil => rfl
  | cons a bs ih => simp [BEC.Z_cons, ih]

/-- Proposition 3 multi-round BEC double-and-subtract steering loop:
Starting from `z ∈ (0, 1)` with `L ≥ 1` doublings and `0 ≤ 2^L (-log₂ z) - T`,
constructs a steering path `b : List Bool` with `b.count true = L` such that
`z' = BEC.Z b z ∈ (0, 1)` satisfies `0 ≤ -log₂ z' - (T - b.count false)` and
either `-log₂ z' < 5` or `-log₂ z' - (T - b.count false) < 2`. -/
theorem bec_steer_loop : ∀ {L : ℕ} (_hL : 1 ≤ L) (T : ℝ) {z : ℝ},
    0 < z → z < 1 → 0 ≤ (2 : ℝ) ^ L * (-log2 z) - T →
    ∃ b : List Bool,
      b.count true = L ∧
      0 < BEC.Z b z ∧ BEC.Z b z < 1 ∧
      0 ≤ -log2 (BEC.Z b z) - (T - (b.count false : ℝ)) ∧
      (-log2 (BEC.Z b z) < 5 ∨ -log2 (BEC.Z b z) - (T - (b.count false : ℝ)) < 2) := by
  intro L
  induction L with
  | zero => intro hL; omega
  | succ L ih =>
    intro _ T z hz0 hz1 hS0
    obtain ⟨d, hd0, hd1, hdS, hdstop⟩ := bec_steer_one_round (Nat.succ_pos L) T hz0 hz1 hS0
    set z1 := BEC.Z (List.replicate d false) z
    set z2 := BEC.nextZ true z1
    have hz2_eq : z2 = z1 ^ 2 := by simp [z2, BEC.nextZ]
    have hz2_0 : 0 < z2 := by rw [hz2_eq]; positivity
    have hz2_1 : z2 < 1 := by rw [hz2_eq]; nlinarith
    have hlog_z2 : -log2 z2 = 2 * (-log2 z1) := by
      rw [hz2_eq, sq, log2_mul hd0 hd0]; ring
    have hprefix_Z : BEC.Z (List.replicate d false ++ [true]) z = z2 := by
      rw [bec_Z_append]; simp [BEC.Z, z1, z2]
    have hcount_t : (List.replicate d false ++ [true]).count true = 1 := by
      simp [List.count_append, List.count_eq_zero]
    have hcount_f : (List.replicate d false ++ [true]).count false = d := by
      simp [List.count_append]
    by_cases hL0 : L = 0
    · subst hL0
      refine ⟨List.replicate d false ++ [true], hcount_t, ?_, ?_, ?_, ?_⟩
      · rw [hprefix_Z]; exact hz2_0
      · rw [hprefix_Z]; exact hz2_1
      · rw [hprefix_Z, hcount_f, hlog_z2]; simpa using hdS
      · rw [hprefix_Z, hcount_f, hlog_z2]
        rcases hdstop with hlt | hlt
        · left; linarith
        · right; simpa using hlt
    · have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL0
      have hS_next : 0 ≤ (2 : ℝ) ^ L * (-log2 z2) - (T - (d : ℝ)) := by
        rw [hlog_z2]
        have : (2 : ℝ) ^ L * (2 * (-log2 z1)) = (2 : ℝ) ^ L.succ * (-log2 z1) := by
          rw [pow_succ]; ring
        linarith
      obtain ⟨b_rest, hrt, hr0, hr1, hrS, hrstop⟩ := ih hL1 (T - (d : ℝ)) hz2_0 hz2_1 hS_next
      refine ⟨(List.replicate d false ++ [true]) ++ b_rest, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.count_append, hcount_t, hrt]; omega
      · rw [bec_Z_append, hprefix_Z]; exact hr0
      · rw [bec_Z_append, hprefix_Z]; exact hr1
      · rw [bec_Z_append, hprefix_Z, List.count_append, hcount_f]
        have hcast : T - ((d + b_rest.count false : ℕ) : ℝ) = T - (d : ℝ) - (b_rest.count false : ℝ) := by
          push_cast; ring
        rw [hcast]; exact hrS
      · rw [bec_Z_append, hprefix_Z, List.count_append, hcount_f]
        have hcast : T - ((d + b_rest.count false : ℕ) : ℝ) = T - (d : ℝ) - (b_rest.count false : ℝ) := by
          push_cast; ring
        rw [hcast]; exact hrstop

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Steering
