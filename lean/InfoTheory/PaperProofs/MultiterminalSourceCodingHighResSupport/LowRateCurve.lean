import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.LowRateLocalMin

/-!
# Appendix A (Part 3): Subsequence Localization & Exact Single-Letter Berger–Tung Curve (Theorem 5(2))

Completes the proof of **Theorem 5(2)** (`exact_lowrate_bt_curve`):
for every fixed `p ∈ (0, 1/2)` with `ρ = 1 - 2p ∈ (0, 1)`, there exists `ε₀ > 0` such that
for all `ε ∈ (0, ε₀)` and `D = 1/2 - ε`:
- if `0 < ρ ≤ √2 - 1`:
  `rSumBT p hp0 hp1 D D = 2 * phiBits (2 * ε) - phiBits (4 * ρ * ε ^ 2)`
  `= 1 + binaryEntropy (binaryConv p (binaryConv D D)) - 2 * binaryEntropy D`;
- if `√2 - 1 < ρ < 1`:
  `rSumBT p hp0 hp1 D D = phiBits (4 * ε / (1 + ρ))`
  `= 1 - binaryEntropy ((2 * D - p) / (2 * (1 - p)))`.
-/

open scoped BigOperators
open Real Set Filter InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-! ### 1. Continuous Normalized Advantage `normF` and Equality Classification -/

/-- Continuous normalized advantage `F_ρ / λ` in compact coordinates `(sA, P, sB, Q)`
    where `uA = sA √(P(1-P))` and `uB = sB √(Q(1-Q))`. -/
noncomputable def normF (ρ sA P sB Q : ℝ) : ℝ :=
  let uA := sA * Real.sqrt (P * (1 - P))
  let uB := sB * Real.sqrt (Q * (1 - Q))
  (|Q * uA + ρ * P * uB| + |ρ * Q * uA + P * uB|) +
  (|(1 - Q) * uA - ρ * P * uB| + |ρ * (1 - Q) * uA - P * uB|) +
  (|-Q * uA + ρ * (1 - P) * uB| + |-ρ * Q * uA + (1 - P) * uB|) +
  (|(1 - Q) * uA + ρ * (1 - P) * uB| + |ρ * (1 - Q) * uA + (1 - P) * uB|)

lemma normF_continuous (ρ : ℝ) :
    Continuous (fun x : ℝ × ℝ × ℝ × ℝ => normF ρ x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold normF
  fun_prop

/-- Exact identity `twoPtF ρ ap am bp bm / lam = normF ρ (√(ap*am)/lam) (twoPtP ap am) (√(bp*bm)/lam) (twoPtP bp bm)`. -/
lemma twoPtF_div_eq_normF {ρ lam ap am bp bm : ℝ} (hlam : 0 < lam)
    (hap : 0 ≤ ap) (ham : 0 ≤ am) (hbp : 0 ≤ bp) (hbm : 0 ≤ bm) :
    twoPtF ρ ap am bp bm / lam =
      normF ρ (Real.sqrt (ap * am) / lam) (twoPtP ap am) (Real.sqrt (bp * bm) / lam) (twoPtP bp bm) := by
  set P := twoPtP ap am
  set Q := twoPtP bp bm
  have h1mP : 1 - P = twoPtQ ap am := by linarith [twoPtP_add_twoPtQ hap ham]
  have h1mQ : 1 - Q = twoPtQ bp bm := by linarith [twoPtP_add_twoPtQ hbp hbm]
  have hP0 : 0 ≤ P := twoPtP_nonneg hap ham
  have h1P0 : 0 ≤ 1 - P := by rw [h1mP]; exact twoPtQ_nonneg hap ham
  have hQ0 : 0 ≤ Q := twoPtP_nonneg hbp hbm
  have h1Q0 : 0 ≤ 1 - Q := by rw [h1mQ]; exact twoPtQ_nonneg hbp hbm
  have huA : Real.sqrt (ap * am) / lam * Real.sqrt (P * (1 - P)) = P * ap / lam := by
    rw [h1mP]; unfold P twoPtP twoPtQ
    by_cases h : ap + am = 0
    · have h1 : ap = 0 := by linarith
      have h2 : am = 0 := by linarith
      simp [h, h1, h2]
    · rw [if_neg h, if_neg h]
      have hpos : 0 < ap + am := lt_of_le_of_ne (by linarith) (Ne.symm h)
      have hmul : am / (ap + am) * (ap / (ap + am)) = ap * am / (ap + am) ^ 2 := by field_simp [hpos.ne']
      rw [hmul, Real.sqrt_div (mul_nonneg hap ham), Real.sqrt_sq hpos.le]
      have hsq : Real.sqrt (ap * am) * Real.sqrt (ap * am) = ap * am := Real.mul_self_sqrt (mul_nonneg hap ham)
      rw [div_mul_div_comm, hsq]; field_simp [hlam.ne', hpos.ne']
  have huA' : Real.sqrt (ap * am) / lam * Real.sqrt (P * (1 - P)) = (1 - P) * am / lam := by
    rw [huA, h1mP]; congr 1; linarith [twoPt_mean_zero hap ham]
  have huB : Real.sqrt (bp * bm) / lam * Real.sqrt (Q * (1 - Q)) = Q * bp / lam := by
    rw [h1mQ]; unfold Q twoPtP twoPtQ
    by_cases h : bp + bm = 0
    · have h1 : bp = 0 := by linarith
      have h2 : bm = 0 := by linarith
      simp [h1, h2]
    · rw [if_neg h, if_neg h]
      have hpos : 0 < bp + bm := lt_of_le_of_ne (by linarith) (Ne.symm h)
      have hmul : bm / (bp + bm) * (bp / (bp + bm)) = bp * bm / (bp + bm) ^ 2 := by field_simp [hpos.ne']
      rw [hmul, Real.sqrt_div (mul_nonneg hbp hbm), Real.sqrt_sq hpos.le]
      have hsq : Real.sqrt (bp * bm) * Real.sqrt (bp * bm) = bp * bm := Real.mul_self_sqrt (mul_nonneg hbp hbm)
      rw [div_mul_div_comm, hsq]; field_simp [hlam.ne', hpos.ne']
  have huB' : Real.sqrt (bp * bm) / lam * Real.sqrt (Q * (1 - Q)) = (1 - Q) * bm / lam := by
    rw [huB, h1mQ]; congr 1; linarith [twoPt_mean_zero hbp hbm]
  have habs_pull : ∀ (c x : ℝ), 0 ≤ c → c * |x| / lam = |c * x / lam| := fun c x hc => by
    rw [abs_div, abs_of_pos hlam, abs_mul, abs_of_nonneg hc]
  unfold twoPtF normF
  dsimp only
  rw [← h1mP, ← h1mQ]
  simp only [add_div, mul_add]
  rw [habs_pull (P * Q) _ (mul_nonneg hP0 hQ0), habs_pull (P * Q) _ (mul_nonneg hP0 hQ0),
      habs_pull (P * (1 - Q)) _ (mul_nonneg hP0 h1Q0), habs_pull (P * (1 - Q)) _ (mul_nonneg hP0 h1Q0),
      habs_pull ((1 - P) * Q) _ (mul_nonneg h1P0 hQ0), habs_pull ((1 - P) * Q) _ (mul_nonneg h1P0 hQ0),
      habs_pull ((1 - P) * (1 - Q)) _ (mul_nonneg h1P0 h1Q0), habs_pull ((1 - P) * (1 - Q)) _ (mul_nonneg h1P0 h1Q0)]
  -- Match each of the 8 absolute value arguments using `huA, huA', huB, huB'`
  have h1 : P * Q * (ap + ρ * bp) / lam = Q * (P * ap / lam) + ρ * P * (Q * bp / lam) := by ring
  have h2 : P * Q * (ρ * ap + bp) / lam = ρ * Q * (P * ap / lam) + P * (Q * bp / lam) := by ring
  have h3 : P * (1 - Q) * (ap - ρ * bm) / lam = (1 - Q) * (P * ap / lam) - ρ * P * ((1 - Q) * bm / lam) := by ring
  have h4 : P * (1 - Q) * (ρ * ap - bm) / lam = ρ * (1 - Q) * (P * ap / lam) - P * ((1 - Q) * bm / lam) := by ring
  have h5 : (1 - P) * Q * (-am + ρ * bp) / lam = -Q * ((1 - P) * am / lam) + ρ * (1 - P) * (Q * bp / lam) := by ring
  have h6 : (1 - P) * Q * (-ρ * am + bp) / lam = -ρ * Q * ((1 - P) * am / lam) + (1 - P) * (Q * bp / lam) := by ring
  have h7 : (1 - P) * (1 - Q) * (-am - ρ * bm) / lam = -((1 - Q) * ((1 - P) * am / lam) + ρ * (1 - P) * ((1 - Q) * bm / lam)) := by ring
  have h8 : (1 - P) * (1 - Q) * (-ρ * am - bm) / lam = -(ρ * (1 - Q) * ((1 - P) * am / lam) + (1 - P) * ((1 - Q) * bm / lam)) := by ring
  rw [h1, h2, h3, h4, h5, h6, h7, h8, abs_neg, abs_neg]
  simp only [← huA, ← huA', ← huB, ← huB']

/-- Upper bound `normF ρ sA P sB Q ≤ gRho ρ * √(sA² + sB²)` for all `sA, sB ≥ 0`, `P, Q ∈ [0, 1]`. -/
lemma normF_le_gRho {ρ sA P sB Q : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hsA : 0 ≤ sA) (hsB : 0 ≤ sB) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) :
    normF ρ sA P sB Q ≤ gRho ρ * Real.sqrt (sA ^ 2 + sB ^ 2) := by
  -- Realize `(sA, P)` and `(sB, Q)` as a two-point zero-mean pair and apply `sharp_abs_moment_ineq_sqrt`!
  by_cases hP_deg : P = 0 ∨ P = 1
  · -- `uA = 0`, so `normF = (1 + ρ) * 2 * uB`
    have huA : sA * Real.sqrt (P * (1 - P)) = 0 := by rcases hP_deg with rfl | rfl <;> simp
    unfold normF; dsimp only; rw [huA]
    set uB := sB * Real.sqrt (Q * (1 - Q))
    have huB0 : 0 ≤ uB := mul_nonneg hsB (Real.sqrt_nonneg _)
    have hval : (|Q * 0 + ρ * P * uB| + |ρ * Q * 0 + P * uB|) +
        (|(1 - Q) * 0 - ρ * P * uB| + |ρ * (1 - Q) * 0 - P * uB|) +
        (|-Q * 0 + ρ * (1 - P) * uB| + |-ρ * Q * 0 + (1 - P) * uB|) +
        (|(1 - Q) * 0 + ρ * (1 - P) * uB| + |ρ * (1 - Q) * 0 + (1 - P) * uB|) =
        2 * (1 + ρ) * uB := by
      simp only [mul_zero, zero_add, zero_sub, abs_neg]
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
          abs_of_nonneg (mul_nonneg (mul_nonneg hρ0 (by linarith)) huB0),
          abs_of_nonneg (mul_nonneg (by linarith) huB0)]
      ring
    rw [hval]
    have h2uB : 2 * uB ≤ sB := by
      have hq : Q * (1 - Q) ≤ 1 / 4 := by nlinarith [sq_nonneg (Q - 1 / 2)]
      have hsq : Real.sqrt (Q * (1 - Q)) ≤ 1 / 2 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
      dsimp only [uB]; nlinarith
    have hsB_le : sB ≤ Real.sqrt (sA ^ 2 + sB ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg sA])
    have hg : 1 + ρ ≤ gRho ρ := le_max_right _ _
    nlinarith [Real.sqrt_nonneg (sA ^ 2 + sB ^ 2)]
  push Not at hP_deg
  by_cases hQ_deg : Q = 0 ∨ Q = 1
  · have huB : sB * Real.sqrt (Q * (1 - Q)) = 0 := by rcases hQ_deg with rfl | rfl <;> simp
    unfold normF; dsimp only; rw [huB]
    set uA := sA * Real.sqrt (P * (1 - P))
    have huA0 : 0 ≤ uA := mul_nonneg hsA (Real.sqrt_nonneg _)
    have hval : (|Q * uA + ρ * P * 0| + |ρ * Q * uA + P * 0|) +
        (|(1 - Q) * uA - ρ * P * 0| + |ρ * (1 - Q) * uA - P * 0|) +
        (|-Q * uA + ρ * (1 - P) * 0| + |-ρ * Q * uA + (1 - P) * 0|) +
        (|(1 - Q) * uA + ρ * (1 - P) * 0| + |ρ * (1 - Q) * uA + (1 - P) * 0|) =
        2 * (1 + ρ) * uA := by
      simp only [mul_zero, add_zero, sub_zero, abs_neg, neg_mul]
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
          abs_of_nonneg (mul_nonneg (by linarith) huA0),
          abs_of_nonneg (mul_nonneg (mul_nonneg hρ0 (by linarith)) huA0)]
      ring
    rw [hval]
    have h2uA : 2 * uA ≤ sA := by
      have hp : P * (1 - P) ≤ 1 / 4 := by nlinarith [sq_nonneg (P - 1 / 2)]
      have hsq : Real.sqrt (P * (1 - P)) ≤ 1 / 2 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
      dsimp only [uA]; nlinarith
    have hsA_le : sA ≤ Real.sqrt (sA ^ 2 + sB ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg sB])
    have hg : 1 + ρ ≤ gRho ρ := le_max_right _ _
    nlinarith [Real.sqrt_nonneg (sA ^ 2 + sB ^ 2)]
  push Not at hQ_deg
  have hPpos : 0 < P := lt_of_le_of_ne hP0 (Ne.symm hP_deg.1)
  have h1Ppos : 0 < 1 - P := sub_pos.mpr (lt_of_le_of_ne hP1 hP_deg.2)
  have hQpos : 0 < Q := lt_of_le_of_ne hQ0 (Ne.symm hQ_deg.1)
  have h1Qpos : 0 < 1 - Q := sub_pos.mpr (lt_of_le_of_ne hQ1 hQ_deg.2)
  -- Construct `ProbDist Bool` with `P_A(false) = P, P_A(true) = 1 - P`, `A(false) = sA √((1-P)/P)`, `A(true) = -sA √(P/(1-P))`
  let PA : ProbDist Bool :=
    { pmf := fun b => if b then 1 - P else P
      nonneg := fun b => by cases b <;> simp [hP0, h1Ppos.le]
      sum_one := by rw [Fintype.sum_bool]; simp }
  let PB : ProbDist Bool :=
    { pmf := fun b => if b then 1 - Q else Q
      nonneg := fun b => by cases b <;> simp [hQ0, h1Qpos.le]
      sum_one := by rw [Fintype.sum_bool]; simp }
  let a : Bool → ℝ := fun b => if b then -(sA * Real.sqrt (P / (1 - P))) else sA * Real.sqrt ((1 - P) / P)
  let b : Bool → ℝ := fun x => if x then -(sB * Real.sqrt (Q / (1 - Q))) else sB * Real.sqrt ((1 - Q) / Q)
  have ha0 : ∑ x : Bool, PA.pmf x * a x = 0 := by
    rw [Fintype.sum_bool]; dsimp only [PA, a]; simp only [↓reduceIte, Bool.false_eq_true]
    have h1 : P * Real.sqrt ((1 - P) / P) = Real.sqrt (P * (1 - P)) := by
      calc P * Real.sqrt ((1 - P) / P) = Real.sqrt (P ^ 2) * Real.sqrt ((1 - P) / P) := by rw [Real.sqrt_sq hPpos.le]
        _ = Real.sqrt (P ^ 2 * ((1 - P) / P)) := (Real.sqrt_mul (sq_nonneg P) _).symm
        _ = Real.sqrt (P * (1 - P)) := by congr 1; field_simp [hPpos.ne']
    have h2 : (1 - P) * Real.sqrt (P / (1 - P)) = Real.sqrt (P * (1 - P)) := by
      calc (1 - P) * Real.sqrt (P / (1 - P)) = Real.sqrt ((1 - P) ^ 2) * Real.sqrt (P / (1 - P)) := by rw [Real.sqrt_sq h1Ppos.le]
        _ = Real.sqrt ((1 - P) ^ 2 * (P / (1 - P))) := (Real.sqrt_mul (sq_nonneg (1 - P)) _).symm
        _ = Real.sqrt (P * (1 - P)) := by congr 1; field_simp [h1Ppos.ne']
    linear_combination sA * h1 - sA * h2
  have hb0 : ∑ y : Bool, PB.pmf y * b y = 0 := by
    rw [Fintype.sum_bool]; dsimp only [PB, b]; simp only [↓reduceIte, Bool.false_eq_true]
    have h1 : Q * Real.sqrt ((1 - Q) / Q) = Real.sqrt (Q * (1 - Q)) := by
      calc Q * Real.sqrt ((1 - Q) / Q) = Real.sqrt (Q ^ 2) * Real.sqrt ((1 - Q) / Q) := by rw [Real.sqrt_sq hQpos.le]
        _ = Real.sqrt (Q ^ 2 * ((1 - Q) / Q)) := (Real.sqrt_mul (sq_nonneg Q) _).symm
        _ = Real.sqrt (Q * (1 - Q)) := by congr 1; field_simp [hQpos.ne']
    have h2 : (1 - Q) * Real.sqrt (Q / (1 - Q)) = Real.sqrt (Q * (1 - Q)) := by
      calc (1 - Q) * Real.sqrt (Q / (1 - Q)) = Real.sqrt ((1 - Q) ^ 2) * Real.sqrt (Q / (1 - Q)) := by rw [Real.sqrt_sq h1Qpos.le]
        _ = Real.sqrt ((1 - Q) ^ 2 * (Q / (1 - Q))) := (Real.sqrt_mul (sq_nonneg (1 - Q)) _).symm
        _ = Real.sqrt (Q * (1 - Q)) := by congr 1; field_simp [h1Qpos.ne']
    linear_combination sB * h1 - sB * h2
  have hvarA : ∑ x : Bool, PA.pmf x * a x ^ 2 = sA ^ 2 := by
    rw [Fintype.sum_bool]; dsimp only [PA, a]; simp only [↓reduceIte, Bool.false_eq_true, neg_sq, mul_pow]
    rw [Real.sq_sqrt (div_nonneg hPpos.le h1Ppos.le), Real.sq_sqrt (div_nonneg h1Ppos.le hPpos.le)]
    field_simp [hPpos.ne', h1Ppos.ne']; ring
  have hvarB : ∑ y : Bool, PB.pmf y * b y ^ 2 = sB ^ 2 := by
    rw [Fintype.sum_bool]; dsimp only [PB, b]; simp only [↓reduceIte, Bool.false_eq_true, neg_sq, mul_pow]
    rw [Real.sq_sqrt (div_nonneg hQpos.le h1Qpos.le), Real.sq_sqrt (div_nonneg h1Qpos.le hQpos.le)]
    field_simp [hQpos.ne', h1Qpos.ne']; ring
  have hmom := (sharp_abs_moment_ineq PA PB a b ha0 hb0 hρ0 hρ1).1
  rw [hvarA, hvarB] at hmom
  -- Verify LHS of `hmom` equals `normF ρ sA P sB Q`!
  have hlhs : (∑ x : Bool, ∑ y : Bool, PA.pmf x * PB.pmf y * (|a x + ρ * b y| + |ρ * a x + b y|)) =
      normF ρ sA P sB Q := by
    have hPa : P * (sA * Real.sqrt ((1 - P) / P)) = sA * Real.sqrt (P * (1 - P)) := by
      have h1 : P * Real.sqrt ((1 - P) / P) = Real.sqrt (P * (1 - P)) := by
        calc P * Real.sqrt ((1 - P) / P) = Real.sqrt (P ^ 2) * Real.sqrt ((1 - P) / P) := by rw [Real.sqrt_sq hPpos.le]
          _ = Real.sqrt (P ^ 2 * ((1 - P) / P)) := (Real.sqrt_mul (sq_nonneg P) _).symm
          _ = Real.sqrt (P * (1 - P)) := by congr 1; field_simp [hPpos.ne']
      linear_combination sA * h1
    have h1Pa : (1 - P) * (sA * Real.sqrt (P / (1 - P))) = sA * Real.sqrt (P * (1 - P)) := by
      have h2 : (1 - P) * Real.sqrt (P / (1 - P)) = Real.sqrt (P * (1 - P)) := by
        calc (1 - P) * Real.sqrt (P / (1 - P)) = Real.sqrt ((1 - P) ^ 2) * Real.sqrt (P / (1 - P)) := by rw [Real.sqrt_sq h1Ppos.le]
          _ = Real.sqrt ((1 - P) ^ 2 * (P / (1 - P))) := (Real.sqrt_mul (sq_nonneg (1 - P)) _).symm
          _ = Real.sqrt (P * (1 - P)) := by congr 1; field_simp [h1Ppos.ne']
      linear_combination sA * h2
    have hQb : Q * (sB * Real.sqrt ((1 - Q) / Q)) = sB * Real.sqrt (Q * (1 - Q)) := by
      have h1 : Q * Real.sqrt ((1 - Q) / Q) = Real.sqrt (Q * (1 - Q)) := by
        calc Q * Real.sqrt ((1 - Q) / Q) = Real.sqrt (Q ^ 2) * Real.sqrt ((1 - Q) / Q) := by rw [Real.sqrt_sq hQpos.le]
          _ = Real.sqrt (Q ^ 2 * ((1 - Q) / Q)) := (Real.sqrt_mul (sq_nonneg Q) _).symm
          _ = Real.sqrt (Q * (1 - Q)) := by congr 1; field_simp [hQpos.ne']
      linear_combination sB * h1
    have h1Qb : (1 - Q) * (sB * Real.sqrt (Q / (1 - Q))) = sB * Real.sqrt (Q * (1 - Q)) := by
      have h2 : (1 - Q) * Real.sqrt (Q / (1 - Q)) = Real.sqrt (Q * (1 - Q)) := by
        calc (1 - Q) * Real.sqrt (Q / (1 - Q)) = Real.sqrt ((1 - Q) ^ 2) * Real.sqrt (Q / (1 - Q)) := by rw [Real.sqrt_sq h1Qpos.le]
          _ = Real.sqrt ((1 - Q) ^ 2 * (Q / (1 - Q))) := (Real.sqrt_mul (sq_nonneg (1 - Q)) _).symm
          _ = Real.sqrt (Q * (1 - Q)) := by congr 1; field_simp [h1Qpos.ne']
      linear_combination sB * h2
    simp only [Fintype.sum_bool, PA, PB, a, b, ↓reduceIte, Bool.false_eq_true, mul_add]
    have habs : ∀ (c x : ℝ), 0 ≤ c → c * |x| = |c * x| := fun c x hc => by rw [abs_mul, abs_of_nonneg hc]
    rw [habs (P * Q) _ (mul_nonneg hP0 hQ0), habs (P * Q) _ (mul_nonneg hP0 hQ0),
        habs (P * (1 - Q)) _ (mul_nonneg hP0 h1Qpos.le), habs (P * (1 - Q)) _ (mul_nonneg hP0 h1Qpos.le),
        habs ((1 - P) * Q) _ (mul_nonneg h1Ppos.le hQ0), habs ((1 - P) * Q) _ (mul_nonneg h1Ppos.le hQ0),
        habs ((1 - P) * (1 - Q)) _ (mul_nonneg h1Ppos.le h1Qpos.le), habs ((1 - P) * (1 - Q)) _ (mul_nonneg h1Ppos.le h1Qpos.le)]
    unfold normF; dsimp only
    -- Match each term via `hPa, h1Pa, hQb, h1Qb`
    have e1 : P * Q * (sA * Real.sqrt ((1 - P) / P) + ρ * (sB * Real.sqrt ((1 - Q) / Q))) =
        Q * (sA * Real.sqrt (P * (1 - P))) + ρ * P * (sB * Real.sqrt (Q * (1 - Q))) := by
      linear_combination Q * hPa + ρ * P * hQb
    have e2 : P * Q * (ρ * (sA * Real.sqrt ((1 - P) / P)) + sB * Real.sqrt ((1 - Q) / Q)) =
        ρ * Q * (sA * Real.sqrt (P * (1 - P))) + P * (sB * Real.sqrt (Q * (1 - Q))) := by
      linear_combination ρ * Q * hPa + P * hQb
    have e3 : P * (1 - Q) * (sA * Real.sqrt ((1 - P) / P) + ρ * -(sB * Real.sqrt (Q / (1 - Q)))) =
        (1 - Q) * (sA * Real.sqrt (P * (1 - P))) - ρ * P * (sB * Real.sqrt (Q * (1 - Q))) := by
      linear_combination (1 - Q) * hPa - ρ * P * h1Qb
    have e4 : P * (1 - Q) * (ρ * (sA * Real.sqrt ((1 - P) / P)) + -(sB * Real.sqrt (Q / (1 - Q)))) =
        ρ * (1 - Q) * (sA * Real.sqrt (P * (1 - P))) - P * (sB * Real.sqrt (Q * (1 - Q))) := by
      linear_combination ρ * (1 - Q) * hPa - P * h1Qb
    have e5 : (1 - P) * Q * (-(sA * Real.sqrt (P / (1 - P))) + ρ * (sB * Real.sqrt ((1 - Q) / Q))) =
        -Q * (sA * Real.sqrt (P * (1 - P))) + ρ * (1 - P) * (sB * Real.sqrt (Q * (1 - Q))) := by
      linear_combination -Q * h1Pa + ρ * (1 - P) * hQb
    have e6 : (1 - P) * Q * (ρ * -(sA * Real.sqrt (P / (1 - P))) + sB * Real.sqrt ((1 - Q) / Q)) =
        -ρ * Q * (sA * Real.sqrt (P * (1 - P))) + (1 - P) * (sB * Real.sqrt (Q * (1 - Q))) := by
      linear_combination -ρ * Q * h1Pa + (1 - P) * hQb
    have e7 : (1 - P) * (1 - Q) * (-(sA * Real.sqrt (P / (1 - P))) + ρ * -(sB * Real.sqrt (Q / (1 - Q)))) =
        -((1 - Q) * (sA * Real.sqrt (P * (1 - P))) + ρ * (1 - P) * (sB * Real.sqrt (Q * (1 - Q)))) := by
      linear_combination -(1 - Q) * h1Pa - ρ * (1 - P) * h1Qb
    have e8 : (1 - P) * (1 - Q) * (ρ * -(sA * Real.sqrt (P / (1 - P))) + -(sB * Real.sqrt (Q / (1 - Q)))) =
        -(ρ * (1 - Q) * (sA * Real.sqrt (P * (1 - P))) + (1 - P) * (sB * Real.sqrt (Q * (1 - Q)))) := by
      linear_combination -ρ * (1 - Q) * h1Pa - (1 - P) * h1Qb
    rw [e1, e2, e3, e4, e5, e6, e7, e8, abs_neg, abs_neg]; ring
  rw [← hlhs]; exact hmom

private lemma strict_aAND_lt_two {t p q : ℝ} (ht0 : 0 < t) (ht_sq : (1 + t) ^ 2 = 2)
    (hp0' : 0 < p) (hp1' : p < 1) (hq0' : 0 < q) (hq1' : q < 1) :
    (4 * p * (1 - p)) * (1 + t * q) ^ 2 + (4 * q * (1 - q)) * p ^ 2 < 2 := by
  set L := (1 + t * q) ^ 2
  set M := q * (1 - q)
  have htq : 0 < t * q := mul_pos ht0 hq0'
  have hL1 : 1 < L := by dsimp only [L]; nlinarith
  have hM_lt : M < L := by dsimp only [M]; nlinarith [sq_nonneg (q - 1 / 2)]
  have hquad : L * p - (L - M) * p ^ 2 ≤ L ^ 2 / (4 * (L - M)) := by
    rw [le_div_iff₀ (by linarith : 0 < 4 * (L - M))]
    nlinarith [sq_nonneg (2 * (L - M) * p - L)]
  have hkey : L ^ 2 / (4 * (L - M)) < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith : 0 < 4 * (L - M))]
    have h2L : 2 - L = (1 - q) * (1 + t ^ 2 * q) := by
      dsimp only [L]; have : 2 * t + t ^ 2 = 1 := by nlinarith [ht_sq]
      linear_combination -q * this
    have hprod : L * (2 - L) = (1 - q) * ((1 + t * q) ^ 2 * (1 + t ^ 2 * q)) := by rw [h2L]; ring
    have hinner : 1 + q < (1 + t * q) ^ 2 * (1 + t ^ 2 * q) := by
      have : 2 * t + t ^ 2 = 1 := by nlinarith [ht_sq]
      have h1 : (1 + t * q) ^ 2 * (1 + t ^ 2 * q) =
          1 + (2 * t + t ^ 2) * q + (t ^ 2 + 2 * t ^ 3) * q ^ 2 + t ^ 4 * q ^ 3 := by ring
      rw [h1, this]
      have h2 : 0 < (t ^ 2 + 2 * t ^ 3) * q ^ 2 := by positivity
      have h3 : 0 < t ^ 4 * q ^ 3 := by positivity
      linarith
    have hgt : 2 * q < 1 + q := by linarith
    have hmul : (1 - q) * (2 * q) < (1 - q) * ((1 + t * q) ^ 2 * (1 + t ^ 2 * q)) :=
      mul_lt_mul_of_pos_left (lt_trans hgt hinner) (by linarith)
    have hM2 : 2 * M = (1 - q) * (2 * q) := by dsimp only [M]; ring
    nlinarith [hprod, hmul, hM2]
  have heq4 : (4 * p * (1 - p)) * (1 + t * q) ^ 2 + (4 * q * (1 - q)) * p ^ 2 =
      4 * (L * p - (L - M) * p ^ 2) := by dsimp only [L, M]; ring
  linarith

private lemma strict_ANDAND_lt_two {p q : ℝ} (hp0' : 0 < p) (hp1' : p < 1) (hq0' : 0 < q) (hq1' : q < 1) :
    2 * (4 * p * (1 - p)) * q ^ 2 + 2 * (4 * q * (1 - q)) * p ^ 2 < 2 := by
  have h1 : 2 * (4 * p * (1 - p)) * q ^ 2 + 2 * (4 * q * (1 - q)) * p ^ 2 =
      8 * p * q * (p + q - 2 * p * q) := by ring
  have h2 : p + q - 2 * p * q < 1 - p * q := by nlinarith
  have h3 : 8 * p * q * (1 - p * q) ≤ 2 := by nlinarith [sq_nonneg (2 * p * q - 1)]
  have hpq : 0 < 8 * p * q := by positivity
  nlinarith

set_option maxHeartbeats 1200000 in
private lemma normF_interior_eq_gRho {ρ sA P sB Q t : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht0 : 0 < t) (ht1 : t < 1) (ht_sq : (1 + t) ^ 2 = 2)
    (hlt : t ≤ ρ) (hsA_pos : 0 < sA) (hsB_pos : 0 < sB)
    (hPpos : 0 < P) (h1Ppos : 0 < 1 - P) (hQpos : 0 < Q) (h1Qpos : 0 < 1 - Q)
    (hsum : sA ^ 2 + sB ^ 2 = (1 + ρ) ^ 2)
    (heq : normF ρ sA P sB Q = (1 + ρ) ^ 2)
    (hFt_eq : normF t sA P sB Q = (1 + t) * (1 + ρ)) :
    ρ ≤ t ∧ sA = 1 ∧ P = 1 / 2 ∧ sB = 1 ∧ Q = 1 / 2 := by
  have hsA : 0 ≤ sA := hsA_pos.le
  have hsB : 0 ≤ sB := hsB_pos.le
  have hP0 : 0 ≤ P := hPpos.le
  have hQ0 : 0 ≤ Q := hQpos.le
  set uA := sA * Real.sqrt (P * (1 - P))
  set uB := sB * Real.sqrt (Q * (1 - Q))
  set u := 2 * Real.sqrt (P * (1 - P))
  set v := 2 * Real.sqrt (Q * (1 - Q))
  have hu_pos : 0 < u := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hPpos h1Ppos))
  have hv_pos : 0 < v := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hQpos h1Qpos))
  have hu_le : u ≤ 1 := by
    dsimp only [u]; have : Real.sqrt (P * (1 - P)) ≤ 1 / 2 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by nlinarith [sq_nonneg (P - 1 / 2)]⟩
    linarith
  have hv_le : v ≤ 1 := by
    dsimp only [v]; have : Real.sqrt (Q * (1 - Q)) ≤ 1 / 2 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by nlinarith [sq_nonneg (Q - 1 / 2)]⟩
    linarith
  have hstrict_aAND : ∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
      (4 * p * (1 - p)) * (1 + t * q) ^ 2 + (4 * q * (1 - q)) * p ^ 2 < 2 :=
    fun _ _ hp0' hp1' hq0' hq1' => strict_aAND_lt_two ht0 ht_sq hp0' hp1' hq0' hq1'
  have hstrict_ANDAND : ∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
      2 * (4 * p * (1 - p)) * q ^ 2 + 2 * (4 * q * (1 - q)) * p ^ 2 < 2 :=
    fun _ _ hp0' hp1' hq0' hq1' => strict_ANDAND_lt_two hp0' hp1' hq0' hq1'
  have hcs_strict : ∀ αA αB : ℝ, αA ^ 2 + αB ^ 2 < 2 →
      αA * sA + αB * sB < (1 + t) * (1 + ρ) := by
    intro αA αB hlt2
    have hsq : (αA * sA + αB * sB) ^ 2 ≤ (αA ^ 2 + αB ^ 2) * (sA ^ 2 + sB ^ 2) := by
      have := sq_nonneg (αA * sB - αB * sA)
      linarith [show (αA * sA + αB * sB) ^ 2 + (αA * sB - αB * sA) ^ 2 = (αA ^ 2 + αB ^ 2) * (sA ^ 2 + sB ^ 2) by ring]
    have hlt_sq : (αA * sA + αB * sB) ^ 2 < ((1 + t) * (1 + ρ)) ^ 2 := by
      rw [hsum] at hsq
      calc (αA * sA + αB * sB) ^ 2 ≤ (αA ^ 2 + αB ^ 2) * (1 + ρ) ^ 2 := hsq
        _ < 2 * (1 + ρ) ^ 2 := mul_lt_mul_of_pos_right hlt2 (sq_pos_of_pos (by linarith))
        _ = ((1 + t) * (1 + ρ)) ^ 2 := by rw [mul_pow, ht_sq]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt_sq
  have huA0 : 0 ≤ uA := mul_nonneg hsA (Real.sqrt_nonneg _)
  have huB0 : 0 ≤ uB := mul_nonneg hsB (Real.sqrt_nonneg _)
  have h1_pos : 0 ≤ Q * uA + t * P * uB := by positivity
  have h2_pos : 0 ≤ t * Q * uA + P * uB := by positivity
  have h7_pos : 0 ≤ (1 - Q) * uA + t * (1 - P) * uB :=
    add_nonneg (mul_nonneg h1Qpos.le huA0) (mul_nonneg (mul_nonneg ht0.le h1Ppos.le) huB0)
  have h8_pos : 0 ≤ t * (1 - Q) * uA + (1 - P) * uB :=
    add_nonneg (mul_nonneg (mul_nonneg ht0.le h1Qpos.le) huA0) (mul_nonneg h1Ppos.le huB0)
  have huA_eq : 2 * uA = u * sA := by dsimp only [uA, u]; ring
  have huB_eq : 2 * uB = v * sB := by dsimp only [uB, v]; ring
  have hu_sq : u ^ 2 = 4 * P * (1 - P) := by dsimp only [u]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hP0 h1Ppos.le)]; ring
  have hv_sq : v ^ 2 = 4 * Q * (1 - Q) := by dsimp only [v]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hQ0 h1Qpos.le)]; ring
  have huA_pos : 0 < uA := mul_pos hsA_pos (Real.sqrt_pos.mpr (mul_pos hPpos h1Ppos))
  have huB_pos : 0 < uB := mul_pos hsB_pos (Real.sqrt_pos.mpr (mul_pos hQpos h1Qpos))
  have hsign34 : 0 ≤ -Q * uA + t * (1 - P) * uB → -t * Q * uA + (1 - P) * uB < 0 → False := by
    intro h3 h4
    have hdiff : (-t * Q * uA + (1 - P) * uB) - (-Q * uA + t * (1 - P) * uB) =
        (1 - t) * (Q * uA + (1 - P) * uB) := by ring
    have hpos : 0 < (1 - t) * (Q * uA + (1 - P) * uB) :=
      mul_pos (sub_pos.mpr ht1) (add_pos (mul_pos hQpos huA_pos) (mul_pos h1Ppos huB_pos))
    linarith
  unfold normF at hFt_eq; dsimp only at hFt_eq
  rw [abs_of_nonneg h1_pos, abs_of_nonneg h2_pos, abs_of_nonneg h7_pos, abs_of_nonneg h8_pos] at hFt_eq
  by_cases c1 : 0 ≤ (1 - Q) * uA - t * P * uB
  · by_cases c2 : 0 ≤ t * (1 - Q) * uA - P * uB
    · by_cases c3 : 0 ≤ -Q * uA + t * (1 - P) * uB
      · by_cases c4 : 0 ≤ -t * Q * uA + (1 - P) * uB
        · rw [abs_of_nonneg c1, abs_of_nonneg c2, abs_of_nonneg c3, abs_of_nonneg c4] at hFt_eq
          have hlin : ((1 + t) * u * (1 - Q)) * sA + ((1 + t) * v * (1 - P)) * sB = (1 + t) * (1 + ρ) := by
            linear_combination hFt_eq - (1 + t) * (1 - Q) * huA_eq - (1 + t) * (1 - P) * huB_eq
          have hlt2 : ((1 + t) * u * (1 - Q)) ^ 2 + ((1 + t) * v * (1 - P)) ^ 2 < 2 := by
            have := hstrict_ANDAND (1 - P) (1 - Q) h1Ppos (by linarith) h1Qpos (by linarith)
            have heq1 : ((1 + t) * u * (1 - Q)) ^ 2 + ((1 + t) * v * (1 - P)) ^ 2 =
                2 * (4 * (1 - P) * (1 - (1 - P))) * (1 - Q) ^ 2 + 2 * (4 * (1 - Q) * (1 - (1 - Q))) * (1 - P) ^ 2 := by
              simp only [mul_pow, ht_sq, hu_sq, hv_sq]; ring
            linarith
          exact absurd hlin (ne_of_lt (hcs_strict _ _ hlt2))
        · exact (hsign34 c3 (not_le.mp c4)).elim
      · push Not at c3
        by_cases c4 : 0 ≤ -t * Q * uA + (1 - P) * uB
        · rw [abs_of_nonneg c1, abs_of_nonneg c2, abs_of_neg c3, abs_of_nonneg c4] at hFt_eq
          have hlin : (u * (1 + t * (1 - Q))) * sA + (v * (1 - P)) * sB = (1 + t) * (1 + ρ) := by
            linear_combination hFt_eq - (1 + t * (1 - Q)) * huA_eq - (1 - P) * huB_eq
          have hlt2 : (u * (1 + t * (1 - Q))) ^ 2 + (v * (1 - P)) ^ 2 < 2 := by
            have := hstrict_aAND (1 - P) (1 - Q) h1Ppos (by linarith) h1Qpos (by linarith)
            have heq1 : (u * (1 + t * (1 - Q))) ^ 2 + (v * (1 - P)) ^ 2 =
                (4 * (1 - P) * (1 - (1 - P))) * (1 + t * (1 - Q)) ^ 2 + (4 * (1 - Q) * (1 - (1 - Q))) * (1 - P) ^ 2 := by
              simp only [mul_pow, hu_sq, hv_sq]; ring
            linarith
          exact absurd hlin (ne_of_lt (hcs_strict _ _ hlt2))
        · push Not at c4
          rw [abs_of_nonneg c1, abs_of_nonneg c2, abs_of_neg c3, abs_of_neg c4] at hFt_eq
          have hlin : (1 + t) * u * sA = (1 + t) * (1 + ρ) := by
            linear_combination hFt_eq - (1 + t) * huA_eq
          have hlt_sA : u * sA < 1 + ρ := by
            have hsA_lt : sA < 1 + ρ := by
              have hsq : sA ^ 2 < (1 + ρ) ^ 2 := by linarith [sq_pos_of_pos hsB_pos]
              exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq
            exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right hu_le hsA).trans_eq (one_mul _)) hsA_lt
          have := mul_lt_mul_of_pos_left hlt_sA (by linarith : 0 < 1 + t)
          linarith
    · push Not at c2
      by_cases c3 : 0 ≤ -Q * uA + t * (1 - P) * uB
      · by_cases c4 : 0 ≤ -t * Q * uA + (1 - P) * uB
        · rw [abs_of_nonneg c1, abs_of_neg c2, abs_of_nonneg c3, abs_of_nonneg c4] at hFt_eq
          have hlin : (u * (1 - Q)) * sA + (v * (1 + t * (1 - P))) * sB = (1 + t) * (1 + ρ) := by
            linear_combination hFt_eq - (1 - Q) * huA_eq - (1 + t * (1 - P)) * huB_eq
          have hlt2 : (u * (1 - Q)) ^ 2 + (v * (1 + t * (1 - P))) ^ 2 < 2 := by
            have := hstrict_aAND (1 - Q) (1 - P) h1Qpos (by linarith) h1Ppos (by linarith)
            have heq1 : (u * (1 - Q)) ^ 2 + (v * (1 + t * (1 - P))) ^ 2 =
                (4 * (1 - Q) * (1 - (1 - Q))) * (1 + t * (1 - P)) ^ 2 + (4 * (1 - P) * (1 - (1 - P))) * (1 - Q) ^ 2 := by
              simp only [mul_pow, hu_sq, hv_sq]; ring
            linarith
          exact absurd hlin (ne_of_lt (hcs_strict _ _ hlt2))
        · exact (hsign34 c3 (not_le.mp c4)).elim
      · push Not at c3
        by_cases c4 : 0 ≤ -t * Q * uA + (1 - P) * uB
        · rw [abs_of_nonneg c1, abs_of_neg c2, abs_of_neg c3, abs_of_nonneg c4] at hFt_eq
          have hlin : u * sA + v * sB = (1 + t) * (1 + ρ) := by
            linear_combination hFt_eq - huA_eq - huB_eq
          have hcs : (u * sA + v * sB) ^ 2 ≤ (u ^ 2 + v ^ 2) * (sA ^ 2 + sB ^ 2) := by
            have := sq_nonneg (u * sB - v * sA); linarith [show (u * sA + v * sB) ^ 2 + (u * sB - v * sA) ^ 2 = (u ^ 2 + v ^ 2) * (sA ^ 2 + sB ^ 2) by ring]
          rw [hlin, hsum, mul_pow, ht_sq] at hcs
          have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu_pos.le hu_le
          have hv2 : v ^ 2 ≤ 1 := pow_le_one₀ hv_pos.le hv_le
          have h2le : 2 ≤ u ^ 2 + v ^ 2 := le_of_mul_le_mul_right hcs (sq_pos_of_pos (by linarith : 0 < 1 + ρ))
          have hu1 : u = 1 := by
            have hsq : u ^ 2 = 1 := by linarith
            have := congrArg Real.sqrt hsq; rwa [Real.sqrt_sq hu_pos.le, Real.sqrt_one] at this
          have hv1 : v = 1 := by
            have hsq : v ^ 2 = 1 := by linarith
            have := congrArg Real.sqrt hsq; rwa [Real.sqrt_sq hv_pos.le, Real.sqrt_one] at this
          have hP_half : P = 1 / 2 := by
            have : 4 * P * (1 - P) = 1 := by rw [← hu_sq, hu1]; norm_num
            have hsq : (P - 1 / 2) ^ 2 = 0 := by linarith [show 4 * (P - 1 / 2) ^ 2 = 1 - 4 * P * (1 - P) by ring]
            have := sq_eq_zero_iff.mp hsq; linarith
          have hQ_half : Q = 1 / 2 := by
            have : 4 * Q * (1 - Q) = 1 := by rw [← hv_sq, hv1]; norm_num
            have hsq : (Q - 1 / 2) ^ 2 = 0 := by linarith [show 4 * (Q - 1 / 2) ^ 2 = 1 - 4 * Q * (1 - Q) by ring]
            have := sq_eq_zero_iff.mp hsq; linarith
          have hs_eq : sA = sB := by
            rw [hu1, hv1, one_mul, one_mul] at hlin
            have hsq : (sA - sB) ^ 2 = 0 := by
              have h1 : (sA + sB) ^ 2 = 2 * (1 + ρ) ^ 2 := by rw [hlin, mul_pow, ht_sq]
              linarith [show (sA + sB) ^ 2 + (sA - sB) ^ 2 = 2 * (sA ^ 2 + sB ^ 2) by ring]
            have := sq_eq_zero_iff.mp hsq; linarith
          rcases hlt.eq_or_lt with hρt | hρgt
          · have hsA1 : sA = 1 := by
              rw [← hρt] at hsum; rw [hs_eq] at hsum
              have hsq : sB ^ 2 = 1 := by linarith [ht_sq]
              have := congrArg Real.sqrt hsq; rw [Real.sqrt_sq hsB, Real.sqrt_one] at this; linarith
            exact ⟨hρt.ge, hsA1, hP_half, by linarith, hQ_half⟩
          · exfalso
            have hnorm_val : normF ρ sA (1 / 2) sA (1 / 2) = 2 * sA := by
              unfold normF; dsimp only
              have hsq4 : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
                rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              rw [hsq4]
              have h1mρ : 0 ≤ (1 - ρ) * sA / 4 := by positivity
              have ha1 : 0 ≤ (1 / 2 : ℝ) * (sA * (1 / 2)) + ρ * (1 / 2) * (sA * (1 / 2)) := by positivity
              have ha2 : 0 ≤ ρ * (1 / 2 : ℝ) * (sA * (1 / 2)) + (1 / 2) * (sA * (1 / 2)) := by positivity
              have ha3 : 0 ≤ (1 - 1 / 2 : ℝ) * (sA * (1 / 2)) - ρ * (1 / 2) * (sA * (1 / 2)) := by linarith
              have ha4 : ρ * (1 - 1 / 2 : ℝ) * (sA * (1 / 2)) - (1 / 2) * (sA * (1 / 2)) ≤ 0 := by linarith
              have ha5 : -(1 / 2 : ℝ) * (sA * (1 / 2)) + ρ * (1 - 1 / 2) * (sA * (1 / 2)) ≤ 0 := by linarith
              have ha6 : 0 ≤ -ρ * (1 / 2 : ℝ) * (sA * (1 / 2)) + (1 - 1 / 2) * (sA * (1 / 2)) := by linarith
              have ha7 : 0 ≤ (1 - 1 / 2 : ℝ) * (sA * (1 / 2)) + ρ * (1 - 1 / 2) * (sA * (1 / 2)) := by positivity
              have ha8 : 0 ≤ ρ * (1 - 1 / 2 : ℝ) * (sA * (1 / 2)) + (1 - 1 / 2) * (sA * (1 / 2)) := by positivity
              rw [abs_of_nonneg ha1, abs_of_nonneg ha2, abs_of_nonneg ha3, abs_of_nonpos ha4,
                  abs_of_nonpos ha5, abs_of_nonneg ha6, abs_of_nonneg ha7, abs_of_nonneg ha8]; ring
            rw [hP_half, hQ_half, ← hs_eq, hnorm_val] at heq
            rw [hu1, hv1, ← hs_eq] at hlin
            have hlt' : (1 + t) * (1 + ρ) < (1 + ρ) ^ 2 := by
              rw [sq]; exact mul_lt_mul_of_pos_right (by linarith) (by linarith)
            linarith
        · push Not at c4
          rw [abs_of_nonneg c1, abs_of_neg c2, abs_of_neg c3, abs_of_neg c4] at hFt_eq
          have hlin : (u * (1 + t * Q)) * sA + (v * P) * sB = (1 + t) * (1 + ρ) := by
            linear_combination hFt_eq - (1 + t * Q) * huA_eq - P * huB_eq
          have hlt2 : (u * (1 + t * Q)) ^ 2 + (v * P) ^ 2 < 2 := by
            have := hstrict_aAND P Q hPpos (by linarith) hQpos (by linarith)
            have heq1 : (u * (1 + t * Q)) ^ 2 + (v * P) ^ 2 =
                (4 * P * (1 - P)) * (1 + t * Q) ^ 2 + (4 * Q * (1 - Q)) * P ^ 2 := by
              simp only [mul_pow, hu_sq, hv_sq]
            linarith
          exact absurd hlin (ne_of_lt (hcs_strict _ _ hlt2))
  · push Not at c1
    have c2 : t * (1 - Q) * uA - P * uB < 0 := by
      have hdiff : ((1 - Q) * uA - t * P * uB) - (t * (1 - Q) * uA - P * uB) =
          (1 - t) * ((1 - Q) * uA + P * uB) := by ring
      have hpos : 0 < (1 - t) * ((1 - Q) * uA + P * uB) :=
        mul_pos (sub_pos.mpr ht1) (add_pos (mul_pos h1Qpos huA_pos) (mul_pos hPpos huB_pos))
      linarith
    by_cases c3 : 0 ≤ -Q * uA + t * (1 - P) * uB
    · by_cases c4 : 0 ≤ -t * Q * uA + (1 - P) * uB
      · rw [abs_of_neg c1, abs_of_neg c2, abs_of_nonneg c3, abs_of_nonneg c4] at hFt_eq
        have hlin : (1 + t) * v * sB = (1 + t) * (1 + ρ) := by
          linear_combination hFt_eq - (1 + t) * huB_eq
        have hlt_sB : v * sB < 1 + ρ := by
          have hsB_lt : sB < 1 + ρ := by
            have hsq : sB ^ 2 < (1 + ρ) ^ 2 := by linarith [sq_pos_of_pos hsA_pos]
            exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq
          exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right hv_le hsB).trans_eq (one_mul _)) hsB_lt
        have := mul_lt_mul_of_pos_left hlt_sB (by linarith : 0 < 1 + t)
        linarith
      · exact (hsign34 c3 (not_le.mp c4)).elim
    · push Not at c3
      by_cases c4 : 0 ≤ -t * Q * uA + (1 - P) * uB
      · rw [abs_of_neg c1, abs_of_neg c2, abs_of_neg c3, abs_of_nonneg c4] at hFt_eq
        have hlin : (u * Q) * sA + (v * (1 + t * P)) * sB = (1 + t) * (1 + ρ) := by
          linear_combination hFt_eq - Q * huA_eq - (1 + t * P) * huB_eq
        have hlt2 : (u * Q) ^ 2 + (v * (1 + t * P)) ^ 2 < 2 := by
          have := hstrict_aAND Q P hQpos (by linarith) hPpos (by linarith)
          have heq1 : (u * Q) ^ 2 + (v * (1 + t * P)) ^ 2 =
              (4 * Q * (1 - Q)) * (1 + t * P) ^ 2 + (4 * P * (1 - P)) * Q ^ 2 := by
            simp only [mul_pow, hu_sq, hv_sq]; ring
          linarith
        exact absurd hlin (ne_of_lt (hcs_strict _ _ hlt2))
      · push Not at c4
        rw [abs_of_neg c1, abs_of_neg c2, abs_of_neg c3, abs_of_neg c4] at hFt_eq
        have hlin : ((1 + t) * u * Q) * sA + ((1 + t) * v * P) * sB = (1 + t) * (1 + ρ) := by
          linear_combination hFt_eq - (1 + t) * Q * huA_eq - (1 + t) * P * huB_eq
        have hlt2 : ((1 + t) * u * Q) ^ 2 + ((1 + t) * v * P) ^ 2 < 2 := by
          have := hstrict_ANDAND P Q hPpos (by linarith) hQpos (by linarith)
          have heq1 : ((1 + t) * u * Q) ^ 2 + ((1 + t) * v * P) ^ 2 =
              2 * (4 * P * (1 - P)) * Q ^ 2 + 2 * (4 * Q * (1 - Q)) * P ^ 2 := by
            simp only [mul_pow, ht_sq, hu_sq, hv_sq]
          linarith
        exact absurd hlin (ne_of_lt (hcs_strict _ _ hlt2))

set_option maxHeartbeats 800000 in
/-- **Equality classification of `normF`** (Appendix A Step 1):
    For `ρ ∈ (0, 1)`, any `(sA, P, sB, Q)` with `sA, sB ≥ 0`, `P, Q ∈ [0, 1]`,
    `sA² + sB² = gRho ρ ^ 2`, and `normF ρ sA P sB Q = gRho ρ ^ 2` must be:
    - `(1, 1/2, 1, 1/2)` if `ρ < √2 - 1`;
    - `(1, 1/2, 1, 1/2)` or `(√2, 1/2, 0, _)` or `(0, _, √2, 1/2)` if `ρ = √2 - 1`;
    - `(1 + ρ, 1/2, 0, _)` or `(0, _, 1 + ρ, 1/2)` if `ρ > √2 - 1`. -/
theorem normF_equality_classify {ρ sA P sB Q : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsA : 0 ≤ sA) (hsB : 0 ≤ sB) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (hsum : sA ^ 2 + sB ^ 2 = gRho ρ ^ 2)
    (heq : normF ρ sA P sB Q = gRho ρ ^ 2) :
    (ρ ≤ Real.sqrt 2 - 1 ∧ sA = 1 ∧ P = 1 / 2 ∧ sB = 1 ∧ Q = 1 / 2) ∨
    (Real.sqrt 2 - 1 ≤ ρ ∧
      ((sA = 1 + ρ ∧ P = 1 / 2 ∧ sB = 0) ∨ (sA = 0 ∧ sB = 1 + ρ ∧ Q = 1 / 2))) := by
  set t := Real.sqrt 2 - 1
  have ht0 : 0 < t := by dsimp only [t]; rw [sub_pos, Real.lt_sqrt zero_le_one]; norm_num
  have ht1 : t < 1 := by dsimp only [t]; rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num)]; norm_num
  have ht_sq : (1 + t) ^ 2 = 2 := by dsimp only [t]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  -- Helper: if `normF 0 sA P sB Q = 2` and `sA² + sB² = 2`, then `sA = 1, P = 1/2, sB = 1, Q = 1/2`!
  have hzero_eq : normF 0 sA P sB Q = 2 → sA ^ 2 + sB ^ 2 = 2 →
      sA = 1 ∧ P = 1 / 2 ∧ sB = 1 ∧ Q = 1 / 2 := by
    intro hf0 hs2
    unfold normF at hf0; dsimp only at hf0
    set uA := sA * Real.sqrt (P * (1 - P))
    set uB := sB * Real.sqrt (Q * (1 - Q))
    have huA0 : 0 ≤ uA := mul_nonneg hsA (Real.sqrt_nonneg _)
    have huB0 : 0 ≤ uB := mul_nonneg hsB (Real.sqrt_nonneg _)
    have hval : (|Q * uA + 0 * P * uB| + |0 * Q * uA + P * uB|) +
        (|(1 - Q) * uA - 0 * P * uB| + |0 * (1 - Q) * uA - P * uB|) +
        (|-Q * uA + 0 * (1 - P) * uB| + |-0 * Q * uA + (1 - P) * uB|) +
        (|(1 - Q) * uA + 0 * (1 - P) * uB| + |0 * (1 - Q) * uA + (1 - P) * uB|) =
        2 * uA + 2 * uB := by
      simp only [zero_mul, add_zero, sub_zero, zero_add, zero_sub, neg_zero, abs_neg, neg_mul]
      rw [abs_of_nonneg (mul_nonneg hQ0 huA0), abs_of_nonneg (mul_nonneg hP0 huB0),
          abs_of_nonneg (mul_nonneg (by linarith) huA0), abs_of_nonneg (mul_nonneg (by linarith) huB0)]
      ring
    rw [hval] at hf0
    have h2uA : 2 * uA ≤ sA := by
      have : Real.sqrt (P * (1 - P)) ≤ 1 / 2 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by nlinarith [sq_nonneg (P - 1 / 2)]⟩
      dsimp only [uA]; nlinarith
    have h2uB : 2 * uB ≤ sB := by
      have : Real.sqrt (Q * (1 - Q)) ≤ 1 / 2 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by nlinarith [sq_nonneg (Q - 1 / 2)]⟩
      dsimp only [uB]; nlinarith
    have hcs : sA + sB ≤ 2 := by nlinarith [sq_nonneg (sA - sB)]
    have hsAB : sA = 1 ∧ sB = 1 := by
      have h1 : sA + sB = 2 := by linarith
      have h2 : (sA - sB) ^ 2 = 0 := by nlinarith
      have h3 : sA = sB := by nlinarith
      exact ⟨by linarith, by linarith⟩
    have hP_eq : P = 1 / 2 := by
      have h1 : Real.sqrt (P * (1 - P)) = 1 / 2 := by
        have huA_eq : 2 * uA = 1 := by linarith [hsAB.1, hsAB.2]
        dsimp only [uA] at huA_eq; rw [hsAB.1, one_mul] at huA_eq; linarith
      have h2 : P * (1 - P) = 1 / 4 := by
        have := congrArg (· ^ 2) h1; rw [Real.sq_sqrt (mul_nonneg hP0 (by linarith))] at this; norm_num at this; exact this
      nlinarith [sq_nonneg (P - 1 / 2)]
    have hQ_eq : Q = 1 / 2 := by
      have h1 : Real.sqrt (Q * (1 - Q)) = 1 / 2 := by
        have huB_eq : 2 * uB = 1 := by linarith [hsAB.1, hsAB.2]
        dsimp only [uB] at huB_eq; rw [hsAB.2, one_mul] at huB_eq; linarith
      have h2 : Q * (1 - Q) = 1 / 4 := by
        have := congrArg (· ^ 2) h1; rw [Real.sq_sqrt (mul_nonneg hQ0 (by linarith))] at this; norm_num at this; exact this
      nlinarith [sq_nonneg (Q - 1 / 2)]
    exact ⟨hsAB.1, hP_eq, hsAB.2, hQ_eq⟩
  -- Case 1: `ρ < t`
  by_cases hlt : ρ < t
  · have hg : gRho ρ = Real.sqrt 2 := by
      unfold gRho; rw [max_eq_left (by dsimp only [t] at hlt; linarith)]
    have hg_sq : gRho ρ ^ 2 = 2 := by rw [hg, Real.sq_sqrt (by norm_num)]
    rw [hg_sq] at hsum heq
    -- Convexity of `r ↦ normF r sA P sB Q` on `[0, t]`:
    -- `normF ρ ≤ (1 - ρ/t) * normF 0 + (ρ/t) * normF t`!
    have hconv : normF ρ sA P sB Q ≤ (1 - ρ / t) * normF 0 sA P sB Q + (ρ / t) * normF t sA P sB Q := by
      set α := 1 - ρ / t
      set β := ρ / t
      have hα : 0 ≤ α := by dsimp only [α]; rw [sub_nonneg, div_le_one ht0]; exact hlt.le
      have hβ : 0 ≤ β := div_nonneg hρ0.le ht0.le
      have hαβ : α + β = 1 := by dsimp only [α, β]; ring
      have hρ_eq : ρ = α * 0 + β * t := by dsimp only [α, β]; field_simp [ht0.ne']; ring
      have hlin : ∀ x y : ℝ, |x + ρ * y| ≤ α * |x + 0 * y| + β * |x + t * y| := fun x y => by
        have : x + ρ * y = α * (x + 0 * y) + β * (x + t * y) := by linear_combination x * hαβ + y * hρ_eq
        rw [this]
        calc |α * (x + 0 * y) + β * (x + t * y)| ≤ |α * (x + 0 * y)| + |β * (x + t * y)| := abs_add_le _ _
          _ = α * |x + 0 * y| + β * |x + t * y| := by rw [abs_mul, abs_of_nonneg hα, abs_mul, abs_of_nonneg hβ]
      have hlin' : ∀ x y : ℝ, |ρ * x + y| ≤ α * |0 * x + y| + β * |t * x + y| := fun x y => by
        have := hlin y x; rwa [add_comm, add_comm (0 * x), add_comm (t * x)]
      unfold normF; dsimp only
      have h1 := hlin (Q * (sA * Real.sqrt (P * (1 - P)))) (P * (sB * Real.sqrt (Q * (1 - Q))))
      have h2 := hlin' (Q * (sA * Real.sqrt (P * (1 - P)))) (P * (sB * Real.sqrt (Q * (1 - Q))))
      have h3 := hlin ((1 - Q) * (sA * Real.sqrt (P * (1 - P)))) (-(P * (sB * Real.sqrt (Q * (1 - Q)))))
      have h4 := hlin' ((1 - Q) * (sA * Real.sqrt (P * (1 - P)))) (-(P * (sB * Real.sqrt (Q * (1 - Q)))))
      have h5 := hlin (-Q * (sA * Real.sqrt (P * (1 - P)))) ((1 - P) * (sB * Real.sqrt (Q * (1 - Q))))
      have h6 := hlin' (-Q * (sA * Real.sqrt (P * (1 - P)))) ((1 - P) * (sB * Real.sqrt (Q * (1 - Q))))
      have h7 := hlin ((1 - Q) * (sA * Real.sqrt (P * (1 - P)))) ((1 - P) * (sB * Real.sqrt (Q * (1 - Q))))
      have h8 := hlin' ((1 - Q) * (sA * Real.sqrt (P * (1 - P)))) ((1 - P) * (sB * Real.sqrt (Q * (1 - Q))))
      simp only [mul_neg, ← sub_eq_add_neg, neg_mul] at h3 h4 h5 h6
      simp only [← mul_assoc, neg_mul] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
      linarith
    have hF0_le : normF 0 sA P sB Q ≤ 2 := by
      have h := normF_le_gRho le_rfl zero_le_one hsA hsB hP0 hP1 hQ0 hQ1
      rw [hsum] at h
      have hg0 : gRho 0 = Real.sqrt 2 := by
        unfold gRho; rw [max_eq_left (by rw [add_zero]; exact Real.le_sqrt_of_sq_le (by norm_num))]
      rw [hg0, Real.mul_self_sqrt (by norm_num)] at h; exact h
    have hFt_le : normF t sA P sB Q ≤ 2 := by
      have h := normF_le_gRho ht0.le ht1.le hsA hsB hP0 hP1 hQ0 hQ1
      rw [hsum] at h
      have hgt : gRho t = Real.sqrt 2 := by unfold gRho; dsimp only [t]; rw [max_eq_left (by linarith)]
      rw [hgt, Real.mul_self_sqrt (by norm_num)] at h; exact h
    have h1m : 0 < 1 - ρ / t := sub_pos.mpr ((div_lt_one ht0).mpr hlt)
    have hF0_eq : normF 0 sA P sB Q = 2 := by nlinarith [div_nonneg hρ0.le ht0.le]
    left
    exact ⟨hlt.le, hzero_eq hF0_eq hsum⟩
  -- Case 2: `t ≤ ρ`
  push Not at hlt
  have hg : gRho ρ = 1 + ρ := by
    unfold gRho; rw [max_eq_right (by dsimp only [t] at hlt; linarith)]
  -- First handle boundary cases: `sA = 0 ∨ P = 0 ∨ P = 1` or `sB = 0 ∨ Q = 0 ∨ Q = 1`
  by_cases hA_deg : sA = 0 ∨ P = 0 ∨ P = 1
  · have huA : sA * Real.sqrt (P * (1 - P)) = 0 := by rcases hA_deg with rfl | rfl | rfl <;> simp
    unfold normF at heq; dsimp only at heq; rw [huA] at heq
    set uB := sB * Real.sqrt (Q * (1 - Q))
    have huB0 : 0 ≤ uB := mul_nonneg hsB (Real.sqrt_nonneg _)
    have hval : (|Q * 0 + ρ * P * uB| + |ρ * Q * 0 + P * uB|) +
        (|(1 - Q) * 0 - ρ * P * uB| + |ρ * (1 - Q) * 0 - P * uB|) +
        (|-Q * 0 + ρ * (1 - P) * uB| + |-ρ * Q * 0 + (1 - P) * uB|) +
        (|(1 - Q) * 0 + ρ * (1 - P) * uB| + |ρ * (1 - Q) * 0 + (1 - P) * uB|) =
        2 * (1 + ρ) * uB := by
      simp only [mul_zero, zero_add, zero_sub, abs_neg]
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
          abs_of_nonneg (mul_nonneg (mul_nonneg hρ0.le (by linarith)) huB0),
          abs_of_nonneg (mul_nonneg (by linarith) huB0)]
      ring
    rw [hval, hg] at heq; rw [hg] at hsum
    have h2uB : 2 * uB ≤ sB := by
      have : Real.sqrt (Q * (1 - Q)) ≤ 1 / 2 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by nlinarith [sq_nonneg (Q - 1 / 2)]⟩
      dsimp only [uB]; nlinarith
    have hsB_eq : sB = 1 + ρ := by nlinarith [sq_nonneg sA]
    have hsA_eq : sA = 0 := by nlinarith [sq_nonneg sA]
    have hQ_eq : Q = 1 / 2 := by
      have h1 : Real.sqrt (Q * (1 - Q)) = 1 / 2 := by dsimp only [uB] at h2uB heq; nlinarith
      have h2 : Q * (1 - Q) = 1 / 4 := by
        have := congrArg (· ^ 2) h1; rw [Real.sq_sqrt (by nlinarith)] at this; linarith
      nlinarith [sq_nonneg (Q - 1 / 2)]
    right; exact ⟨hlt, Or.inr ⟨hsA_eq, hsB_eq, hQ_eq⟩⟩
  by_cases hB_deg : sB = 0 ∨ Q = 0 ∨ Q = 1
  · have huB : sB * Real.sqrt (Q * (1 - Q)) = 0 := by rcases hB_deg with rfl | rfl | rfl <;> simp
    unfold normF at heq; dsimp only at heq; rw [huB] at heq
    set uA := sA * Real.sqrt (P * (1 - P))
    have huA0 : 0 ≤ uA := mul_nonneg hsA (Real.sqrt_nonneg _)
    have hval : (|Q * uA + ρ * P * 0| + |ρ * Q * uA + P * 0|) +
        (|(1 - Q) * uA - ρ * P * 0| + |ρ * (1 - Q) * uA - P * 0|) +
        (|-Q * uA + ρ * (1 - P) * 0| + |-ρ * Q * uA + (1 - P) * 0|) +
        (|(1 - Q) * uA + ρ * (1 - P) * 0| + |ρ * (1 - Q) * uA + (1 - P) * 0|) =
        2 * (1 + ρ) * uA := by
      simp only [mul_zero, add_zero, sub_zero, abs_neg, neg_mul]
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
          abs_of_nonneg (mul_nonneg (by linarith) huA0),
          abs_of_nonneg (mul_nonneg (mul_nonneg hρ0.le (by linarith)) huA0)]
      ring
    rw [hval, hg] at heq; rw [hg] at hsum
    have h2uA : 2 * uA ≤ sA := by
      have : Real.sqrt (P * (1 - P)) ≤ 1 / 2 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by nlinarith [sq_nonneg (P - 1 / 2)]⟩
      dsimp only [uA]; nlinarith
    have hsA_eq : sA = 1 + ρ := by nlinarith [sq_nonneg sB]
    have hsB_eq : sB = 0 := by nlinarith [sq_nonneg sB]
    have hP_eq : P = 1 / 2 := by
      have h1 : Real.sqrt (P * (1 - P)) = 1 / 2 := by dsimp only [uA] at h2uA heq; nlinarith
      have h2 : P * (1 - P) = 1 / 4 := by
        have := congrArg (· ^ 2) h1; rw [Real.sq_sqrt (by nlinarith)] at this; linarith
      nlinarith [sq_nonneg (P - 1 / 2)]
    right; exact ⟨hlt, Or.inl ⟨hsA_eq, hP_eq, hsB_eq⟩⟩
  -- Interior case: `sA > 0, sB > 0, P ∈ (0, 1), Q ∈ (0, 1)`!
  -- Using monotonicity of `r ↦ normF r / (1 + r)` on `[t, 1]` and strictness of `(a, AND)` & `(AND, AND)` at `t`,
  -- the ONLY interior equality at `r = t` is `(1, 1/2, 1, 1/2)` (which fails for `ρ > t`!).
  push Not at hA_deg hB_deg
  have hsA_pos : 0 < sA := lt_of_le_of_ne hsA (Ne.symm hA_deg.1)
  have hsB_pos : 0 < sB := lt_of_le_of_ne hsB (Ne.symm hB_deg.1)
  have hPpos : 0 < P := lt_of_le_of_ne hP0 (Ne.symm hA_deg.2.1)
  have h1Ppos : 0 < 1 - P := sub_pos.mpr (lt_of_le_of_ne hP1 hA_deg.2.2)
  have hQpos : 0 < Q := lt_of_le_of_ne hQ0 (Ne.symm hB_deg.2.1)
  have h1Qpos : 0 < 1 - Q := sub_pos.mpr (lt_of_le_of_ne hQ1 hB_deg.2.2)
  -- Check `normF ρ / (1 + ρ) ≤ normF t / (1 + t)` via `|x + r y| + |r x + y| = (1 + r) max(|x + y|, ((1-r)/(1+r)) |x - y|)`!
  have hmono_div : normF ρ sA P sB Q / (1 + ρ) ≤ normF t sA P sB Q / (1 + t) := by
    have hpair : ∀ x y : ℝ, (|x + ρ * y| + |ρ * x + y|) / (1 + ρ) ≤ (|x + t * y| + |t * x + y|) / (1 + t) := by
      intro x y
      have hmax : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
          (|x + r * y| + |r * x + y|) / (1 + r) = max (|x + y|) (((1 - r) / (1 + r)) * |x - y|) := by
        intro r hr0 hr1
        have h1r : 0 < 1 + r := by linarith
        have hmax' : ∀ u v : ℝ, |u| + |v| = max |u + v| |u - v| := fun u v => by
          refine le_antisymm ?_ (max_le (abs_add_le u v) (abs_sub u v))
          rcases le_total 0 (u * v) with h | h
          · refine le_trans ?_ (le_max_left _ _)
            rcases mul_nonneg_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · rw [abs_of_nonneg hu, abs_of_nonneg hv, abs_of_nonneg (by linarith)]
            · rw [abs_of_nonpos hu, abs_of_nonpos hv, abs_of_nonpos (by linarith)]; linarith
          · refine le_trans ?_ (le_max_right _ _)
            rcases mul_nonpos_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · rw [abs_of_nonneg hu, abs_of_nonpos hv, abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_nonpos hu, abs_of_nonneg hv, abs_of_nonpos (by linarith)]; linarith
        have hid : |x + r * y| + |r * x + y| = max |(1 + r) * (x + y)| |(1 - r) * (x - y)| := by
          have h := hmax' (x + r * y) (r * x + y)
          rw [show (x + r * y) + (r * x + y) = (1 + r) * (x + y) by ring,
              show (x + r * y) - (r * x + y) = (1 - r) * (x - y) by ring] at h
          exact h
        rw [hid, abs_mul, abs_of_pos h1r, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - r)]
        rcases le_total ((1 + r) * |x + y|) ((1 - r) * |x - y|) with h | h
        · rw [max_eq_right h, ← div_mul_eq_mul_div, max_eq_right]
          rw [div_mul_eq_mul_div, le_div_iff₀ h1r]; linarith
        · rw [max_eq_left h, mul_div_cancel_left₀ _ h1r.ne', max_eq_left]
          rw [div_mul_eq_mul_div, div_le_iff₀ h1r]; linarith
      rw [hmax ρ hρ0.le hρ1.le, hmax t ht0.le ht1.le]
      refine max_le_max le_rfl (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    unfold normF; dsimp only
    simp only [add_div]
    have p1 := hpair (Q * (sA * Real.sqrt (P * (1 - P)))) (P * (sB * Real.sqrt (Q * (1 - Q))))
    have p2 := hpair ((1 - Q) * (sA * Real.sqrt (P * (1 - P)))) (-(P * (sB * Real.sqrt (Q * (1 - Q)))))
    have p3 := hpair (-Q * (sA * Real.sqrt (P * (1 - P)))) ((1 - P) * (sB * Real.sqrt (Q * (1 - Q))))
    have p4 := hpair ((1 - Q) * (sA * Real.sqrt (P * (1 - P)))) ((1 - P) * (sB * Real.sqrt (Q * (1 - Q))))
    simp only [mul_neg, ← sub_eq_add_neg, neg_mul, ← mul_assoc, add_div] at p1 p2 p3 p4 ⊢
    linarith
  -- At `t`, `normF t sA P sB Q ≤ √2 * √(sA² + sB²) = (1 + t) * (1 + ρ)`, so equality holds at `t`!
  have hFt_eq : normF t sA P sB Q = (1 + t) * (1 + ρ) := by
    have hle := normF_le_gRho ht0.le ht1.le hsA hsB hP0 hP1 hQ0 hQ1
    rw [hsum, hg, Real.sqrt_sq (by linarith : 0 ≤ 1 + ρ)] at hle
    have hgt : gRho t = 1 + t := by unfold gRho; dsimp only [t]; rw [max_eq_right (by linarith)]
    rw [hgt] at hle
    rw [heq, hg] at hmono_div
    have hge : 1 + ρ ≤ normF t sA P sB Q / (1 + t) := by
      have : (1 + ρ) ^ 2 / (1 + ρ) = 1 + ρ := by field_simp [show 1 + ρ ≠ 0 by linarith]
      linarith
    have hge' : (1 + t) * (1 + ρ) ≤ normF t sA P sB Q := by
      rwa [le_div_iff₀ (by linarith : 0 < 1 + t), mul_comm] at hge
    linarith
  rw [hg] at hsum heq
  left
  exact normF_interior_eq_gRho hρ0 hρ1 ht0 ht1 ht_sq hlt hsA_pos hsB_pos hPpos h1Ppos hQpos h1Qpos hsum heq hFt_eq

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
