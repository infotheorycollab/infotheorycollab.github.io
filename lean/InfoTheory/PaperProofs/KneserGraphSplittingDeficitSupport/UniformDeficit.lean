import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.KneserBasic

/-!
# Theorem 1: the exact uniform-law deficit of `KG(n,k)`

`D_{KG(n,k)}(u) = log₂ (n / (k ⌊n/k⌋))`, which vanishes iff `k ∣ n` and is always below
`log₂(3/2) < 0.584963`, with supremum `log₂(3/2)` approached along `n = 3k-1`.
-/

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
  (KneserVertices kneserGraph VertexTransitive kneser_vertexTransitive)
open InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse (kneserGraph_card kneserGraph_nonempty)
open scoped BigOperators

namespace InfoTheory.PaperProofs.KneserGraphSplittingDeficit

theorem log2_mul' {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log2 (x * y) = log2 x + log2 y := by
  unfold log2; rw [Real.log_mul hx.ne' hy.ne', add_div]

theorem log2_div' {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log2 (x / y) = log2 x - log2 y := by
  unfold log2; rw [Real.log_div hx.ne' hy.ne', sub_div]

theorem log2_lt_log2 {x y : ℝ} (hx : 0 < x) (hxy : x < y) : log2 x < log2 y := by
  unfold log2
  exact div_lt_div_of_pos_right (Real.log_lt_log hx hxy) (Real.log_pos (by norm_num))

theorem log2_eq_zero_iff {x : ℝ} (hx : 0 < x) : log2 x = 0 ↔ x = 1 := by
  unfold log2
  rw [div_eq_zero_iff, or_iff_left (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  constructor
  · intro h
    rcases Real.log_eq_zero.1 h with h | h | h
    · linarith
    · exact h
    · linarith
  · rintro rfl; simp

/-- `n · C(n-1,k-1) = k · C(n,k)`. -/
theorem mul_choose_pred {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    n * (n - 1).choose (k - 1) = n.choose k * k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simpa using Nat.add_one_mul_choose_eq m j

/-- **Theorem 1 (exact uniform-law deficit).** For `n ≥ 2k ≥ 2`,
`D_{KG(n,k)}(u) = log₂ (n / (k ⌊n/k⌋))`. -/
theorem uniform_deficit_eq (hP : CKLMSPackingAll) {n k : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n)
    [Nonempty (KneserVertices n k)] :
    deficitAt (kneserGraph n k) ProbDist.uniform = log2 ((n : ℝ) / (k * (n / k : ℕ))) := by
  have hP' := hP (KneserVertices n k)
  have h1 := kornerGraphEntropy_uniform_of_transitive hP' (kneser_vertexTransitive n k)
  have h2 := kornerGraphEntropy_uniform_of_transitive hP'
    (vertexTransitive_compl (kneser_vertexTransitive n k))
  unfold deficitAt
  rw [h1, h2, shannonEntropy_uniform, indepNumber_kneser hk hn, indepNumber_kneser_compl hk,
    kneserGraph_card]
  have hn0 : 0 < n := by omega
  have hq : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk).2 (by linarith)
  have hN : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hα : (0 : ℝ) < (n - 1).choose (k - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have hqR : (0 : ℝ) < (n / k : ℕ) := by exact_mod_cast (by omega : 0 < n / k)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hid : ((n.choose k : ℕ) : ℝ) / ((n - 1).choose (k - 1) : ℕ) = (n : ℝ) / k := by
    rw [div_eq_div_iff hα.ne' hkR.ne']
    exact_mod_cast (mul_choose_pred hn0 hk).symm
  rw [log2_div' hN hα, log2_div' hN hqR, log2_div' hnR (mul_pos hkR hqR),
    log2_mul' hkR hqR]
  have := congrArg log2 hid
  rw [log2_div' hN hα, log2_div' hnR hkR] at this
  linarith

/-- Writing `n = qk + r`, the uniform ratio satisfies `1 ≤ n/(kq) < 3/2`. -/
theorem uniform_ratio_bounds {n k : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n) :
    1 ≤ (n : ℝ) / (k * (n / k : ℕ)) ∧ (n : ℝ) / (k * (n / k : ℕ)) < 3 / 2 := by
  have hq : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk).2 (by linarith)
  have hpos : (0 : ℝ) < k * (n / k : ℕ) := by
    have : (0 : ℝ) < (n / k : ℕ) := by exact_mod_cast (by omega : 0 < n / k)
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  have hle : k * (n / k) ≤ n := Nat.mul_div_le n k
  have hlt : n < k * (n / k) + k := by
    have := Nat.lt_mul_div_succ n hk; rw [Nat.mul_succ] at this; linarith
  have hlt' : 2 * n < 3 * (k * (n / k)) := by nlinarith
  constructor
  · rw [le_div_iff₀ hpos, one_mul]; exact_mod_cast hle
  · rw [div_lt_iff₀ hpos]
    have : (2 * n : ℝ) < 3 * (k * (n / k : ℕ)) := by exact_mod_cast hlt'
    linarith

theorem uniform_deficit_eq_zero_iff (hP : CKLMSPackingAll) {n k : ℕ} (hk : 0 < k)
    (hn : 2 * k ≤ n) [Nonempty (KneserVertices n k)] :
    deficitAt (kneserGraph n k) ProbDist.uniform = 0 ↔ k ∣ n := by
  rw [uniform_deficit_eq hP hk hn]
  have hb := uniform_ratio_bounds hk hn
  rw [log2_eq_zero_iff (lt_of_lt_of_le one_pos hb.1)]
  have hpos : (0 : ℝ) < k * (n / k : ℕ) := by
    have hq : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk).2 (by linarith)
    have : (0 : ℝ) < (n / k : ℕ) := by exact_mod_cast (by omega : 0 < n / k)
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  rw [div_eq_one_iff_eq hpos.ne']
  constructor
  · intro h
    have h' : n = k * (n / k) := by exact_mod_cast h
    exact ⟨n / k, h'⟩
  · rintro ⟨c, rfl⟩
    rw [Nat.mul_div_cancel_left c hk]
    push_cast; ring

theorem uniform_deficit_lt (hP : CKLMSPackingAll) {n k : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n)
    [Nonempty (KneserVertices n k)] :
    deficitAt (kneserGraph n k) ProbDist.uniform < log2 (3 / 2) := by
  rw [uniform_deficit_eq hP hk hn]
  have hb := uniform_ratio_bounds hk hn
  exact log2_lt_log2 (lt_of_lt_of_le one_pos hb.1) hb.2

/-- `log₂ x < a/b` from the integer comparison `x^b < 2^a`. -/
theorem log2_lt_of_pow_lt {x : ℝ} (hx : 0 < x) {a b : ℕ} (hb : 0 < b)
    (h : x ^ b < 2 ^ a) : log2 x < a / b := by
  have hl := log2_lt_log2 (pow_pos hx b) h
  have e1 : log2 (x ^ b) = b * log2 x := by unfold log2; rw [Real.log_pow]; ring
  have e2 : log2 ((2 : ℝ) ^ a) = a := by
    unfold log2; rw [Real.log_pow]; field_simp
  rw [e1, e2] at hl
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [lt_div_iff₀ hbR]; linarith

/-- `log₂ x > a/b` from the integer comparison `2^a < x^b`. -/
theorem lt_log2_of_lt_pow {x : ℝ} (hx : 0 < x) {a b : ℕ} (hb : 0 < b)
    (h : 2 ^ a < x ^ b) : (a : ℝ) / b < log2 x := by
  have hl := log2_lt_log2 (by positivity) h
  have e1 : log2 (x ^ b) = b * log2 x := by unfold log2; rw [Real.log_pow]; ring
  have e2 : log2 ((2 : ℝ) ^ a) = a := by
    unfold log2; rw [Real.log_pow]; field_simp
  rw [e1, e2] at hl
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_lt_iff₀ hbR]; linarith

/-- Rational form of `log2_lt_of_pow_lt`: `log₂ (p/q) < a/b` from `p^b < 2^a q^b` in `ℕ`. -/
theorem log2_div_lt_of_nat {p q a b : ℕ} (hp : 0 < p) (hq : 0 < q) (hb : 0 < b)
    (h : p ^ b < 2 ^ a * q ^ b) : log2 ((p : ℝ) / q) < (a : ℝ) / b := by
  apply log2_lt_of_pow_lt (by positivity) hb
  have hqR : (0 : ℝ) < (q : ℝ) ^ b := by positivity
  rw [div_pow, div_lt_iff₀ hqR]
  exact_mod_cast h

/-- Rational form of `lt_log2_of_lt_pow`: `a/b < log₂ (p/q)` from `2^a q^b < p^b` in `ℕ`. -/
theorem lt_log2_div_of_nat {p q a b : ℕ} (hp : 0 < p) (hq : 0 < q) (hb : 0 < b)
    (h : 2 ^ a * q ^ b < p ^ b) : (a : ℝ) / b < log2 ((p : ℝ) / q) := by
  apply lt_log2_of_lt_pow (by positivity) hb
  have hqR : (0 : ℝ) < (q : ℝ) ^ b := by positivity
  rw [div_pow, lt_div_iff₀ hqR]
  exact_mod_cast h

set_option exponentiation.threshold 5000 in
theorem three_pow_lt : (3 : ℕ) ^ 2966 < 2 ^ 1735 * 2 ^ 2966 := by norm_num

/-- `log₂(3/2) < 1735/2966 ≤ 0.584963`. -/
theorem log2_three_halves_lt : log2 (3 / 2) < 0.584963 := by
  have h := log2_div_lt_of_nat (p := 3) (q := 2) (a := 1735) (b := 2966) (by norm_num)
    (by norm_num) (by norm_num) three_pow_lt
  have e : ((3 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 3 / 2 := by norm_num
  rw [e] at h
  refine h.trans_le ?_
  norm_num

/-- The ceiling `log₂(3/2)` is not attained but is approached along `n = 3k - 1`. -/
theorem uniform_deficit_sup (hP : CKLMSPackingAll) :
    (∀ n k : ℕ, 0 < k → 2 * k ≤ n → ∀ [Nonempty (KneserVertices n k)],
        deficitAt (kneserGraph n k) ProbDist.uniform < log2 (3 / 2)) ∧
      ∀ t < log2 (3 / 2), ∃ n k : ℕ, 0 < k ∧ 2 * k ≤ n ∧ n = 3 * k - 1 ∧
        ∀ [Nonempty (KneserVertices n k)], t < deficitAt (kneserGraph n k) ProbDist.uniform := by
  refine ⟨fun n k hk hn _ => uniform_deficit_lt hP hk hn, fun t ht => ?_⟩
  -- choose `k` with `(3k-1)/(2k) > 2^t`
  have h2t : (2 : ℝ) ^ t < 3 / 2 := by
    have := rpow_log2 (by norm_num : (0 : ℝ) < 3 / 2)
    rw [← this]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ht
  have hgap : 0 < 3 / 2 - (2 : ℝ) ^ t := by linarith
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / (2 * (3 / 2 - (2 : ℝ) ^ t)))
  set k := k₀ + 1 with hkdef
  have hk1 : 1 ≤ k := by omega
  have hk : 1 / (2 * (3 / 2 - (2 : ℝ) ^ t)) < k := by
    have : (k₀ : ℝ) < k := by rw [hkdef]; push_cast; linarith
    linarith
  refine ⟨3 * k - 1, k, by omega, by omega, rfl, fun {_} => ?_⟩
  rw [uniform_deficit_eq hP (by omega) (by omega)]
  have hdiv : (3 * k - 1) / k = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hdiv]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hcast : ((3 * k - 1 : ℕ) : ℝ) = 3 * k - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]
  have hval : (3 * (k : ℝ) - 1) / (k * ((2 : ℕ) : ℝ)) = 3 / 2 - 1 / (2 * k) := by
    push_cast; field_simp
  rw [hval]
  have hsmall : 1 / (2 * (k : ℝ)) < 3 / 2 - (2 : ℝ) ^ t := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hk
    nlinarith
  have h2 : (2 : ℝ) ^ t < 3 / 2 - 1 / (2 * k) := by linarith
  have hlog := log2_lt_log2 (by positivity) h2
  have : log2 ((2 : ℝ) ^ t) = t := by
    unfold log2; rw [Real.log_rpow (by norm_num)]; field_simp
  rw [this] at hlog
  exact hlog

end InfoTheory.PaperProofs.KneserGraphSplittingDeficit
