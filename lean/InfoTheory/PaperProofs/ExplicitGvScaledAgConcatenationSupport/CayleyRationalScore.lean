import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyCosineApprox
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyInputPrecision
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyRationalDegree

/-! An executable rational evaluator for entire Cayley prefix scores. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Evaluate each contribution as the mean of two rational exponential approximations. -/
def cayleyRationalScore {q : ℕ} (degree : ℕ) (tilt : ℚ) (bits : ℕ)
    (generators : List (Fin q)) : ℚ :=
  let offset := ((degree - generators.length : ℕ) : ℚ) * tilt ^ 2 / 2
  let terms := cayleyTaylorHalfTerms (3 * degree) bits
  ∑ j ∈ Icc 1 (q - 1),
    let sumCos := (generators.map fun g => cayleyCosRational q j g.val bits).sum
    (cayleyExpPartial (offset + tilt * sumCos) terms + cayleyExpPartial (offset - tilt * sumCos) terms) / 2

private theorem list_sum_difference_le {A : Type*} (l : List A) (f g : A → ℝ) {error : ℝ}
    (h : ∀ a ∈ l, |f a - g a| ≤ error) :
    |(l.map f).sum - (l.map g).sum| ≤ (l.length : ℝ) * error := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hHead := h a (by simp)
    have hTail := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    calc
      _ = |(f a - g a) + ((l.map f).sum - (l.map g).sum)| := by congr 1; ring
      _ ≤ |f a - g a| + |(l.map f).sum - (l.map g).sum| := abs_add_le _ _
      _ ≤ error + (l.length : ℝ) * error := add_le_add hHead hTail
      _ = _ := by ring

private theorem list_sum_abs_le_length {A : Type*} (l : List A) (f : A → ℝ)
    (h : ∀ a ∈ l, |f a| ≤ 1) : |(l.map f).sum| ≤ l.length := by
  have hZero : (l.map (fun _ => (0 : ℝ))).sum = 0 := by simp
  have h' := list_sum_difference_le l f (fun _ => 0) (error := 1) (fun a ha => by simpa using h a ha)
  simpa only [hZero, sub_zero, mul_one] using h'

/-- Bounds the perturbation of each of the two exponential arguments before
any Taylor approximation is used. -/
private theorem cayley_exponent_argument_error {d remaining : ℕ} (hRem : remaining ≤ d)
    {t u f g error : ℝ} (ht : t ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc 0 1)
    (hf : |f| ≤ d) (hg : |g| ≤ d) (hTilt : |t - u| ≤ error)
    (hSum : |f - g| ≤ (d : ℝ) * error) {sign : ℝ} (hSign : |sign| = 1) :
    let a := (remaining : ℝ) * t ^ 2 / 2 + sign * (t * f)
    let b := (remaining : ℝ) * u ^ 2 / 2 + sign * (u * g)
    |a| ≤ 3 * (d : ℝ) ∧ |b| ≤ 3 * (d : ℝ) ∧ |a - b| ≤ 3 * (d : ℝ) * error := by
  intro a b
  have hRemR : (remaining : ℝ) ≤ d := by exact_mod_cast hRem
  have h0 : 0 ≤ error := (abs_nonneg _).trans hTilt
  have hArgBound {z w : ℝ} (hz : z ∈ Set.Icc 0 1) (hw : |w| ≤ d) :
      |(remaining : ℝ) * z ^ 2 / 2 + sign * (z * w)| ≤ 3 * (d : ℝ) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_mul, abs_mul, hSign, one_mul, abs_of_nonneg hz.1]
    have hRate : z ^ 2 ≤ 1 := pow_le_one₀ hz.1 hz.2
    nlinarith only [mul_le_mul_of_nonneg_left hRate (Nat.cast_nonneg remaining),
      mul_le_mul hz.2 hw (abs_nonneg w) (by norm_num : (0 : ℝ) ≤ 1), hRemR, Nat.cast_nonneg (α := ℝ) d]
  refine ⟨hArgBound ht hf, hArgBound hu hg, ?_⟩
  have hSquare : |t ^ 2 - u ^ 2| ≤ 2 * error := by
    rw [show t ^ 2 - u ^ 2 = (t - u) * (t + u) by ring, abs_mul, abs_of_nonneg (add_nonneg ht.1 hu.1)]
    exact (mul_le_mul hTilt (by linarith only [ht.2, hu.2] : t + u ≤ 2) (add_nonneg ht.1 hu.1) h0).trans_eq (mul_comm _ _)
  have hOffset : |(remaining : ℝ) * (t ^ 2 - u ^ 2) / 2| ≤ (d : ℝ) * error := by
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg remaining), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    nlinarith only [mul_le_mul hRemR hSquare (abs_nonneg _) (Nat.cast_nonneg (α := ℝ) d)]
  have hOsc : |t * f - u * g| ≤ 2 * (d : ℝ) * error := by
    rw [show t * f - u * g = (t - u) * f + u * (f - g) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hu.1]
    nlinarith only [mul_le_mul hTilt hf (abs_nonneg f) h0,
      mul_le_mul hu.2 hSum (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
  have hSplit : a - b = (remaining : ℝ) * (t ^ 2 - u ^ 2) / 2 + sign * (t * f - u * g) := by
    dsimp only [a, b]
    ring
  rw [hSplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, hSign, one_mul]
  nlinarith only [hOffset, hOsc]

/-- Fourier score evaluations are uniform over all prefixes of the prescribed degree. -/
theorem cayleyRationalScore_error {q degree bits : ℕ} (hq : 0 < q)
    {tilt : ℝ} {approxTilt : ℚ} (ht : tilt ∈ Set.Icc 0 1) (hu : (approxTilt : ℝ) ∈ Set.Icc 0 1)
    (hApprox : |tilt - (approxTilt : ℝ)| ≤ ((2 : ℝ) ^ bits)⁻¹)
    (generators : List (Fin q)) (hLength : generators.length ≤ degree) :
    let ε := ((2 : ℝ) ^ bits)⁻¹
    |(cayleyRationalScore degree approxTilt bits generators : ℝ) -
        cayleyPrefixPotential degree tilt generators| ≤
      (q : ℝ) * (Real.exp (3 * (degree : ℝ)) * (3 * (degree : ℝ) * ε) + ε) := by
  intro ε
  let realCos := fun (j : ℕ) (g : Fin q) => Real.cos (2 * Real.pi * (j : ℝ) * (g.val : ℝ) / (q : ℝ))
  let approxCos := fun (j : ℕ) (g : Fin q) => cayleyCosRational q j g.val bits
  let remaining := degree - generators.length
  let terms := cayleyTaylorHalfTerms (3 * degree) bits
  let offset := (remaining : ℝ) * tilt ^ 2 / 2
  let approxOffset := (remaining : ℚ) * approxTilt ^ 2 / 2
  let score := fun j =>
    let repr := (generators.map (approxCos j)).sum
    ((cayleyExpPartial (approxOffset + approxTilt * repr) terms : ℝ) +
      (cayleyExpPartial (approxOffset - approxTilt * repr) terms : ℝ)) / 2
  let value := fun j => Real.exp offset * Real.cosh (tilt * (generators.map (realCos j)).sum)
  let err := Real.exp (3 * (degree : ℝ)) * (3 * (degree : ℝ) * ε) + ε
  have hRow (j : ℕ) (hj : j ∈ Icc 1 (q - 1)) : |score j - value j| ≤ err := by
    let a := (generators.map (realCos j)).sum
    let approxRat := (generators.map (approxCos j)).sum
    let b := (approxRat : ℝ)
    have hjq : j ≤ q := (mem_Icc.mp hj).2.trans (Nat.sub_le _ _)
    have hCos (g : Fin q) := cayleyCosRational_bounds hq hjq g.isLt.le bits
    have hbCast : b = (generators.map fun g => (approxCos j g : ℝ)).sum := by
      simp only [b, approxRat, Rat.cast_list_sum, List.map_map, Function.comp_def]
    have hLenR : (generators.length : ℝ) ≤ degree := by exact_mod_cast hLength
    have ha : |a| ≤ (degree : ℝ) := (list_sum_abs_le_length _ _ (fun g _ => Real.abs_cos_le_one _)).trans hLenR
    have hb : |b| ≤ (degree : ℝ) := by
      rw [hbCast]
      exact (list_sum_abs_le_length _ _ (fun g _ => abs_le.mpr ⟨(hCos g).1, (hCos g).2.1⟩)).trans hLenR
    have hDiff : |a - b| ≤ (degree : ℝ) * ε := by
      rw [hbCast]
      refine (list_sum_difference_le _ _ _ (error := ε) (fun g _ => ?_)).trans
        (mul_le_mul_of_nonneg_right hLenR (by dsimp only [ε]; positivity))
      rw [abs_sub_comm]
      exact (hCos g).2.2
    have hPos := cayley_exponent_argument_error (Nat.sub_le degree generators.length) ht hu ha hb hApprox hDiff
      (sign := 1) (by norm_num)
    have hNeg := cayley_exponent_argument_error (Nat.sub_le degree generators.length) ht hu ha hb hApprox hDiff
      (sign := -1) (by norm_num)
    have hPlus := cayleyExpPartial_input_error (bits := bits)
      (x := offset + tilt * a) (y := approxOffset + approxTilt * approxRat) (bound := 3 * degree)
      (by simpa only [offset, remaining, one_mul, Nat.cast_mul, Nat.cast_ofNat] using hPos.1)
      (by simpa only [approxOffset, b, remaining, one_mul, Nat.cast_mul, Nat.cast_ofNat,
        Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hPos.2.1)
      (by simpa only [offset, approxOffset, b, remaining, one_mul, Rat.cast_add, Rat.cast_mul,
        Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hPos.2.2)
    have hMinus := cayleyExpPartial_input_error (bits := bits)
      (x := offset - tilt * a) (y := approxOffset - approxTilt * approxRat) (bound := 3 * degree)
      (by simpa only [offset, remaining, neg_one_mul, ← sub_eq_add_neg, Nat.cast_mul, Nat.cast_ofNat] using hNeg.1)
      (by simpa only [approxOffset, b, remaining, neg_one_mul, ← sub_eq_add_neg, Nat.cast_mul, Nat.cast_ofNat,
        Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hNeg.2.1)
      (by simpa only [offset, approxOffset, b, remaining, neg_one_mul, ← sub_eq_add_neg, Rat.cast_sub,
        Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hNeg.2.2)
    have hValue : value j = (Real.exp (offset + tilt * a) + Real.exp (offset - tilt * a)) / 2 := by
      simp only [value, a, Real.cosh_eq, sub_eq_add_neg, Real.exp_add]
      ring
    rw [hValue]
    have hDiffRow : score j - (Real.exp (offset + tilt * a) + Real.exp (offset - tilt * a)) / 2 =
        (((cayleyExpPartial (approxOffset + approxTilt * approxRat) terms : ℝ) - Real.exp (offset + tilt * a)) +
        ((cayleyExpPartial (approxOffset - approxTilt * approxRat) terms : ℝ) - Real.exp (offset - tilt * a))) / 2 := by
      dsimp only [score, approxRat]
      ring
    rw [hDiffRow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have h := (abs_add_le _ _).trans (add_le_add hPlus hMinus)
    simpa only [err, terms, ε, Nat.cast_mul, Nat.cast_ofNat, mul_two] using h
  simp only [cayleyRationalScore, Rat.cast_sum, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, cayleyPrefixPotential]
  change |(∑ j ∈ Icc 1 (q - 1), score j) - ∑ j ∈ Icc 1 (q - 1), value j| ≤ _
  rw [← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum hRow).trans ?_)
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show q - 1 + 1 - 1 ≤ q by omega))
    (by dsimp only [err, ε]; positivity)

/-- A linear number of precision bits suffices even when each candidate is
evaluated on the full interval of possible exponential arguments. -/
theorem cayleyRationalScore_precision {q degree : ℕ} (hDegree : 0 < degree) :
    let bits := q + 8 * degree + 5
    let ε := ((2 : ℝ) ^ bits)⁻¹
    (q : ℝ) * (Real.exp (3 * (degree : ℝ)) * (3 * (degree : ℝ) * ε) + ε) ≤ 1 / (8 * (degree : ℝ)) := by
  intro bits ε
  let d : ℝ := degree
  let Q : ℝ := q
  let M := (2 : ℝ) ^ (6 * degree)
  have hd : 0 < d := by
    dsimp only [d]
    exact_mod_cast hDegree
  have hd1 : 1 ≤ d := by
    dsimp only [d]
    exact_mod_cast (Nat.succ_le_of_lt hDegree)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hExp : Real.exp (3 * d) ≤ M := by
    have hArg : 3 * d = ((3 * degree : ℕ) : ℝ) * 1 := by simp [d]
    rw [hArg, Real.exp_nat_mul]
    have hBase : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by linarith only [Real.exp_one_lt_three]
    have hExp := pow_le_pow_left₀ (Real.exp_pos _).le hBase (3 * degree)
    rw [← pow_mul] at hExp
    simpa only [M, show 2 * (3 * degree) = 6 * degree by omega] using hExp
  have hCoeff : 8 * d * (Q * (Real.exp (3 * d) * (3 * d) + 1)) ≤ 32 * Q * d ^ 2 * M := by
    have hTerm : Real.exp (3 * d) * (3 * d) + 1 ≤ 4 * d * M := by
      nlinarith only [mul_le_mul_of_nonneg_right hExp (show 0 ≤ 3 * d by positivity),
        mul_le_mul hd1 hM zero_le_one hd.le]
    have h := mul_le_mul_of_nonneg_left hTerm (show 0 ≤ 8 * d * Q by positivity)
    nlinarith only [h]
  have hPowQ : Q ≤ (2 : ℝ) ^ q := by
    dsimp only [Q]
    exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
  have hPowD : d ≤ (2 : ℝ) ^ degree := by
    dsimp only [d]
    exact_mod_cast (Nat.lt_two_pow_self (n := degree)).le
  have hCoeff' : 32 * Q * d ^ 2 * M ≤ (2 : ℝ) ^ bits := by
    calc
      _ ≤ 32 * (2 : ℝ) ^ q * ((2 : ℝ) ^ degree) ^ 2 * M := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hPowQ (by norm_num))
            (pow_le_pow_left₀ hd.le hPowD _) (sq_nonneg _) (by positivity)) (by positivity)
      _ = _ := by
        rw [← pow_mul, show 32 = (2 : ℝ) ^ 5 by norm_num, ← pow_add, ← pow_add]
        dsimp only [M, bits]
        rw [← pow_add]
        congr 1
        omega
  have hn : (0 : ℝ) < (2 : ℝ) ^ bits := by positivity
  rw [le_div_iff₀ (show 0 < 8 * (degree : ℝ) by positivity)]
  rw [show (q : ℝ) * (Real.exp (3 * (degree : ℝ)) * (3 * (degree : ℝ) * ε) + ε) * (8 * (degree : ℝ)) =
      (8 * d * (Q * (Real.exp (3 * d) * (3 * d) + 1))) / (2 : ℝ) ^ bits by dsimp only [d, Q, ε]; ring]
  exact (div_le_one hn).mpr (hCoeff.trans hCoeff')

/-- The deterministic generator loop uses only the precision-certified rational scores. -/
def cayleyRationalGenerators {q : ℕ} (hq : 0 < q) (threshold approxTilt : ℚ) : List (Fin q) :=
  let degree := (2 : ℕ) ^ cayleyDegreeExponent threshold
  let bits := q + 8 * degree + 5
  rationalGreedyExtend hq (cayleyRationalScore degree approxTilt bits) degree []

theorem cayleyRationalGenerators_spectral {q : ℕ} (hq : 2 ≤ q) {tilt : ℝ}
    (hTilt : 0 < tilt) (hTilt1 : tilt ≤ 1) (threshold approxTilt : ℚ) (hThreshold1 : 1 ≤ threshold)
    (hThreshold : 2 * Real.log (4 * (q : ℝ)) / tilt ^ 2 ≤ (threshold : ℝ))
    (hApproxRange : (approxTilt : ℝ) ∈ Set.Icc 0 1)
    (hApproxTilt : |tilt - (approxTilt : ℝ)| ≤ ((2 : ℝ) ^ (q + 8 * 2 ^ cayleyDegreeExponent threshold + 5))⁻¹) :
    let e := cayleyDegreeExponent threshold
    let degree := (2 : ℕ) ^ e
    let result := cayleyRationalGenerators (show 0 < q by omega) threshold approxTilt
    (2 * degree : ℝ) ≤ 4 * (threshold : ℝ) ∧
    ∃ hLen : result.length = degree,
      let gs := fun i : Fin degree => result.get (Fin.cast hLen.symm i)
      let P := cayleyMatrix q degree gs
      P.transpose = P ∧ (∀ x, ∑ y : Fin q, P x y = 1) ∧ (∀ x y, 0 ≤ P x y) ∧
        ∀ v : Fin q → ℝ, (∑ x : Fin q, v x = 0) →
          ∑ x : Fin q, (P.mulVec v x) ^ 2 ≤ tilt ^ 2 * ∑ x : Fin q, (v x) ^ 2 := by
  intro e degree result
  let bits := q + 8 * degree + 5
  let error := 1 / (8 * (degree : ℝ))
  have hd : 0 < degree := by dsimp only [degree]; positivity
  have hScore (g : List (Fin q)) (hLen : g.length ≤ degree) :
      |(cayleyRationalScore degree approxTilt bits g : ℝ) - cayleyPrefixPotential degree tilt g| ≤ error :=
    (cayleyRationalScore_error (zero_lt_two.trans_le hq) ⟨hTilt.le, hTilt1⟩ hApproxRange hApproxTilt g hLen).trans
      (cayleyRationalScore_precision (q := q) hd)
  have hExp : 1 ≤ Real.exp ((degree : ℝ) * tilt ^ 2) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  have hError : 2 * error * (degree : ℝ) ≤ Real.exp ((degree : ℝ) * tilt ^ 2) / 4 := by
    have hdR : (0 : ℝ) < degree := by exact_mod_cast hd
    have hEval : 2 * error * (degree : ℝ) = 1 / 4 := by
      dsimp only [error]
      field_simp [hdR.ne'] <;> ring
    rw [hEval]
    exact div_le_div_of_nonneg_right hExp (by norm_num)
  have hCast : (degree : ℝ) = (2 : ℝ) ^ e := by simp [degree]
  exact cayley_rational_degree_graph hq hTilt threshold hThreshold1 hThreshold _ hScore
    (by simpa only [hCast, e] using hError)

/-- Dyadic inputs for the degree selection and the rational score, with
explicit numerator and denominator bounds. -/
def cayleyGeneratorDyadicInputs (q exponent : ℕ) (threshold approxTilt : ℚ) : Prop :=
  ∃ a b : ℕ,
    threshold = (a : ℚ) / (2 : ℚ) ^ (q + 1) ∧
    a < 2 ^ (exponent + (q + 1)) ∧
    approxTilt = (b : ℚ) / (2 : ℚ) ^ (q + 8 * 2 ^ exponent + 5) ∧
    b ≤ 2 ^ (q + 8 * 2 ^ exponent + 5)

/-- The slack from `q` to `q+1` permits a rational degree threshold
without changing the constant-distance step-seed bound. -/
theorem exists_cayley_rational_inputs {q : ℕ} (hq : 2 ≤ q) {tilt : ℝ}
    (hTilt : 0 < tilt) (hUnit : tilt < 1) :
    ∃ threshold approxTilt : ℚ, 1 ≤ threshold ∧
      2 * Real.log (4 * (q : ℝ)) / tilt ^ 2 ≤ (threshold : ℝ) ∧
      (threshold : ℝ) ≤ 2 * Real.log (4 * ((q + 1 : ℕ) : ℝ)) / tilt ^ 2 ∧
      (approxTilt : ℝ) ∈ Set.Icc 0 1 ∧
      |tilt - (approxTilt : ℝ)| ≤ ((2 : ℝ) ^ (q + 8 * 2 ^ cayleyDegreeExponent threshold + 5))⁻¹ ∧
      cayleyGeneratorDyadicInputs q (cayleyDegreeExponent threshold) threshold approxTilt := by
  let lower := 2 * Real.log (4 * (q : ℝ)) / tilt ^ 2
  let upper := 2 * Real.log (4 * ((q + 1 : ℕ) : ℝ)) / tilt ^ 2
  have hQ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hDen : 0 < tilt ^ 2 := sq_pos_of_pos hTilt
  have hLog : (1 / 2 : ℝ) < Real.log (4 * (q : ℝ)) := by
    exact (by linarith only [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log (by norm_num) (by linarith only [hQ]))
  have hLower : 1 ≤ lower := by
    dsimp only [lower]
    apply (le_div_iff₀ hDen).mpr
    nlinarith only [hLog, pow_le_one₀ (n := 2) hTilt.le hUnit.le]
  obtain ⟨a, hLCast, hUCast⟩ := cayleyThreshold_dyadic hq hTilt hUnit.le
  let threshold := (a : ℚ) / (2 : ℚ) ^ (q + 1)
  have hThresholdL : lower < (threshold : ℝ) := by
    simpa only [threshold, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hLCast
  have hThresholdU : (threshold : ℝ) < upper := by
    simpa only [threshold, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hUCast
  have hThresholdOne : 1 ≤ threshold := by exact_mod_cast hLower.trans hThresholdL.le
  let e := cayleyDegreeExponent threshold
  have hNumeratorRat : (a : ℚ) < (2 : ℚ) ^ (e + (q + 1)) := by
    rw [pow_add]
    exact (div_lt_iff₀ (by positivity : 0 < (2 : ℚ) ^ (q + 1))).mp
      (cayleyDegreeExponent_spec hThresholdOne).1
  have hNumerator : a < 2 ^ (e + (q + 1)) := by exact_mod_cast hNumeratorRat
  let bits := q + 8 * 2 ^ e + 5
  obtain ⟨b, hB, hRange, hApprox⟩ := unitReal_dyadic_approximation hTilt.le hUnit.le bits
  refine ⟨threshold, (b : ℚ) / (2 : ℚ) ^ bits, hThresholdOne, hThresholdL.le, hThresholdU.le, ?_, ?_,
    ⟨a, b, rfl, hNumerator, rfl, hB⟩⟩
  · simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hRange
  · simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hApprox

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``cayleyRationalScore_error, ``cayleyRationalScore_precision,
      ``cayleyRationalGenerators_spectral, ``exists_cayley_rational_inputs] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
