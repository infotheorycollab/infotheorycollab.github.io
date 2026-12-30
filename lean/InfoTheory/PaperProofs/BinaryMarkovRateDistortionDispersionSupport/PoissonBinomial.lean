import InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersionSupport.Defs
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.Appendix
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Lower bounds for binomial and Poisson-binomial atoms
-/

open scoped BigOperators Real
open Finset

namespace InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion

/-- The constant `c_B = 2√(2π)/e²` of the binomial lower bound. -/
noncomputable def cB : ℝ := 2 * Real.sqrt (2 * π) / Real.exp 1 ^ 2

lemma cB_pos : 0 < cB := by unfold cB; positivity

/-- **Binomial atoms, lower bound.** -/
theorem binom_lower {N j : ℕ} (hj : 1 ≤ j) (hjN : j + 1 ≤ N) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    cB / Real.sqrt N * Real.exp (-(((j : ℝ) - N * d) ^ 2 / (N * d * (1 - d)))) ≤
      (N.choose j : ℝ) * d ^ j * (1 - d) ^ (N - j) := by
  obtain ⟨l, rfl⟩ : ∃ l, N = j + l := ⟨N - j, by omega⟩
  have hl : 1 ≤ l := by omega
  have h1d : 0 < 1 - d := by linarith
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hNR : (0 : ℝ) < ((j + l : ℕ) : ℝ) := by push_cast; positivity
  have e0 : 0 < Real.exp 1 := Real.exp_pos 1
  have sN := (ListDecodingBinaryLinearSieve.lem_stirling_factorial (n := j + l) (by omega)).1
  have sj := (ListDecodingBinaryLinearSieve.lem_stirling_factorial hj).2
  have sl := (ListDecodingBinaryLinearSieve.lem_stirling_factorial hl).2
  have hfj : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have hfl : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  -- one-coordinate exponential bound
  have hone : ∀ (a b : ℝ) (m : ℕ), 0 < a → 0 < b → (m : ℝ) = a →
      Real.exp (-(a * (a / b - 1))) * a ^ m ≤ b ^ m := by
    intro a b m ha hb hm
    have h := Real.add_one_le_exp (a / b - 1)
    rw [sub_add_cancel, div_le_iff₀ hb] at h
    have h2 : a ^ m ≤ (Real.exp (a / b - 1) * b) ^ m := pow_le_pow_left₀ ha.le h m
    rw [mul_pow, ← Real.exp_nat_mul, hm] at h2
    calc Real.exp (-(a * (a / b - 1))) * a ^ m
        ≤ Real.exp (-(a * (a / b - 1))) * (Real.exp (a * (a / b - 1)) * b ^ m) := by gcongr
      _ = b ^ m := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hA := hone j (((j + l : ℕ) : ℝ) * d) j hjR (by positivity) rfl
  have hB := hone l (((j + l : ℕ) : ℝ) * (1 - d)) l hlR (by positivity) rfl
  have hexp : Real.exp (-(((j : ℝ) - ((j + l : ℕ) : ℝ) * d) ^ 2 /
      (((j + l : ℕ) : ℝ) * d * (1 - d)))) =
      Real.exp (-((j : ℝ) * (j / (((j + l : ℕ) : ℝ) * d) - 1))) *
        Real.exp (-((l : ℝ) * (l / (((j + l : ℕ) : ℝ) * (1 - d)) - 1))) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    push_cast at hNR
    field_simp
    ring
  have hprod : Real.exp (-(((j : ℝ) - ((j + l : ℕ) : ℝ) * d) ^ 2 /
      (((j + l : ℕ) : ℝ) * d * (1 - d)))) * ((j : ℝ) ^ j * (l : ℝ) ^ l) ≤
      ((j + l : ℕ) : ℝ) ^ (j + l) * (d ^ j * (1 - d) ^ l) := by
    rw [hexp]
    calc _ = (Real.exp (-((j : ℝ) * (j / (((j + l : ℕ) : ℝ) * d) - 1))) * (j : ℝ) ^ j) *
        (Real.exp (-((l : ℝ) * (l / (((j + l : ℕ) : ℝ) * (1 - d)) - 1))) * (l : ℝ) ^ l) := by ring
      _ ≤ (((j + l : ℕ) : ℝ) * d) ^ j * (((j + l : ℕ) : ℝ) * (1 - d)) ^ l := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, pow_add]; ring
  have hch : ((j + l).choose j : ℝ) = ((j + l).factorial : ℝ) / (j.factorial * l.factorial) := by
    rw [eq_div_iff (by positivity)]
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j l)
    rw [Nat.add_sub_cancel_left] at this
    have h' : ((j + l).choose j * j.factorial * l.factorial : ℕ) = (j + l).factorial := this
    rw [← h']; push_cast; ring
  have hsq : Real.sqrt j * Real.sqrt l ≤ ((j + l : ℕ) : ℝ) / 2 := by
    push_cast
    nlinarith [Real.sq_sqrt hjR.le, Real.sq_sqrt hlR.le, sq_nonneg (Real.sqrt j - Real.sqrt l)]
  rw [show j + l - j = l by omega, hch]
  set Ex := Real.exp (-(((j : ℝ) - ((j + l : ℕ) : ℝ) * d) ^ 2 /
      (((j + l : ℕ) : ℝ) * d * (1 - d)))) with hEx
  have hEx0 : 0 < Ex := Real.exp_pos _
  set NN : ℝ := ((j + l : ℕ) : ℝ) with hNN
  have hs0 : 0 < Real.sqrt NN := Real.sqrt_pos.2 hNR
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff₀ hs0 (by positivity)]
  have hden : (j.factorial : ℝ) * l.factorial ≤
      Real.exp 1 ^ 2 * (Real.sqrt j * Real.sqrt l) * ((j : ℝ) ^ j * (l : ℝ) ^ l) /
        Real.exp 1 ^ (j + l) := by
    refine (mul_le_mul sj sl hfl.le (by positivity)).trans (le_of_eq ?_)
    rw [div_pow, div_pow, pow_add]; field_simp
  have hnum : Real.sqrt (2 * π * NN) * NN ^ (j + l) / Real.exp 1 ^ (j + l) ≤
      ((j + l).factorial : ℝ) := by
    refine le_trans (le_of_eq ?_) sN
    rw [div_pow]; ring
  have hs2 : Real.sqrt (2 * π * NN) = Real.sqrt (2 * π) * Real.sqrt NN :=
    Real.sqrt_mul (by positivity) _
  have hcore : cB * (Real.exp 1 ^ 2 * (Real.sqrt j * Real.sqrt l)) ≤ Real.sqrt (2 * π) * NN := by
    unfold cB
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hsq
      (by positivity : 0 ≤ 2 * Real.sqrt (2 * π) * Real.exp 1 ^ 2)
    nlinarith
  calc cB * Ex * ((j.factorial : ℝ) * l.factorial)
      ≤ cB * Ex * (Real.exp 1 ^ 2 * (Real.sqrt j * Real.sqrt l) * ((j : ℝ) ^ j * (l : ℝ) ^ l) /
        Real.exp 1 ^ (j + l)) := by have := cB_pos; gcongr
    _ = (cB * (Real.exp 1 ^ 2 * (Real.sqrt j * Real.sqrt l))) *
        (Ex * ((j : ℝ) ^ j * (l : ℝ) ^ l)) / Real.exp 1 ^ (j + l) := by ring
    _ ≤ (Real.sqrt (2 * π) * NN) * (NN ^ (j + l) * (d ^ j * (1 - d) ^ l)) /
        Real.exp 1 ^ (j + l) := by gcongr
    _ = (Real.sqrt (2 * π * NN) * NN ^ (j + l) / Real.exp 1 ^ (j + l)) *
        (d ^ j * (1 - d) ^ l) * Real.sqrt NN := by
        rw [hs2]
        have : NN = Real.sqrt NN * Real.sqrt NN := (Real.mul_self_sqrt hNR.le).symm
        conv_lhs => rw [show Real.sqrt (2 * π) * NN = Real.sqrt (2 * π) *
          (Real.sqrt NN * Real.sqrt NN) by rw [← this]]
        ring
    _ ≤ ((j + l).factorial : ℝ) * (d ^ j * (1 - d) ^ l) * Real.sqrt NN := by gcongr
    _ = ((j + l).factorial : ℝ) * d ^ j * (1 - d) ^ l * Real.sqrt NN := by ring

/-! ### Poisson-binomial laws as polynomial coefficients -/

open Polynomial in
/-- Generating polynomial of the number of successes. -/
noncomputable def pbPoly {ι : Type*} (s : Finset ι) (q : ι → ℝ) : Polynomial ℝ :=
  ∏ i ∈ s, (C (1 - q i) + C (q i) * X)

open Polynomial in
/-- Number of errors as a coefficient. -/
theorem sum_errors_eq_coeff {n : ℕ} (q : Fin n → ℝ) (x : Word n) (k : ℕ) :
    ∑ y : Word n, (if hammingDist x y = k then ∏ i, (if x i = y i then 1 - q i else q i) else 0) =
      (pbPoly univ q).coeff k := by
  have h1 : pbPoly univ q = ∏ i : Fin n, ∑ b : Bool,
      (C (if x i = b then 1 - q i else q i) * X ^ (if x i = b then 0 else 1) : Polynomial ℝ) := by
    unfold pbPoly
    refine prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    cases x i <;> simp [add_comm]
  rw [h1, prod_univ_sum, Fintype.piFinset_univ, finsetSum_coeff]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← map_prod]
  have h2 : ∑ i, (if x i = y i then 0 else 1) = hammingDist x y := by
    simp [hammingDist, card_filter, ite_not]
  rw [h2, coeff_C_mul, coeff_X_pow]
  by_cases h : hammingDist x y = k
  · simp [h]
  · simp [h, Ne.symm h]

open Polynomial in
lemma pb_const_coeff {ι : Type*} (s : Finset ι) {q : ι → ℝ} {d : ℝ} (h : ∀ i ∈ s, q i = d)
    (j : ℕ) : (pbPoly s q).coeff j = (s.card.choose j : ℝ) * d ^ j * (1 - d) ^ (s.card - j) := by
  have h1 : pbPoly s q = (C d * X + C (1 - d)) ^ s.card := by
    unfold pbPoly
    rw [← prod_const]
    refine prod_congr rfl fun i hi => ?_
    rw [h i hi, add_comm]
  rw [h1, add_pow, finsetSum_coeff]
  have : ∀ m ∈ range (s.card + 1),
      ((C d * X) ^ m * C (1 - d) ^ (s.card - m) * ((s.card.choose m : ℕ) : ℝ[X])).coeff j =
        if m = j then (s.card.choose j : ℝ) * d ^ j * (1 - d) ^ (s.card - j) else 0 := by
    intro m _
    rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast,
      show C (d ^ m) * X ^ m * C ((1 - d) ^ (s.card - m)) * C ((s.card.choose m : ℕ) : ℝ) =
        C (d ^ m * (1 - d) ^ (s.card - m) * ((s.card.choose m : ℕ) : ℝ)) * X ^ m by
        simp only [C_mul]; ring, coeff_C_mul, coeff_X_pow]
    by_cases hm : m = j
    · subst hm; simp; ring
    · simp [hm, Ne.symm hm]
  rw [sum_congr rfl this, sum_ite_eq']
  split_ifs with hj
  · rfl
  · have : s.card < j := by simpa [Nat.lt_succ_iff] using hj
    rw [Nat.choose_eq_zero_of_lt this]; simp

lemma pb_coeff_nonneg {ι : Type*} (s : Finset ι) {q : ι → ℝ} (h0 : ∀ i, 0 ≤ q i)
    (h1 : ∀ i, q i ≤ 1) (j : ℕ) : 0 ≤ (pbPoly s q).coeff j := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    simp only [pbPoly, prod_empty, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | insert a s ha ih =>
    have e : pbPoly (insert a s) q =
        (Polynomial.C (1 - q a) + Polynomial.C (q a) * Polynomial.X) * pbPoly s q := by
      unfold pbPoly; rw [prod_insert ha]
    rw [e, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
      Polynomial.coeff_C_mul]
    refine add_nonneg (mul_nonneg (by linarith [h1 a]) (ih _)) (mul_nonneg (h0 a) ?_)
    rcases j with _ | j
    · simp
    · rw [Polynomial.coeff_X_mul]; exact ih _

/-- Mean and second moment of a centred additive functional of independent bits. -/
lemma centred_moments : ∀ {n : ℕ} (w c : Fin n → Bool → ℝ), (∀ i, ∑ b, w i b = 1) →
    (∀ i, ∑ b, w i b * c i b = 0) →
    ∑ y : Word n, (∏ i, w i (y i)) = 1 ∧
    ∑ y : Word n, (∏ i, w i (y i)) * (∑ i, c i (y i)) = 0 ∧
    ∑ y : Word n, (∏ i, w i (y i)) * (∑ i, c i (y i)) ^ 2 = ∑ i, ∑ b, w i b * c i b ^ 2
  | 0, w, c, _, _ => by simp
  | n + 1, w, c, hw, hc => by
      obtain ⟨i1, i2, i3⟩ := centred_moments (fun i => w i.succ) (fun i => c i.succ)
        (fun i => hw _) (fun i => hc _)
      refine ⟨?_, ?_, ?_⟩
      · rw [sum_word_succ]
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_sum]
        rw [i1]; simpa using hw 0
      · rw [sum_word_succ]
        simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        have : ∀ b, ∑ y : Word n, w 0 b * (∏ i, w i.succ (y i)) * (c 0 b + ∑ i, c i.succ (y i)) =
            w 0 b * c 0 b := by
          intro b
          have e : ∀ y : Word n, w 0 b * (∏ i, w i.succ (y i)) * (c 0 b + ∑ i, c i.succ (y i)) =
            w 0 b * c 0 b * (∏ i, w i.succ (y i)) +
              w 0 b * ((∏ i, w i.succ (y i)) * ∑ i, c i.succ (y i)) := fun y => by ring
          simp_rw [e, sum_add_distrib, ← mul_sum]
          rw [i1, i2]; ring
        simp_rw [this]
        exact hc 0
      · rw [sum_word_succ, Fin.sum_univ_succ]
        simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        have : ∀ b, ∑ y : Word n, w 0 b * (∏ i, w i.succ (y i)) *
            (c 0 b + ∑ i, c i.succ (y i)) ^ 2 =
            w 0 b * c 0 b ^ 2 + w 0 b * ∑ i : Fin n, ∑ b, w i.succ b * c i.succ b ^ 2 := by
          intro b
          have e : ∀ y : Word n, w 0 b * (∏ i, w i.succ (y i)) *
              (c 0 b + ∑ i, c i.succ (y i)) ^ 2 =
            w 0 b * c 0 b ^ 2 * (∏ i, w i.succ (y i)) +
            2 * w 0 b * c 0 b * ((∏ i, w i.succ (y i)) * ∑ i, c i.succ (y i)) +
              w 0 b * ((∏ i, w i.succ (y i)) * (∑ i, c i.succ (y i)) ^ 2) := fun y => by ring
          simp_rw [e, sum_add_distrib, ← mul_sum]
          rw [i1, i2, i3]; ring
        simp_rw [this, sum_add_distrib, ← sum_mul]
        rw [hw 0, one_mul]

/-- Chebyshev for the number of errors: at least `3/4` of the mass lies within `√n` of the mean. -/
lemma pb_chebyshev {n : ℕ} (hn : 0 < n) {q : Fin n → ℝ} (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) :
    3 / 4 ≤ ∑ j ∈ (range (n + 1)).filter (fun j : ℕ => |(j : ℝ) - ∑ i, q i| ≤ Real.sqrt n),
      (pbPoly univ q).coeff j := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let x : Word n := fun _ => false
  let w : Fin n → Bool → ℝ := fun i b => if x i = b then 1 - q i else q i
  let c : Fin n → Bool → ℝ := fun i b => (if x i = b then 0 else 1) - q i
  obtain ⟨m1, -, m3⟩ := centred_moments w c (fun i => by simp [w, x]) (fun i => by
    simp [w, c, x]; ring)
  have hw0 : ∀ y : Word n, 0 ≤ ∏ i, w i (y i) := fun y => prod_nonneg fun i _ => by
    simp only [w]; split_ifs <;> linarith [h0 i, h1 i]
  have hcs : ∀ y : Word n, ∑ i, c i (y i) = (hammingDist x y : ℝ) - ∑ i, q i := by
    intro y
    simp only [c, sum_sub_distrib]
    congr 1
    simp [hammingDist, card_filter, ite_not]
  have hvar : ∑ i, ∑ b, w i b * c i b ^ 2 ≤ n / 4 := by
    calc ∑ i, ∑ b, w i b * c i b ^ 2 ≤ ∑ _i : Fin n, (1 / 4 : ℝ) := by
          refine sum_le_sum fun i _ => ?_
          simp only [w, c, x, Fintype.sum_bool]
          simp
          nlinarith [sq_nonneg (q i - 1 / 2)]
      _ = n / 4 := by simp; ring
  -- rewrite the coefficient sum as a word sum
  have hS : ∑ j ∈ (range (n + 1)).filter (fun j : ℕ => |(j : ℝ) - ∑ i, q i| ≤ Real.sqrt n),
      (pbPoly univ q).coeff j =
      ∑ y : Word n, if |(hammingDist x y : ℝ) - ∑ i, q i| ≤ Real.sqrt n then ∏ i, w i (y i)
        else 0 := by
    simp_rw [← sum_errors_eq_coeff q x]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_ite_eq]
    simp only [mem_filter, mem_range, Nat.lt_succ_iff, hammingDist_le n x y, true_and]
    rfl
  rw [hS]
  have hpt : ∀ y : Word n, (∏ i, w i (y i)) - (∏ i, w i (y i)) * (∑ i, c i (y i)) ^ 2 / n ≤
      if |(hammingDist x y : ℝ) - ∑ i, q i| ≤ Real.sqrt n then ∏ i, w i (y i) else 0 := by
    intro y
    rw [hcs]
    split_ifs with h
    · have := mul_nonneg (hw0 y) (sq_nonneg ((hammingDist x y : ℝ) - ∑ i, q i))
      have := div_nonneg this hnR.le
      linarith
    · push Not at h
      have h2 : (n : ℝ) ≤ ((hammingDist x y : ℝ) - ∑ i, q i) ^ 2 := by
        rw [← sq_abs, ← Real.sq_sqrt hnR.le]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h.le 2
      have : ∏ i, w i (y i) ≤ (∏ i, w i (y i)) * ((hammingDist x y : ℝ) - ∑ i, q i) ^ 2 / n := by
        rw [le_div_iff₀ hnR]
        exact mul_le_mul_of_nonneg_left h2 (hw0 y)
      linarith
  refine le_trans ?_ (sum_le_sum fun y _ => hpt y)
  rw [sum_sub_distrib, m1, ← sum_div, m3]
  have : (∑ i, ∑ b, w i b * c i b ^ 2) / n ≤ 1 / 4 := by
    rw [div_le_iff₀ hnR]; linarith
  linarith

/-- **Poisson-binomial lower bound.** If the errors on the index set `I` have probability `d` and
the residual target stays in the bulk of `Bin(|I|, d)`, the atom at `k` is at least of order
`n^{-1/2} e^{-B}`. -/
theorem pb_lower {n : ℕ} (hn : 0 < n) {q : Fin n → ℝ} (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (I : Finset (Fin n)) (hI : ∀ i ∈ I, q i = d)
    (k : ℕ) (B : ℝ)
    (H : ∀ w : ℕ, |(w : ℝ) - (∑ i, q i - I.card * d)| ≤ Real.sqrt n →
      w + 1 ≤ k ∧ k + 1 ≤ w + I.card ∧
        ((k : ℝ) - w - I.card * d) ^ 2 / (I.card * d * (1 - d)) ≤ B) :
    3 / 4 * (cB / Real.sqrt n * Real.exp (-B)) ≤ (pbPoly univ q).coeff k := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let q' : Fin n → ℝ := fun i => if i ∈ I then 0 else q i
  have hq0 : ∀ i, 0 ≤ q' i := fun i => by simp only [q']; split_ifs <;> simp [h0]
  have hq1 : ∀ i, q' i ≤ 1 := fun i => by simp only [q']; split_ifs <;> simp [h1]
  have hsum : ∑ i, q' i = ∑ i, q i - I.card * d := by
    have a : ∑ i, q i = ∑ i ∈ I, q i + ∑ i ∈ Iᶜ, q i := (sum_add_sum_compl I q).symm
    have b : ∑ i, q' i = ∑ i ∈ I, q' i + ∑ i ∈ Iᶜ, q' i := (sum_add_sum_compl I q').symm
    have c : ∑ i ∈ I, q' i = 0 := sum_eq_zero fun i hi => by simp [q', hi]
    have e : ∑ i ∈ Iᶜ, q' i = ∑ i ∈ Iᶜ, q i := sum_congr rfl fun i hi => by
      simp [q', mem_compl.1 hi]
    have f : ∑ i ∈ I, q i = I.card * d := by
      rw [sum_congr rfl hI, sum_const, nsmul_eq_mul]
    rw [b, c, e, a, f]; ring
  have hpoly : pbPoly univ q = pbPoly I q * pbPoly univ q' := by
    have a : pbPoly univ q' = pbPoly Iᶜ q := by
      unfold pbPoly
      rw [← prod_mul_prod_compl I]
      have c : ∏ i ∈ I, (Polynomial.C (1 - q' i) + Polynomial.C (q' i) * Polynomial.X) = 1 :=
        prod_eq_one fun i hi => by simp [q', hi]
      rw [c, one_mul]
      refine prod_congr rfl fun i hi => ?_
      simp [q', mem_compl.1 hi]
    rw [a]; unfold pbPoly; rw [prod_mul_prod_compl]
  have hcheb := pb_chebyshev hn hq0 hq1
  rw [hsum] at hcheb
  set J := (range (n + 1)).filter
    (fun j : ℕ => |(j : ℝ) - (∑ i, q i - I.card * d)| ≤ Real.sqrt n) with hJ
  have hE0 : 0 ≤ cB / Real.sqrt n * Real.exp (-B) :=
    mul_nonneg (div_nonneg cB_pos.le (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  have hterm : ∀ w ∈ J, cB / Real.sqrt n * Real.exp (-B) * (pbPoly univ q').coeff w ≤
      (pbPoly I q).coeff (k - w) * (pbPoly univ q').coeff w := by
    intro w hw
    obtain ⟨a1, a2, a3⟩ := H w (mem_filter.1 hw).2
    refine mul_le_mul_of_nonneg_right ?_ (pb_coeff_nonneg _ hq0 hq1 _)
    rw [pb_const_coeff I hI]
    have hb := binom_lower (N := I.card) (j := k - w) (by omega) (by omega) hd0 hd1
    refine le_trans ?_ hb
    have hc : ((k - w : ℕ) : ℝ) = (k : ℝ) - w := by rw [Nat.cast_sub (by omega)]
    rw [hc]
    have hN0 : (0 : ℝ) < I.card := by
      have : 0 < I.card := by omega
      exact_mod_cast this
    have hNn : (I.card : ℝ) ≤ n := by
      have := card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have := cB_pos
    have hs : 0 < Real.sqrt I.card := Real.sqrt_pos.2 hN0
    gcongr
  calc 3 / 4 * (cB / Real.sqrt n * Real.exp (-B))
      ≤ (∑ w ∈ J, (pbPoly univ q').coeff w) * (cB / Real.sqrt n * Real.exp (-B)) :=
        mul_le_mul_of_nonneg_right hcheb hE0
    _ = ∑ w ∈ J, cB / Real.sqrt n * Real.exp (-B) * (pbPoly univ q').coeff w := by
        rw [sum_mul]; exact sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ w ∈ J, (pbPoly I q).coeff (k - w) * (pbPoly univ q').coeff w := sum_le_sum hterm
    _ ≤ ∑ w ∈ range (k + 1), (pbPoly I q).coeff (k - w) * (pbPoly univ q').coeff w := by
        refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ =>
          mul_nonneg (pb_coeff_nonneg _ h0 h1 _) (pb_coeff_nonneg _ hq0 hq1 _)
        have := (H w (mem_filter.1 hw).2).1
        exact mem_range.2 (by omega)
    _ = (pbPoly univ q).coeff k := by
        rw [hpoly, Polynomial.coeff_mul,
          Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        rw [← sum_range_reflect]
        refine sum_congr rfl fun w hw => ?_
        have := mem_range.1 hw
        simp only [Nat.succ_sub_one]
        congr 2 <;> omega

end InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion
