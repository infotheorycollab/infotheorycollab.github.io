import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Channel

/-! # Lemma 4, Step 3: Chernoff bound for the pair counts `C₁₂`, `C₂₁`. -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

variable {p : ℝ}

/-- A pair pattern on (inserted-bit target `b`, site `2i`, site `2i+1`). -/
abbrev PairPat := Bool → Option Bool → Option Bool → Prop

/-- Lengths `(1,2)` with inserted bit equal to the second input bit. -/
def pat12 : PairPat := fun b s0 s1 => s0 = none ∧ s1 = some b
/-- Lengths `(2,1)` with inserted bit equal to the second input bit. -/
def pat21 : PairPat := fun b s0 s1 => s0 = some b ∧ s1 = none

/-- Pattern `Q` holds on pair `i` (sites `2i`, `2i+1`). -/
def onPair (Q : PairPat) {m : ℕ} (x : Fin m → Bool) (h : Fin m → Option Bool) (i : ℕ) : Prop :=
  ∃ b s0 s1, (List.ofFn x)[2 * i + 1]? = some b ∧ (List.ofFn h)[2 * i]? = some s0 ∧
    (List.ofFn h)[2 * i + 1]? = some s1 ∧ Q b s0 s1

/-- Number of pairs `i < d` with pattern `Q`. -/
def cnt (Q : PairPat) (d : ℕ) {m : ℕ} (x : Fin m → Bool) (h : Fin m → Option Bool) : ℕ :=
  ((range d).filter (onPair Q x h)).card

theorem ofFn_cons2 {α : Type*} {m : ℕ} (a b : α) (f : Fin m → α) (t : ℕ) :
    (List.ofFn (Fin.cons a (Fin.cons b f) : Fin (m + 2) → α))[t + 2]? = (List.ofFn f)[t]? := by
  simp [List.ofFn_succ]

theorem onPair_cons_succ (Q : PairPat) {m : ℕ} (b0 b1 : Bool) (x : Fin m → Bool)
    (s0 s1 : Option Bool) (h : Fin m → Option Bool) (i : ℕ) :
    onPair Q (Fin.cons b0 (Fin.cons b1 x) : Fin (m + 2) → Bool)
        (Fin.cons s0 (Fin.cons s1 h) : Fin (m + 2) → Option Bool) (i + 1) ↔ onPair Q x h i := by
  unfold onPair
  rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by ring, show 2 * (i + 1) = 2 * i + 2 by ring,
    ofFn_cons2, ofFn_cons2, ofFn_cons2]

theorem onPair_cons_zero (Q : PairPat) {m : ℕ} (b0 b1 : Bool) (x : Fin m → Bool)
    (s0 s1 : Option Bool) (h : Fin m → Option Bool) :
    onPair Q (Fin.cons b0 (Fin.cons b1 x) : Fin (m + 2) → Bool)
        (Fin.cons s0 (Fin.cons s1 h) : Fin (m + 2) → Option Bool) 0 ↔ Q b1 s0 s1 := by
  unfold onPair
  simp [List.ofFn_succ]

theorem cnt_succ (Q : PairPat) (d : ℕ) {m : ℕ} (b0 b1 : Bool) (x : Fin m → Bool)
    (s0 s1 : Option Bool) (h : Fin m → Option Bool) :
    cnt Q (d + 1) (Fin.cons b0 (Fin.cons b1 x) : Fin (m + 2) → Bool)
        (Fin.cons s0 (Fin.cons s1 h) : Fin (m + 2) → Option Bool) =
      cnt Q d x h + (if Q b1 s0 s1 then 1 else 0) := by
  unfold cnt
  rw [card_filter, card_filter, sum_range_succ']
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp only [onPair_cons_succ]
  · simp only [onPair_cons_zero]

theorem sum_cons2 {α : Type*} [Fintype α] {n : ℕ} (F : (Fin (n + 2) → α) → ℝ) :
    ∑ f, F f = ∑ a, ∑ b, ∑ g : Fin n → α, F (Fin.cons a (Fin.cons b g)) := by
  rw [sum_cons]; exact sum_congr rfl fun a _ => sum_cons _

/-- `E[2^{-C}] = (1 - pq/4)^d` for a pattern of probability `pq/2`. -/
theorem exp_cnt (Q : PairPat)
    (hQ : ∑ b : Bool, ∑ s0 : Option Bool, ∑ s1 : Option Bool,
      (if Q b s0 s1 then (2 : ℝ)⁻¹ * sw p s0 * sw p s1 else 0) = p * (1 - p) / 2) :
    ∀ (d m : ℕ), 2 * d ≤ m →
      ∑ x : Fin m → Bool, ∑ h : Fin m → Option Bool,
        (2 : ℝ)⁻¹ ^ m * hw p h * (2 : ℝ)⁻¹ ^ cnt Q d x h = (1 - p * (1 - p) / 4) ^ d := by
  intro d
  induction d with
  | zero =>
    intro m _
    simp only [cnt, range_zero, filter_empty, card_empty, pow_zero, mul_one]
    rw [sum_comm]; simp_rw [← sum_mul, ← mul_sum]
    simp [sum_hw, sum_const, card_univ, Fintype.card_fun]
  | succ d ih =>
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    have ih' := ih m' (by omega)
    set X := 1 - p * (1 - p) / 4
    set c : Bool → Option Bool → Option Bool → ℝ := fun b1 s0 s1 =>
      (2 : ℝ)⁻¹ ^ 2 * sw p s0 * sw p s1 * (2 : ℝ)⁻¹ ^ (if Q b1 s0 s1 then 1 else 0)
    set G : (Fin m' → Bool) → ℝ := fun x' =>
      ∑ h' : Fin m' → Option Bool, (2 : ℝ)⁻¹ ^ m' * hw p h' * (2 : ℝ)⁻¹ ^ cnt Q d x' h'
    have ih'' : ∑ x', G x' = X ^ d := ih'
    have hx : ∀ (b0 b1 : Bool) (x' : Fin m' → Bool),
        (∑ h : Fin (m' + 2) → Option Bool, (2 : ℝ)⁻¹ ^ (m' + 2) * hw p h *
          (2 : ℝ)⁻¹ ^ cnt Q (d + 1) (Fin.cons b0 (Fin.cons b1 x') : Fin (m' + 2) → Bool) h) =
        ∑ s0 : Option Bool, ∑ s1 : Option Bool, c b1 s0 s1 * G x' := by
      intro b0 b1 x'
      rw [sum_cons2]
      refine sum_congr rfl fun s0 _ => sum_congr rfl fun s1 _ => ?_
      simp only [G, mul_sum]
      refine sum_congr rfl fun h' _ => ?_
      rw [cnt_succ, hw_cons, hw_cons, pow_add, pow_add]
      simp only [c]; ring
    rw [sum_cons2]
    simp_rw [hx]
    have hy : ∀ b1 : Bool, ∑ x' : Fin m' → Bool, ∑ s0 : Option Bool, ∑ s1 : Option Bool,
        c b1 s0 s1 * G x' = (∑ s0 : Option Bool, ∑ s1 : Option Bool, c b1 s0 s1) * X ^ d := by
      intro b1
      rw [← ih'', sum_mul, sum_comm]
      refine sum_congr rfl fun s0 _ => ?_
      rw [sum_mul, sum_comm]
      refine sum_congr rfl fun s1 _ => ?_
      rw [mul_sum]
    simp_rw [hy]
    have hsw : ∑ s0 : Option Bool, ∑ s1 : Option Bool, sw p s0 * sw p s1 = 1 := by
      simp_rw [← mul_sum, sum_sw, mul_one, sum_sw]
    have hc' : ∀ b1 : Bool, ∑ s0 : Option Bool, ∑ s1 : Option Bool, c b1 s0 s1 =
        (4 : ℝ)⁻¹ * (∑ s0 : Option Bool, ∑ s1 : Option Bool, sw p s0 * sw p s1) -
        (4 : ℝ)⁻¹ * ∑ s0 : Option Bool, ∑ s1 : Option Bool,
          (if Q b1 s0 s1 then (2 : ℝ)⁻¹ * sw p s0 * sw p s1 else 0) := by
      intro b1
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun s0 _ => ?_
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun s1 _ => ?_
      simp only [c]; split_ifs <;> ring
    have hA : ∑ _b0 : Bool, ∑ b1 : Bool, ∑ s0 : Option Bool, ∑ s1 : Option Bool, c b1 s0 s1 = X := by
      simp_rw [hc', hsw]
      rw [Fintype.sum_bool] at hQ
      simp only [Fintype.sum_bool, X]
      linarith
    have e : ∑ b0 : Bool, ∑ b1 : Bool, (∑ s0 : Option Bool, ∑ s1 : Option Bool, c b1 s0 s1) * X ^ d =
        (∑ _b0 : Bool, ∑ b1 : Bool, ∑ s0 : Option Bool, ∑ s1 : Option Bool, c b1 s0 s1) * X ^ d := by
      rw [sum_mul]; exact sum_congr rfl fun _ _ => (sum_mul _ _ _).symm
    rw [e, hA, pow_succ, mul_comm]

theorem sum_pat12 :
    ∑ b : Bool, ∑ s0 : Option Bool, ∑ s1 : Option Bool,
      (if pat12 b s0 s1 then (2 : ℝ)⁻¹ * sw p s0 * sw p s1 else 0) = p * (1 - p) / 2 := by
  simp [pat12, Fintype.sum_option, Fintype.sum_bool, sw]; ring

theorem sum_pat21 :
    ∑ b : Bool, ∑ s0 : Option Bool, ∑ s1 : Option Bool,
      (if pat21 b s0 s1 then (2 : ℝ)⁻¹ * sw p s0 * sw p s1 else 0) = p * (1 - p) / 2 := by
  simp [pat21, Fintype.sum_option, Fintype.sum_bool, sw]; ring

/-- The Chernoff step: `P(C < dρ/2) ≤ e^{-dρ/8}` with `ρ = pq/2`. -/
theorem chernoff (hp : 0 < p) (hp1 : p < 1) (Q : PairPat)
    (hQ : ∑ b : Bool, ∑ s0 : Option Bool, ∑ s1 : Option Bool,
      (if Q b s0 s1 then (2 : ℝ)⁻¹ * sw p s0 * sw p s1 else 0) = p * (1 - p) / 2)
    {d m : ℕ} (hdm : 2 * d ≤ m) :
    ∑ x : Fin m → Bool, ∑ h : Fin m → Option Bool,
      (if (cnt Q d x h : ℝ) < d * (p * (1 - p) / 2) / 2 then (2 : ℝ)⁻¹ ^ m * hw p h else 0) ≤
      Real.exp (-(d * (p * (1 - p) / 2) / 8)) := by
  set T : ℝ := d * (p * (1 - p) / 2) / 2
  have hw0 := hw_nonneg (n := m) hp hp1
  have step : ∀ (x : Fin m → Bool) (h : Fin m → Option Bool), (if (cnt Q d x h : ℝ) < T then (2 : ℝ)⁻¹ ^ m * hw p h else 0) ≤
      Real.exp (T * Real.log 2) * ((2 : ℝ)⁻¹ ^ m * hw p h * (2 : ℝ)⁻¹ ^ cnt Q d x h) := by
    intro x h
    have hpos : 0 ≤ (2 : ℝ)⁻¹ ^ m * hw p h := mul_nonneg (by positivity) (hw0 h)
    split_ifs with hc
    · have : 1 ≤ Real.exp (T * Real.log 2) * (2 : ℝ)⁻¹ ^ cnt Q d x h := by
        rw [inv_pow, ← Real.exp_log (show (0 : ℝ) < 2 ^ cnt Q d x h by positivity),
          Real.log_pow, ← Real.exp_neg, ← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [Real.log_pos one_lt_two])
      nlinarith
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hpos (by positivity))
  refine (sum_le_sum fun x _ => sum_le_sum fun h _ => step x h).trans ?_
  simp_rw [← mul_sum]
  rw [exp_cnt Q hQ d m hdm]
  have hx : 0 ≤ p * (1 - p) / 4 := by nlinarith
  have hx1 : p * (1 - p) / 4 ≤ 1 := by nlinarith
  have hpow : (1 - p * (1 - p) / 4) ^ d ≤ Real.exp (-(p * (1 - p) / 4)) ^ d :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(p * (1 - p) / 4))]) d
  rw [← Real.exp_nat_mul] at hpow
  calc Real.exp (T * Real.log 2) * (1 - p * (1 - p) / 4) ^ d
      ≤ Real.exp (T * Real.log 2) * Real.exp (d * -(p * (1 - p) / 4)) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (T * Real.log 2 + d * -(p * (1 - p) / 4)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(d * (p * (1 - p) / 2) / 8)) := by
        apply Real.exp_le_exp.2
        have hl := Real.log_two_lt_d9
        have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have : 0 ≤ (d : ℝ) * (p * (1 - p)) := mul_nonneg hd (by nlinarith)
        simp only [T]
        nlinarith

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
