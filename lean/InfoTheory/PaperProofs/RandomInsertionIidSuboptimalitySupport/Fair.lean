import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Local

/-! # Fair outputs: for a fixed mask, inputs and inserted bits correspond to outputs. -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

/-- Sum of a function of lists over all bit lists of length `L`. -/
def sumLen (L : ℕ) (F : List Bool → ℝ) : ℝ := ∑ y : Fin L → Bool, F (List.ofFn y)

theorem sumLen_zero (F : List Bool → ℝ) : sumLen 0 F = F [] := by
  simp [sumLen]

theorem sumLen_succ (L : ℕ) (F : List Bool → ℝ) :
    sumLen (L + 1) F = ∑ b, sumLen L (fun y => F (b :: y)) := by
  unfold sumLen
  rw [sum_cons]
  simp [List.ofFn_succ]

theorem sumLen_add (u v : ℕ) (F : List Bool → ℝ) :
    sumLen (u + v) F = sumLen u (fun w => sumLen v (fun y => F (w ++ y))) := by
  induction u generalizing F with
  | zero => simp [sumLen_zero]
  | succ u ih =>
    rw [show u + 1 + v = (u + v) + 1 by omega, sumLen_succ, sumLen_succ]
    exact sum_congr rfl fun b _ => ih _

theorem sumLen_const (L : ℕ) (c : ℝ) : sumLen L (fun _ => c) = 2 ^ L * c := by
  simp [sumLen]

/-- The output length for a mask. -/
def maskLen {n : ℕ} (a : Fin n → Bool) : ℕ := ∑ i, if a i then 1 else 2

theorem maskLen_cons {n : ℕ} (a₀ : Bool) (a : Fin n → Bool) :
    maskLen (Fin.cons a₀ a : Fin (n + 1) → Bool) = maskLen a + (if a₀ then 1 else 2) := by
  simp [maskLen, Fin.sum_univ_succ, add_comm]

theorem length_out_mask {n : ℕ} (x : Fin n → Bool) (h : Fin n → Option Bool) :
    (out x h).length = maskLen (mask h) := by
  rw [length_out]; unfold maskLen mask
  refine sum_congr rfl fun i _ => ?_
  cases h i <;> simp [ell]

/-- For a fixed mask, `(x, inserted bits) ↦ output` is a bijection onto all lists of the
right length. -/
theorem sum_mask_out {n : ℕ} (a : Fin n → Bool) (F : List Bool → ℝ) :
    ∑ x : Fin n → Bool, ∑ h : Fin n → Option Bool,
      (if mask h = a then F (out x h) else 0) = sumLen (maskLen a) F := by
  induction n generalizing F with
  | zero =>
    have : maskLen a = 0 := by simp [maskLen]
    rw [this, sumLen_zero]
    simp [out_zero, Subsingleton.elim (mask _) a]
  | succ n ih =>
    rw [← Fin.cons_self_tail a, maskLen_cons, sum_cons]
    simp_rw [sum_cons (F := fun h : Fin (n + 1) → Option Bool => if mask h = _ then _ else _),
      mask_cons, out_cons, Fin.cons_inj]
    cases ha : a 0
    · -- an insertion: `s = some z`
      rw [show maskLen (Fin.tail a) + (if false = true then 1 else 2) =
        maskLen (Fin.tail a) + 1 + 1 by simp, sumLen_succ]
      refine sum_congr rfl fun b _ => ?_
      rw [sumLen_succ, sum_comm, Fintype.sum_option]
      simp only [Option.isNone_none, Option.isNone_some, Bool.true_eq_false, false_and,
        ite_false, sum_const_zero, zero_add, Option.toList_some, List.singleton_append, true_and]
      refine sum_congr rfl fun z _ => ?_
      exact ih (Fin.tail a) (fun y => F (b :: z :: y))
    · rw [show maskLen (Fin.tail a) + (if true = true then 1 else 2) =
        maskLen (Fin.tail a) + 1 by simp, sumLen_succ]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm, Fintype.sum_option]
      simp only [Option.isNone_none, Option.isNone_some, Bool.false_eq_true, false_and,
        ite_false, sum_const_zero, add_zero, Option.toList_none, List.nil_append, true_and]
      exact ih (Fin.tail a) (fun y => F (b :: y))

/-- The prior weight of every history with mask `a`. -/
def maskHW (p : ℝ) {n : ℕ} (a : Fin n → Bool) : ℝ := ∏ i, if a i then 1 - p else p / 2

theorem hw_eq_maskHW (p : ℝ) {n : ℕ} (h : Fin n → Option Bool) : hw p h = maskHW p (mask h) := by
  unfold hw maskHW mask
  refine prod_congr rfl fun i _ => ?_
  cases h i <;> simp [sw]

theorem sumLen_indicator (L : ℕ) (y : List Bool) :
    sumLen L (fun y' => if y' = y then 1 else 0) = if y.length = L then 1 else 0 := by
  induction L generalizing y with
  | zero => cases y <;> simp [sumLen_zero]
  | succ L ih =>
    rw [sumLen_succ]
    cases y with
    | nil => simp [sumLen]
    | cons c y =>
      simp only [List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff]
      rw [Fintype.sum_bool]
      cases c
      · simp only [Bool.true_eq_false, false_and, if_false, true_and]
        rw [show sumLen L (fun _ => (0 : ℝ)) = 0 by simp [sumLen], zero_add]
        exact ih y
      · simp only [true_and, Bool.false_eq_true, false_and, if_false]
        rw [show sumLen L (fun _ => (0 : ℝ)) = 0 by simp [sumLen], add_zero]
        exact ih y

/-- The number of histories with a given mask, times `2^n`. -/
theorem card_mask (n : ℕ) (a : Fin n → Bool) :
    (2 : ℝ) ^ n * ∑ h : Fin n → Option Bool, (if mask h = a then (1 : ℝ) else 0) =
      2 ^ maskLen a := by
  have := sum_mask_out a (fun _ => (1 : ℝ))
  rw [sumLen_const, mul_one] at this
  rw [← this, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; ring

/-- Grouping by mask. -/
theorem sum_by_mask {n : ℕ} (Φ : (Fin n → Bool) → (Fin n → Option Bool) → ℝ) :
    ∑ x, ∑ h, Φ x h = ∑ a : Fin n → Bool, ∑ x, ∑ h, (if mask h = a then Φ x h else 0) := by
  calc ∑ x, ∑ h, Φ x h
      = ∑ x, ∑ h, ∑ a : Fin n → Bool, (if mask h = a then Φ x h else 0) := by simp
    _ = ∑ x, ∑ a : Fin n → Bool, ∑ h, (if mask h = a then Φ x h else 0) :=
        sum_congr rfl fun x _ => sum_comm
    _ = _ := sum_comm

/-- Output law of fair input: `Q_Y(y) = P_S(|y|) 2^{-|y|}`. -/
theorem fair_output (p : ℝ) {n : ℕ} (x₀ : Fin n → Bool) (y : List Bool) :
    ∑ x : Fin n → Bool, ∑ h : Fin n → Option Bool,
      (if out x h = y then (2 : ℝ)⁻¹ ^ n * hw p h else 0) =
      (∑ h : Fin n → Option Bool, if (out x₀ h).length = y.length then hw p h else 0) *
        (2 : ℝ)⁻¹ ^ y.length := by
  rw [sum_by_mask]
  have lhs : ∀ a : Fin n → Bool, (∑ x : Fin n → Bool, ∑ h : Fin n → Option Bool,
      (if mask h = a then (if out x h = y then (2 : ℝ)⁻¹ ^ n * hw p h else 0) else 0)) =
      (2 : ℝ)⁻¹ ^ n * maskHW p a * (if y.length = maskLen a then 1 else 0) := by
    intro a
    rw [← sumLen_indicator, ← sum_mask_out, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    by_cases hm : mask h = a
    · rw [if_pos hm, if_pos hm, hw_eq_maskHW, hm]; split_ifs <;> ring
    · rw [if_neg hm, if_neg hm, mul_zero]
  simp_rw [lhs]
  rw [show (∑ h : Fin n → Option Bool, if (out x₀ h).length = y.length then hw p h else 0) =
    ∑ a : Fin n → Bool, ∑ h : Fin n → Option Bool,
      (if mask h = a then (if (out x₀ h).length = y.length then hw p h else 0) else 0) by
    rw [sum_comm]; refine sum_congr rfl fun h _ => ?_; rw [sum_ite_eq]; simp]
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have : ∑ h : Fin n → Option Bool,
      (if mask h = a then (if (out x₀ h).length = y.length then hw p h else 0) else 0) =
      maskHW p a * (if maskLen a = y.length then 1 else 0) *
        ∑ h : Fin n → Option Bool, (if mask h = a then (1 : ℝ) else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    by_cases hm : mask h = a
    · rw [if_pos hm, if_pos hm, length_out_mask, hm, hw_eq_maskHW, hm]; split_ifs <;> ring
    · rw [if_neg hm, if_neg hm, mul_zero]
  rw [this]
  have hc := card_mask n a
  by_cases hl : y.length = maskLen a
  · rw [if_pos hl, if_pos hl.symm, hl]
    have h2 : (2 : ℝ)⁻¹ ^ maskLen a * 2 ^ maskLen a = 1 := by
      rw [← mul_pow]; norm_num
    have h3 : (2 : ℝ)⁻¹ ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    have : ∑ h : Fin n → Option Bool, (if mask h = a then (1 : ℝ) else 0) =
        (2 : ℝ)⁻¹ ^ n * 2 ^ maskLen a := by
      rw [← hc, ← mul_assoc, h3, one_mul]
    rw [this]
    calc (2 : ℝ)⁻¹ ^ n * maskHW p a * 1
        = (2 : ℝ)⁻¹ ^ n * maskHW p a * ((2 : ℝ)⁻¹ ^ maskLen a * 2 ^ maskLen a) := by rw [h2]
      _ = _ := by ring
  · rw [if_neg hl, if_neg (Ne.symm hl)]; ring

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
