import Mathlib
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.Core

open scoped BigOperators

namespace InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds

/-! ### Section 3.1 & Appendix A: Nine-Rule Four-Message Cancellation Mixture (Lemma 5) -/

/-- Disagreement mask `b(w) ∈ Fin 8` for `w : Fin 4 → Bool`:
    bit `ℓ - 1` is `1` iff `w ℓ ≠ w 0` (`ℓ ∈ {1, 2, 3}`). -/
def disagreeMask (w : Fin 4 → Bool) : Fin 8 :=
  ⟨(if w 1 ≠ w 0 then 1 else 0) +
   (if w 2 ≠ w 0 then 2 else 0) +
   (if w 3 ≠ w 0 then 4 else 0), by split_ifs <;> omega⟩

/-- Sign pattern `o^{(r)} ∈ Fin 8` for each of the 9 rules (Table II). -/
def ruleOpp : Fin 9 → Fin 8
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 3
  | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 1
  | ⟨8, _⟩ => 0

/-- Target sign `s_ℓ^{(r)} ∈ {-1, 1}` for copy `ℓ ∈ Fin 4` of rule `r ∈ Fin 9`. -/
def ruleSign (r : Fin 9) (ℓ : Fin 4) : ℤ :=
  match ℓ with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => if ((ruleOpp r).val &&& 1) ≠ 0 then -1 else 1
  | ⟨2, _⟩ => if ((ruleOpp r).val &&& 2) ≠ 0 then -1 else 1
  | ⟨3, _⟩ => if ((ruleOpp r).val &&& 4) ≠ 0 then -1 else 1

/-- Integer flip-probability numerators `p_b^{(r)} ∈ {0, ..., 100}` (Table II). -/
def ruleP : Fin 9 → Fin 8 → ℤ
  | ⟨0, _⟩ => ![0, 0, 92, 97, 0, 0, 0, 0]
  | ⟨1, _⟩ => ![0, 78, 0, 0, 0, 17, 0, 94]
  | ⟨2, _⟩ => ![0, 79, 0, 0, 0, 16, 0, 94]
  | ⟨3, _⟩ => ![0, 79, 0, 0, 0, 17, 0, 93]
  | ⟨4, _⟩ => ![0, 81, 81, 27, 0, 0, 0, 0]
  | ⟨5, _⟩ => ![0, 82, 0, 0, 0, 7, 100, 0]
  | ⟨6, _⟩ => ![0, 100, 0, 0, 0, 12, 77, 0]
  | ⟨7, _⟩ => ![19, 70, 0, 0, 0, 0, 100, 0]
  | ⟨8, _⟩ => ![0, 0, 0, 0, 0, 0, 0, 0]

/-- Exact integer mixture weight numerators `N_r` (Table II). -/
def ruleNum : Fin 9 → ℤ
  | ⟨0, _⟩ => 81847019120341016872493044084640396812500
  | ⟨1, _⟩ => 9309262646949746282574366179914150491000
  | ⟨2, _⟩ => 8518998059816342654320711769954433600000
  | ⟨3, _⟩ => 50812456080414539050551141641073830304000
  | ⟨4, _⟩ => 2745317001254773567972346293162026700000
  | ⟨5, _⟩ => 9596379182018115151663235379470463480000
  | ⟨6, _⟩ => 2104649718864796855667407092513949147500
  | ⟨7, _⟩ => 3418864109657220094955590589298613800000
  | ⟨8, _⟩ => 41126863638315282680191757327033670341

/-- Common denominator `N_tot = ∑_{r=0}^8 N_r`. -/
def ruleDen : ℤ := 168394072782954865812878034787354898005341

/-- Rational mixture weights `π_r = N_r / N_tot`. -/
noncomputable def ruleWeight (r : Fin 9) : ℝ := (ruleNum r : ℝ) / (ruleDen : ℝ)

lemma ruleNum_pos (r : Fin 9) : 0 < ruleNum r := by fin_cases r <;> decide

lemma sum_ruleNum : ∑ r : Fin 9, ruleNum r = ruleDen := by decide

lemma ruleWeight_pos (r : Fin 9) : 0 < ruleWeight r := by
  unfold ruleWeight
  exact div_pos (Int.cast_pos.mpr (ruleNum_pos r)) (by unfold ruleDen; positivity)

lemma sum_ruleWeight : ∑ r : Fin 9, ruleWeight r = 1 := by
  unfold ruleWeight
  rw [← Finset.sum_div]
  have h : (∑ r : Fin 9, (ruleNum r : ℝ)) = (ruleDen : ℝ) := by
    exact_mod_cast sum_ruleNum
  rw [h, div_self (by unfold ruleDen; norm_num)]

/-- Real-valued flip probability `q^{(r)}(w) = p_{b(w)}^{(r)} / 100`. -/
noncomputable def ruleQ (r : Fin 9) (w : Fin 4 → Bool) : ℝ :=
  (ruleP r (disagreeMask w) : ℝ) / 100

lemma ruleQ_bounds (r : Fin 9) (w : Fin 4 → Bool) : 0 ≤ ruleQ r w ∧ ruleQ r w ≤ 1 := by
  have hb : ∀ (r : Fin 9) (b : Fin 8), 0 ≤ ruleP r b ∧ ruleP r b ≤ 100 := by decide
  have h := hb r (disagreeMask w)
  unfold ruleQ
  constructor
  · exact div_nonneg (by exact_mod_cast h.1) (by norm_num)
  · rw [div_le_one (by norm_num)]; exact_mod_cast h.2

lemma ruleQ_even (r : Fin 9) (w : Fin 4 → Bool) :
    ruleQ r (fun ℓ => !w ℓ) = ruleQ r w := by
  unfold ruleQ disagreeMask
  have h : ∀ j : Fin 4, ((!w j) ≠ (!w 0)) ↔ (w j ≠ w 0) := by
    intro j; cases w j <;> cases w 0 <;> simp
  simp only [h]

/-! #### Part 1: Bias-slack budget `E[q^{(r)}(w)] ≤ 189/800 - m^2/25` -/

/-- Helper expanding a sum over `Fin 4 → Bool` into 16 terms. -/
lemma sum_fin4_bool (f : (Fin 4 → Bool) → ℝ) :
    ∑ w : Fin 4 → Bool, f w =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, f ![b0, b1, b2, b3] := by
  let e : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      invFun := fun w => (w 0, w 1, w 2, w 3)
      left_inv := by rintro ⟨_, _, _, _⟩; rfl
      right_inv := by intro w; ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

/-- Exact quartic cost identity (Appendix A): for any `p : Fin 8 → ℝ` and `m : ℝ`,
    `800 * E[p(b(w))/100] = (∑ p) + (6 p_0 - 2(p_3 + p_5 + p_6)) m^2 +
     (p_0 - (p_1 + p_2 + p_4) + (p_3 + p_5 + p_6) - p_7) m^4`. -/
lemma quartic_cost_identity (p : Fin 8 → ℝ) (m : ℝ) :
    800 * ∑ w : Fin 4 → Bool,
      (∏ ℓ : Fin 4, (1 + bitSign (w ℓ) * m) / 2) * (p (disagreeMask w) / 100) =
    (p 0 + p 1 + p 2 + p 3 + p 4 + p 5 + p 6 + p 7) +
    (6 * p 0 - 2 * (p 3 + p 5 + p 6)) * m ^ 2 +
    (p 0 - (p 1 + p 2 + p 4) + (p 3 + p 5 + p 6) - p 7) * m ^ 4 := by
  rw [sum_fin4_bool]
  simp only [Fintype.sum_bool, Fin.prod_univ_four, disagreeMask, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, bitSign_false, bitSign_true]
  norm_num
  ring

lemma ruleP8_zero : ∀ d : Fin 8, ruleP ⟨8, by omega⟩ d = 0 := by decide

/-- **Lemma 5, Part 1 (Per-Component Bias-Slack Budget)**:
    For every rule `r ∈ Fin 9` and every `m ∈ [-1, 1]`,
    `E[q^{(r)}(w_0, w_1, w_2, w_3)] ≤ 189/800 - m^2/25`. -/
theorem lem_nine_rules_budget (r : Fin 9) {m : ℝ} (hm : |m| ≤ 1) :
    ∑ w : Fin 4 → Bool, (∏ ℓ : Fin 4, (1 + bitSign (w ℓ) * m) / 2) * ruleQ r w ≤
      189 / 800 - m ^ 2 / 25 := by
  have hm2 : 0 ≤ m ^ 2 ∧ m ^ 2 ≤ 1 := ⟨sq_nonneg m, by nlinarith [sq_abs m, abs_nonneg m]⟩
  have h800 := quartic_cost_identity (fun b => (ruleP r b : ℝ)) m
  have hcheck : ∀ r : Fin 9,
      r.val = 8 ∨
      ((ruleP r 0 + ruleP r 1 + ruleP r 2 + ruleP r 3 + ruleP r 4 + ruleP r 5 + ruleP r 6 + ruleP r 7 = 189) ∧
       16 ≤ ruleP r 3 + ruleP r 5 + ruleP r 6 - 3 * ruleP r 0 ∧
       8 * ruleP r 0 ≤ 152) := by decide
  rcases hcheck r with hr8 | ⟨hsum, hD, hp0⟩
  · have hr_eq : r = ⟨8, by omega⟩ := Fin.ext hr8
    rw [hr_eq]
    have hzero : ∀ w, ruleQ ⟨8, by omega⟩ w = 0 := by
      intro w; unfold ruleQ
      have hp0 : ruleP ⟨8, by omega⟩ (disagreeMask w) = 0 := ruleP8_zero (disagreeMask w)
      rw [hp0]; norm_num
    simp_rw [hzero, mul_zero, Finset.sum_const_zero]
    nlinarith
  · have hsum' : (ruleP r 0 : ℝ) + ruleP r 1 + ruleP r 2 + ruleP r 3 + ruleP r 4 + ruleP r 5 +
        ruleP r 6 + ruleP r 7 = 189 := by exact_mod_cast hsum
    have hD' : (16 : ℝ) ≤ ruleP r 3 + ruleP r 5 + ruleP r 6 - 3 * ruleP r 0 := by exact_mod_cast hD
    have hp0' : 8 * (ruleP r 0 : ℝ) ≤ 152 := by exact_mod_cast hp0
    set D : ℝ := ruleP r 3 + ruleP r 5 + ruleP r 6 - 3 * ruleP r 0
    have hident :
        ((ruleP r 0 : ℝ) + ruleP r 1 + ruleP r 2 + ruleP r 3 + ruleP r 4 + ruleP r 5 + ruleP r 6 + ruleP r 7) +
        (6 * ruleP r 0 - 2 * (ruleP r 3 + ruleP r 5 + ruleP r 6)) * m ^ 2 +
        (ruleP r 0 - (ruleP r 1 + ruleP r 2 + ruleP r 4) + (ruleP r 3 + ruleP r 5 + ruleP r 6) - ruleP r 7) * m ^ 4 =
        189 + m ^ 2 * (-2 * D * (1 - m ^ 2) + (8 * ruleP r 0 - 189) * m ^ 2) := by
      simp only [D]; linear_combination (1 - m ^ 4) * hsum'
    have hbound : -2 * D * (1 - m ^ 2) + (8 * (ruleP r 0 : ℝ) - 189) * m ^ 2 ≤ -32 := by
      nlinarith
    have h800_le : 800 * ∑ w : Fin 4 → Bool, (∏ ℓ : Fin 4, (1 + bitSign (w ℓ) * m) / 2) * ruleQ r w ≤
        189 - 32 * m ^ 2 := by
      change 800 * ∑ w : Fin 4 → Bool,
        (∏ ℓ : Fin 4, (1 + bitSign (w ℓ) * m) / 2) * ((ruleP r (disagreeMask w) : ℝ) / 100) ≤ _
      rw [h800, hident]
      nlinarith
    linarith

/-! #### Part 3: Exact integer Walsh coefficients and `ℓ_1` norm bound `≤ 411/200` -/

/-- Bitmask representation of `S ⊆ Fin 4` as `Fin 16`, and integer Walsh coefficient
    `1600 * a_S^{(r)} ∈ ℤ`. -/
def walshIntMask (r : Fin 9) (mask : Fin 16) : ℤ :=
  ∑ w : Fin 16,
    let b0 := (w.val &&& 1) ≠ 0
    let b1 := (w.val &&& 2) ≠ 0
    let b2 := (w.val &&& 4) ≠ 0
    let b3 := (w.val &&& 8) ≠ 0
    let dm : Fin 8 :=
      ⟨(if b1 ≠ b0 then 1 else 0) + (if b2 ≠ b0 then 2 else 0) + (if b3 ≠ b0 then 4 else 0),
        by split_ifs <;> omega⟩
    let s0 : ℤ := if b0 then -1 else 1
    let gVal : ℤ := s0 * (100 - 2 * ruleP r dm)
    let chi : ℤ :=
      (if ((mask.val &&& 1) ≠ 0) && b0 then -1 else 1) *
      (if ((mask.val &&& 2) ≠ 0) && b1 then -1 else 1) *
      (if ((mask.val &&& 4) ≠ 0) && b2 then -1 else 1) *
      (if ((mask.val &&& 8) ≠ 0) && b3 then -1 else 1)
    gVal * chi

/-- Convert `S : Finset (Fin 4)` to its `Fin 16` bitmask. -/
def finsetToMask4 (S : Finset (Fin 4)) : Fin 16 :=
  ⟨(if (0 : Fin 4) ∈ S then 1 else 0) +
   (if (1 : Fin 4) ∈ S then 2 else 0) +
   (if (2 : Fin 4) ∈ S then 4 else 0) +
   (if (3 : Fin 4) ∈ S then 8 else 0), by split_ifs <;> omega⟩

/-- Real Walsh coefficient `a_S^{(r)} = walshIntMask r (finsetToMask4 S) / 1600`. -/
noncomputable def ruleWalsh (r : Fin 9) (S : Finset (Fin 4)) : ℝ :=
  (walshIntMask r (finsetToMask4 S) : ℝ) / 1600

lemma walshIntMask_l1_int : ∀ r : Fin 9, ∑ mask : Fin 16, |walshIntMask r mask| ≤ 3288 := by
  decide

lemma finsetToMask4_bijective : Function.Bijective finsetToMask4 := by
  refine ⟨?_, ?_⟩
  · intro S1 S2 heq
    ext i
    have hval := congrArg Fin.val heq
    unfold finsetToMask4 at hval
    have h01 : ((0 : Fin 4) ∈ S1 ↔ (0 : Fin 4) ∈ S2) ∧ ((1 : Fin 4) ∈ S1 ↔ (1 : Fin 4) ∈ S2) ∧
        ((2 : Fin 4) ∈ S1 ↔ (2 : Fin 4) ∈ S2) ∧ ((3 : Fin 4) ∈ S1 ↔ (3 : Fin 4) ∈ S2) := by
      by_cases a0 : (0 : Fin 4) ∈ S1 <;> by_cases b0 : (0 : Fin 4) ∈ S2 <;>
        by_cases a1 : (1 : Fin 4) ∈ S1 <;> by_cases b1 : (1 : Fin 4) ∈ S2 <;>
        by_cases a2 : (2 : Fin 4) ∈ S1 <;> by_cases b2 : (2 : Fin 4) ∈ S2 <;>
        by_cases a3 : (3 : Fin 4) ∈ S1 <;> by_cases b3 : (3 : Fin 4) ∈ S2 <;>
        simp [a0, b0, a1, b1, a2, b2, a3, b3] at hval ⊢ <;> omega
    fin_cases i
    · exact h01.1
    · exact h01.2.1
    · exact h01.2.2.1
    · exact h01.2.2.2
  · intro m
    refine ⟨Finset.univ.filter (fun i : Fin 4 => (m.val >>> i.val) % 2 = 1), ?_⟩
    fin_cases m <;> decide

/-- **Lemma 5, Part 3 (Bounded Walsh `ℓ_1` Norm)**:
    Every rule satisfies `∑_{S ⊆ {0,1,2,3}} |a_S^{(r)}| ≤ 411/200 < 5/2`. -/
theorem lem_nine_rules_walsh_l1 (r : Fin 9) :
    ∑ S : Finset (Fin 4), |ruleWalsh r S| ≤ 411 / 200 := by
  unfold ruleWalsh
  have hsum : ∑ S : Finset (Fin 4), |(walshIntMask r (finsetToMask4 S) : ℝ) / 1600| =
      (∑ mask : Fin 16, |(walshIntMask r mask : ℝ)|) / 1600 := by
    rw [Finset.sum_div]
    let e := Equiv.ofBijective finsetToMask4 finsetToMask4_bijective
    rw [← Equiv.sum_comp e (fun mask : Fin 16 => |(walshIntMask r mask : ℝ)| / 1600)]
    apply Finset.sum_congr rfl; intro S _
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1600)]; rfl
  rw [hsum]
  have hint : (∑ mask : Fin 16, |(walshIntMask r mask : ℝ)|) ≤ 3288 := by
    have h1 := walshIntMask_l1_int r
    have hcast : (∑ mask : Fin 16, |(walshIntMask r mask : ℝ)|) =
        ((∑ mask : Fin 16, |walshIntMask r mask| : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast]; exact_mod_cast h1
  linarith

/-- Exact integer Walsh inversion identity: `1600 * g^{(r)}(w) = ∑_mask walshIntMask r mask * χ_mask(w)`. -/
lemma walshIntMask_inversion :
    ∀ (r : Fin 9) (w : Fin 16),
      let b0 := (w.val &&& 1) ≠ 0
      let b1 := (w.val &&& 2) ≠ 0
      let b2 := (w.val &&& 4) ≠ 0
      let b3 := (w.val &&& 8) ≠ 0
      let dm : Fin 8 :=
        ⟨(if b1 ≠ b0 then 1 else 0) + (if b2 ≠ b0 then 2 else 0) + (if b3 ≠ b0 then 4 else 0),
          by split_ifs <;> omega⟩
      let s0 : ℤ := if b0 then -1 else 1
      16 * (s0 * (100 - 2 * ruleP r dm)) =
      ∑ mask : Fin 16, walshIntMask r mask *
        ((if ((mask.val &&& 1) ≠ 0) && b0 then -1 else 1) *
         (if ((mask.val &&& 2) ≠ 0) && b1 then -1 else 1) *
         (if ((mask.val &&& 4) ≠ 0) && b2 then -1 else 1) *
         (if ((mask.val &&& 8) ≠ 0) && b3 then -1 else 1)) := by
  decide

/-- Real Walsh expansion of `g^{(r)}(w) = w_0 (1 - 2 q^{(r)}(w))`. -/
theorem ruleWalsh_expansion (r : Fin 9) (w : Fin 4 → Bool) :
    bitSign (w 0) * (1 - 2 * ruleQ r w) =
      ∑ S : Finset (Fin 4), ruleWalsh r S * ∏ ℓ ∈ S, bitSign (w ℓ) := by
  let wm : Fin 16 :=
    ⟨(if w 0 then 1 else 0) + (if w 1 then 2 else 0) +
     (if w 2 then 4 else 0) + (if w 3 then 8 else 0), by split_ifs <;> omega⟩
  have hinv := walshIntMask_inversion r wm
  have hcast : ((16 * ((if (wm.val &&& 1) ≠ 0 then (-1 : ℤ) else 1) *
      (100 - 2 * ruleP r ⟨(if ((wm.val &&& 2) ≠ 0) ≠ ((wm.val &&& 1) ≠ 0) then 1 else 0) +
        (if ((wm.val &&& 4) ≠ 0) ≠ ((wm.val &&& 1) ≠ 0) then 2 else 0) +
        (if ((wm.val &&& 8) ≠ 0) ≠ ((wm.val &&& 1) ≠ 0) then 4 else 0), by split_ifs <;> omega⟩)) : ℤ) : ℝ) / 1600 =
      (∑ mask : Fin 16, (walshIntMask r mask : ℝ) / 1600 *
        (((if ((mask.val &&& 1) ≠ 0) && ((wm.val &&& 1) ≠ 0) then (-1 : ℤ) else 1) *
          (if ((mask.val &&& 2) ≠ 0) && ((wm.val &&& 2) ≠ 0) then (-1 : ℤ) else 1) *
          (if ((mask.val &&& 4) ≠ 0) && ((wm.val &&& 4) ≠ 0) then (-1 : ℤ) else 1) *
          (if ((mask.val &&& 8) ≠ 0) && ((wm.val &&& 8) ≠ 0) then (-1 : ℤ) else 1) : ℤ) : ℝ)) := by
    rw [hinv]; push_cast; rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro mask _; ring
  have hb0 : ((wm.val &&& 1) ≠ 0) = (w 0 = true) := by
    simp only [wm]; cases w 0 <;> cases w 1 <;> cases w 2 <;> cases w 3 <;> decide
  have hb1 : ((wm.val &&& 2) ≠ 0) = (w 1 = true) := by
    simp only [wm]; cases w 0 <;> cases w 1 <;> cases w 2 <;> cases w 3 <;> decide
  have hb2 : ((wm.val &&& 4) ≠ 0) = (w 2 = true) := by
    simp only [wm]; cases w 0 <;> cases w 1 <;> cases w 2 <;> cases w 3 <;> decide
  have hb3 : ((wm.val &&& 8) ≠ 0) = (w 3 = true) := by
    simp only [wm]; cases w 0 <;> cases w 1 <;> cases w 2 <;> cases w 3 <;> decide
  have hlhs : bitSign (w 0) * (1 - 2 * ruleQ r w) =
      ((16 * ((if (wm.val &&& 1) ≠ 0 then (-1 : ℤ) else 1) *
      (100 - 2 * ruleP r ⟨(if ((wm.val &&& 2) ≠ 0) ≠ ((wm.val &&& 1) ≠ 0) then 1 else 0) +
        (if ((wm.val &&& 4) ≠ 0) ≠ ((wm.val &&& 1) ≠ 0) then 2 else 0) +
        (if ((wm.val &&& 8) ≠ 0) ≠ ((wm.val &&& 1) ≠ 0) then 4 else 0), by split_ifs <;> omega⟩)) : ℤ) : ℝ) / 1600 := by
    have hdm : disagreeMask w =
        ⟨(if ((wm.val &&& 2) ≠ 0) ≠ ((wm.val &&& 1) ≠ 0) then 1 else 0) +
         (if ((wm.val &&& 4) ≠ 0) ≠ ((wm.val &&& 1) ≠ 0) then 2 else 0) +
         (if ((wm.val &&& 8) ≠ 0) ≠ ((wm.val &&& 1) ≠ 0) then 4 else 0), by split_ifs <;> omega⟩ := by
      apply Fin.ext; unfold disagreeMask; simp only [hb0, hb1, hb2, hb3]
      cases h0 : w 0 <;> cases h1 : w 1 <;> cases h2 : w 2 <;> cases h3 : w 3 <;> decide
    have halg : ∀ (x : Bool) (dm : Fin 8),
        bitSign x * (1 - 2 * ((ruleP r dm : ℝ) / 100)) =
        (((16 * ((if x then (-1 : ℤ) else 1) * (100 - 2 * ruleP r dm)) : ℤ) : ℝ)) / 1600 := by
      intro x dm; cases x <;> simp [bitSign] <;> ring
    unfold ruleQ; rw [halg (w 0) (disagreeMask w), hdm]; simp only [hb0]
  rw [hlhs, hcast]
  let e := Equiv.ofBijective finsetToMask4 finsetToMask4_bijective
  rw [← Equiv.sum_comp e (fun mask : Fin 16 => (walshIntMask r mask : ℝ) / 1600 *
    (((if ((mask.val &&& 1) ≠ 0) && ((wm.val &&& 1) ≠ 0) then (-1 : ℤ) else 1) *
      (if ((mask.val &&& 2) ≠ 0) && ((wm.val &&& 2) ≠ 0) then (-1 : ℤ) else 1) *
      (if ((mask.val &&& 4) ≠ 0) && ((wm.val &&& 4) ≠ 0) then (-1 : ℤ) else 1) *
      (if ((mask.val &&& 8) ≠ 0) && ((wm.val &&& 8) ≠ 0) then (-1 : ℤ) else 1) : ℤ) : ℝ))]
  apply Finset.sum_congr rfl
  intro S _
  unfold ruleWalsh
  congr 1
  simp only [e, Equiv.ofBijective_apply, hb0, hb1, hb2, hb3]
  have hprod : ∏ ℓ ∈ S, bitSign (w ℓ) =
      (if (0 : Fin 4) ∈ S then bitSign (w 0) else 1) *
      (if (1 : Fin 4) ∈ S then bitSign (w 1) else 1) *
      (if (2 : Fin 4) ∈ S then bitSign (w 2) else 1) *
      (if (3 : Fin 4) ∈ S then bitSign (w 3) else 1) := by
    conv_lhs => rw [← Finset.univ_inter S, ← Finset.prod_ite_mem, Fin.prod_univ_four]
  rw [hprod]
  have hm0 : ((finsetToMask4 S).val &&& 1 ≠ 0) = ((0 : Fin 4) ∈ S) := by
    unfold finsetToMask4
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [h0, h1, h2, h3]
  have hm1 : ((finsetToMask4 S).val &&& 2 ≠ 0) = ((1 : Fin 4) ∈ S) := by
    unfold finsetToMask4
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [h0, h1, h2, h3]
  have hm2 : ((finsetToMask4 S).val &&& 4 ≠ 0) = ((2 : Fin 4) ∈ S) := by
    unfold finsetToMask4
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [h0, h1, h2, h3]
  have hm3 : ((finsetToMask4 S).val &&& 8 ≠ 0) = ((3 : Fin 4) ∈ S) := by
    unfold finsetToMask4
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [h0, h1, h2, h3]
  simp only [hm0, hm1, hm2, hm3]
  push_cast
  congr 1; congr 1; congr 1
  · by_cases h : (0 : Fin 4) ∈ S <;> cases w 0 <;> simp [h, bitSign]
  · by_cases h : (1 : Fin 4) ∈ S <;> cases w 1 <;> simp [h, bitSign]
  · by_cases h : (2 : Fin 4) ∈ S <;> cases w 2 <;> simp [h, bitSign]
  · by_cases h : (3 : Fin 4) ∈ S <;> cases w 3 <;> simp [h, bitSign]

/-! #### Part 2: Exact formal triple annihilation across all 16 monomials -/

/-- The 8 odd-size masks of `Fin 4`: `{1, 2, 4, 7, 8, 11, 13, 14}`. -/
def oddMask4 : Fin 8 → Fin 16
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 7
  | ⟨4, _⟩ => 8
  | ⟨5, _⟩ => 11
  | ⟨6, _⟩ => 13
  | ⟨7, _⟩ => 14

/-- Every even-size mask has zero Walsh coefficient for all 9 rules. -/
lemma walshIntMask_even_zero :
    ∀ (r : Fin 9) (mask : Fin 16),
      (∀ i : Fin 8, oddMask4 i ≠ mask) → walshIntMask r mask = 0 := by
  decide

/-- Precomputed odd-mask integer Walsh table (`1600 * a_S^{(r)}`) for fast kernel evaluation. -/
def walshOddTable : Fin 9 → Fin 8 → ℤ
  | ⟨0, _⟩ => ![844, 20, 756, -20, -756, 20, 756, -20]
  | ⟨1, _⟩ => ![844, 756, -4, 4, 132, -132, -620, 620]
  | ⟨2, _⟩ => ![844, 756, -4, 4, 124, -124, -628, 628]
  | ⟨3, _⟩ => ![844, 756, -12, 12, 124, -124, -620, 620]
  | ⟨4, _⟩ => ![844, 108, 108, 540, -756, 108, 108, 540]
  | ⟨5, _⟩ => ![844, -44, 44, 756, 100, 700, -700, -100]
  | ⟨6, _⟩ => ![844, 140, -140, 756, -44, 660, -660, 44]
  | ⟨7, _⟩ => ![844, -196, 44, 604, 44, 604, -756, -196]
  | ⟨8, _⟩ => ![1600, 0, 0, 0, 0, 0, 0, 0]

lemma walshIntMask_odd_eq_table : ∀ (r : Fin 9) (i : Fin 8),
    walshIntMask r (oddMask4 i) = walshOddTable r i := by
  decide

/-- The 16 active monomials evaluated at `μ : Fin 8 → ℝ` (with `μ 0 = 1`) and `t : ℝ`. -/
def evalMonomial16 (μ : Fin 8 → ℝ) (t : ℝ) (k : Fin 16) : ℝ :=
  match k.val with
  | 0 => μ 1 * μ 1 * t
  | 1 => μ 1 * μ 2 * μ 3 * t
  | 2 => μ 1 * μ 4 * μ 5 * t
  | 3 => μ 1 * μ 6 * μ 7 * t
  | 4 => μ 2 * μ 2 * t
  | 5 => μ 2 * μ 4 * μ 6 * t
  | 6 => μ 2 * μ 5 * μ 7 * t
  | 7 => μ 3 * μ 3 * t
  | 8 => μ 3 * μ 4 * μ 7 * t
  | 9 => μ 3 * μ 5 * μ 6 * t
  | 10 => μ 4 * μ 4 * t
  | 11 => μ 5 * μ 5 * t
  | 12 => μ 6 * μ 6 * t
  | 13 => μ 7 * μ 7 * t
  | 14 => t
  | _ => t ^ 3

/-- Classify a triple of odd masks `(m0, m1, m2)` and a 4-bit choice `ch : Fin 16` (selecting
    `s_ℓ * t` vs `μ 7` on copies `ℓ` with `U_ℓ = 7`) into `(sign_coeff, monomial_index)`. -/
def classifyTripleTerm (u0 u1 u2 u3 : Fin 8) (ch : Fin 16) : Option (Fin 16) :=
  -- Each copy ℓ with bit ℓ of ch set MUST have u_ℓ = 7; total number of set bits in ch must be odd (1 or 3).
  let c0 := (ch.val &&& 1) ≠ 0
  let c1 := (ch.val &&& 2) ≠ 0
  let c2 := (ch.val &&& 4) ≠ 0
  let c3 := (ch.val &&& 8) ≠ 0
  let cnt := (if c0 then 1 else 0) + (if c1 then 1 else 0) + (if c2 then 1 else 0) + (if c3 then 1 else 0)
  if cnt % 2 = 0 then none
  else if (c0 && u0.val ≠ 7) || (c1 && u1.val ≠ 7) || (c2 && u2.val ≠ 7) || (c3 && u3.val ≠ 7) then none
  else if cnt = 3 then some ⟨15, by omega⟩
  else
    -- cnt = 1: collect the 3 remaining u values (replacing the chosen one by 0)
    let a0 := if c0 then 0 else u0.val
    let a1 := if c1 then 0 else u1.val
    let a2 := if c2 then 0 else u2.val
    let a3 := if c3 then 0 else u3.val
    -- Exactly 1 of a0..a3 is the replaced 0; sort the nonzeros!
    let nz := [a0, a1, a2, a3].filter (· ≠ 0)
    match nz with
    | [] => some ⟨14, by omega⟩
    | [x, y] =>
      if x = y then
        match x with
        | 1 => some ⟨0, by omega⟩
        | 2 => some ⟨4, by omega⟩
        | 3 => some ⟨7, by omega⟩
        | 4 => some ⟨10, by omega⟩
        | 5 => some ⟨11, by omega⟩
        | 6 => some ⟨12, by omega⟩
        | 7 => some ⟨13, by omega⟩
        | _ => none
      else none
    | [x, y, z] =>
      let mn := min x (min y z)
      let mx := max x (max y z)
      let md := x + y + z - mn - mx
      if mn = 1 && md = 2 && mx = 3 then some ⟨1, by omega⟩
      else if mn = 1 && md = 4 && mx = 5 then some ⟨2, by omega⟩
      else if mn = 1 && md = 6 && mx = 7 then some ⟨3, by omega⟩
      else if mn = 2 && md = 4 && mx = 6 then some ⟨5, by omega⟩
      else if mn = 2 && md = 5 && mx = 7 then some ⟨6, by omega⟩
      else if mn = 3 && md = 4 && mx = 7 then some ⟨8, by omega⟩
      else if mn = 3 && md = 5 && mx = 6 then some ⟨9, by omega⟩
      else none
    | _ => none

/-- Fast kernel-reducible sums over `Fin 8`, `Fin 9`, `Fin 16` (avoids `Finset.univ` reduction). -/
def sumFin8 (f : Fin 8 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

def sumFin9 (f : Fin 9 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

def sumFin16 (f : Fin 16 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
  f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15

lemma sumFin8_eq (f : Fin 8 → ℤ) : sumFin8 f = ∑ i : Fin 8, f i := by
  rw [Fin.sum_univ_eight]; rfl

lemma sumFin9_eq (f : Fin 9 → ℤ) : sumFin9 f = ∑ i : Fin 9, f i := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, sumFin9]
  have h1 : (0 : Fin 8).succ = 1 := rfl
  have h2 : (1 : Fin 8).succ = 2 := rfl
  have h3 : (2 : Fin 8).succ = 3 := rfl
  have h4 : (3 : Fin 8).succ = 4 := rfl
  have h5 : (4 : Fin 8).succ = 5 := rfl
  have h6 : (5 : Fin 8).succ = 6 := rfl
  have h7 : (6 : Fin 8).succ = 7 := rfl
  have h8 : (7 : Fin 8).succ = 8 := rfl
  dsimp only [Fin.succ]
  change f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + 0))))))))
  ring

lemma sumFin16_eq (f : Fin 16 → ℤ) : sumFin16 f = ∑ i : Fin 16, f i := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, sumFin16]
  change f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
    f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
      (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + 0)))))))))))))))
  ring

lemma classifyTripleTerm_none_of_ne7 (a0 a1 a2 a3 : Fin 8) (ch : Fin 16)
    (h0 : a0.val ≠ 7) (h1 : a1.val ≠ 7) (h2 : a2.val ≠ 7) (h3 : a3.val ≠ 7) :
    classifyTripleTerm a0 a1 a2 a3 ch = none := by
  fin_cases ch <;> simp [classifyTripleTerm, h0, h1, h2, h3]

/-- Exact integer coefficient of monomial `k : Fin 16` in the scaled (`1600^3`) formal triple
    half-difference polynomial of rule `r : Fin 9`. -/
def ruleTripleCoeff (r : Fin 9) (k : Fin 16) : ℤ :=
  sumFin8 fun i0 =>
    let w0 := walshOddTable r i0
    if w0 = 0 then 0 else
    sumFin8 fun i1 =>
      let w1 := walshOddTable r i1
      if w1 = 0 then 0 else
      sumFin8 fun i2 =>
        let w2 := walshOddTable r i2
        if w2 = 0 then 0 else
        let m0 := oddMask4 i0
        let m1 := oddMask4 i1
        let m2 := oddMask4 i2
        let u0 : Fin 8 := ⟨(if (m0.val &&& 1) ≠ 0 then 1 else 0) + (if (m1.val &&& 1) ≠ 0 then 2 else 0) + (if (m2.val &&& 1) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
        let u1 : Fin 8 := ⟨(if (m0.val &&& 2) ≠ 0 then 1 else 0) + (if (m1.val &&& 2) ≠ 0 then 2 else 0) + (if (m2.val &&& 2) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
        let u2 : Fin 8 := ⟨(if (m0.val &&& 4) ≠ 0 then 1 else 0) + (if (m1.val &&& 4) ≠ 0 then 2 else 0) + (if (m2.val &&& 4) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
        let u3 : Fin 8 := ⟨(if (m0.val &&& 8) ≠ 0 then 1 else 0) + (if (m1.val &&& 8) ≠ 0 then 2 else 0) + (if (m2.val &&& 8) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
        if u0.val ≠ 7 && u1.val ≠ 7 && u2.val ≠ 7 && u3.val ≠ 7 then 0 else
        (w0 * w1 * w2) * sumFin16 fun ch =>
          if classifyTripleTerm u0 u1 u2 u3 ch = some k then
            (if (ch.val &&& 1) ≠ 0 then ruleSign r 0 else 1) *
            (if (ch.val &&& 2) ≠ 0 then ruleSign r 1 else 1) *
            (if (ch.val &&& 4) ≠ 0 then ruleSign r 2 else 1) *
            (if (ch.val &&& 8) ≠ 0 then ruleSign r 3 else 1)
          else 0

lemma ruleTripleCoeff_eq_sum (r : Fin 9) (k : Fin 16) :
    ruleTripleCoeff r k =
    ∑ i0 : Fin 8, ∑ i1 : Fin 8, ∑ i2 : Fin 8,
      let m0 := oddMask4 i0
      let m1 := oddMask4 i1
      let m2 := oddMask4 i2
      let wprod := walshOddTable r i0 * walshOddTable r i1 * walshOddTable r i2
      if wprod = 0 then 0
      else
        let u0 : Fin 8 := ⟨(if (m0.val &&& 1) ≠ 0 then 1 else 0) + (if (m1.val &&& 1) ≠ 0 then 2 else 0) + (if (m2.val &&& 1) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
        let u1 : Fin 8 := ⟨(if (m0.val &&& 2) ≠ 0 then 1 else 0) + (if (m1.val &&& 2) ≠ 0 then 2 else 0) + (if (m2.val &&& 2) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
        let u2 : Fin 8 := ⟨(if (m0.val &&& 4) ≠ 0 then 1 else 0) + (if (m1.val &&& 4) ≠ 0 then 2 else 0) + (if (m2.val &&& 4) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
        let u3 : Fin 8 := ⟨(if (m0.val &&& 8) ≠ 0 then 1 else 0) + (if (m1.val &&& 8) ≠ 0 then 2 else 0) + (if (m2.val &&& 8) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
        wprod * ∑ ch : Fin 16,
          if classifyTripleTerm u0 u1 u2 u3 ch = some k then
            (if (ch.val &&& 1) ≠ 0 then ruleSign r 0 else 1) *
            (if (ch.val &&& 2) ≠ 0 then ruleSign r 1 else 1) *
            (if (ch.val &&& 4) ≠ 0 then ruleSign r 2 else 1) *
            (if (ch.val &&& 8) ≠ 0 then ruleSign r 3 else 1)
          else 0 := by
  unfold ruleTripleCoeff
  rw [sumFin8_eq]
  apply Finset.sum_congr rfl; intro i0 _
  by_cases hw0 : walshOddTable r i0 = 0
  · simp [hw0]
  · rw [if_neg hw0, sumFin8_eq]
    apply Finset.sum_congr rfl; intro i1 _
    by_cases hw1 : walshOddTable r i1 = 0
    · simp [hw1]
    · rw [if_neg hw1, sumFin8_eq]
      apply Finset.sum_congr rfl; intro i2 _
      by_cases hw2 : walshOddTable r i2 = 0
      · simp [hw2]
      · have hwp : walshOddTable r i0 * walshOddTable r i1 * walshOddTable r i2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero hw0 hw1) hw2
        rw [if_neg hw2, if_neg hwp]
        dsimp only
        rw [sumFin16_eq]
        set u0 : Fin 8 := ⟨(if ((oddMask4 i0).val &&& 1) ≠ 0 then 1 else 0) + (if ((oddMask4 i1).val &&& 1) ≠ 0 then 2 else 0) + (if ((oddMask4 i2).val &&& 1) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
        set u1 : Fin 8 := ⟨(if ((oddMask4 i0).val &&& 2) ≠ 0 then 1 else 0) + (if ((oddMask4 i1).val &&& 2) ≠ 0 then 2 else 0) + (if ((oddMask4 i2).val &&& 2) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
        set u2 : Fin 8 := ⟨(if ((oddMask4 i0).val &&& 4) ≠ 0 then 1 else 0) + (if ((oddMask4 i1).val &&& 4) ≠ 0 then 2 else 0) + (if ((oddMask4 i2).val &&& 4) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
        set u3 : Fin 8 := ⟨(if ((oddMask4 i0).val &&& 8) ≠ 0 then 1 else 0) + (if ((oddMask4 i1).val &&& 8) ≠ 0 then 2 else 0) + (if ((oddMask4 i2).val &&& 8) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
        change (if (u0.val != 7 && u1.val != 7 && u2.val != 7 && u3.val != 7) = true then 0 else _) = _
        by_cases hnone : ((u0.val != 7) && (u1.val != 7) && (u2.val != 7) && (u3.val != 7)) = true
        · rw [if_pos hnone]
          symm; apply mul_eq_zero_of_right; apply Finset.sum_eq_zero; intro ch _
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hnone
          rw [classifyTripleTerm_none_of_ne7 u0 u1 u2 u3 ch hnone.1.1.1 hnone.1.1.2 hnone.1.2 hnone.2]; simp
        · rw [if_neg hnone]

set_option maxHeartbeats 800000 in
/-- Exact vanishing of the `N_r`-weighted sum of all 16 monomial coefficients! -/
theorem ruleTripleCoeff_annihilates :
    ∀ k : Fin 16, ∑ r : Fin 9, ruleNum r * ruleTripleCoeff r k = 0 := by
  intro k
  rw [← sumFin9_eq]
  fin_cases k <;> decide

/-- The formal 4-copy triple correlation polynomial `(E[Y_0 Y_1 Y_2 | Z=+1] - E[Y_0 Y_1 Y_2 | Z=-1]) / 2`
    of rule `r` evaluated at real moments `μ : Fin 8 → ℝ` (with `μ 0 = 1`) and `t : ℝ`. -/
noncomputable def ruleTriplePoly (r : Fin 9) (μ : Fin 8 → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ∑ z : Bool, bitSign z *
    ∑ S0 : Finset (Fin 4), ∑ S1 : Finset (Fin 4), ∑ S2 : Finset (Fin 4),
      ruleWalsh r S0 * ruleWalsh r S1 * ruleWalsh r S2 *
      ∏ ℓ : Fin 4,
        let u : Fin 8 :=
          ⟨(if ℓ ∈ S0 then 1 else 0) + (if ℓ ∈ S1 then 2 else 0) + (if ℓ ∈ S2 then 4 else 0),
            by split_ifs <;> omega⟩
        if u.val = 7 then μ 7 + (ruleSign r ℓ : ℝ) * bitSign z * t else μ u

/-- Sorted 4-tuple of `Fin 9` values via a 5-comparator sorting network. -/
def sort4 (a b c d : Fin 9) : Fin 9 × Fin 9 × Fin 9 × Fin 9 :=
  let a1 := min a b; let b1 := max a b
  let c1 := min c d; let d1 := max c d
  let a2 := min a1 c1; let c2 := max a1 c1
  let b2 := min b1 d1; let d2 := max b1 d1
  let b3 := min b2 c2; let c3 := max b2 c2
  (a2, b3, c3, d2)

/-- Target sorted 4-tuple in `Fin 9` for each of the 16 active monomials. -/
def targetTuple16 (k : Fin 16) : Fin 9 × Fin 9 × Fin 9 × Fin 9 :=
  match k.val with
  | 0  => (0, 1, 1, 8)
  | 1  => (1, 2, 3, 8)
  | 2  => (1, 4, 5, 8)
  | 3  => (1, 6, 7, 8)
  | 4  => (0, 2, 2, 8)
  | 5  => (2, 4, 6, 8)
  | 6  => (2, 5, 7, 8)
  | 7  => (0, 3, 3, 8)
  | 8  => (3, 4, 7, 8)
  | 9  => (3, 5, 6, 8)
  | 10 => (0, 4, 4, 8)
  | 11 => (0, 5, 5, 8)
  | 12 => (0, 6, 6, 8)
  | 13 => (0, 7, 7, 8)
  | 14 => (0, 0, 0, 8)
  | _  => (0, 8, 8, 8)

lemma prod_min_max (f : Fin 9 → ℝ) (x y : Fin 9) :
    f (min x y) * f (max x y) = f x * f y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm]

lemma prod_sort4 (f : Fin 9 → ℝ) (a b c d : Fin 9) :
    let s := sort4 a b c d
    f s.1 * f s.2.1 * f s.2.2.1 * f s.2.2.2 = f a * f b * f c * f d := by
  unfold sort4
  dsimp only
  calc f (min (min a b) (min c d)) *
        f (min (min (max a b) (max c d)) (max (min a b) (min c d))) *
        f (max (min (max a b) (max c d)) (max (min a b) (min c d))) *
        f (max (max a b) (max c d))
      = f (min (min a b) (min c d)) *
        (f (min (max a b) (max c d)) * f (max (min a b) (min c d))) *
        f (max (max a b) (max c d)) := by
          rw [mul_assoc (f (min (min a b) (min c d))), prod_min_max]
    _ = (f (min (min a b) (min c d)) * f (max (min a b) (min c d))) *
        (f (min (max a b) (max c d)) * f (max (max a b) (max c d))) := by ring
    _ = (f (min a b) * f (min c d)) * (f (max a b) * f (max c d)) := by
          rw [prod_min_max, prod_min_max]
    _ = (f (min a b) * f (max a b)) * (f (min c d) * f (max c d)) := by ring
    _ = f a * f b * f c * f d := by rw [prod_min_max, prod_min_max]; ring

def classifyTripleTermSoundCheck (a0 a1 a2 : Fin 8) (ch : Fin 16) : Bool :=
  let a3 : Fin 8 := ⟨a0.val ^^^ a1.val ^^^ a2.val ^^^ 7,
    Nat.xor_lt_two_pow (n := 3) (Nat.xor_lt_two_pow (n := 3) (Nat.xor_lt_two_pow (n := 3) a0.isLt a1.isLt) a2.isLt) (by norm_num)⟩
  let c0 := decide ((ch.val &&& 1) ≠ 0)
  let c1 := decide ((ch.val &&& 2) ≠ 0)
  let c2 := decide ((ch.val &&& 4) ≠ 0)
  let c3 := decide ((ch.val &&& 8) ≠ 0)
  let cnt := (if c0 then 1 else 0) + (if c1 then 1 else 0) + (if c2 then 1 else 0) + (if c3 then 1 else 0)
  let x0 : Fin 9 := if c0 then 8 else ⟨a0.val, by omega⟩
  let x1 : Fin 9 := if c1 then 8 else ⟨a1.val, by omega⟩
  let x2 : Fin 9 := if c2 then 8 else ⟨a2.val, by omega⟩
  let x3 : Fin 9 := if c3 then 8 else ⟨a3.val, by omega⟩
  match classifyTripleTerm a0 a1 a2 a3 ch with
  | some k => decide (cnt % 2 = 1) && (!c0 || decide (a0.val = 7)) && (!c1 || decide (a1.val = 7)) &&
              (!c2 || decide (a2.val = 7)) && (!c3 || decide (a3.val = 7)) &&
              decide (sort4 x0 x1 x2 x3 = targetTuple16 k)
  | none => decide (cnt % 2 = 0) || (c0 && decide (a0.val ≠ 7)) || (c1 && decide (a1.val ≠ 7)) ||
            (c2 && decide (a2.val ≠ 7)) || (c3 && decide (a3.val ≠ 7))

lemma classifyTripleTermSoundCheck_true :
    ∀ (a0 a1 a2 : Fin 8) (ch : Fin 16), classifyTripleTermSoundCheck a0 a1 a2 ch = true := by
  decide

lemma classifyTripleTerm_sound (a0 a1 a2 a3 : Fin 8) (ch : Fin 16)
    (ha3 : a3 = ⟨a0.val ^^^ a1.val ^^^ a2.val ^^^ 7,
      Nat.xor_lt_two_pow (n := 3) (Nat.xor_lt_two_pow (n := 3) (Nat.xor_lt_two_pow (n := 3) a0.isLt a1.isLt) a2.isLt) (by norm_num)⟩) :
    let c0 := (ch.val &&& 1) ≠ 0
    let c1 := (ch.val &&& 2) ≠ 0
    let c2 := (ch.val &&& 4) ≠ 0
    let c3 := (ch.val &&& 8) ≠ 0
    let cnt := (if c0 then 1 else 0) + (if c1 then 1 else 0) + (if c2 then 1 else 0) + (if c3 then 1 else 0)
    let x0 : Fin 9 := if c0 then 8 else ⟨a0.val, by omega⟩
    let x1 : Fin 9 := if c1 then 8 else ⟨a1.val, by omega⟩
    let x2 : Fin 9 := if c2 then 8 else ⟨a2.val, by omega⟩
    let x3 : Fin 9 := if c3 then 8 else ⟨a3.val, by omega⟩
    match classifyTripleTerm a0 a1 a2 a3 ch with
    | some k => cnt % 2 = 1 ∧ (c0 → a0.val = 7) ∧ (c1 → a1.val = 7) ∧ (c2 → a2.val = 7) ∧
                (c3 → a3.val = 7) ∧ sort4 x0 x1 x2 x3 = targetTuple16 k
    | none => cnt % 2 = 0 ∨ (c0 ∧ a0.val ≠ 7) ∨ (c1 ∧ a1.val ≠ 7) ∨ (c2 ∧ a2.val ≠ 7) ∨ (c3 ∧ a3.val ≠ 7) := by
  subst ha3
  have h := classifyTripleTermSoundCheck_true a0 a1 a2 ch
  unfold classifyTripleTermSoundCheck at h
  dsimp only at h ⊢
  cases hcls : classifyTripleTerm a0 a1 a2 _ ch with
  | none =>
    rw [hcls] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    tauto
  | some k =>
    rw [hcls] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at h
    refine ⟨h.1.1.1.1.1, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, h.2⟩
    · exact h.1.1.1.1.2.resolve_left (not_not.mpr hc)
    · exact h.1.1.1.2.resolve_left (not_not.mpr hc)
    · exact h.1.1.2.resolve_left (not_not.mpr hc)
    · exact h.1.2.resolve_left (not_not.mpr hc)

def eBool4 : (Bool × Bool × Bool × Bool) ≃ Fin 16 :=
  { toFun := fun p => ⟨(if p.1 then 1 else 0) + (if p.2.1 then 2 else 0) +
      (if p.2.2.1 then 4 else 0) + (if p.2.2.2 then 8 else 0), by split_ifs <;> omega⟩
    invFun := fun ch => (decide ((ch.val &&& 1) ≠ 0), decide ((ch.val &&& 2) ≠ 0),
      decide ((ch.val &&& 4) ≠ 0), decide ((ch.val &&& 8) ≠ 0))
    left_inv := by rintro ⟨b0, b1, b2, b3⟩; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
    right_inv := by intro ch; fin_cases ch <;> rfl }

lemma eBool4_bits : ∀ b0 b1 b2 b3 : Bool,
    decide (((eBool4 (b0, b1, b2, b3)).val &&& 1) ≠ 0) = b0 ∧
    decide (((eBool4 (b0, b1, b2, b3)).val &&& 2) ≠ 0) = b1 ∧
    decide (((eBool4 (b0, b1, b2, b3)).val &&& 4) ≠ 0) = b2 ∧
    decide (((eBool4 (b0, b1, b2, b3)).val &&& 8) ≠ 0) = b3 := by
  decide

/-- Algebraic identity: for any odd-mask triple `(m0, m1, m2)`, the half-difference of the
    4-copy product expands cleanly over `classifyTripleTerm`. -/
lemma oddMask_product_half_diff (r : Fin 9) (μ : Fin 8 → ℝ) (hμ0 : μ 0 = 1) (t : ℝ)
    (i0 i1 i2 : Fin 8) :
    let m0 := oddMask4 i0
    let m1 := oddMask4 i1
    let m2 := oddMask4 i2
    let u0 : Fin 8 := ⟨(if (m0.val &&& 1) ≠ 0 then 1 else 0) + (if (m1.val &&& 1) ≠ 0 then 2 else 0) + (if (m2.val &&& 1) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
    let u1 : Fin 8 := ⟨(if (m0.val &&& 2) ≠ 0 then 1 else 0) + (if (m1.val &&& 2) ≠ 0 then 2 else 0) + (if (m2.val &&& 2) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
    let u2 : Fin 8 := ⟨(if (m0.val &&& 4) ≠ 0 then 1 else 0) + (if (m1.val &&& 4) ≠ 0 then 2 else 0) + (if (m2.val &&& 4) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
    let u3 : Fin 8 := ⟨(if (m0.val &&& 8) ≠ 0 then 1 else 0) + (if (m1.val &&& 8) ≠ 0 then 2 else 0) + (if (m2.val &&& 8) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
    (1 / 2) * ∑ z : Bool, bitSign z *
      ((if u0.val = 7 then μ 7 + (ruleSign r 0 : ℝ) * bitSign z * t else μ u0) *
       (if u1.val = 7 then μ 7 + (ruleSign r 1 : ℝ) * bitSign z * t else μ u1) *
       (if u2.val = 7 then μ 7 + (ruleSign r 2 : ℝ) * bitSign z * t else μ u2) *
       (if u3.val = 7 then μ 7 + (ruleSign r 3 : ℝ) * bitSign z * t else μ u3)) =
    ∑ k : Fin 16,
      (∑ ch : Fin 16,
        if classifyTripleTerm u0 u1 u2 u3 ch = some k then
          ((if (ch.val &&& 1) ≠ 0 then (ruleSign r 0 : ℝ) else 1) *
           (if (ch.val &&& 2) ≠ 0 then (ruleSign r 1 : ℝ) else 1) *
           (if (ch.val &&& 4) ≠ 0 then (ruleSign r 2 : ℝ) else 1) *
           (if (ch.val &&& 8) ≠ 0 then (ruleSign r 3 : ℝ) else 1))
        else 0) * evalMonomial16 μ t k := by
  intro m0 m1 m2 u0 u1 u2 u3
  have hu3_eq : u3 = ⟨u0.val ^^^ u1.val ^^^ u2.val ^^^ 7,
      Nat.xor_lt_two_pow (n := 3) (Nat.xor_lt_two_pow (n := 3) (Nat.xor_lt_two_pow (n := 3) u0.isLt u1.isLt) u2.isLt) (by norm_num)⟩ := by
    revert i0 i1 i2; decide
  let val9 : Fin 9 → ℝ := fun c => if h : c.val < 8 then μ ⟨c.val, h⟩ else t
  have htarget : ∀ k : Fin 16,
      let s := targetTuple16 k
      val9 s.1 * val9 s.2.1 * val9 s.2.2.1 * val9 s.2.2.2 = evalMonomial16 μ t k := by
    intro k; fin_cases k <;> simp [targetTuple16, evalMonomial16, val9, hμ0] <;> ring
  -- Expand LHS over ch : Fin 16
  let termZ (z : Bool) (a : Fin 8) (ℓ : Fin 4) (c : Bool) : ℝ :=
    if c then (if a.val = 7 then (ruleSign r ℓ : ℝ) * bitSign z * t else 0) else μ a
  have hfac_split : ∀ (z : Bool) (a : Fin 8) (ℓ : Fin 4),
      (if a.val = 7 then μ 7 + (ruleSign r ℓ : ℝ) * bitSign z * t else μ a) =
      termZ z a ℓ false + termZ z a ℓ true := by
    intro z a ℓ; simp only [termZ, Bool.false_eq_true, ↓reduceIte]; split_ifs with h
    · have ha7 : a = 7 := Fin.ext h; subst ha7; ring
    · ring
  have hlhs_ch :
      (1 / 2) * ∑ z : Bool, bitSign z *
        ((if u0.val = 7 then μ 7 + (ruleSign r 0 : ℝ) * bitSign z * t else μ u0) *
         (if u1.val = 7 then μ 7 + (ruleSign r 1 : ℝ) * bitSign z * t else μ u1) *
         (if u2.val = 7 then μ 7 + (ruleSign r 2 : ℝ) * bitSign z * t else μ u2) *
         (if u3.val = 7 then μ 7 + (ruleSign r 3 : ℝ) * bitSign z * t else μ u3)) =
      ∑ ch : Fin 16,
        (1 / 2) * ∑ z : Bool, bitSign z *
          (termZ z u0 0 (decide ((ch.val &&& 1) ≠ 0)) *
           termZ z u1 1 (decide ((ch.val &&& 2) ≠ 0)) *
           termZ z u2 2 (decide ((ch.val &&& 4) ≠ 0)) *
           termZ z u3 3 (decide ((ch.val &&& 8) ≠ 0))) := by
    symm
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1; apply Finset.sum_congr rfl; intro z _
    rw [← Finset.mul_sum]
    congr 1
    rw [hfac_split z u0 0, hfac_split z u1 1, hfac_split z u2 2, hfac_split z u3 3]
    rw [← Equiv.sum_comp eBool4, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, eBool4_bits]
    ring
  rw [hlhs_ch]
  -- Swap RHS sum over k and ch, then match term-by-term for each ch : Fin 16
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ch _
  have hsound := classifyTripleTerm_sound u0 u1 u2 u3 ch hu3_eq
  cases hcls : classifyTripleTerm u0 u1 u2 u3 ch with
  | none =>
    simp only [hcls, reduceCtorEq, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    rw [hcls] at hsound
    rw [Fintype.sum_bool]
    simp only [termZ, bitSign_true, bitSign_false]
    rcases hsound with heven | ⟨hc0, ha0⟩ | ⟨hc1, ha1⟩ | ⟨hc2, ha2⟩ | ⟨hc3, ha3⟩
    · fin_cases ch <;> (simp at heven ⊢; try (split_ifs <;> ring))
    · simp only [decide_eq_true hc0, if_neg ha0, ↓reduceIte]; ring
    · simp only [decide_eq_true hc1, if_neg ha1, ↓reduceIte]; ring
    · simp only [decide_eq_true hc2, if_neg ha2, ↓reduceIte]; ring
    · simp only [decide_eq_true hc3, if_neg ha3, ↓reduceIte]; ring
  | some k0 =>
    rw [hcls] at hsound
    rcases hsound with ⟨hodd, h0, h1, h2, h3, hsort⟩
    rw [Finset.sum_eq_single k0]
    · simp only [↓reduceIte]
      rw [← htarget k0, ← hsort, prod_sort4]
      rw [Fintype.sum_bool]
      simp only [termZ, val9, bitSign_true, bitSign_false]
      have hu0 : u0.val < 8 := u0.isLt; have hu1 : u1.val < 8 := u1.isLt
      have hu2 : u2.val < 8 := u2.isLt; have hu3 : u3.val < 8 := u3.isLt
      fin_cases ch <;>
        (simp at hodd h0 h1 h2 h3 ⊢;
         try (simp [h0, h1, h2, h3, hu0, hu1, hu2, hu3, show ¬ ((8 : Fin 9).val < 8) by decide]; ring))
    · intro k _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ k0) h

set_option maxHeartbeats 600000 in
/-- **Lemma 5, Part 2 (Exact Formal Triple Annihilation)**:
    The `π`-weighted mixture of the formal triple polynomials vanishes identically for all
    real moments `μ : Fin 8 → ℝ` (with `μ 0 = 1`) and `t : ℝ`. -/
theorem lem_nine_rules_annihilate (μ : Fin 8 → ℝ) (hμ0 : μ 0 = 1) (t : ℝ) :
    ∑ r : Fin 9, ruleWeight r * ruleTriplePoly r μ t = 0 := by
  -- Express ruleTriplePoly r μ t = (1 / 1600^3) * ∑ k : Fin 16, ruleTripleCoeff r k * evalMonomial16 μ t k
  have hpoly_eq : ∀ r : Fin 9,
      ruleTriplePoly r μ t =
      (∑ k : Fin 16, (ruleTripleCoeff r k : ℝ) * evalMonomial16 μ t k) / (1600 : ℝ) ^ 3 := by
    intro r
    unfold ruleTriplePoly ruleWalsh
    -- Replace sums over Finset (Fin 4) with sums over Fin 16 via finsetToMask4, then restrict to oddMask4
    let e := Equiv.ofBijective finsetToMask4 finsetToMask4_bijective
    have hbit : ∀ (S : Finset (Fin 4)) (ℓ : Fin 4),
        (ℓ ∈ S) ↔ ((finsetToMask4 S).val &&& (2 ^ ℓ.val) ≠ 0) := by
      intro S ℓ
      unfold finsetToMask4
      fin_cases ℓ <;> (
        by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        simp [h0, h1, h2, h3])
    have hsum_mask :
        (1 / 2) * ∑ z : Bool, bitSign z *
          ∑ S0 : Finset (Fin 4), ∑ S1 : Finset (Fin 4), ∑ S2 : Finset (Fin 4),
            ((walshIntMask r (finsetToMask4 S0) : ℝ) / 1600) *
            ((walshIntMask r (finsetToMask4 S1) : ℝ) / 1600) *
            ((walshIntMask r (finsetToMask4 S2) : ℝ) / 1600) *
            (∏ ℓ : Fin 4,
              let u : Fin 8 := ⟨(if ℓ ∈ S0 then 1 else 0) + (if ℓ ∈ S1 then 2 else 0) + (if ℓ ∈ S2 then 4 else 0), by split_ifs <;> omega⟩
              (if u.val = 7 then μ 7 + (ruleSign r ℓ : ℝ) * bitSign z * t else μ u)) =
        (∑ i0 : Fin 8, ∑ i1 : Fin 8, ∑ i2 : Fin 8,
          ((walshOddTable r i0 * walshOddTable r i1 * walshOddTable r i2 : ℤ) : ℝ) *
          ((1 / 2) * ∑ z : Bool, bitSign z *
            (∏ ℓ : Fin 4,
              let u : Fin 8 := ⟨(if ((oddMask4 i0).val &&& 2 ^ ℓ.val) ≠ 0 then 1 else 0) +
                (if ((oddMask4 i1).val &&& 2 ^ ℓ.val) ≠ 0 then 2 else 0) +
                (if ((oddMask4 i2).val &&& 2 ^ ℓ.val) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
              (if u.val = 7 then μ 7 + (ruleSign r ℓ : ℝ) * bitSign z * t else μ u)))) / (1600 : ℝ) ^ 3 := by
      -- First swap z inward, reindex S0, S1, S2 to Fin 16 via e, and restrict to oddMask4 using walshIntMask_even_zero
      have hodd_sum : ∀ f : Fin 16 → ℝ, (∀ m, (∀ i : Fin 8, oddMask4 i ≠ m) → f m = 0) →
          ∑ m : Fin 16, f m = ∑ i : Fin 8, f (oddMask4 i) := by
        intro f hf
        have hinj : Function.Injective oddMask4 := by decide
        have hsub : Finset.univ.image oddMask4 ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        · intro m _ hm
          apply hf m
          intro i hi; exact hm (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      have hinner_z : ∀ z : Bool,
          ∑ S0 : Finset (Fin 4), ∑ S1 : Finset (Fin 4), ∑ S2 : Finset (Fin 4),
            ((walshIntMask r (finsetToMask4 S0) : ℝ) / 1600) *
            ((walshIntMask r (finsetToMask4 S1) : ℝ) / 1600) *
            ((walshIntMask r (finsetToMask4 S2) : ℝ) / 1600) *
            (∏ ℓ : Fin 4,
              let u : Fin 8 := ⟨(if ℓ ∈ S0 then 1 else 0) + (if ℓ ∈ S1 then 2 else 0) + (if ℓ ∈ S2 then 4 else 0), by split_ifs <;> omega⟩
              (if u.val = 7 then μ 7 + (ruleSign r ℓ : ℝ) * bitSign z * t else μ u)) =
          (∑ i0 : Fin 8, ∑ i1 : Fin 8, ∑ i2 : Fin 8,
            ((walshOddTable r i0 * walshOddTable r i1 * walshOddTable r i2 : ℤ) : ℝ) *
            (∏ ℓ : Fin 4,
              let u : Fin 8 := ⟨(if ((oddMask4 i0).val &&& 2 ^ ℓ.val) ≠ 0 then 1 else 0) +
                (if ((oddMask4 i1).val &&& 2 ^ ℓ.val) ≠ 0 then 2 else 0) +
                (if ((oddMask4 i2).val &&& 2 ^ ℓ.val) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
              (if u.val = 7 then μ 7 + (ruleSign r ℓ : ℝ) * bitSign z * t else μ u))) / (1600 : ℝ) ^ 3 := by
        intro z
        have hstep : ∀ S0 S1 S2 : Finset (Fin 4),
            ((walshIntMask r (finsetToMask4 S0) : ℝ) / 1600) *
            ((walshIntMask r (finsetToMask4 S1) : ℝ) / 1600) *
            ((walshIntMask r (finsetToMask4 S2) : ℝ) / 1600) *
            (∏ ℓ : Fin 4,
              let u : Fin 8 := ⟨(if ℓ ∈ S0 then 1 else 0) + (if ℓ ∈ S1 then 2 else 0) + (if ℓ ∈ S2 then 4 else 0), by split_ifs <;> omega⟩
              (if u.val = 7 then μ 7 + (ruleSign r ℓ : ℝ) * bitSign z * t else μ u)) =
            (((walshIntMask r (finsetToMask4 S0) * walshIntMask r (finsetToMask4 S1) * walshIntMask r (finsetToMask4 S2) : ℤ) : ℝ) *
            (∏ ℓ : Fin 4,
              let u : Fin 8 := ⟨(if ((finsetToMask4 S0).val &&& 2 ^ ℓ.val) ≠ 0 then 1 else 0) +
                (if ((finsetToMask4 S1).val &&& 2 ^ ℓ.val) ≠ 0 then 2 else 0) +
                (if ((finsetToMask4 S2).val &&& 2 ^ ℓ.val) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
              (if u.val = 7 then μ 7 + (ruleSign r ℓ : ℝ) * bitSign z * t else μ u))) / (1600 : ℝ) ^ 3 := by
          intro S0 S1 S2
          simp only [hbit, Int.cast_mul]; ring
        simp_rw [hstep, ← Finset.sum_div]
        apply congrArg (· / (1600 : ℝ) ^ 3)
        have he_apply : ∀ S : Finset (Fin 4), e S = finsetToMask4 S := fun _ => rfl
        rw [Fintype.sum_equiv e _ (fun m0 => ∑ S1 : Finset (Fin 4), ∑ S2 : Finset (Fin 4),
            ((walshIntMask r m0 * walshIntMask r (finsetToMask4 S1) * walshIntMask r (finsetToMask4 S2) : ℤ) : ℝ) *
            (∏ ℓ : Fin 4,
              let u : Fin 8 := ⟨(if (m0.val &&& 2 ^ ℓ.val) ≠ 0 then 1 else 0) +
                (if ((finsetToMask4 S1).val &&& 2 ^ ℓ.val) ≠ 0 then 2 else 0) +
                (if ((finsetToMask4 S2).val &&& 2 ^ ℓ.val) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
              (if u.val = 7 then μ 7 + (ruleSign r ℓ : ℝ) * bitSign z * t else μ u))) (fun _ => by simp only [he_apply])]
        rw [hodd_sum _ (fun m0 hm0 => by simp [walshIntMask_even_zero r m0 hm0])]
        apply Finset.sum_congr rfl; intro i0 _
        rw [Fintype.sum_equiv e _ (fun m1 => ∑ S2 : Finset (Fin 4),
            ((walshIntMask r (oddMask4 i0) * walshIntMask r m1 * walshIntMask r (finsetToMask4 S2) : ℤ) : ℝ) *
            (∏ ℓ : Fin 4,
              let u : Fin 8 := ⟨(if ((oddMask4 i0).val &&& 2 ^ ℓ.val) ≠ 0 then 1 else 0) +
                (if (m1.val &&& 2 ^ ℓ.val) ≠ 0 then 2 else 0) +
                (if ((finsetToMask4 S2).val &&& 2 ^ ℓ.val) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
              (if u.val = 7 then μ 7 + (ruleSign r ℓ : ℝ) * bitSign z * t else μ u))) (fun _ => by simp only [he_apply])]
        rw [hodd_sum _ (fun m1 hm1 => by simp [walshIntMask_even_zero r m1 hm1])]
        apply Finset.sum_congr rfl; intro i1 _
        rw [Fintype.sum_equiv e _ (fun m2 =>
            ((walshIntMask r (oddMask4 i0) * walshIntMask r (oddMask4 i1) * walshIntMask r m2 : ℤ) : ℝ) *
            (∏ ℓ : Fin 4,
              let u : Fin 8 := ⟨(if ((oddMask4 i0).val &&& 2 ^ ℓ.val) ≠ 0 then 1 else 0) +
                (if ((oddMask4 i1).val &&& 2 ^ ℓ.val) ≠ 0 then 2 else 0) +
                (if (m2.val &&& 2 ^ ℓ.val) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
              (if u.val = 7 then μ 7 + (ruleSign r ℓ : ℝ) * bitSign z * t else μ u))) (fun _ => by simp only [he_apply])]
        rw [hodd_sum _ (fun m2 hm2 => by simp [walshIntMask_even_zero r m2 hm2])]
        apply Finset.sum_congr rfl; intro i2 _
        rw [walshIntMask_odd_eq_table, walshIntMask_odd_eq_table, walshIntMask_odd_eq_table]
      simp_rw [hinner_z, mul_div_assoc', ← Finset.sum_div]
      rw [← mul_div_assoc]
      apply congrArg (· / (1600 : ℝ) ^ 3)
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i0 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i2 _
      apply Finset.sum_congr rfl; intro z _
      ring
    rw [hsum_mask]
    apply congrArg (· / (1600 : ℝ) ^ 3)
    have hterm : ∀ i0 i1 i2 : Fin 8,
        ((walshOddTable r i0 * walshOddTable r i1 * walshOddTable r i2 : ℤ) : ℝ) *
        ((1 / 2) * ∑ z : Bool, bitSign z *
          (∏ ℓ : Fin 4,
            let u : Fin 8 := ⟨(if ((oddMask4 i0).val &&& 2 ^ ℓ.val) ≠ 0 then 1 else 0) +
              (if ((oddMask4 i1).val &&& 2 ^ ℓ.val) ≠ 0 then 2 else 0) +
              (if ((oddMask4 i2).val &&& 2 ^ ℓ.val) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
            (if u.val = 7 then μ 7 + (ruleSign r ℓ : ℝ) * bitSign z * t else μ u))) =
        ∑ k : Fin 16,
          ((let m0 := oddMask4 i0; let m1 := oddMask4 i1; let m2 := oddMask4 i2
            let wprod := walshOddTable r i0 * walshOddTable r i1 * walshOddTable r i2
            if wprod = 0 then (0 : ℤ)
            else
              let u0 : Fin 8 := ⟨(if (m0.val &&& 1) ≠ 0 then 1 else 0) + (if (m1.val &&& 1) ≠ 0 then 2 else 0) + (if (m2.val &&& 1) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
              let u1 : Fin 8 := ⟨(if (m0.val &&& 2) ≠ 0 then 1 else 0) + (if (m1.val &&& 2) ≠ 0 then 2 else 0) + (if (m2.val &&& 2) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
              let u2 : Fin 8 := ⟨(if (m0.val &&& 4) ≠ 0 then 1 else 0) + (if (m1.val &&& 4) ≠ 0 then 2 else 0) + (if (m2.val &&& 4) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
              let u3 : Fin 8 := ⟨(if (m0.val &&& 8) ≠ 0 then 1 else 0) + (if (m1.val &&& 8) ≠ 0 then 2 else 0) + (if (m2.val &&& 8) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
              wprod * ∑ ch : Fin 16,
                if classifyTripleTerm u0 u1 u2 u3 ch = some k then
                  (if (ch.val &&& 1) ≠ 0 then ruleSign r 0 else 1) *
                  (if (ch.val &&& 2) ≠ 0 then ruleSign r 1 else 1) *
                  (if (ch.val &&& 4) ≠ 0 then ruleSign r 2 else 1) *
                  (if (ch.val &&& 8) ≠ 0 then ruleSign r 3 else 1)
                else 0 : ℤ) : ℝ) * evalMonomial16 μ t k := by
      intro i0 i1 i2
      have hhd := oddMask_product_half_diff r μ hμ0 t i0 i1 i2
      have h22 : (2 : ℕ) ^ 2 = 4 := rfl
      have h23 : (2 : ℕ) ^ (3 : Fin 4).val = 8 := rfl
      simp only [Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, h22, h23] at hhd ⊢
      change _ * ((1 / 2) * ∑ z : Bool, bitSign z * _) = _
      rw [hhd, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      by_cases hw0 : walshOddTable r i0 * walshOddTable r i1 * walshOddTable r i2 = 0
      · simp [hw0]
      · rw [if_neg hw0]
        have hsum_cast :
            (∑ ch : Fin 16,
              if classifyTripleTerm
                ⟨(if ((oddMask4 i0).val &&& 1) ≠ 0 then 1 else 0) + (if ((oddMask4 i1).val &&& 1) ≠ 0 then 2 else 0) + (if ((oddMask4 i2).val &&& 1) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
                ⟨(if ((oddMask4 i0).val &&& 2) ≠ 0 then 1 else 0) + (if ((oddMask4 i1).val &&& 2) ≠ 0 then 2 else 0) + (if ((oddMask4 i2).val &&& 2) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
                ⟨(if ((oddMask4 i0).val &&& 4) ≠ 0 then 1 else 0) + (if ((oddMask4 i1).val &&& 4) ≠ 0 then 2 else 0) + (if ((oddMask4 i2).val &&& 4) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
                ⟨(if ((oddMask4 i0).val &&& 8) ≠ 0 then 1 else 0) + (if ((oddMask4 i1).val &&& 8) ≠ 0 then 2 else 0) + (if ((oddMask4 i2).val &&& 8) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
                ch = some k then
                (if (ch.val &&& 1) ≠ 0 then (ruleSign r 0 : ℝ) else 1) *
                (if (ch.val &&& 2) ≠ 0 then (ruleSign r 1 : ℝ) else 1) *
                (if (ch.val &&& 4) ≠ 0 then (ruleSign r 2 : ℝ) else 1) *
                (if (ch.val &&& 8) ≠ 0 then (ruleSign r 3 : ℝ) else 1)
              else (0 : ℝ)) =
            ((∑ ch : Fin 16,
              if classifyTripleTerm
                ⟨(if ((oddMask4 i0).val &&& 1) ≠ 0 then 1 else 0) + (if ((oddMask4 i1).val &&& 1) ≠ 0 then 2 else 0) + (if ((oddMask4 i2).val &&& 1) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
                ⟨(if ((oddMask4 i0).val &&& 2) ≠ 0 then 1 else 0) + (if ((oddMask4 i1).val &&& 2) ≠ 0 then 2 else 0) + (if ((oddMask4 i2).val &&& 2) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
                ⟨(if ((oddMask4 i0).val &&& 4) ≠ 0 then 1 else 0) + (if ((oddMask4 i1).val &&& 4) ≠ 0 then 2 else 0) + (if ((oddMask4 i2).val &&& 4) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
                ⟨(if ((oddMask4 i0).val &&& 8) ≠ 0 then 1 else 0) + (if ((oddMask4 i1).val &&& 8) ≠ 0 then 2 else 0) + (if ((oddMask4 i2).val &&& 8) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
                ch = some k then
                (if (ch.val &&& 1) ≠ 0 then ruleSign r 0 else 1) *
                (if (ch.val &&& 2) ≠ 0 then ruleSign r 1 else 1) *
                (if (ch.val &&& 4) ≠ 0 then ruleSign r 2 else 1) *
                (if (ch.val &&& 8) ≠ 0 then ruleSign r 3 else 1)
              else (0 : ℤ) : ℤ) : ℝ) := by
          rw [Int.cast_sum]
          apply Finset.sum_congr rfl; intro ch _
          split_ifs <;> push_cast <;> rfl
        rw [hsum_cast]
        push_cast; ring
    simp_rw [hterm]
    -- Swap ∑ k outside ∑ i0, ∑ i1, ∑ i2
    have hrhs_eq : ∑ k : Fin 16, (ruleTripleCoeff r k : ℝ) * evalMonomial16 μ t k =
        ∑ k : Fin 16, ∑ i0 : Fin 8, ∑ i1 : Fin 8, ∑ i2 : Fin 8,
          ((let m0 := oddMask4 i0; let m1 := oddMask4 i1; let m2 := oddMask4 i2
            let wprod := walshOddTable r i0 * walshOddTable r i1 * walshOddTable r i2
            if wprod = 0 then (0 : ℤ)
            else
              let u0 : Fin 8 := ⟨(if (m0.val &&& 1) ≠ 0 then 1 else 0) + (if (m1.val &&& 1) ≠ 0 then 2 else 0) + (if (m2.val &&& 1) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
              let u1 : Fin 8 := ⟨(if (m0.val &&& 2) ≠ 0 then 1 else 0) + (if (m1.val &&& 2) ≠ 0 then 2 else 0) + (if (m2.val &&& 2) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
              let u2 : Fin 8 := ⟨(if (m0.val &&& 4) ≠ 0 then 1 else 0) + (if (m1.val &&& 4) ≠ 0 then 2 else 0) + (if (m2.val &&& 4) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
              let u3 : Fin 8 := ⟨(if (m0.val &&& 8) ≠ 0 then 1 else 0) + (if (m1.val &&& 8) ≠ 0 then 2 else 0) + (if (m2.val &&& 8) ≠ 0 then 4 else 0), by split_ifs <;> omega⟩
              wprod * ∑ ch : Fin 16,
                if classifyTripleTerm u0 u1 u2 u3 ch = some k then
                  (if (ch.val &&& 1) ≠ 0 then ruleSign r 0 else 1) *
                  (if (ch.val &&& 2) ≠ 0 then ruleSign r 1 else 1) *
                  (if (ch.val &&& 4) ≠ 0 then ruleSign r 2 else 1) *
                  (if (ch.val &&& 8) ≠ 0 then ruleSign r 3 else 1)
                else 0 : ℤ) : ℝ) * evalMonomial16 μ t k := by
      apply Finset.sum_congr rfl; intro k _
      rw [ruleTripleCoeff_eq_sum]; simp_rw [Int.cast_sum, Finset.sum_mul]
    rw [hrhs_eq]
    symm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i0 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i1 _
    rw [Finset.sum_comm]
  simp_rw [hpoly_eq, ruleWeight]
  have hcomb :
      ∑ r : Fin 9, ((ruleNum r : ℝ) / (ruleDen : ℝ)) *
        ((∑ k : Fin 16, (ruleTripleCoeff r k : ℝ) * evalMonomial16 μ t k) / (1600 : ℝ) ^ 3) =
      (∑ k : Fin 16, (((∑ r : Fin 9, ruleNum r * ruleTripleCoeff r k : ℤ) : ℝ) * evalMonomial16 μ t k)) /
        ((ruleDen : ℝ) * (1600 : ℝ) ^ 3) := by
    have h1 : ∀ r : Fin 9,
        ((ruleNum r : ℝ) / (ruleDen : ℝ)) *
          ((∑ k : Fin 16, (ruleTripleCoeff r k : ℝ) * evalMonomial16 μ t k) / (1600 : ℝ) ^ 3) =
        (∑ k : Fin 16, ((ruleNum r : ℝ) * (ruleTripleCoeff r k : ℝ)) * evalMonomial16 μ t k) /
          ((ruleDen : ℝ) * (1600 : ℝ) ^ 3) := by
      intro r
      rw [div_mul_div_comm, Finset.mul_sum]
      apply congrArg (· / ((ruleDen : ℝ) * (1600 : ℝ) ^ 3))
      apply Finset.sum_congr rfl; intro k _; ring
    simp_rw [h1, ← Finset.sum_div]
    apply congrArg (· / ((ruleDen : ℝ) * (1600 : ℝ) ^ 3))
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [← Finset.sum_mul]; push_cast; rfl
  rw [hcomb]
  have hzero : ∀ k : Fin 16, ((∑ r : Fin 9, ruleNum r * ruleTripleCoeff r k : ℤ) : ℝ) * evalMonomial16 μ t k = 0 := by
    intro k; rw [ruleTripleCoeff_annihilates k]; simp
  simp_rw [hzero, Finset.sum_const_zero, zero_div]

end InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds
