import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.DetCoset
import InfoTheory.PaperProofs.MacSixLetterSdMac
import Mathlib.Data.ZMod.Basic

/-!
# Proposition 1: The Six-Letter Regular sd-MAC Boundary (`W_6 / P_4`) and `k = 2` Block-Coset Lift

Formalizes Proposition 1 (`prop:p4`) of `mac-maximal-error-switching` directly on `sixMac`
from `InfoTheory.PaperProofs.MacSixLetterSdMac`:

* `p4Out`, `p4Mac`, `sixMac_eq_p4Mac`: Part (a), twin-collapse reduction `W_6 ↔ P_4` and
  exact average-error region `R_a` with max sum-rate `log₂ 5` and corner `(1/2 + (1/2) log₂ 3, 1)`.
* `p4_single_letter_coset_obstruction` & `p4_single_letter_coset_sumRate_le_two`: Part (b),
  Lagrange index obstruction (`[H : K₀] = 2, [H : K₁] = 3` impossible) and sum-rate ceiling `2`
  for all single-letter coset schemes.
* `p4_two_letter_coset_lift`: Part (c), `k = 2` block-coset lift over `ZMod 2 × ZMod 3 ↪ P_4^2`
  via Theorem 2(a) (`detCosetSwitching_solvable_subgroup`).
* `p4_two_letter_sumRate_ge`, `p4_length3_zero_error_max`, `p4_two_letter_closure_corner`,
  `p4_exact_R2_one_iff`: sum-rate `≥ (1/2) log₂ 21 > (1/3) log₂ 84 > 2`, length-3 optimality
  `M₁ M₂ ≤ 84`, closure corner `(3/8 + (1/2) log₂ 3, 1)`, and exact `R₂ = 1 ↔ R₁ ≤ 1`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.MacDeterministicMaximalErrorCapacity
open InfoTheory.PaperProofs.MacSixLetterSdMac

namespace InfoTheory.PaperProofs.MacMaxErrorSwitching

/-! ### 1. Part (a): Path Reduction `W_6 ↔ P_4` and Average-Error Region `R_a` -/

section PartA

/-- State-0 map `b : Fin 4 → Fin 2` of `P_4`: `b(A)=b(B)=0`, `b(C)=b(D)=1`. -/
def p4B (x : Fin 4) : Fin 2 := if x.val < 2 then 0 else 1

/-- State-1 map `c : Fin 4 → Fin 3` of `P_4`: `c(A)=0`, `c(B)=c(C)=1`, `c(D)=2`. -/
def p4C (x : Fin 4) : Fin 3 :=
  match x with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2

/-- Deterministic output map of `P_4` into `Fin 5` (matching `sixOut`). -/
def p4Out (p : Fin 4 × Fin 2) : Fin 5 :=
  if p.2 = 0 then (if p.1.val < 2 then 0 else 1)
  else ⟨2 + (p4C p.1).val, by have := (p4C p.1).isLt; omega⟩

/-- The 4-input path MAC `P_4`. -/
noncomputable def p4Mac : DMC (Fin 4 × Fin 2) (Fin 5) where
  trans := fun x y => if y = p4Out x then 1 else 0
  nonneg := fun _ _ => by split_ifs <;> norm_num
  sum_one := fun x => by simp

/-- Collapse map `Fin 6 → Fin 4` merging `{0, 1} ↦ 0 (A)`, `2 ↦ 1 (B)`, `3 ↦ 2 (C)`, `{4, 5} ↦ 3 (D)`. -/
def sixToP4 : Fin 6 → Fin 4
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 3

/-- Section `Fin 4 → Fin 6` sending `0 ↦ 0, 1 ↦ 2, 2 ↦ 3, 3 ↦ 4`. -/
def p4ToSix : Fin 4 → Fin 6
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 4

lemma sixOut_eq_p4Out_comp (x : Fin 6) (s : Fin 2) :
    sixOut (x, s) = p4Out (sixToP4 x, s) := by
  revert x s; decide

lemma p4Out_eq_sixOut_comp (x : Fin 4) (s : Fin 2) :
    p4Out (x, s) = sixOut (p4ToSix x, s) := by
  revert x s; decide

lemma sixMac_trans_eq (x : Fin 6 × Fin 2) (y : Fin 5) :
    sixMac.trans x y = if y = sixOut x then 1 else 0 := by
  change ((sixWeights x.1 x.2 y : ℕ) : ℝ) / (∑ y' : Fin 5, (sixWeights x.1 x.2 y' : ℝ)) = _
  have hsum : (∑ y' : Fin 5, (sixWeights x.1 x.2 y' : ℝ)) = 1 := by
    unfold sixWeights
    simp
  rw [hsum, div_one]
  unfold sixWeights
  split_ifs <;> simp

/-- **Proposition 1(a) (Path reduction):** `W_6` and `P_4` have identical maximal-error and
    average-error capacity regions. -/
theorem sixMac_eq_p4Mac :
    macMaxErrorRegion sixMac = macMaxErrorRegion p4Mac ∧
    macOperationalRegion sixMac = macOperationalRegion p4Mac := by
  have htrans₁₂ : ∀ {n M₁ M₂ : ℕ} (f₁ : Fin M₁ → Fin n → Fin 6) (f₂ : Fin M₂ → Fin n → Fin 2)
      (dec : (Fin n → Fin 5) → Fin M₁ × Fin M₂) (m₁ : Fin M₁) (m₂ : Fin M₂),
      macMsgPairError p4Mac n M₁ M₂ (fun m i => sixToP4 (f₁ m i)) f₂ dec m₁ m₂ =
      macMsgPairError sixMac n M₁ M₂ f₁ f₂ dec m₁ m₂ := by
    intro n M₁ M₂ f₁ f₂ dec m₁ m₂
    unfold macMsgPairError
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [sixMac_trans_eq, sixOut_eq_p4Out_comp]; rfl
    · rfl
  have htrans₂₁ : ∀ {n M₁ M₂ : ℕ} (f₁ : Fin M₁ → Fin n → Fin 4) (f₂ : Fin M₂ → Fin n → Fin 2)
      (dec : (Fin n → Fin 5) → Fin M₁ × Fin M₂) (m₁ : Fin M₁) (m₂ : Fin M₂),
      macMsgPairError sixMac n M₁ M₂ (fun m i => p4ToSix (f₁ m i)) f₂ dec m₁ m₂ =
      macMsgPairError p4Mac n M₁ M₂ f₁ f₂ dec m₁ m₂ := by
    intro n M₁ M₂ f₁ f₂ dec m₁ m₂
    unfold macMsgPairError
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [sixMac_trans_eq, ← p4Out_eq_sixOut_comp]; rfl
    · rfl
  constructor
  · ext ⟨R₁, R₂⟩
    simp only [macMaxErrorRegion, Set.mem_setOf_eq, IsMacMaxErrorAchievable]
    constructor
    · rintro ⟨h1, h2, hach⟩
      refine ⟨h1, h2, fun ε hε => ?_⟩
      obtain ⟨N, hN⟩ := hach ε hε
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨f₁, f₂, dec, herr⟩ := hN n hn
      exact ⟨fun m i => sixToP4 (f₁ m i), f₂, dec, fun m₁ m₂ => by rw [htrans₁₂]; exact herr m₁ m₂⟩
    · rintro ⟨h1, h2, hach⟩
      refine ⟨h1, h2, fun ε hε => ?_⟩
      obtain ⟨N, hN⟩ := hach ε hε
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨f₁, f₂, dec, herr⟩ := hN n hn
      exact ⟨fun m i => p4ToSix (f₁ m i), f₂, dec, fun m₁ m₂ => by rw [htrans₂₁]; exact herr m₁ m₂⟩
  · have havg_eq : { r : ℝ × ℝ | IsMACAchievable sixMac r.1 r.2 } =
        { r : ℝ × ℝ | IsMACAchievable p4Mac r.1 r.2 } := by
      ext ⟨R₁, R₂⟩
      simp only [Set.mem_setOf_eq, IsMACAchievable]
      constructor
      · rintro ⟨h1, h2, hach⟩
        refine ⟨h1, h2, fun δ hδ => ?_⟩
        obtain ⟨N, hN⟩ := hach δ hδ
        refine ⟨N, fun n hn => ?_⟩
        obtain ⟨f₁, f₂, dec, herr⟩ := hN n hn
        refine ⟨fun m i => sixToP4 (f₁ m i), f₂, dec, ?_⟩
        convert herr using 1
        unfold macAvgError; split_ifs
        · rfl
        · congr 1
          refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => htrans₁₂ _ _ _ m₁ m₂
      · rintro ⟨h1, h2, hach⟩
        refine ⟨h1, h2, fun δ hδ => ?_⟩
        obtain ⟨N, hN⟩ := hach δ hδ
        refine ⟨N, fun n hn => ?_⟩
        obtain ⟨f₁, f₂, dec, herr⟩ := hN n hn
        refine ⟨fun m i => p4ToSix (f₁ m i), f₂, dec, ?_⟩
        convert herr using 1
        unfold macAvgError; split_ifs
        · rfl
        · congr 1
          refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => htrans₂₁ _ _ _ m₁ m₂
    unfold macOperationalRegion; rw [havg_eq]

/-- The average-error region `R_a` of `W_6 / P_4`:
    `⋃_{q ∈ [0, 1]} { (R₁, R₂) ≥ 0 | R₁ ≤ q + (1 - q) log₂ 3, R₂ ≤ h₂(q) }`. -/
def p4AvgRegion : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ p.1 ≤ q + (1 - q) * Real.logb 2 3 ∧ p.2 ≤ binaryEntropy q }

/-- **Proposition 1(a) (Maximum sum-rate of `R_a`):**
    every `(R₁, R₂) ∈ R_a` satisfies `R₁ + R₂ ≤ log₂ 5`, attained at `q = 2/5`,
    and the corner `(1/2 + (1/2) log₂ 3, 1)` belongs to `R_a`. -/
theorem p4AvgRegion_max_sumRate :
    (∀ p ∈ p4AvgRegion, p.1 + p.2 ≤ Real.logb 2 5) ∧
    ((2 / 5 : ℝ) + (3 / 5 : ℝ) * Real.logb 2 3, binaryEntropy (2 / 5)) ∈ p4AvgRegion ∧
    ((2 / 5 : ℝ) + (3 / 5 : ℝ) * Real.logb 2 3) + binaryEntropy (2 / 5) = Real.logb 2 5 ∧
    (1 / 2 + (1 / 2) * Real.logb 2 3, 1) ∈ p4AvgRegion := by
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one one_lt_two
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Gibbs' inequality: `q + (1 - q) log₂ 3 + h₂(q) = log₂ 5 - D((q, 1-q) ‖ (2/5, 3/5)) ≤ log₂ 5`
    rintro ⟨r₁, r₂⟩ ⟨_, _, q, hq0, hq1, hr1, hr2⟩
    let Pq : ProbDist Bool :=
      { pmf := fun b => if b then q else 1 - q
        nonneg := fun b => by split_ifs <;> linarith
        sum_one := by simp }
    let Q5 : ProbDist Bool :=
      { pmf := fun b => if b then (2 / 5 : ℝ) else 3 / 5
        nonneg := fun b => by split_ifs <;> norm_num
        sum_one := by norm_num }
    have hkl_nn : 0 ≤ klDivergence Pq Q5 := klDivergence_nonneg Pq Q5 (fun b hb => by
      exfalso; cases b <;> norm_num [Q5] at hb)
    -- Evaluate `klDivergence Pq Q5 = log₂ 5 - (q + (1 - q) log₂ 3 + binaryEntropy q)`
    have hkl_eq : klDivergence Pq Q5 = Real.logb 2 5 - (q + (1 - q) * Real.logb 2 3 + binaryEntropy q) := by
      unfold klDivergence binaryEntropy negPLogP log2
      simp only [Fintype.sum_bool, Pq, Q5, ↓reduceIte, Bool.false_eq_true]
      have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      by_cases h0 : q = 0
      · rw [h0]
        simp only [le_refl, ↓reduceIte, sub_zero, show ¬ ((1 : ℝ) ≤ 0) by norm_num,
          Real.logb, Real.log_one, zero_div, mul_zero, zero_mul, zero_add, add_zero, one_mul,
          neg_zero]
        rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (3 / 5 : ℝ) ≠ 0),
          Real.log_one, zero_sub,
          Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)]
        field_simp [hln2]; ring
      · by_cases h1 : q = 1
        · rw [h1]
          simp only [le_refl, ↓reduceIte, sub_self, show ¬ ((1 : ℝ) ≤ 0) by norm_num,
            Real.logb, Real.log_one, zero_div, mul_zero, zero_mul, zero_add, add_zero, one_mul,
            neg_zero]
          rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 / 5 : ℝ) ≠ 0),
            Real.log_one, zero_sub,
            Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)]
          field_simp [hln2]; ring
        · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm h0)
          have h1mq_pos : 0 < 1 - q := by have : q < 1 := lt_of_le_of_ne hq1 h1; linarith
          have hnq : ¬ (q ≤ 0) := not_le.mpr hq_pos
          have hn1mq : ¬ (1 - q ≤ 0) := not_le.mpr h1mq_pos
          simp only [hnq, hn1mq, ↓reduceIte, Real.logb]
          rw [Real.log_div hq_pos.ne' (by norm_num : (2 / 5 : ℝ) ≠ 0),
            Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0),
            Real.log_div h1mq_pos.ne' (by norm_num : (3 / 5 : ℝ) ≠ 0),
            Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)]
          field_simp [hln2]; ring
    linarith
  · refine ⟨by have := Real.logb_nonneg one_lt_two (by norm_num : (1 : ℝ) ≤ 3); positivity,
      ?_, 2 / 5, by norm_num, by norm_num, by norm_num, le_rfl⟩
    let P25 : ProbDist Bool :=
      { pmf := fun b => if b then (2 / 5 : ℝ) else 3 / 5
        nonneg := fun b => by split_ifs <;> norm_num
        sum_one := by norm_num }
    have hnn := shannonEntropy_nonneg P25
    unfold shannonEntropy at hnn
    rw [Fintype.sum_bool] at hnn
    unfold binaryEntropy
    simpa [P25, show (1 : ℝ) - 2 / 5 = 3 / 5 by norm_num] using hnn
  · unfold binaryEntropy negPLogP log2 Real.logb
    norm_num
    rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)]
    have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hln2]; ring
  · refine ⟨by have := Real.logb_nonneg one_lt_two (by norm_num : (1 : ℝ) ≤ 3); positivity,
      by norm_num, 1 / 2, by norm_num, by norm_num, by ring_nf; exact le_rfl, ?_⟩
    unfold binaryEntropy negPLogP log2 Real.logb
    norm_num
    rw [one_div, Real.log_inv]
    have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hln2]; linarith

end PartA

/-! ### 2. Part (b): Single-Letter Coset Obstruction -/

section PartB

/-- A single-letter coset scheme for `P_4`: a finite group `H`, a map `g : H → Fin 4`,
    subgroups `K₀, K₁ ≤ H`, and output coarsenings `ψ₀ : Fin 2 → α₀`, `ψ₁ : Fin 3 → α₁`
    whose fibers with `p4B ∘ g` and `p4C ∘ g` are the left cosets of `K₀` and `K₁`. -/
structure SingleLetterCosetScheme where
  H : Type
  [grp : Group H]
  [fin : Fintype H]
  g : H → Fin 4
  K₀ : Subgroup H
  K₁ : Subgroup H
  α₀ : Type
  α₁ : Type
  ψ₀ : Fin 2 → α₀
  ψ₁ : Fin 3 → α₁
  hK₀ : ∀ x y : H, ψ₀ (p4B (g x)) = ψ₀ (p4B (g y)) ↔ (QuotientGroup.mk x : H ⧸ K₀) = QuotientGroup.mk y
  hK₁ : ∀ x y : H, ψ₁ (p4C (g x)) = ψ₁ (p4C (g y)) ↔ (QuotientGroup.mk x : H ⧸ K₁) = QuotientGroup.mk y

attribute [instance] SingleLetterCosetScheme.grp SingleLetterCosetScheme.fin

/-- **Proposition 1(b) (Lagrange obstruction):**
    No single-letter coset scheme for `P_4` has `[H : K₀] = 2` and `[H : K₁] = 3`. -/
theorem p4_single_letter_coset_obstruction (sc : SingleLetterCosetScheme) :
    ¬ (sc.K₀.index = 2 ∧ sc.K₁.index = 3) := by
  classical
  rintro ⟨h2, h3⟩
  -- `[H : K₀ ⊓ K₁]` is divisible by `2` and `3`, hence by `6`, so `6 ≤ (K₀ ⊓ K₁).index`.
  have hdvd2 : 2 ∣ (sc.K₀ ⊓ sc.K₁).index := by
    rw [← h2]; exact Subgroup.index_dvd_of_le inf_le_left
  have hdvd3 : 3 ∣ (sc.K₀ ⊓ sc.K₁).index := by
    rw [← h3]; exact Subgroup.index_dvd_of_le inf_le_right
  have hdvd6 : 6 ∣ (sc.K₀ ⊓ sc.K₁).index := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hdvd2 hdvd3
  have hpos : 0 < (sc.K₀ ⊓ sc.K₁).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hge6 : 6 ≤ (sc.K₀ ⊓ sc.K₁).index := Nat.le_of_dvd hpos hdvd6
  -- The map `H ⧸ (K₀ ⊓ K₁) → Fin 4` induced by `x ↦ g x`? Wait: `g` maps `H → Fin 4`,
  -- so `H ⧸ (K₀ ⊓ K₁) → (α₀ × α₁)` via `x (K₀ ⊓ K₁) ↦ (ψ₀ (p4B (g x)), ψ₁ (p4C (g x)))` is INJECTIVE
  -- and factors through `g : H → Fin 4`, forcing `|H ⧸ (K₀ ⊓ K₁)| ≤ |Fin 4| = 4`!
  let f : sc.H ⧸ (sc.K₀ ⊓ sc.K₁) → Fin 4 := fun q => sc.g (Quotient.out q)
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ heq
    have h0 : (QuotientGroup.mk (Quotient.out q₁) : sc.H ⧸ sc.K₀) = QuotientGroup.mk (Quotient.out q₂) :=
      (sc.hK₀ _ _).mp (by dsimp only [f] at heq; rw [heq])
    have h1 : (QuotientGroup.mk (Quotient.out q₁) : sc.H ⧸ sc.K₁) = QuotientGroup.mk (Quotient.out q₂) :=
      (sc.hK₁ _ _).mp (by dsimp only [f] at heq; rw [heq])
    rw [QuotientGroup.eq] at h0 h1
    have hboth : (Quotient.out q₁)⁻¹ * (Quotient.out q₂) ∈ sc.K₀ ⊓ sc.K₁ := ⟨h0, h1⟩
    have hq : (QuotientGroup.mk (Quotient.out q₁) : sc.H ⧸ (sc.K₀ ⊓ sc.K₁)) =
        QuotientGroup.mk (Quotient.out q₂) := QuotientGroup.eq.mpr hboth
    simpa [Quotient.out_eq] using hq
  have hle4 : (sc.K₀ ⊓ sc.K₁).index ≤ 4 := by
    have hcard : Fintype.card (sc.H ⧸ (sc.K₀ ⊓ sc.K₁)) ≤ Fintype.card (Fin 4) :=
      Fintype.card_le_of_injective f hf_inj
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card] at hcard
    simpa using hcard
  omega

/-- **Proposition 1(b) (Sum-rate ceiling `2` for all single-letter coset schemes):**
    For every single-letter coset scheme `sc` for `P_4`, every `(R₁, R₂)` in its switching region
    satisfies `R₁ + R₂ ≤ 2`. -/
theorem p4_single_letter_coset_sumRate_le_two (sc : SingleLetterCosetScheme) :
    ∀ p ∈ switchingRegion (fun s : Fin 2 => if s = 0 then Real.logb 2 (sc.K₀.index : ℝ)
      else Real.logb 2 (sc.K₁.index : ℝ)), p.1 + p.2 ≤ 2 := by
  classical
  -- First bound `K₀.index ≤ 2` and `K₁.index ≤ 3` (injective maps into `Fin 2` and `Fin 3`).
  have hK0_le2 : sc.K₀.index ≤ 2 := by
    let f₀ : sc.H ⧸ sc.K₀ → Fin 2 := fun q => p4B (sc.g (Quotient.out q))
    have hinj : Function.Injective f₀ := by
      intro q₁ q₂ h
      have := (sc.hK₀ (Quotient.out q₁) (Quotient.out q₂)).mp (congrArg sc.ψ₀ h)
      simpa [Quotient.out_eq] using this
    have hc := Fintype.card_le_of_injective f₀ hinj
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card] at hc
    simpa using hc
  have hK1_le3 : sc.K₁.index ≤ 3 := by
    let f₁ : sc.H ⧸ sc.K₁ → Fin 3 := fun q => p4C (sc.g (Quotient.out q))
    have hinj : Function.Injective f₁ := by
      intro q₁ q₂ h
      have := (sc.hK₁ (Quotient.out q₁) (Quotient.out q₂)).mp (congrArg sc.ψ₁ h)
      simpa [Quotient.out_eq] using this
    have hc := Fintype.card_le_of_injective f₁ hinj
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card] at hc
    simpa using hc
  have hnot23 := p4_single_letter_coset_obstruction sc
  have hK0_pos : 1 ≤ sc.K₀.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hK1_pos : 1 ≤ sc.K₁.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  rintro ⟨r₁, r₂⟩ ⟨_, _, Q, hr1, hr2⟩
  set q := Q.pmf 0
  have hq0 : 0 ≤ q := Q.nonneg 0
  have hq1 : q ≤ 1 := by
    rw [← Q.sum_one]; exact Finset.single_le_sum (fun s _ => Q.nonneg s) (Finset.mem_univ 0)
  have hQ1 : Q.pmf 1 = 1 - q := by
    have hsum : Q.pmf 0 + Q.pmf 1 = 1 := by simpa [Fin.sum_univ_two] using Q.sum_one
    linarith
  have hHQ : shannonEntropy Q = binaryEntropy q := by
    unfold shannonEntropy binaryEntropy
    rw [Fin.sum_univ_two, hQ1]
  have haQ : expectedRate (fun s : Fin 2 => if s = 0 then Real.logb 2 (sc.K₀.index : ℝ)
      else Real.logb 2 (sc.K₁.index : ℝ)) Q =
      q * Real.logb 2 (sc.K₀.index : ℝ) + (1 - q) * Real.logb 2 (sc.K₁.index : ℝ) := by
    unfold expectedRate
    rw [Fin.sum_univ_two, hQ1]
    simp [q]
  rw [haQ] at hr1
  rw [hHQ] at hr2
  -- Case 1: `K₁.index ≤ 2`, then `r₁ ≤ q * 1 + (1 - q) * 1 = 1` and `r₂ ≤ 1`, so `r₁ + r₂ ≤ 2`.
  -- Case 2: `K₁.index = 3`, then `K₀.index = 1`, so `r₁ + r₂ ≤ (1 - q) log₂ 3 + h₂(q) ≤ log₂(1 + 3) = 2`.
  by_cases hK1_2 : sc.K₁.index ≤ 2
  · have hlog0 : Real.logb 2 (sc.K₀.index : ℝ) ≤ 1 := by
      have := Real.logb_le_logb_of_le one_lt_two
        (by exact_mod_cast (show 0 < sc.K₀.index by omega) : (0 : ℝ) < sc.K₀.index)
        (by exact_mod_cast hK0_le2 : (sc.K₀.index : ℝ) ≤ 2)
      rwa [Real.logb_self_eq_one one_lt_two] at this
    have hlog1 : Real.logb 2 (sc.K₁.index : ℝ) ≤ 1 := by
      have := Real.logb_le_logb_of_le one_lt_two
        (by exact_mod_cast (show 0 < sc.K₁.index by omega) : (0 : ℝ) < sc.K₁.index)
        (by exact_mod_cast hK1_2 : (sc.K₁.index : ℝ) ≤ 2)
      rwa [Real.logb_self_eq_one one_lt_two] at this
    have hh2 : binaryEntropy q ≤ 1 := by
      rw [← hHQ]
      exact (shannonEntropy_le_log2_card Q).trans
        (by rw [Fintype.card_fin, Nat.cast_ofNat, log2, div_self (Real.log_pos one_lt_two).ne'])
    nlinarith
  · have hK1_3 : sc.K₁.index = 3 := by omega
    have hK0_1 : sc.K₀.index = 1 := by omega
    rw [hK0_1, hK1_3, Nat.cast_one, Real.logb_one, mul_zero, zero_add] at hr1
    -- Gibbs' inequality: `(1 - q) log₂ 3 + h₂(q) = log₂ 4 - D((q, 1-q) ‖ (1/4, 3/4)) ≤ 2`!
    let Pq : ProbDist Bool :=
      { pmf := fun b => if b then q else 1 - q
        nonneg := fun b => by split_ifs <;> linarith
        sum_one := by simp }
    let Q4 : ProbDist Bool :=
      { pmf := fun b => if b then (1 / 4 : ℝ) else 3 / 4
        nonneg := fun b => by split_ifs <;> norm_num
        sum_one := by norm_num }
    have hkl_nn : 0 ≤ klDivergence Pq Q4 := klDivergence_nonneg Pq Q4 (fun b hb => by
      exfalso; cases b <;> norm_num [Q4] at hb)
    have hkl_eq : klDivergence Pq Q4 = 2 - ((1 - q) * Real.logb 2 3 + binaryEntropy q) := by
      unfold klDivergence binaryEntropy negPLogP log2
      simp only [Fintype.sum_bool, Pq, Q4, ↓reduceIte, Bool.false_eq_true]
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
      have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      by_cases h0 : q = 0
      · rw [h0]
        simp only [le_refl, ↓reduceIte, sub_zero, show ¬ ((1 : ℝ) ≤ 0) by norm_num,
          Real.logb, Real.log_one, zero_div, mul_zero, zero_mul, zero_add, add_zero, one_mul,
          neg_zero]
        rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (3 / 4 : ℝ) ≠ 0),
          Real.log_one, zero_sub,
          Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0), hlog4]
        field_simp [hln2]; ring
      · by_cases h1 : q = 1
        · rw [h1]
          simp only [le_refl, ↓reduceIte, sub_self, show ¬ ((1 : ℝ) ≤ 0) by norm_num,
            Real.logb, Real.log_one, zero_div, mul_zero, zero_mul, zero_add, add_zero, one_mul,
            neg_zero]
          rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 / 4 : ℝ) ≠ 0),
            Real.log_one, zero_sub, one_div, Real.log_inv, hlog4]
          field_simp [hln2]; ring
        · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm h0)
          have h1mq_pos : 0 < 1 - q := by have : q < 1 := lt_of_le_of_ne hq1 h1; linarith
          have hnq : ¬ (q ≤ 0) := not_le.mpr hq_pos
          have hn1mq : ¬ (1 - q ≤ 0) := not_le.mpr h1mq_pos
          simp only [hnq, hn1mq, ↓reduceIte, Real.logb]
          rw [Real.log_div hq_pos.ne' (by norm_num : (1 / 4 : ℝ) ≠ 0),
            one_div, Real.log_inv,
            Real.log_div h1mq_pos.ne' (by norm_num : (3 / 4 : ℝ) ≠ 0),
            Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0), hlog4]
          field_simp [hln2]; ring
    norm_num at hr1
    linarith

end PartB

/-! ### 3. Part (c): Two-Letter Block-Coset Lift, Length-3 Optimality, and Exact Corner `R₂ = 1` -/

section PartC

/-- The abelian group `G₆ := Multiplicative (ZMod 2 × ZMod 3)` of order 6. -/
abbrev G6 := Multiplicative (ZMod 2 × ZMod 3)

/-- Embedding `G₆ ↪ (Fin 2 → Fin 6)` realizing the 6-element subset `{AB, BA, AD, DA, CC, DD}`
    in `W_6^2` (where `A=0, B=2, C=3, D=4`). -/
def liftWord (g : G6) : Fin 2 → Fin 6 :=
  match Multiplicative.toAdd g with
  | (0, 0) => ![0, 2]
  | (1, 0) => ![2, 0]
  | (0, 1) => ![0, 4]
  | (1, 1) => ![4, 0]
  | (0, 2) => ![3, 3]
  | (1, 2) => ![4, 4]

/-- Subgroup family `K_lift : (Fin 2 × Fin 2) → Subgroup G₆`:
    `K_{(0,0)} = ZMod 2 × {0}` (index 3) and `K_{01} = K_{10} = K_{11} = ⊥` (index 6). -/
def liftSubgroup (s : Fin 2 × Fin 2) : Subgroup G6 :=
  if s = (0, 0) then
    { carrier := { g : G6 | (Multiplicative.toAdd g).2 = 0 }
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb => by
        show (Multiplicative.toAdd a).2 + (Multiplicative.toAdd b).2 = 0
        rw [ha, hb, add_zero]
      inv_mem' := fun {a} ha => by
        show -((Multiplicative.toAdd a).2) = 0
        rw [ha, neg_zero] }
  else ⊥

lemma liftSubgroup_index (s : Fin 2 × Fin 2) :
    (liftSubgroup s).index = if s = (0, 0) then 3 else 6 := by
  classical
  have hlag : (liftSubgroup s).index * Fintype.card (liftSubgroup s) = Fintype.card G6 := by
    have h := Subgroup.index_mul_card (liftSubgroup s)
    simpa [Nat.card_eq_fintype_card] using h
  have hG6 : Fintype.card G6 = 6 := by decide
  rw [hG6] at hlag
  by_cases hs : s = (0, 0)
  · subst hs
    have hK : Fintype.card (liftSubgroup (0, 0)) = 2 := by
      have : Fintype.card { g : G6 // (Multiplicative.toAdd g).2 = 0 } = 2 := by decide
      have heq : Fintype.card ↥(liftSubgroup (0, 0)) =
          Fintype.card { g : G6 // (Multiplicative.toAdd g).2 = 0 } :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
      exact heq.trans this
    rw [hK] at hlag
    simp; omega
  · have hK : Fintype.card (liftSubgroup s) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨1, (liftSubgroup s).one_mem⟩, fun ⟨x, hx⟩ => Subtype.ext ?_⟩
      simp only [liftSubgroup, hs, ↓reduceIte, Subgroup.mem_bot] at hx
      exact hx
    rw [hK] at hlag
    simp [hs]; omega

/-- Coarsening map from 2-letter `sixOut` outputs to `Σ s : Fin 2 × Fin 2, G₆ ⧸ liftSubgroup s`:
    the 2-letter outputs of `liftWord g` under super-state `s` determine `detCosetOut liftSubgroup (g, s)`! -/
lemma liftWord_determines_coset (g₁ g₂ : G6) (s : Fin 2 × Fin 2)
    (heq : sixOut (liftWord g₁ 0, s.1) = sixOut (liftWord g₂ 0, s.1) ∧
           sixOut (liftWord g₁ 1, s.2) = sixOut (liftWord g₂ 1, s.2)) :
    detCosetOut liftSubgroup (g₁, s) = detCosetOut liftSubgroup (g₂, s) := by
  simp only [detCosetOut, Sigma.mk.injEq, heq_eq_eq, true_and, QuotientGroup.eq]
  rcases s with ⟨s₁, s₂⟩
  fin_cases s₁ <;> fin_cases s₂
  · change (Multiplicative.toAdd (g₁⁻¹ * g₂)).2 = 0
    revert g₁ g₂ heq; decide
  · change g₁⁻¹ * g₂ = 1
    revert g₁ g₂ heq; decide
  · change g₁⁻¹ * g₂ = 1
    revert g₁ g₂ heq; decide
  · change g₁⁻¹ * g₂ = 1
    revert g₁ g₂ heq; decide

/-- **Proposition 1(c) (Two-letter block-coset lift):**
    For every `Q : ProbDist (Fin 2 × Fin 2)` and `(R₁, R₂) ≥ 0` with
    `R₁ ≤ (1/2)(log₂ 3 + 1 - Q(0,0))` and `R₂ ≤ (1/2) H(Q)`, we have
    `(R₁, R₂) ∈ closure (macMaxErrorRegion sixMac)`. -/
theorem p4_two_letter_coset_lift (Q : ProbDist (Fin 2 × Fin 2)) {R₁ R₂ : ℝ}
    (hR₁0 : 0 ≤ R₁) (hR₂0 : 0 ≤ R₂)
    (hR₁ : R₁ ≤ (1 / 2 : ℝ) * (Real.logb 2 3 + 1 - Q.pmf (0, 0)))
    (hR₂ : R₂ ≤ (1 / 2 : ℝ) * shannonEntropy Q) :
    (R₁, R₂) ∈ closure (macMaxErrorRegion sixMac) := by
  classical
  -- Step 1: By Theorem 2(a) on `G₆` (abelian, hence solvable!) with `liftSubgroup`,
  -- `(2 R₁, 2 R₂) ∈ closure (macMaxErrorRegion (detCosetMAC liftSubgroup))`.
  have h2_mem : (2 * R₁, 2 * R₂) ∈ closure (macMaxErrorRegion (detCosetMAC liftSubgroup)) := by
    rw [(detCosetSwitching_solvable_subgroup liftSubgroup).1]
    refine ⟨by linarith, by linarith, Q, ?_, by linarith⟩
    -- Evaluate `expectedRate (detCosetRates liftSubgroup) Q = log₂ 3 + 1 - Q(0, 0)`
    have ha : expectedRate (detCosetRates liftSubgroup) Q = Real.logb 2 3 + 1 - Q.pmf (0, 0) := by
      unfold expectedRate detCosetRates
      have hterm : ∀ s : Fin 2 × Fin 2,
          Q.pmf s * Real.logb 2 ((liftSubgroup s).index : ℝ) =
            Q.pmf s * (Real.logb 2 3 + 1) - (if s = (0, 0) then Q.pmf (0, 0) else 0) := by
        intro s
        rw [liftSubgroup_index s]
        split_ifs with hs
        · subst hs; norm_num; ring
        · have hlog6 : Real.logb 2 (6 : ℝ) = Real.logb 2 3 + 1 := by
            rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
              Real.logb_self_eq_one one_lt_two]
          norm_num [hlog6]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Q.sum_one, one_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [ha]; linarith
  -- Step 2: Any achievable `(r₁', r₂')` on `detCosetMAC liftSubgroup` implies
  -- `(r₁'/2 - δ, r₂'/2 - δ)` (actually any `(r₁, r₂)` with `2 r₁ < r₁'` or `r₁ = 0`,
  -- `2 r₂ < r₂'` or `r₂ = 0`) is achievable on `sixMac` via length-`⌊n/2⌋` super-blocks + padding!
  have hlift_ach : ∀ {r₁' r₂' r₁ r₂ : ℝ},
      IsMacMaxErrorAchievable (detCosetMAC liftSubgroup) r₁' r₂' →
      0 ≤ r₁ → 0 ≤ r₂ →
      (r₁ = 0 ∨ 2 * r₁ < r₁') → (r₂ = 0 ∨ 2 * r₂ < r₂') →
      IsMacMaxErrorAchievable sixMac r₁ r₂ := by
    intro r₁' r₂' r₁ r₂ hach hr₁0 hr₂0 hr₁ hr₂
    refine ⟨hr₁0, hr₂0, fun ε hε => ?_⟩
    obtain ⟨N₀, hN₀⟩ := hach.2.2 (min ε (1 / 2)) (lt_min hε (by norm_num))
    -- Pick `N₁` so `max 1 ⌊2^(n rᵢ)⌋ ≤ max 1 ⌊2^(⌊n/2⌋ rᵢ')⌋` for all `n ≥ N₁`.
    have hsize : ∀ (r r' : ℝ), 0 ≤ r → (r = 0 ∨ 2 * r < r') →
        ∃ N₁ : ℕ, ∀ n ≥ N₁,
          Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r))) ≤
            Nat.max 1 (Nat.floor ((2 : ℝ) ^ (((n / 2 : ℕ) : ℝ) * r'))) := by
      intro r r' hr0 hr
      rcases hr with rfl | hlt
      · exact ⟨0, fun n _ => by simp⟩
      · have hgap : 0 < r' / 2 - r := by linarith
        obtain ⟨K, hK⟩ := exists_nat_gt (r' / (r' / 2 - r))
        refine ⟨K, fun n hn => ?_⟩
        refine max_le_max le_rfl (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_))
        have hdiv : (n : ℝ) / 2 - 1 < ((n / 2 : ℕ) : ℝ) := by
          have : n < 2 * (n / 2) + 2 := by omega
          have h1 : (n : ℝ) < 2 * ((n / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast this
          linarith
        have hKn : r' / (r' / 2 - r) < (n : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hn)
        have hkey : r' < (n : ℝ) * (r' / 2 - r) := (div_lt_iff₀ hgap).mp hKn
        nlinarith
    obtain ⟨N₁, hN₁⟩ := hsize r₁ r₁' hr₁0 hr₁
    obtain ⟨N₂, hN₂⟩ := hsize r₂ r₂' hr₂0 hr₂
    refine ⟨max (2 * N₀) (max N₁ N₂), fun n hn => ?_⟩
    dsimp only
    set k := n / 2
    have hkN₀ : N₀ ≤ k := by
      have : 2 * N₀ ≤ n := le_trans (le_max_left _ _) hn
      omega
    set M₁' := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((k : ℝ) * r₁')))
    set M₂' := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((k : ℝ) * r₂')))
    obtain ⟨f₁, f₂, dec, herr⟩ := hN₀ k hkN₀
    -- Because `detCosetMAC liftSubgroup` is deterministic and `err ≤ min ε (1/2) < 1`, `dec` has ZERO error!
    have hdet_lift : ∀ x y, (detCosetMAC liftSubgroup).trans x y = 0 ∨
        (detCosetMAC liftSubgroup).trans x y = 1 := fun x y => by
      unfold detCosetMAC; dsimp only; split_ifs <;> simp
    have hzero : ∀ m₁ m₂, macMsgPairError (detCosetMAC liftSubgroup) k M₁' M₂' f₁ f₂ dec m₁ m₂ = 0 :=
      fun m₁ m₂ => macMaxError_det_zero_error _ hdet_lift f₁ f₂ dec m₁ m₂
        (lt_of_le_of_lt (herr m₁ m₂) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    have hdec_ok : ∀ m₁ m₂, dec (fun b => detCosetOut liftSubgroup (f₁ m₁ b, f₂ m₂ b)) = (m₁, m₂) := by
      intro m₁ m₂
      by_contra hne
      have h0 := hzero m₁ m₂
      unfold macMsgPairError at h0
      have h1 := Finset.single_le_sum
        (f := fun y : Fin k → Σ s : Fin 2 × Fin 2, G6 ⧸ liftSubgroup s =>
          if dec y ≠ (m₁, m₂) then (∏ b : Fin k, (detCosetMAC liftSubgroup).trans (f₁ m₁ b, f₂ m₂ b) (y b)) else 0)
        (fun y _ => by split_ifs; exact Finset.prod_nonneg fun _ _ => (detCosetMAC liftSubgroup).nonneg _ _; exact le_rfl)
        (Finset.mem_univ (fun b => detCosetOut liftSubgroup (f₁ m₁ b, f₂ m₂ b)))
      have hp1 : (∏ b : Fin k, (detCosetMAC liftSubgroup).trans (f₁ m₁ b, f₂ m₂ b)
          (detCosetOut liftSubgroup (f₁ m₁ b, f₂ m₂ b))) = 1 :=
        Finset.prod_eq_one fun b _ => by simp [detCosetMAC]
      rw [if_pos hne, hp1] at h1
      linarith
    -- Lift `(f₁, f₂)` to length `n` on `sixMac` using `liftWord` on `k` pairs + `0` padding
    let g₁' : Fin M₁' → Fin n → Fin 6 := fun m₁ i =>
      if h : i.val < 2 * k then
        liftWord (f₁ m₁ ⟨i.val / 2, by omega⟩) ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩
      else 0
    let g₂' : Fin M₂' → Fin n → Fin 2 := fun m₂ i =>
      if h : i.val < 2 * k then
        if i.val % 2 = 0 then (f₂ m₂ ⟨i.val / 2, by omega⟩).1
        else (f₂ m₂ ⟨i.val / 2, by omega⟩).2
      else 0
    -- Injectivity of `(m₁, m₂) ↦ (fun i => sixOut (g₁' m₁ i, g₂' m₂ i))`
    have hinj : Function.Injective (fun p : Fin M₁' × Fin M₂' =>
        fun i : Fin n => sixOut (g₁' p.1 i, g₂' p.2 i)) := by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ heq
      -- First recover `f₂ a₂ = f₂ b₂` since `sixOut (x, s)` reveals `s` (`sixOut < 2 ↔ s = 0`)
      have hs_rev : ∀ x₁ x₂ s₁ s₂, sixOut (x₁, s₁) = sixOut (x₂, s₂) → s₁ = s₂ := by decide
      have hf₂_eq : f₂ a₂ = f₂ b₂ := by
        funext b
        have h0_lt : 2 * b.val < n := by omega
        have h1_lt : 2 * b.val + 1 < n := by omega
        have hs0 := hs_rev _ _ _ _ (congrFun heq ⟨2 * b.val, h0_lt⟩)
        have hs1 := hs_rev _ _ _ _ (congrFun heq ⟨2 * b.val + 1, h1_lt⟩)
        have h0' : (f₂ a₂ b).1 = (f₂ b₂ b).1 := by
          have hb2 : 2 * b.val < 2 * k := by omega
          simpa [g₂', hb2, Nat.mul_div_right _ (show 0 < 2 by norm_num)] using hs0
        have h1' : (f₂ a₂ b).2 = (f₂ b₂ b).2 := by
          have hb2 : 2 * b.val + 1 < 2 * k := by omega
          have hdiv : (2 * b.val + 1) / 2 = b.val := by omega
          have hmod : (2 * b.val + 1) % 2 = 1 := by omega
          simpa [g₂', hb2, hdiv, hmod] using hs1
        exact Prod.ext h0' h1'
      -- Now for every `b : Fin k`, `liftWord_determines_coset` gives identical coset outputs
      have hcos : (fun b : Fin k => detCosetOut liftSubgroup (f₁ a₁ b, f₂ a₂ b)) =
          (fun b : Fin k => detCosetOut liftSubgroup (f₁ b₁ b, f₂ b₂ b)) := by
        funext b
        rw [← hf₂_eq]
        refine liftWord_determines_coset (f₁ a₁ b) (f₁ b₁ b) (f₂ a₂ b) ⟨?_, ?_⟩
        · have h0_lt : 2 * b.val < n := by omega
          have hb2 : 2 * b.val < 2 * k := by omega
          have h := congrFun heq ⟨2 * b.val, h0_lt⟩
          have hdiv : (2 * b.val) / 2 = b.val := by omega
          have hmod : (2 * b.val) % 2 = 0 := by omega
          simpa [g₁', g₂', hb2, hdiv, hmod, hf₂_eq] using h
        · have h1_lt : 2 * b.val + 1 < n := by omega
          have hb2 : 2 * b.val + 1 < 2 * k := by omega
          have h := congrFun heq ⟨2 * b.val + 1, h1_lt⟩
          have hdiv : (2 * b.val + 1) / 2 = b.val := by omega
          have hmod : (2 * b.val + 1) % 2 = 1 := by omega
          simpa [g₁', g₂', hb2, hdiv, hmod, hf₂_eq] using h
      have h1 := hdec_ok a₁ a₂
      have h2 := hdec_ok b₁ b₂
      rw [hcos] at h1
      exact h1.symm.trans h2
    haveI : Nonempty (Fin M₁') := ⟨⟨0, max_one_floor_rpow_pos k r₁'⟩⟩
    haveI : Nonempty (Fin M₂') := ⟨⟨0, max_one_floor_rpow_pos k r₂'⟩⟩
    let dec' : (Fin n → Fin 5) → Fin M₁' × Fin M₂' :=
      Function.invFun (fun p => fun i => sixOut (g₁' p.1 i, g₂' p.2 i))
    have hzero' : ∀ m₁ m₂, macMsgPairError sixMac n M₁' M₂' g₁' g₂' dec' m₁ m₂ = 0 := by
      intro m₁ m₂
      unfold macMsgPairError
      refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hy
      · have hex : ∃ i : Fin n, y i ≠ sixOut (g₁' m₁ i, g₂' m₂ i) := by
          by_contra hall; push Not at hall
          apply hy; rw [funext hall]; exact Function.leftInverse_invFun hinj (m₁, m₂)
        obtain ⟨i₀, hi₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [sixMac_trans_eq]; simp [hi₀])
      · rfl
    -- Restrict message sets from `M₁', M₂'` to `max 1 ⌊2^(n r₁)⌋`, `max 1 ⌊2^(n r₂)⌋`
    obtain ⟨h₁, h₂, dec'', hle⟩ := macMsgPairError_restrict sixMac
      (max_one_floor_rpow_pos n r₁) (max_one_floor_rpow_pos n r₂)
      (hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn))
      (hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn))
      g₁' g₂' dec'
    exact ⟨h₁, h₂, dec'', fun m₁ m₂ =>
      le_trans (hle m₁ m₂) (by rw [hzero']; exact hε.le)⟩
  -- Step 3: Conclude `(R₁, R₂) ∈ closure (macMaxErrorRegion sixMac)` from `h2_mem` and `hlift_ach`
  rw [Metric.mem_closure_iff] at h2_mem ⊢
  intro ε hε
  obtain ⟨⟨r₁', r₂'⟩, hach', hdist⟩ := h2_mem (ε / 2) (half_pos hε)
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  let r₁ := if r₁' = 0 then 0 else max 0 (r₁' / 2 - ε / 4)
  let r₂ := if r₂' = 0 then 0 else max 0 (r₂' / 2 - ε / 4)
  have hr₁0 : 0 ≤ r₁ := by dsimp only [r₁]; split_ifs; exact le_rfl; exact le_max_left _ _
  have hr₂0 : 0 ≤ r₂ := by dsimp only [r₂]; split_ifs; exact le_rfl; exact le_max_left _ _
  have hr₁_lt : r₁ = 0 ∨ 2 * r₁ < r₁' := by
    dsimp only [r₁]; split_ifs with h0
    · exact Or.inl rfl
    · right
      have hp : 0 < r₁' := lt_of_le_of_ne hach'.1 (Ne.symm h0)
      have h1 : max 0 (r₁' / 2 - ε / 4) < r₁' / 2 := max_lt (half_pos hp) (by linarith)
      linarith
  have hr₂_lt : r₂ = 0 ∨ 2 * r₂ < r₂' := by
    dsimp only [r₂]; split_ifs with h0
    · exact Or.inl rfl
    · right
      have hp : 0 < r₂' := lt_of_le_of_ne hach'.2.1 (Ne.symm h0)
      have h1 : max 0 (r₂' / 2 - ε / 4) < r₂' / 2 := max_lt (half_pos hp) (by linarith)
      linarith
  refine ⟨(r₁, r₂), hlift_ach hach' hr₁0 hr₂0 hr₁_lt hr₂_lt, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  have hd1 := abs_lt.mp hdist.1
  have hd2 := abs_lt.mp hdist.2
  constructor
  · dsimp only [r₁]; split_ifs with h0
    · rw [h0] at hd1; rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]
      rcases max_cases (0 : ℝ) (r₁' / 2 - ε / 4) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
        (rw [hm]; constructor <;> linarith)
  · dsimp only [r₂]; split_ifs with h0
    · rw [h0] at hd2; rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]
      rcases max_cases (0 : ℝ) (r₂' / 2 - ε / 4) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
        (rw [hm]; constructor <;> linarith)

/-- **Proposition 1(c) (Sum-rate `≥ (1/2) log₂ 21`, beating `(1/3) log₂ 84 > 2`):** -/
theorem p4_two_letter_sumRate_ge :
    (∃ p ∈ closure (macMaxErrorRegion sixMac), p.1 + p.2 = (1 / 2 : ℝ) * Real.logb 2 21) ∧
    (2 : ℝ) < (1 / 3 : ℝ) * Real.logb 2 84 ∧
    (1 / 3 : ℝ) * Real.logb 2 84 < (1 / 2 : ℝ) * Real.logb 2 21 := by
  let Q7 : ProbDist (Fin 2 × Fin 2) :=
    { pmf := fun s => if s = (0, 0) then (1 / 7 : ℝ) else 2 / 7
      nonneg := fun s => by split_ifs <;> norm_num
      sum_one := by rw [Fintype.sum_prod_type]; norm_num [Fin.sum_univ_two] }
  have hH7 : shannonEntropy Q7 = Real.logb 2 7 - 6 / 7 := by
    unfold shannonEntropy negPLogP log2
    rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_two, Q7, Real.logb]
    rw [one_div, Real.log_inv, Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (7 : ℝ) ≠ 0)]
    have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hln2]; ring
  refine ⟨⟨((1 / 2 : ℝ) * (Real.logb 2 3 + 6 / 7), (1 / 2 : ℝ) * (Real.logb 2 7 - 6 / 7)), ?_, ?_⟩,
    ?_, ?_⟩
  · refine p4_two_letter_coset_lift Q7 ?_ ?_ ?_ ?_
    · have := Real.logb_nonneg one_lt_two (by norm_num : (1 : ℝ) ≤ 3); linarith
    · have : (1 : ℝ) < Real.logb 2 7 := by
        rw [Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)]; norm_num
      linarith
    · simp only [Q7, ↓reduceIte]; linarith
    · rw [hH7]
  · have h21 : Real.logb 2 (21 : ℝ) = Real.logb 2 3 + Real.logb 2 7 := by
      rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.logb_mul (by norm_num) (by norm_num)]
    rw [h21]; ring
  · have h6 : (6 : ℝ) < Real.logb 2 84 := by
      rw [Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)]; norm_num
    linarith
  · -- `2 * log₂ 84 < 3 * log₂ 21` ↔ `84^2 = 7056 < 9261 = 21^3`
    have h1 : 2 * Real.logb 2 (84 : ℝ) = Real.logb 2 (84 ^ (2 : ℕ)) := by rw [Real.logb_pow]; norm_num
    have h2 : 3 * Real.logb 2 (21 : ℝ) = Real.logb 2 (21 ^ (3 : ℕ)) := by rw [Real.logb_pow]; norm_num
    have hlt : Real.logb 2 ((84 : ℝ) ^ (2 : ℕ)) < Real.logb 2 ((21 : ℝ) ^ (3 : ℕ)) :=
      Real.logb_lt_logb one_lt_two (by positivity) (by norm_num)
    linarith

/-- **Proposition 1(c) (Closure corner `(3/8 + (1/2) log₂ 3, 1)`):** -/
theorem p4_two_letter_closure_corner :
    (3 / 8 + (1 / 2 : ℝ) * Real.logb 2 3, 1) ∈ closure (macMaxErrorRegion sixMac) := by
  let Q4 : ProbDist (Fin 2 × Fin 2) :=
    { pmf := fun _ => (1 / 4 : ℝ)
      nonneg := fun _ => by norm_num
      sum_one := by rw [Fintype.sum_prod_type]; norm_num [Fin.sum_univ_two] }
  have hH4 : shannonEntropy Q4 = 2 := by
    unfold shannonEntropy negPLogP log2
    rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_two, Q4, Real.logb]
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hln2]; ring
  refine p4_two_letter_coset_lift Q4 ?_ (by norm_num) ?_ ?_
  · have := Real.logb_nonneg one_lt_two (by norm_num : (1 : ℝ) ≤ 3); linarith
  · simp only [Q4]; linarith
  · rw [hH4]; norm_num

/-- **Proposition 1(c) (Length-3 zero-error optimality):**
    Every length-3 zero-error code `(f₁, f₂, dec)` on `sixMac` satisfies `M₁ * M₂ ≤ 84`
    (attained by `MacSixLetterSdMac.six_injective₃a` with `12 * 7 = 84`). -/
theorem p4_length3_zero_error_max {M₁ M₂ : ℕ}
    (f₁ : Fin M₁ → Fin 3 → Fin 6) (f₂ : Fin M₂ → Fin 3 → Fin 2)
    (hinj : Function.Injective (fun p : Fin M₁ × Fin M₂ => fun i : Fin 3 => sixOut (f₁ p.1 i, f₂ p.2 i))) :
    M₁ * M₂ ≤ 84 := by
  classical
  by_cases hM₂ : M₂ = 0
  · subst hM₂; simp
  · have hne₂ : (Finset.univ : Finset (Fin M₂)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hM₂⟩, Finset.mem_univ _⟩
    let wt (s : Fin 3 → Fin 2) : ℕ := (Finset.univ.filter (fun i : Fin 3 => s i = 1)).card
    obtain ⟨m₂_min, _, hm₂_min⟩ := Finset.univ.exists_min_image (fun m₂ : Fin M₂ => wt (f₂ m₂)) hne₂
    set s₀ := f₂ m₂_min
    set w := wt s₀
    -- 1. `M₁ ≤ ∏ i : Fin 3, (if s₀ i = 0 then 2 else 3) = 2^(3 - w) * 3^w`
    have hM₁_le : M₁ ≤ ∏ i : Fin 3, (if s₀ i = 0 then 2 else 3) := by
      -- Map `m₁ ↦ (fun i => sixOut (f₁ m₁ i, s₀ i))` into `∀ i, { y : Fin 5 // ∃ x, sixOut (x, s₀ i) = y }`
      let S (i : Fin 3) : Finset (Fin 5) := Finset.univ.image (fun x : Fin 6 => sixOut (x, s₀ i))
      have hS_card : ∀ i : Fin 3, (S i).card = if s₀ i = 0 then 2 else 3 := by
        intro i
        have h2 : ∀ s : Fin 2, (Finset.univ.image (fun x : Fin 6 => sixOut (x, s))).card =
            if s = 0 then 2 else 3 := by decide
        exact h2 (s₀ i)
      let φ : Fin M₁ → (∀ i : Fin 3, S i) := fun m₁ i =>
        ⟨sixOut (f₁ m₁ i, s₀ i), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hφ_inj : Function.Injective φ := by
        intro a b hab
        have heq : (fun p : Fin M₁ × Fin M₂ => fun i : Fin 3 => sixOut (f₁ p.1 i, f₂ p.2 i)) (a, m₂_min) =
            (fun p : Fin M₁ × Fin M₂ => fun i : Fin 3 => sixOut (f₁ p.1 i, f₂ p.2 i)) (b, m₂_min) :=
          funext fun i => congrArg Subtype.val (congrFun hab i)
        exact congrArg Prod.fst (hinj heq)
      have hc := Fintype.card_le_of_injective φ hφ_inj
      simp only [Fintype.card_fin, Fintype.card_pi, Fintype.card_coe] at hc
      simpa [hS_card] using hc
    -- 2. `M₂ ≤ |{ s : Fin 3 → Fin 2 | w ≤ wt s }|` (since `f₂` is injective when `M₁ > 0`, or trivial if `M₁ = 0`)
    by_cases hM₁ : M₁ = 0
    · subst hM₁; simp
    · have hf₂_inj : Function.Injective f₂ := by
        intro a b hab
        have heq : (fun p : Fin M₁ × Fin M₂ => fun i : Fin 3 => sixOut (f₁ p.1 i, f₂ p.2 i))
            (⟨0, Nat.pos_of_ne_zero hM₁⟩, a) =
            (fun p : Fin M₁ × Fin M₂ => fun i : Fin 3 => sixOut (f₁ p.1 i, f₂ p.2 i))
            (⟨0, Nat.pos_of_ne_zero hM₁⟩, b) := by
          ext i; simp [hab]
        exact congrArg Prod.snd (hinj heq)
      have hM₂_le : M₂ ≤ (Finset.univ.filter (fun s : Fin 3 → Fin 2 => w ≤ wt s)).card := by
        let φ₂ : Fin M₂ → Finset.univ.filter (fun s : Fin 3 → Fin 2 => w ≤ wt s) := fun m₂ =>
          ⟨f₂ m₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₂_min m₂ (Finset.mem_univ m₂)⟩⟩
        have hφ₂_inj : Function.Injective φ₂ := fun a b h => hf₂_inj (congrArg Subtype.val h)
        have hc := Fintype.card_le_of_injective φ₂ hφ₂_inj
        rw [Fintype.card_fin, Fintype.card_coe] at hc
        exact hc
      -- 3. Finite check over all `s₀ : Fin 3 → Fin 2`: `(∏ i, if s₀ i = 0 then 2 else 3) * |{ s | wt s₀ ≤ wt s }| ≤ 84`!
      have hfin_bound : ∀ s₀ : Fin 3 → Fin 2,
          (∏ i : Fin 3, (if s₀ i = 0 then 2 else 3)) *
          (Finset.univ.filter (fun s : Fin 3 → Fin 2 => wt s₀ ≤ wt s)).card ≤ 84 := by decide
      exact (Nat.mul_le_mul hM₁_le hM₂_le).trans (hfin_bound s₀)

/-- **Proposition 1(c) (Exact corner at `R₂ = 1`):**
    `(R₁, 1) ∈ C_max(W_6)` iff `0 ≤ R₁ ≤ 1`. -/
theorem p4_exact_R2_one_iff (R₁ : ℝ) :
    IsMacMaxErrorAchievable sixMac R₁ 1 ↔ 0 ≤ R₁ ∧ R₁ ≤ 1 := by
  constructor
  · intro hach
    refine ⟨hach.1, ?_⟩
    -- At `R₂ = 1`, `M₂ = 2^n`; for `ε = 1/2`, zero error forces `f₂` surjective onto `Fin n → Fin 2`,
    -- hence `0^n` is in `Im(f₂)`, under which `sixOut` takes only `2^n` values, forcing `M₁ ≤ 2^n`, so `R₁ ≤ 1`!
    obtain ⟨N, hN⟩ := hach.2.2 (1 / 2) (by norm_num)
    by_contra hgt; push Not at hgt
    set δ := R₁ - 1
    have hδ : 0 < δ := sub_pos.mpr hgt
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
    set n := max N m
    set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (1 : ℝ))))
    obtain ⟨f₁, f₂, dec, herr⟩ := hN n (le_max_left _ _)
    have hM₂ : M₂ = 2 ^ n := by
      have hpow : (2 : ℝ) ^ ((n : ℝ) * (1 : ℝ)) = ((2 ^ n : ℕ) : ℝ) := by
        rw [mul_one, Real.rpow_natCast]; push_cast; rfl
      dsimp only [M₂]
      rw [hpow, Nat.floor_natCast]
      exact max_eq_right Nat.one_le_two_pow
    have hdet : ∀ x y, sixMac.trans x y = 0 ∨ sixMac.trans x y = 1 := fun x y => by
      rw [sixMac_trans_eq]; split_ifs <;> simp
    have hzero : ∀ m₁ m₂, macMsgPairError sixMac n M₁ M₂ f₁ f₂ dec m₁ m₂ = 0 :=
      fun m₁ m₂ => macMaxError_det_zero_error sixMac hdet f₁ f₂ dec m₁ m₂
        (lt_of_le_of_lt (herr m₁ m₂) (by norm_num))
    have hdec_ok : ∀ m₁ m₂, dec (fun i => sixOut (f₁ m₁ i, f₂ m₂ i)) = (m₁, m₂) := by
      intro m₁ m₂
      by_contra hne
      have h0 := hzero m₁ m₂
      unfold macMsgPairError at h0
      have h1 := Finset.single_le_sum
        (f := fun y : Fin n → Fin 5 =>
          if dec y ≠ (m₁, m₂) then (∏ i : Fin n, sixMac.trans (f₁ m₁ i, f₂ m₂ i) (y i)) else 0)
        (fun y _ => by split_ifs; exact Finset.prod_nonneg fun _ _ => sixMac.nonneg _ _; exact le_rfl)
        (Finset.mem_univ (fun i => sixOut (f₁ m₁ i, f₂ m₂ i)))
      have hp1 : (∏ i : Fin n, sixMac.trans (f₁ m₁ i, f₂ m₂ i) (sixOut (f₁ m₁ i, f₂ m₂ i))) = 1 :=
        Finset.prod_eq_one fun i _ => by rw [sixMac_trans_eq]; simp
      rw [if_pos hne, hp1] at h1
      linarith
    have hf₂_inj : Function.Injective f₂ := fun a b hab => by
      have h1 := hdec_ok ⟨0, max_one_floor_rpow_pos n R₁⟩ a
      have h2 := hdec_ok ⟨0, max_one_floor_rpow_pos n R₁⟩ b
      rw [hab] at h1; exact congrArg Prod.snd (h1.symm.trans h2)
    have hf₂_surj : Function.Surjective f₂ :=
      (Fintype.bijective_iff_injective_and_card f₂).mpr ⟨hf₂_inj, by
        rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact hM₂⟩ |>.2
    obtain ⟨m₂₀, hm₂₀⟩ := hf₂_surj (fun _ => 0)
    -- Under `f₂ m₂₀ = 0^n`, `sixOut (x, 0) ∈ {0, 1}`, so `M₁ ≤ 2^n`
    let φ : Fin M₁ → (Fin n → Bool) := fun m₁ i => decide ((f₁ m₁ i).val < 3)
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      have heq : (fun i => sixOut (f₁ a i, f₂ m₂₀ i)) = (fun i => sixOut (f₁ b i, f₂ m₂₀ i)) := by
        funext i
        have hbi : decide ((f₁ a i).val < 3) = decide ((f₁ b i).val < 3) := congrFun hab i
        rw [hm₂₀]
        unfold sixOut
        simp only [↓reduceIte]
        by_cases ha : (f₁ a i).val < 3
        · have hb : (f₁ b i).val < 3 := by simpa [ha] using hbi
          simp [ha, hb]
        · have hb : ¬ ((f₁ b i).val < 3) := by simpa [ha] using hbi
          simp [ha, hb]
      have h1 := hdec_ok a m₂₀
      have h2 := hdec_ok b m₂₀
      rw [heq] at h1
      exact congrArg Prod.fst (h1.symm.trans h2)
    have hM₁_le : M₁ ≤ 2 ^ n := by
      simpa using Fintype.card_le_of_injective φ hφ_inj
    have hhalf : (2 : ℝ) ^ ((n : ℝ) * R₁) / 2 ≤ (M₁ : ℝ) := by
      have hfl : (2 : ℝ) ^ ((n : ℝ) * R₁) - 1 < (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hfl_le : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) : ℝ) ≤ (M₁ : ℝ) := by
        exact_mod_cast le_max_right 1 _
      have h1_le : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast le_max_left 1 _
      by_cases h2 : (2 : ℝ) ^ ((n : ℝ) * R₁) ≤ 2 <;> linarith
    have hineq : (2 : ℝ) ^ ((n : ℝ) * R₁) / 2 ≤ (2 : ℝ) ^ n := by
      have h2n : (M₁ : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hM₁_le
      linarith
    have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hineq
    rw [Real.logb_div (by positivity) (by norm_num),
      Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_self_eq_one one_lt_two, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
    have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N m
    have hlt : 1 < (n : ℝ) * δ := by
      have := (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hm hmn); linarith
    dsimp only [δ] at hlt
    linarith
  · -- Converse: `(1, 1)` is achievable via `{0, 4}^n × {0, 1}^n`, then downward closure gives `(R₁, 1)`.
    rintro ⟨hR₁0, hR₁1⟩
    have h11 : IsMacMaxErrorAchievable sixMac 1 1 := by
      refine ⟨by norm_num, by norm_num, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
      dsimp only
      have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (1 : ℝ)))) = 2 ^ n := by
        have hpow : (2 : ℝ) ^ ((n : ℝ) * (1 : ℝ)) = ((2 ^ n : ℕ) : ℝ) := by
          rw [mul_one, Real.rpow_natCast]; push_cast; rfl
        rw [hpow, Nat.floor_natCast]
        exact max_eq_right Nat.one_le_two_pow
      rw [hM]
      let eB : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)
      let f₁ : Fin (2 ^ n) → Fin n → Fin 6 := fun m i => if eB.symm m i then 4 else 0
      let f₂ : Fin (2 ^ n) → Fin n → Fin 2 := fun m i => if eB.symm m i then 1 else 0
      have hinj : Function.Injective (fun p : Fin (2 ^ n) × Fin (2 ^ n) =>
          fun i : Fin n => sixOut (f₁ p.1 i, f₂ p.2 i)) := by
        rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ heq
        have hdec : ∀ (x₁ x₂ s₁ s₂ : Bool),
            sixOut (if x₁ then 4 else 0, if s₁ then 1 else 0) =
            sixOut (if x₂ then 4 else 0, if s₂ then 1 else 0) → x₁ = x₂ ∧ s₁ = s₂ := by decide
        have h1 : eB.symm a₁ = eB.symm b₁ := funext fun i => (hdec _ _ _ _ (congrFun heq i)).1
        have h2 : eB.symm a₂ = eB.symm b₂ := funext fun i => (hdec _ _ _ _ (congrFun heq i)).2
        exact Prod.ext (eB.symm.injective h1) (eB.symm.injective h2)
      haveI : Nonempty (Fin (2 ^ n)) := ⟨⟨0, Nat.two_pow_pos n⟩⟩
      let dec : (Fin n → Fin 5) → Fin (2 ^ n) × Fin (2 ^ n) :=
        Function.invFun (fun p => fun i => sixOut (f₁ p.1 i, f₂ p.2 i))
      refine ⟨f₁, f₂, dec, fun m₁ m₂ => ?_⟩
      have herr : macMsgPairError sixMac n (2 ^ n) (2 ^ n) f₁ f₂ dec m₁ m₂ = 0 := by
        unfold macMsgPairError
        refine Finset.sum_eq_zero fun y _ => ?_
        split_ifs with hy
        · have hex : ∃ i : Fin n, y i ≠ sixOut (f₁ m₁ i, f₂ m₂ i) := by
            by_contra hall; push Not at hall
            apply hy; rw [funext hall]; exact Function.leftInverse_invFun hinj (m₁, m₂)
          obtain ⟨i₀, hi₀⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [sixMac_trans_eq]; simp [hi₀])
        · rfl
      rw [herr]; exact hε.le
    exact macMaxError_downward_closed sixMac h11 hR₁0 (by norm_num) hR₁1 le_rfl

end PartC

end InfoTheory.PaperProofs.MacMaxErrorSwitching
