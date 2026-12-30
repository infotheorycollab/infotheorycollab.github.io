import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.AddOt
import Mathlib.Logic.Equiv.Prod

/-! # The law of the message and one shown symbol per letter

The letters are independent and need not be identically distributed. A *table* for a letter is the
joint law of its input `X` and the symbol that is shown to the detector. -/

open Real Finset

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

variable {J : Type} [Fintype J] [DecidableEq J] {X M : Type} [Fintype X] [DecidableEq X]
  [Fintype M] {V : J → Type} [∀ j, Fintype (V j)]

/-- The law of the message and of the shown symbols, for the encoder `enc` and tables `τ`. -/
def lw (enc : (J → X) → M → ℝ) (τ : ∀ j, X → V j → ℝ) (m : M) (v : ∀ j, V j) : ℝ :=
  ∑ x, enc x m * ∏ j, τ j (x j) (v j)

/-- Insert the symbol of letter `j`. -/
def glue (j : J) (s : V j) (w : ∀ i : {i // i ≠ j}, V i) : ∀ i, V i :=
  (Equiv.piSplitAt j V).symm (s, w)

@[simp] theorem glue_same (j : J) (s : V j) (w : ∀ i : {i // i ≠ j}, V i) : glue j s w j = s := by
  simp [glue]

theorem glue_ne (j : J) (s : V j) (w : ∀ i : {i // i ≠ j}, V i) (i : {i // i ≠ j}) :
    glue j s w i = w i := by
  simp [glue, i.2]

theorem sum_glue {R : Type*} [AddCommMonoid R] (j : J) (F : (∀ i, V i) → R) :
    ∑ v, F v = ∑ w, ∑ s, F (glue j s w) := by
  rw [← (Equiv.piSplitAt j V).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

theorem prod_split (j : J) (f : J → ℝ) : ∏ i, f i = f j * ∏ i : {i // i ≠ j}, f i :=
  Fintype.prod_eq_mul_prod_subtype_ne f j

/-- Everything but letter `j`, as a function of the input of letter `j`. -/
def side (enc : (J → X) → M → ℝ) (τ : ∀ j, X → V j → ℝ) (j : J) (m : M)
    (w : ∀ i : {i // i ≠ j}, V i) (x : X) : ℝ :=
  ∑ x' : J → X, if x' j = x then enc x' m * ∏ i : {i // i ≠ j}, τ i (x' i) (w i) else 0

variable {enc : (J → X) → M → ℝ} {τ τ' : ∀ j, X → V j → ℝ}

theorem lw_glue (j : J) (m : M) (w : ∀ i : {i // i ≠ j}, V i) (s : V j) :
    lw enc τ m (glue j s w) = ∑ x, side enc τ j m w x * τ j x s := by
  simp only [side, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  rw [sum_ite_eq univ (x' j), if_pos (mem_univ _), prod_split j, glue_same]
  simp_rw [glue_ne]
  ring

theorem side_congr (j : J) (h : ∀ i, i ≠ j → τ i = τ' i) : side enc τ j = side enc τ' j := by
  funext m w x
  refine sum_congr rfl fun x' _ => ?_
  congr 2
  exact prod_congr rfl fun i _ => by rw [h i i.2]

@[simp] theorem side_update (j : J) (σ : X → V j → ℝ) :
    side enc (Function.update τ j σ) j = side enc τ j :=
  side_congr j fun i hi => Function.update_of_ne hi _ _

theorem side_nonneg (henc : ∀ x m, 0 ≤ enc x m) (hτ : ∀ j x s, 0 ≤ τ j x s) (j : J) (m : M)
    (w : ∀ i : {i // i ≠ j}, V i) (x : X) : 0 ≤ side enc τ j m w x :=
  sum_nonneg fun x' _ => by
    split_ifs
    · exact mul_nonneg (henc _ _) (prod_nonneg fun i _ => hτ _ _ _)
    · exact le_rfl

theorem side_ac (henc : ∀ x m, 0 ≤ enc x m) (hτ' : ∀ j x s, 0 ≤ τ' j x s)
    (hac : ∀ j x s, τ' j x s = 0 → τ j x s = 0) (j : J) (m : M)
    (w : ∀ i : {i // i ≠ j}, V i) (x : X) (h : side enc τ' j m w x = 0) :
    side enc τ j m w x = 0 := by
  rw [side, sum_eq_zero_iff_of_nonneg fun x' _ => by
    split_ifs
    · exact mul_nonneg (henc _ _) (prod_nonneg fun i _ => hτ' _ _ _)
    · exact le_rfl] at h
  refine sum_eq_zero fun x' hx' => ?_
  have h1 := h x' hx'
  split_ifs at h1 ⊢ with hx
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · rw [h2, zero_mul]
    · obtain ⟨i, hi, h3⟩ := prod_eq_zero_iff.mp h2
      rw [prod_eq_zero hi (hac _ _ _ h3), mul_zero]
  · rfl

theorem lw_nonneg (henc : ∀ x m, 0 ≤ enc x m) (hτ : ∀ j x s, 0 ≤ τ j x s) (m : M)
    (v : ∀ j, V j) : 0 ≤ lw enc τ m v :=
  sum_nonneg fun x _ => mul_nonneg (henc _ _) (prod_nonneg fun j _ => hτ _ _ _)

theorem lw_ac (henc : ∀ x m, 0 ≤ enc x m) (hτ' : ∀ j x s, 0 ≤ τ' j x s)
    (hac : ∀ j x s, τ' j x s = 0 → τ j x s = 0) (m : M) (v : ∀ j, V j)
    (h : lw enc τ' m v = 0) : lw enc τ m v = 0 := by
  rw [lw, sum_eq_zero_iff_of_nonneg fun x _ =>
    mul_nonneg (henc _ _) (prod_nonneg fun j _ => hτ' _ _ _)] at h
  refine sum_eq_zero fun x hx => ?_
  rcases mul_eq_zero.mp (h x hx) with h2 | h2
  · rw [h2, zero_mul]
  · obtain ⟨i, hi, h3⟩ := prod_eq_zero_iff.mp h2
    rw [prod_eq_zero hi (hac _ _ _ h3), mul_zero]

/-- The rest of the letters and the message carry total mass one for each input. -/
theorem sum_side (hsum : ∀ x, ∑ m, enc x m = 1) {pX : J → X → ℝ}
    (hτ : ∀ j x, ∑ s, τ j x s = pX j x) (hp : ∀ j, ∑ x, pX j x = 1) (j : J) (x : X) :
    ∑ m, ∑ w, side enc τ j m w x = 1 := by
  have h1 (m : M) : ∑ w, side enc τ j m w x = ∑ x' : J → X,
      if x' j = x then enc x' m * ∏ i : {i // i ≠ j}, pX i (x' i) else 0 := by
    simp only [side]
    rw [sum_comm]
    refine sum_congr rfl fun x' _ => ?_
    split_ifs
    · rw [← mul_sum, ← Fintype.prod_sum]
      simp_rw [hτ]
    · simp
  simp_rw [h1]
  rw [sum_comm]
  have h2 (x' : J → X) : (∑ m, if x' j = x then enc x' m * ∏ i : {i // i ≠ j}, pX i (x' i) else 0) =
      if x' j = x then ∏ i : {i // i ≠ j}, pX i (x' i) else 0 := by
    split_ifs
    · rw [← sum_mul, hsum, one_mul]
    · simp
  simp_rw [h2]
  rw [sum_glue j]
  simp_rw [glue_same, glue_ne]
  simp only [sum_ite_eq', mem_univ, if_true]
  rw [← Fintype.prod_sum]
  simp [hp]

/-- The divergence between the laws of two table families. -/
def klw (enc : (J → X) → M → ℝ) (τ τ' : ∀ j, X → V j → ℝ) : ℝ :=
  ∑ m, ∑ v, rl (lw enc τ m v) (lw enc τ' m v)

/-- Minus the entropy. -/
def nh (enc : (J → X) → M → ℝ) (τ : ∀ j, X → V j → ℝ) : ℝ := ∑ m, ∑ v, rl (lw enc τ m v) 1

theorem klw_split (j : J) (enc : (J → X) → M → ℝ) (τ τ' : ∀ j, X → V j → ℝ) :
    klw enc τ τ' = ∑ m, ∑ w, ∑ s, rl (∑ x, side enc τ j m w x * τ j x s)
      (∑ x, side enc τ' j m w x * τ' j x s) := by
  simp only [klw]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_glue j]
  simp_rw [lw_glue]

theorem nh_split (j : J) (enc : (J → X) → M → ℝ) (τ : ∀ j, X → V j → ℝ) :
    nh enc τ = ∑ m, ∑ w, ∑ s, rl (∑ x, side enc τ j m w x * τ j x s) 1 := by
  simp only [nh]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_glue j]
  simp_rw [lw_glue]

theorem klw_self (enc : (J → X) → M → ℝ) (τ : ∀ j, X → V j → ℝ) : klw enc τ τ = 0 := by
  simp [klw, rl_self]

/-- Pass every shown symbol through its own channel. -/
theorem side_degrade {D : ∀ j, V j → V j → ℝ} (j : J)
    (h : ∀ i, i ≠ j → ∀ x s, τ' i x s = ∑ r, τ i x r * D i r s) (m : M)
    (w : ∀ i : {i // i ≠ j}, V i) (x : X) :
    side enc τ' j m w x =
      ∑ w', (∏ i : {i // i ≠ j}, D i (w' i) (w i)) * side enc τ j m w' x := by
  simp only [side, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  split_ifs
  · have h1 (i : {i // i ≠ j}) : τ' i (x' i) (w i) = ∑ r, τ i (x' i) r * D i r (w i) := h i i.2 _ _
    simp_rw [h1]
    rw [Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun w' _ => ?_
    rw [prod_mul_distrib]; ring
  · simp

theorem lw_degrade {D : ∀ j, V j → V j → ℝ}
    (h : ∀ i x s, τ' i x s = ∑ r, τ i x r * D i r s) (m : M) (v : ∀ j, V j) :
    lw enc τ' m v = ∑ v', lw enc τ m v' * ∏ i, D i (v' i) (v i) := by
  simp only [lw, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [h]
  rw [Fintype.prod_sum, mul_sum]
  refine sum_congr rfl fun w' _ => ?_
  rw [prod_mul_distrib]; ring

/-- The law of one shown symbol. -/
theorem sum_lw_letter (hsum : ∀ x, ∑ m, enc x m = 1) {pX : J → X → ℝ}
    (hτ : ∀ j x, ∑ s, τ j x s = pX j x) (hp : ∀ j, ∑ x, pX j x = 1) (j : J) (f : V j → ℝ) :
    ∑ m, ∑ v, lw enc τ m v * f (v j) = ∑ s, (∑ x, τ j x s) * f s := by
  have h1 (m : M) : ∑ v, lw enc τ m v * f (v j) =
      ∑ x, (∑ w, side enc τ j m w x) * ∑ s, τ j x s * f s := by
    rw [sum_glue j]
    simp_rw [lw_glue, glue_same, sum_mul]
    rw [sum_comm (s := univ (α := X))]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by ring
  simp_rw [h1]
  rw [sum_comm]
  simp_rw [← sum_mul, sum_side hsum hτ hp, one_mul]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => by rw [sum_mul]

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
