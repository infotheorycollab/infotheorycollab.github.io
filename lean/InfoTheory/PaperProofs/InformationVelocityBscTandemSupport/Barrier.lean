import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.B2Velocity

/-!
# Proposition 1: a barrier for the `B`-step method

Any weights satisfying (dual-op) obey `β_j ≥ r η / (1 + (r - 1) η)` with `r = B - j`
(`j` 0-indexed, `η = (1 - 2p)^2`). The witness is the two-point input
`X_i = 0` for `i < j` and `X_j = … = X_{B-1}` a uniform bit, and the test function
`g(y) = Σ_{i ≥ j} (-1)^{y_i}`. Consequences:
* `v_B ≥ η / (1 + (B - 1) η) ≥ η - (B - 1) η^2` for every `B` and every valid weights;
* for `B = 2`, `v_B ≥ 2η / ((1 + η)(2 - η))`, so the weights of Theorem 2 are optimal
  for `η ≤ 1/3`, and `1 - v_B ≤ 6p` for every `p ∈ (0, 1/2)`.
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

open Finset

section Barrier

variable {B : ℕ}

/-- The word with `x_i = false` for `i < j` and `x_i = b` for `i ≥ j`. -/
def tw (j : ℕ) (b : Bool) : Word B := fun i => if (i : ℕ) < j then false else b

/-- The uniform distribution on `{tw j false, tw j true}`. -/
noncomputable def Pbar (j : ℕ) (x : Word B) : ℝ :=
  (if x = tw j false then 1 / 2 else 0) + (if x = tw j true then 1 / 2 else 0)

theorem sum_Pbar (j : ℕ) (f : Word B → ℝ) :
    ∑ x, Pbar j x * f x = (f (tw j false) + f (tw j true)) / 2 := by
  simp only [Pbar, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

theorem isDist_Pbar (j : ℕ) : IsDist (Pbar (B := B) j) := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold Pbar; split_ifs <;> norm_num
  · have h := sum_Pbar (B := B) j (fun _ => 1)
    simp only [mul_one] at h
    rw [h]; norm_num

theorem prefixEq_tw {j : ℕ} (hjB : j < B) (l : ℕ) (b b' : Bool) :
    PrefixEq l (tw j b : Word B) (tw j b') ↔ (l ≤ j ∨ b = b') := by
  constructor
  · intro h
    by_cases hl : l ≤ j
    · exact Or.inl hl
    · right
      have := h ⟨j, hjB⟩ (by show j < l; omega)
      simpa [tw] using this
  · rintro (hl | rfl) i hi
    · have : (i : ℕ) < j := by omega
      simp [tw, this]
    · rfl

theorem condPrefix_Pbar {j : ℕ} (hjB : j < B) (h : Word B → ℝ) (l : ℕ) (b : Bool) :
    condPrefix (Pbar j) h l (tw j b) =
      if l ≤ j then (h (tw j false) + h (tw j true)) / 2 else h (tw j b) := by
  have key : ∀ F : Word B → ℝ,
      (∑ x' : Word B, if PrefixEq l (tw j b) x' then Pbar j x' * F x' else 0) =
        ((if PrefixEq l (tw j b : Word B) (tw j false) then F (tw j false) else 0) +
          (if PrefixEq l (tw j b : Word B) (tw j true) then F (tw j true) else 0)) / 2 := by
    intro F
    rw [← sum_Pbar j (fun x' => if PrefixEq l (tw j b) x' then F x' else 0)]
    refine Finset.sum_congr rfl fun x' _ => ?_
    split_ifs <;> ring
  have key1 := key (fun _ => 1)
  simp only [mul_one] at key1
  unfold condPrefix
  rw [key h, key1]
  simp only [prefixEq_tw hjB]
  by_cases hl : l ≤ j
  · simp only [hl, true_or, if_true]; ring
  · cases b <;> simp [hl] <;> ring

theorem mdNormSq_Pbar {j : ℕ} (hjB : j < B) (h : Word B → ℝ) (l : ℕ) :
    mdNormSq (Pbar j) h l =
      if l = j then ((h (tw j false) - h (tw j true)) / 2) ^ 2 else 0 := by
  simp only [mdNormSq, expect, sum_Pbar, condPrefix_Pbar hjB]
  split_ifs <;> first | omega | ring

/-- `Σ_y W^{⊗B}(y|x) Π_i F_i(y_i) = Π_i Σ_b W(b|x_i) F_i(b)`. -/
theorem sum_bscProd_prod (p : ℝ) (x : Word B) (F : Fin B → Bool → ℝ) :
    ∑ y, bscProd p x y * ∏ i, F i (y i) =
      ∏ i, ∑ b, (if b = x i then 1 - p else p) * F i b := by
  rw [← sum_prod_bool (fun i b => (if b = x i then 1 - p else p) * F i b)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [bscProd, Finset.prod_mul_distrib]

theorem zsign_mul_self (b : Bool) : zsign b * zsign b = 1 := by cases b <;> simp

/-- Pair marginals of `(-1)^{Y_i}` under `W^{⊗B}(·|x)`. -/
theorem marg2 (p : ℝ) (x : Word B) (i k : Fin B) :
    ∑ y, bscProd p x y * (zsign (y i) * zsign (y k)) =
      if i = k then 1 else (1 - 2 * p) ^ 2 * zsign (x i) * zsign (x k) := by
  by_cases hik : i = k
  · subst hik
    simp only [zsign_mul_self, mul_one, if_true]
    exact sum_bscProd p x
  · rw [if_neg hik]
    calc ∑ y, bscProd p x y * (zsign (y i) * zsign (y k))
        = ∑ y, bscProd p x y * ∏ l, ((if l = i then zsign (y l) else 1) *
            (if l = k then zsign (y l) else 1)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
          simp only [Finset.mem_univ, if_true]
      _ = ∏ l, ∑ b, (if b = x l then 1 - p else p) *
            ((if l = i then zsign b else 1) * (if l = k then zsign b else 1)) :=
          sum_bscProd_prod p x (fun l b => (if l = i then zsign b else 1) *
            (if l = k then zsign b else 1))
      _ = ∏ l, ((if l = i then (1 - 2 * p) * zsign (x l) else 1) *
            (if l = k then (1 - 2 * p) * zsign (x l) else 1)) := by
          refine Finset.prod_congr rfl fun l _ => ?_
          split_ifs with h1 h2 h2 <;>
            first
              | exact absurd (h1.symm.trans h2) hik
              | (rcases Bool.eq_false_or_eq_true (x l) with hx | hx <;>
                  simp [hx, Fintype.sum_bool] <;> ring)
      _ = (1 - 2 * p) ^ 2 * zsign (x i) * zsign (x k) := by
          rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
          simp only [Finset.mem_univ, if_true]
          ring

/-- Single marginals of `(-1)^{Y_i}` under `W^{⊗B}(·|x)`. -/
theorem marg1 (p : ℝ) (x : Word B) (i : Fin B) :
    ∑ y, bscProd p x y * zsign (y i) = (1 - 2 * p) * zsign (x i) := by
  calc ∑ y, bscProd p x y * zsign (y i)
      = ∑ y, bscProd p x y * ∏ l, (if l = i then zsign (y l) else 1) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.prod_ite_eq']
        simp only [Finset.mem_univ, if_true]
    _ = ∏ l, ∑ b, (if b = x l then 1 - p else p) * (if l = i then zsign b else 1) :=
        sum_bscProd_prod p x (fun l b => if l = i then zsign b else 1)
    _ = ∏ l, (if l = i then (1 - 2 * p) * zsign (x l) else 1) := by
        refine Finset.prod_congr rfl fun l _ => ?_
        split_ifs <;>
          (rcases Bool.eq_false_or_eq_true (x l) with hx | hx <;>
            simp [hx, Fintype.sum_bool] <;> ring)
    _ = (1 - 2 * p) * zsign (x i) := by
        rw [Finset.prod_ite_eq']
        simp only [Finset.mem_univ, if_true]

/-- Indicator of `i ≥ j`. -/
noncomputable def ind (j : ℕ) (i : Fin B) : ℝ := if j ≤ (i : ℕ) then 1 else 0

/-- The test function `g(y) = Σ_{i ≥ j} (-1)^{y_i}`. -/
noncomputable def gbar (j : ℕ) (y : Word B) : ℝ := ∑ i, ind j i * zsign (y i)

theorem ind_mul_self (j : ℕ) (i : Fin B) : ind j i * ind j i = ind j i := by
  unfold ind; split_ifs <;> norm_num

theorem sum_ind {j : ℕ} (hjB : j ≤ B) : ∑ i : Fin B, ind j i = (B : ℝ) - j := by
  unfold ind
  rw [Fin.sum_univ_eq_sum_range (fun i => if j ≤ i then (1 : ℝ) else 0) B, Finset.sum_boole]
  have : (Finset.range B).filter (fun i => j ≤ i) = Finset.Ico j B := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩
  rw [this, Nat.card_Ico, Nat.cast_sub hjB]

theorem ind_zsign_tw (j : ℕ) (b : Bool) (i : Fin B) :
    ind j i * zsign ((tw j b : Word B) i) = ind j i * zsign b := by
  unfold ind tw
  by_cases h : j ≤ (i : ℕ)
  · simp [h, show ¬ (i : ℕ) < j by omega]
  · simp [h]

theorem chan_gbar (p : ℝ) (j : ℕ) (x : Word B) :
    chan p (gbar j) x = (1 - 2 * p) * ∑ i, ind j i * zsign (x i) := by
  unfold chan gbar
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ y : Word B, bscProd p x y * (ind j i * zsign (y i)) =
      ind j i * (bscProd p x y * zsign (y i)) := fun y => by ring
  rw [Finset.sum_congr rfl fun y _ => this y, ← Finset.mul_sum, marg1]
  ring

theorem chan_gbar_tw {j : ℕ} (hjB : j ≤ B) (p : ℝ) (b : Bool) :
    chan p (gbar j) (tw j b : Word B) = (1 - 2 * p) * (((B : ℝ) - j) * zsign b) := by
  rw [chan_gbar]
  simp only [ind_zsign_tw]
  rw [← Finset.sum_mul, sum_ind hjB]

theorem sum_pair (a : Fin B → ℝ) (η : ℝ) (ha : ∀ i, a i * a i = a i) :
    ∑ i, ∑ k, a i * a k * (if i = k then 1 else η) =
      η * (∑ i, a i) ^ 2 + (1 - η) * ∑ i, a i := by
  have e : ∀ i k, a i * a k * (if i = k then (1 : ℝ) else η) =
      η * (a i * a k) + (if i = k then (1 - η) * a i else 0) := by
    intro i k
    split_ifs with h
    · subst h; rw [ha]; ring
    · ring
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ => e i k, Finset.sum_add_distrib,
    Finset.sum_ite_eq]
  simp

theorem second_moment_tw {j : ℕ} (hjB : j ≤ B) (p : ℝ) (b : Bool) :
    ∑ y, bscProd p (tw j b : Word B) y * gbar j y ^ 2 =
      (1 - 2 * p) ^ 2 * ((B : ℝ) - j) ^ 2 + (1 - (1 - 2 * p) ^ 2) * ((B : ℝ) - j) := by
  have hy : ∀ y : Word B, bscProd p (tw j b) y * gbar j y ^ 2 =
      ∑ i, ∑ k, ind j i * ind j k * (bscProd p (tw j b) y * (zsign (y i) * zsign (y k))) := by
    intro y
    unfold gbar
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [Finset.sum_congr rfl fun y _ => hy y, Finset.sum_comm]
  have hik : ∀ i k : Fin B, ∑ y : Word B, ind j i * ind j k *
      (bscProd p (tw j b) y * (zsign (y i) * zsign (y k))) =
      ind j i * ind j k * (if i = k then 1 else (1 - 2 * p) ^ 2) := by
    intro i k
    rw [← Finset.mul_sum, marg2]
    by_cases hik : i = k
    · simp [hik]
    · simp only [if_neg hik]
      have e1 := ind_zsign_tw (B := B) j b i
      have e2 := ind_zsign_tw (B := B) j b k
      have hz := zsign_mul_self b
      calc ind j i * ind j k * ((1 - 2 * p) ^ 2 * zsign ((tw j b : Word B) i) *
            zsign ((tw j b : Word B) k))
          = (1 - 2 * p) ^ 2 * (ind j i * zsign ((tw j b : Word B) i)) *
              (ind j k * zsign ((tw j b : Word B) k)) := by ring
        _ = (1 - 2 * p) ^ 2 * (ind j i * zsign b) * (ind j k * zsign b) := by rw [e1, e2]
        _ = ind j i * ind j k * (1 - 2 * p) ^ 2 * (zsign b * zsign b) := by ring
        _ = ind j i * ind j k * (1 - 2 * p) ^ 2 := by rw [hz, mul_one]
  have : ∑ i : Fin B, ∑ y : Word B, ∑ k : Fin B, ind j i * ind j k *
      (bscProd p (tw j b : Word B) y * (zsign (y i) * zsign (y k))) =
      ∑ i : Fin B, ∑ k : Fin B, ind j i * ind j k * (if i = k then 1 else (1 - 2 * p) ^ 2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hik i k
  rw [this, sum_pair _ _ (ind_mul_self j), sum_ind hjB]

/-- **Proposition 1 (barrier for the weights).** If `β > 0` satisfies (dual-op), then
`r η ≤ β_j (1 + (r - 1) η)` with `r = B - j` and `η = (1 - 2p)^2`. -/
theorem beta_barrier {p : ℝ} {β : Fin B → ℝ} (hβ : ∀ j, 0 < β j) (hD : DualOp p β)
    (j : Fin B) :
    ((B : ℝ) - j) * (1 - 2 * p) ^ 2 ≤
      β j * (1 + ((B : ℝ) - j - 1) * (1 - 2 * p) ^ 2) := by
  have hjB : (j : ℕ) < B := j.2
  have H := hD (Pbar j) (isDist_Pbar _) (gbar j)
  have hL : ∑ l : Fin B, (1 / β l) * mdNormSq (Pbar (B := B) (j : ℕ)) (chan p (gbar j)) l =
      (1 / β j) * (((B : ℝ) - j) * (1 - 2 * p)) ^ 2 := by
    rw [Finset.sum_eq_single j]
    · rw [mdNormSq_Pbar hjB, if_pos rfl, chan_gbar_tw hjB.le, chan_gbar_tw hjB.le]
      simp only [zsign_false, zsign_true]
      ring
    · intro l _ hl
      rw [mdNormSq_Pbar hjB, if_neg (fun h => hl (Fin.ext h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hR : variance (outDist p (Pbar (B := B) (j : ℕ))) (gbar j) =
      (1 - 2 * p) ^ 2 * ((B : ℝ) - j) ^ 2 + (1 - (1 - 2 * p) ^ 2) * ((B : ℝ) - j) := by
    rw [variance_outDist, sum_Pbar, sum_Pbar, second_moment_tw hjB.le,
      second_moment_tw hjB.le, chan_gbar_tw hjB.le, chan_gbar_tw hjB.le]
    simp only [zsign_false, zsign_true]
    ring
  rw [hL, hR] at H
  have hr : (1 : ℝ) ≤ (B : ℝ) - j := by
    have : ((j : ℕ) : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hjB
    linarith
  have hb := hβ j
  set r : ℝ := (B : ℝ) - j with hrdef
  set η : ℝ := (1 - 2 * p) ^ 2 with hη
  have hη0 : 0 ≤ η := sq_nonneg _
  rw [mul_pow, ← hη, one_div, inv_mul_le_iff₀ hb] at H
  -- `H : r^2 η ≤ β (η r^2 + (1 - η) r)`; divide by `r > 0`.
  have hr0 : 0 < r := by linarith
  have : r * (r * η) ≤ r * (β j * (1 + (r - 1) * η)) := by nlinarith
  exact le_of_mul_le_mul_left this hr0

/-- `β_j ≥ r η / (1 + (r - 1) η)` in quotient form. -/
theorem beta_barrier' {p : ℝ} {β : Fin B → ℝ} (hβ : ∀ j, 0 < β j) (hD : DualOp p β)
    (j : Fin B) :
    ((B : ℝ) - j) * (1 - 2 * p) ^ 2 / (1 + ((B : ℝ) - j - 1) * (1 - 2 * p) ^ 2) ≤ β j := by
  have hjB : (j : ℕ) < B := j.2
  have hr : (1 : ℝ) ≤ (B : ℝ) - j := by
    have : ((j : ℕ) : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hjB
    linarith
  have hd : 0 < 1 + ((B : ℝ) - j - 1) * (1 - 2 * p) ^ 2 := by
    nlinarith [sq_nonneg (1 - 2 * p)]
  rw [div_le_iff₀ hd]
  exact beta_barrier hβ hD j

/-- **Proposition 1(2).** Every admissible weight vector gives `v_B ≥ η / (1 + (B - 1) η)`. -/
theorem vB_barrier (hB : 1 ≤ B) {p : ℝ} {β : Fin B → ℝ} (hβ : ∀ j, 0 < β j)
    (hβ1 : ∀ j, β j ≤ 1) (hD : DualOp p β) :
    (1 - 2 * p) ^ 2 / (1 + ((B : ℝ) - 1) * (1 - 2 * p) ^ 2) ≤ vB β := by
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin B, (j0 : ℕ) = 0 := ⟨⟨0, hB⟩, rfl⟩
  have hbar := beta_barrier hβ hD j0
  simp only [hj0, Nat.cast_zero, sub_zero] at hbar
  have hN : (∑ j : Fin B, if (j : ℕ) = 0 then β j else 0) = β j0 := by
    rw [Finset.sum_eq_single j0]
    · rw [if_pos hj0]
    · intro l _ hl
      rw [if_neg]
      intro h; exact hl (Fin.ext (h.trans hj0.symm))
    · intro h; exact absurd (Finset.mem_univ j0) h
  have hsplit : (∑ j : Fin B, if (j : ℕ) = 0 then β j else 0) +
      (∑ j : Fin B, if (j : ℕ) = 0 then 0 else β j) = ∑ j, β j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hsum : ∑ j, β j ≤ (B : ℝ) := by
    calc ∑ j, β j ≤ ∑ _j : Fin B, (1 : ℝ) := Finset.sum_le_sum fun j _ => hβ1 j
      _ = B := by simp
  have hb0 := hβ j0
  rw [hN] at hsplit
  unfold vB
  rw [hN]
  set S := ∑ j : Fin B, if (j : ℕ) = 0 then 0 else β j with hS
  set η : ℝ := (1 - 2 * p) ^ 2 with hη
  have hη0 : 0 ≤ η := sq_nonneg _
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hS0 : 0 ≤ S :=
    Finset.sum_nonneg fun j _ => by split_ifs; exacts [le_rfl, (hβ j).le]
  have hD0 : 0 < (B : ℝ) - S := by linarith
  have hDB : (B : ℝ) - S ≤ B := by linarith
  have hd : 0 < 1 + ((B : ℝ) - 1) * η := by nlinarith
  rw [div_le_div_iff₀ hd hD0]
  nlinarith [mul_le_mul_of_nonneg_left hDB hη0]

/-- The barrier of Proposition 1(2) is `η - O_B(η^2)`. -/
theorem barrier_ge_quad {η c : ℝ} (hη : 0 ≤ η) (hc : 0 ≤ c) :
    η - c * η ^ 2 ≤ η / (1 + c * η) := by
  have hd : 0 < 1 + c * η := by nlinarith
  rw [le_div_iff₀ hd]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg c) (sq_nonneg η)) hη]

/-- **Proposition 1(2), polynomial form.** `v_B ≥ η - (B - 1) η^2` for admissible weights. -/
theorem vB_barrier_quad (hB : 1 ≤ B) {p : ℝ} {β : Fin B → ℝ} (hβ : ∀ j, 0 < β j)
    (hβ1 : ∀ j, β j ≤ 1) (hD : DualOp p β) :
    (1 - 2 * p) ^ 2 - ((B : ℝ) - 1) * ((1 - 2 * p) ^ 2) ^ 2 ≤ vB β := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  exact (barrier_ge_quad (sq_nonneg _) (by linarith)).trans (vB_barrier hB hβ hβ1 hD)

end Barrier

/-- **Proposition 1(1), all `p`.** For `B = 2`, admissible weights give
`v_2 ≥ 2η / ((1 + η)(2 - η))`, the value of the repetition weights `(η_rep(p,2), η)`. -/
theorem vB2_barrier {p : ℝ} {β : Fin 2 → ℝ} (hβ : ∀ j, 0 < β j) (hβ1 : ∀ j, β j ≤ 1)
    (hD : DualOp p β) :
    2 * (1 - 2 * p) ^ 2 / ((1 + (1 - 2 * p) ^ 2) * (2 - (1 - 2 * p) ^ 2)) ≤ vB β := by
  have h0 := beta_barrier hβ hD 0
  have h1 := beta_barrier hβ hD 1
  have c0 : (((0 : Fin 2) : ℕ) : ℝ) = 0 := by simp
  have c1 : (((1 : Fin 2) : ℕ) : ℝ) = 1 := by simp
  have c2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [c0, c2] at h0
  rw [c1, c2] at h1
  have hβeq : β = ![β 0, β 1] := by
    funext j; fin_cases j <;> rfl
  rw [hβeq, vB_two]
  set η : ℝ := (1 - 2 * p) ^ 2 with hη
  have hη0 : 0 ≤ η := sq_nonneg _
  have hb1 := hβ1 1
  have hb0 := hβ 0
  have hb1' : η ≤ β 1 := by nlinarith
  have hb0' : 2 * η ≤ β 0 * (1 + η) := by nlinarith
  have hb1le : η ≤ 1 := hb1'.trans hb1
  rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith [mul_nonneg hη0 (sub_nonneg.2 hb1'),
    mul_le_mul_of_nonneg_right hb0' (by linarith : (0 : ℝ) ≤ 2 - η)]

/-- **Proposition 1(1).** For `η ≤ 1/3` the weights of Theorem 2 are optimal: no admissible
`B = 2` weights give a smaller `v_2` than `v_ub^{(2)}`. -/
theorem vub2_optimal {p : ℝ} (hη : (1 - 2 * p) ^ 2 ≤ 1 / 3) {β : Fin 2 → ℝ}
    (hβ : ∀ j, 0 < β j) (hβ1 : ∀ j, β j ≤ 1) (hD : DualOp p β) :
    vub2 ((1 - 2 * p) ^ 2) ≤ vB β := by
  unfold vub2
  rw [if_pos hη]
  exact vB2_barrier hβ hβ1 hD

/-- **Proposition 1(3).** No admissible two-step weights certify
`1 - v_2 > 6p`: `1 - v_2 ≤ 6p` for every `p ∈ (0, 1/2)`. -/
theorem one_sub_vB2_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) {β : Fin 2 → ℝ}
    (hβ : ∀ j, 0 < β j) (hβ1 : ∀ j, β j ≤ 1) (hD : DualOp p β) :
    1 - vB β ≤ 6 * p := by
  have h := vB2_barrier hβ hβ1 hD
  have hη0 : 0 ≤ (1 - 2 * p) ^ 2 := sq_nonneg _
  have hη1 : (1 - 2 * p) ^ 2 < 1 := by nlinarith [mul_pos hp0 (by linarith : (0 : ℝ) < 1 - p)]
  have hη2 : 0 < 2 - (1 - 2 * p) ^ 2 := by linarith
  have hd : 0 < (1 + (1 - 2 * p) ^ 2) * (2 - (1 - 2 * p) ^ 2) := by
    exact mul_pos (by linarith) hη2
  have key : (1 - 6 * p) ≤ 2 * (1 - 2 * p) ^ 2 / ((1 + (1 - 2 * p) ^ 2) * (2 - (1 - 2 * p) ^ 2)) := by
    rw [le_div_iff₀ hd]
    have hid : 2 * (1 - 2 * p) ^ 2 - (1 - 6 * p) * ((1 + (1 - 2 * p) ^ 2) * (2 - (1 - 2 * p) ^ 2)) =
        2 * p * (6 * p + 8 * p * (1 - p) ^ 2 + 12 * p * (1 - p) * (1 - 2 * p) ^ 2) := by ring
    have hpos : 0 ≤ 2 * p * (6 * p + 8 * p * (1 - p) ^ 2 + 12 * p * (1 - p) * (1 - 2 * p) ^ 2) := by
      have hq : 0 ≤ 1 - p := by linarith
      have t1 : 0 ≤ 8 * p * (1 - p) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have t2 : 0 ≤ 12 * p * (1 - p) * (1 - 2 * p) ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) hq) (sq_nonneg _)
      exact mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

end InfoTheory.PaperProofs.InformationVelocityBscTandem
