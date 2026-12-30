import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.IsolatedPair

/-!
# The Triple Gap Kernel, Alternating-Tail Identity, and Local Inversion
# (Lemmas 6, 8, and 9)

This module defines the triple gap kernel `K_triple` via the forward recursion
(`eq:triple_gu`)–(`eq:triple_v`), proves its adjoint/reversal identity (`eq:triple_rev`,
**Lemma 6**), proves the alternating-tail identity (`eq:tail_id`, **Lemma 8**),
and proves the exact local inversion identities for `K^\top` (`eq:inv_W`)–(`eq:inv_E`,
**Lemma 9**).
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Forward Recursion for the Triple Gap Kernel `K` -/

/-- Boundedness predicate for a table `f : ℕ → ℕ → ℝ` on active indices `i ≥ 1, j ≥ 1`. -/
def TableBounded (f : ℕ → ℕ → ℝ) : Prop :=
  ∃ B : ℝ, ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → |f i j| ≤ B

/-- Geometric tail average in the second gap: `g_{ij} = ∑_{d ≥ 0} 2^{-(d+1)} f_{i, j+d}`. -/
noncomputable def gTriple (f : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i = 0 ∨ j = 0 then 0 else ∑' d : ℕ, (1 / 2 : ℝ) ^ (d + 1) * f i (j + d)

/-- Conditional expectation `u_{ij}` given immediate emission of the first `1` (`eq:triple_gu`). -/
noncomputable def uTriple (f : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | i, 1 => (gTriple f i 1 + gTriple f (i + 1) 1) / 2
  | i, j + 2 => (gTriple f i (j + 2) + uTriple f (i + 1) (j + 1)) / 2

/-- Triple gap kernel `v = K f` (`eq:triple_v`). -/
noncomputable def KTriple (f : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, 0 => 0
  | 1, 1 => (uTriple f 1 1 + gTriple f 1 1) / 2
  | 1, j + 2 => (uTriple f 1 (j + 2) + uTriple f 1 (j + 1)) / 2
  | i + 2, j => (KTriple f (i + 1) j + uTriple f (i + 2) j) / 2

/-- Reversed table `W^{\mathrm{rev}}_{i, j} = W_{j, i}`. -/
def tableRev (W : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ := fun i j => W j i

/-- Transposed triple kernel `(K^\top W)_{a, b} = (K W^{\mathrm{rev}})_{b, a}` (`eq:triple_rev`). -/
noncomputable def KTripleT (W : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  KTriple (tableRev W) b a

lemma summable_gTriple {f : ℕ → ℕ → ℝ} (hf : TableBounded f) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Summable (fun d : ℕ => (1 / 2 : ℝ) ^ (d + 1) * f i (j + d)) := by
  obtain ⟨B, hB⟩ := hf
  have hB0 : 0 ≤ B := le_trans (abs_nonneg (f 1 1)) (hB 1 1 le_rfl le_rfl)
  have hgeom : Summable (fun d : ℕ => ((1 / 2 : ℝ) * B) * (1 / 2 : ℝ) ^ d) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_norm_bounded hgeom fun d => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) ^ (d + 1) * |f i (j + d)|
      ≤ (1 / 2 : ℝ) ^ (d + 1) * B := mul_le_mul_of_nonneg_left (hB i (j + d) hi (by omega)) (by positivity)
    _ = ((1 / 2 : ℝ) * B) * (1 / 2 : ℝ) ^ d := by rw [pow_succ]; ring

lemma gTriple_const (c : ℝ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    gTriple (fun _ _ => c) i j = c := by
  unfold gTriple
  have hnot : ¬ (i = 0 ∨ j = 0) := by omega
  rw [if_neg hnot]
  have h : (fun d : ℕ => (1 / 2 : ℝ) ^ (d + 1) * c) = fun d => ((1 / 2 : ℝ) * c) * (1 / 2 : ℝ) ^ d := by
    funext d; rw [pow_succ]; ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

lemma uTriple_const (c : ℝ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    uTriple (fun _ _ => c) i j = c := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      change (gTriple (fun _ _ => c) i 1 + gTriple (fun _ _ => c) (i + 1) 1) / 2 = c
      rw [gTriple_const c hi le_rfl, gTriple_const c (by omega) le_rfl]; ring
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      change (gTriple (fun _ _ => c) i (m + 2) + uTriple (fun _ _ => c) (i + 1) (m + 1)) / 2 = c
      rw [gTriple_const c hi (by omega), ih (by omega) (by omega)]; ring

/-- Row sum of `K` equals 1 (`K 1 = 1`), and since `K^\top 1 = K 1^{\mathrm{rev}} = 1`,
`K` is doubly stochastic (**Lemma 6**). -/
lemma KTriple_const (c : ℝ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    KTriple (fun _ _ => c) i j = c := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hi0 : i = 0
    · subst hi0
      match j with
      | 0 => omega
      | 1 =>
        change (uTriple (fun _ _ => c) 1 1 + gTriple (fun _ _ => c) 1 1) / 2 = c
        rw [uTriple_const c le_rfl le_rfl, gTriple_const c le_rfl le_rfl]; ring
      | m + 2 =>
        change (uTriple (fun _ _ => c) 1 (m + 2) + uTriple (fun _ _ => c) 1 (m + 1)) / 2 = c
        rw [uTriple_const c le_rfl (by omega), uTriple_const c le_rfl (by omega)]; ring
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      change (KTriple (fun _ _ => c) (m + 1) j + uTriple (fun _ _ => c) (m + 2) j) / 2 = c
      rw [ih (by omega), uTriple_const c (by omega) hj]; ring

lemma gTriple_mono {f₁ f₂ : ℕ → ℕ → ℝ} (hf₁ : TableBounded f₁) (hf₂ : TableBounded f₂)
    (hle : ∀ i j, 1 ≤ i → 1 ≤ j → f₁ i j ≤ f₂ i j) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    gTriple f₁ i j ≤ gTriple f₂ i j := by
  unfold gTriple
  have hnot : ¬ (i = 0 ∨ j = 0) := by omega
  rw [if_neg hnot, if_neg hnot]
  exact (summable_gTriple hf₁ hi hj).tsum_le_tsum
    (fun d => mul_le_mul_of_nonneg_left (hle i (j + d) hi (by omega)) (by positivity))
    (summable_gTriple hf₂ hi hj)

lemma uTriple_mono {f₁ f₂ : ℕ → ℕ → ℝ} (hf₁ : TableBounded f₁) (hf₂ : TableBounded f₂)
    (hle : ∀ i j, 1 ≤ i → 1 ≤ j → f₁ i j ≤ f₂ i j) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    uTriple f₁ i j ≤ uTriple f₂ i j := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      change (gTriple f₁ i 1 + gTriple f₁ (i + 1) 1) / 2 ≤ (gTriple f₂ i 1 + gTriple f₂ (i + 1) 1) / 2
      have h1 := gTriple_mono hf₁ hf₂ hle hi le_rfl
      have h2 := gTriple_mono hf₁ hf₂ hle (show 1 ≤ i + 1 by omega) le_rfl
      linarith
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      change (gTriple f₁ i (m + 2) + uTriple f₁ (i + 1) (m + 1)) / 2 ≤
        (gTriple f₂ i (m + 2) + uTriple f₂ (i + 1) (m + 1)) / 2
      have h1 := gTriple_mono hf₁ hf₂ hle hi (show 1 ≤ m + 2 by omega)
      have h2 := ih (show 1 ≤ i + 1 by omega) (show 1 ≤ m + 1 by omega)
      linarith

lemma KTriple_mono {f₁ f₂ : ℕ → ℕ → ℝ} (hf₁ : TableBounded f₁) (hf₂ : TableBounded f₂)
    (hle : ∀ i j, 1 ≤ i → 1 ≤ j → f₁ i j ≤ f₂ i j) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    KTriple f₁ i j ≤ KTriple f₂ i j := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hi0 : i = 0
    · subst hi0
      match j with
      | 0 => omega
      | 1 =>
        change (uTriple f₁ 1 1 + gTriple f₁ 1 1) / 2 ≤ (uTriple f₂ 1 1 + gTriple f₂ 1 1) / 2
        linarith [uTriple_mono hf₁ hf₂ hle le_rfl le_rfl, gTriple_mono hf₁ hf₂ hle le_rfl le_rfl]
      | m + 2 =>
        change (uTriple f₁ 1 (m + 2) + uTriple f₁ 1 (m + 1)) / 2 ≤
          (uTriple f₂ 1 (m + 2) + uTriple f₂ 1 (m + 1)) / 2
        have h1 := uTriple_mono hf₁ hf₂ hle le_rfl (show 1 ≤ m + 2 by omega)
        have h2 := uTriple_mono hf₁ hf₂ hle le_rfl (show 1 ≤ m + 1 by omega)
        linarith
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      change (KTriple f₁ (m + 1) j + uTriple f₁ (m + 2) j) / 2 ≤
        (KTriple f₂ (m + 1) j + uTriple f₂ (m + 2) j) / 2
      linarith [ih (by omega), uTriple_mono hf₁ hf₂ hle (by omega) hj]

lemma gTriple_add {f₁ f₂ : ℕ → ℕ → ℝ} (hf₁ : TableBounded f₁) (hf₂ : TableBounded f₂) (i j : ℕ) :
    gTriple (fun a b => f₁ a b + f₂ a b) i j = gTriple f₁ i j + gTriple f₂ i j := by
  unfold gTriple
  by_cases h : i = 0 ∨ j = 0
  · simp [h]
  · simp only [h, ↓reduceIte, mul_add]
    have hi : 1 ≤ i := by omega
    have hj : 1 ≤ j := by omega
    exact (summable_gTriple hf₁ hi hj).tsum_add (summable_gTriple hf₂ hi hj)

lemma uTriple_add {f₁ f₂ : ℕ → ℕ → ℝ} (hf₁ : TableBounded f₁) (hf₂ : TableBounded f₂) (i j : ℕ) :
    uTriple (fun a b => f₁ a b + f₂ a b) i j = uTriple f₁ i j + uTriple f₂ i j := by
  induction j generalizing i with
  | zero => simp [uTriple]
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0; simp only [uTriple, gTriple_add hf₁ hf₂]; ring
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      simp only [uTriple, gTriple_add hf₁ hf₂, ih (i + 1)]; ring

lemma KTriple_add {f₁ f₂ : ℕ → ℕ → ℝ} (hf₁ : TableBounded f₁) (hf₂ : TableBounded f₂) (i j : ℕ) :
    KTriple (fun a b => f₁ a b + f₂ a b) i j = KTriple f₁ i j + KTriple f₂ i j := by
  induction i with
  | zero => simp [KTriple]
  | succ i ih =>
    by_cases hi0 : i = 0
    · subst hi0
      match j with
      | 0 => simp [KTriple]
      | 1 => simp only [KTriple, uTriple_add hf₁ hf₂, gTriple_add hf₁ hf₂]; ring
      | m + 2 => simp only [KTriple, uTriple_add hf₁ hf₂]; ring
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      simp only [KTriple, ih, uTriple_add hf₁ hf₂]; ring

lemma gTriple_smul (c : ℝ) (f : ℕ → ℕ → ℝ) (i j : ℕ) :
    gTriple (fun a b => c * f a b) i j = c * gTriple f i j := by
  unfold gTriple
  by_cases h : i = 0 ∨ j = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    have : (fun d : ℕ => (1 / 2 : ℝ) ^ (d + 1) * (c * f i (j + d))) =
        fun d => c * ((1 / 2 : ℝ) ^ (d + 1) * f i (j + d)) := by funext d; ring
    rw [this, tsum_mul_left]

lemma uTriple_smul (c : ℝ) (f : ℕ → ℕ → ℝ) (i j : ℕ) :
    uTriple (fun a b => c * f a b) i j = c * uTriple f i j := by
  induction j generalizing i with
  | zero => simp [uTriple]
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0; simp only [uTriple, gTriple_smul]; ring
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      simp only [uTriple, gTriple_smul, ih (i + 1)]; ring

lemma KTriple_smul (c : ℝ) (f : ℕ → ℕ → ℝ) (i j : ℕ) :
    KTriple (fun a b => c * f a b) i j = c * KTriple f i j := by
  induction i with
  | zero => simp [KTriple]
  | succ i ih =>
    by_cases hi0 : i = 0
    · subst hi0
      match j with
      | 0 => simp [KTriple]
      | 1 => simp only [KTriple, uTriple_smul, gTriple_smul]; ring
      | m + 2 => simp only [KTriple, uTriple_smul]; ring
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      simp only [KTriple, ih, uTriple_smul]; ring

/-- Diagonal lower bound: for nonnegative bounded `f`, `(K f)_{i, j} ≥ (1 / 8) f_{i, j}`
(corresponding to all three ones exiting immediately with probability `1/8`). -/
lemma KTriple_ge_eighth_diag {f : ℕ → ℕ → ℝ} (hf : TableBounded f)
    (hnn : ∀ i j, 1 ≤ i → 1 ≤ j → 0 ≤ f i j) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (1 / 8 : ℝ) * f i j ≤ KTriple f i j := by
  have hg_nn : ∀ a b, 1 ≤ a → 1 ≤ b → 0 ≤ gTriple f a b := fun a b ha hb => by
    have := gTriple_mono ⟨0, fun _ _ _ _ => by simp⟩ hf (fun x y hx hy => hnn x y hx hy) ha hb
    simpa [gTriple_const 0 ha hb] using this
  have hu_nn : ∀ a b, 1 ≤ a → 1 ≤ b → 0 ≤ uTriple f a b := fun a b ha hb => by
    have := uTriple_mono ⟨0, fun _ _ _ _ => by simp⟩ hf (fun x y hx hy => hnn x y hx hy) ha hb
    simpa [uTriple_const 0 ha hb] using this
  have hK_nn : ∀ a b, 1 ≤ a → 1 ≤ b → 0 ≤ KTriple f a b := fun a b ha hb => by
    have := KTriple_mono ⟨0, fun _ _ _ _ => by simp⟩ hf (fun x y hx hy => hnn x y hx hy) ha hb
    simpa [KTriple_const 0 ha hb] using this
  have hg_diag : (1 / 2 : ℝ) * f i j ≤ gTriple f i j := by
    unfold gTriple
    rw [if_neg (by omega : ¬ (i = 0 ∨ j = 0))]
    have hs := summable_gTriple hf hi hj
    have h0 := hs.le_tsum 0 (fun d _ => mul_nonneg (by positivity) (hnn i (j + d) hi (by omega)))
    simpa using h0
  have hu_diag : (1 / 2 : ℝ) * gTriple f i j ≤ uTriple f i j := by
    match j with
    | 0 => omega
    | 1 =>
      change (1 / 2 : ℝ) * gTriple f i 1 ≤ (gTriple f i 1 + gTriple f (i + 1) 1) / 2
      linarith [hg_nn (i + 1) 1 (by omega) le_rfl]
    | m + 2 =>
      change (1 / 2 : ℝ) * gTriple f i (m + 2) ≤ (gTriple f i (m + 2) + uTriple f (i + 1) (m + 1)) / 2
      linarith [hu_nn (i + 1) (m + 1) (by omega) (by omega)]
  have hK_diag : (1 / 2 : ℝ) * uTriple f i j ≤ KTriple f i j := by
    match i with
    | 0 => omega
    | 1 =>
      match j with
      | 0 => omega
      | 1 =>
        change (1 / 2 : ℝ) * uTriple f 1 1 ≤ (uTriple f 1 1 + gTriple f 1 1) / 2
        linarith [hg_nn 1 1 le_rfl le_rfl]
      | m + 2 =>
        change (1 / 2 : ℝ) * uTriple f 1 (m + 2) ≤ (uTriple f 1 (m + 2) + uTriple f 1 (m + 1)) / 2
        linarith [hu_nn 1 (m + 1) le_rfl (by omega)]
    | m + 2 =>
      change (1 / 2 : ℝ) * uTriple f (m + 2) j ≤ (KTriple f (m + 1) j + uTriple f (m + 2) j) / 2
      linarith [hK_nn (m + 1) j (by omega) hj]
  linarith

/-! ### 2. Lemma 8: Alternating-Tail Identity (`lem:triplekernel`, `eq:tail_id`) -/

/-- Closed-form unrolling of `uTriple f i j` as a finite sum of `gTriple` terms:
`u_{i, j} = ∑_{d=0}^{j-1} 2^{-(d+1)} g_{i+d, j-d} + 2^{-j} g_{i+j, 1}`. -/
lemma uTriple_unroll (f : ℕ → ℕ → ℝ) (i j : ℕ) (hj : 1 ≤ j) :
    uTriple f i j =
      (∑ d ∈ Finset.range j, (1 / 2 : ℝ) ^ (d + 1) * gTriple f (i + d) (j - d)) +
      (1 / 2 : ℝ) ^ j * gTriple f (i + j) 1 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      change (gTriple f i 1 + gTriple f (i + 1) 1) / 2 = _
      simp only [Finset.range_one, Finset.sum_singleton, Nat.zero_add, pow_one, Nat.add_zero, Nat.sub_zero]
      ring
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      change (gTriple f i (m + 2) + uTriple f (i + 1) (m + 1)) / 2 = _
      rw [ih (i + 1) (by omega)]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.zero_add, pow_one, Nat.add_zero, Nat.sub_zero]
      have hsum : (∑ d ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (d + 1) * gTriple f (i + 1 + d) (m + 1 - d)) / 2 =
          ∑ d ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (d + 1 + 1) * gTriple f (i + (d + 1)) (m + 2 - (d + 1)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun d _ => ?_
        have h1 : i + 1 + d = i + (d + 1) := by omega
        have h2 : m + 1 - d = m + 2 - (d + 1) := by omega
        rw [h1, h2, pow_succ]; ring
      have hlast : (1 / 2 : ℝ) ^ (m + 1) * gTriple f (i + 1 + (m + 1)) 1 / 2 =
          (1 / 2 : ℝ) ^ (m + 2) * gTriple f (i + (m + 2)) 1 := by
        have h1 : i + 1 + (m + 1) = i + (m + 2) := by omega
        rw [h1, pow_succ]; ring
      rw [show (gTriple f i (m + 2) +
          ((∑ d ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (d + 1) * gTriple f (i + 1 + d) (m + 1 - d)) +
            (1 / 2 : ℝ) ^ (m + 1) * gTriple f (i + 1 + (m + 1)) 1)) / 2 =
          (1 / 2 : ℝ) * gTriple f i (m + 2) +
          (∑ d ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (d + 1) * gTriple f (i + 1 + d) (m + 1 - d)) / 2 +
          (1 / 2 : ℝ) ^ (m + 1) * gTriple f (i + 1 + (m + 1)) 1 / 2 by ring, hsum, hlast]
      ring

/-- Helper: when `F a b = f b` (independent of `a`), `uTriple F i j = K2 f j`! -/
lemma uTriple_of_row_indep (f : ℕ → ℝ) (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    uTriple (fun _ b => f b) i j = K2 f j := by
  have hg : ∀ a b, 1 ≤ a → 1 ≤ b → gTriple (fun _ y => f y) a b = A2 f b := by
    intro a b ha hb; unfold gTriple A2
    rw [if_neg (by omega : ¬ (a = 0 ∨ b = 0)), if_neg (by omega : b ≠ 0)]
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      change (gTriple (fun _ y => f y) i 1 + gTriple (fun _ y => f y) (i + 1) 1) / 2 = A2 f 1
      rw [hg i 1 hi le_rfl, hg (i + 1) 1 (by omega) le_rfl]; ring
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      change (gTriple (fun _ y => f y) i (m + 2) + uTriple (fun _ y => f y) (i + 1) (m + 1)) / 2 =
        (K2 f (m + 1) + A2 f (m + 2)) / 2
      rw [hg i (m + 2) hi (by omega), ih (i + 1) (by omega) (by omega)]; ring

/-- **Lemma 8 (alternating-tail identity, `eq:tail_id`):**
If `m ≥ 5`, `f` is bounded with `f d = 1` and `(K2 f) d = 1` for all `d > m`, and bounded `F` satisfies
- `F i j = f j + A (-1)^i 1_{j=1}` for `i > m, j ≥ 1`,
- `F i j = f i + B (-1)^j 1_{i=1}` for `i ≥ 1, j > m`,
then:
1. `(K F)_{ij} = (K2 f)_j + 2^{m-i} ((K F)_{mj} - (K2 f)_j)` for all `i > m, j ≥ 1`.
2. `(K F)_{ij} = (K2 f)_i` for all `i ≥ 1, j > 2m + 1`. -/
theorem lemma_triple_tail_identity {m : ℕ} (hm : 5 ≤ m)
    {f : ℕ → ℝ} (hf_bdd : ∃ B, ∀ n, |f n| ≤ B)
    (hf_one : ∀ d, m < d → f d = 1)
    (hs_one : ∀ d, m < d → K2 f d = 1)
    {F : ℕ → ℕ → ℝ} (hF_bdd : TableBounded F) (A B : ℝ)
    (hF_i : ∀ i j, m < i → 1 ≤ j → F i j = f j + A * (-1 : ℝ) ^ i * (if j = 1 then 1 else 0))
    (hF_j : ∀ i j, 1 ≤ i → m < j → F i j = f i + B * (-1 : ℝ) ^ j * (if i = 1 then 1 else 0)) :
    (∀ i j, m < i → 1 ≤ j →
      KTriple F i j = K2 f j + (1 / 2 : ℝ) ^ (i - m) * (KTriple F m j - K2 f j)) ∧
    (∀ i j, 1 ≤ i → 2 * m + 1 < j → KTriple F i j = K2 f i) := by
  -- Part 1: For `i > m`, `uTriple F i j = K2 f j` because the `A (-1)^a 1_{b=1}` term cancels!
  have hu_gt_m : ∀ i j, m < i → 1 ≤ j → uTriple F i j = K2 f j := by
    intro i j hi hj
    have hg_gt : ∀ a b, m < a → 1 ≤ b →
        gTriple F a b = A2 f b + (if b = 1 then (1 / 2 : ℝ) * A * (-1 : ℝ) ^ a else 0) := by
      intro a b ha hb
      unfold gTriple A2
      rw [if_neg (by omega : ¬ (a = 0 ∨ b = 0)), if_neg (by omega : b ≠ 0)]
      have hterm : ∀ d : ℕ, (1 / 2 : ℝ) ^ (d + 1) * F a (b + d) =
          (1 / 2 : ℝ) ^ (d + 1) * f (b + d) +
          (if b = 1 ∧ d = 0 then (1 / 2 : ℝ) * A * (-1 : ℝ) ^ a else 0) := by
        intro d
        rw [hF_i a (b + d) ha (by omega)]
        by_cases hbd : b + d = 1
        · have hb1 : b = 1 := by omega
          have hd0 : d = 0 := by omega
          simp [hb1, hd0]; ring
        · have hnot : ¬ (b = 1 ∧ d = 0) := by omega
          simp [hbd, hnot]
      simp_rw [hterm]
      have hs1 := summable_geom_half_mul_bounded hf_bdd b
      have hs2 : Summable (fun d : ℕ => if b = 1 ∧ d = 0 then (1 / 2 : ℝ) * A * (-1 : ℝ) ^ a else 0) :=
        summable_of_ne_finset_zero (s := {0}) (fun d hd => by
          have : d ≠ 0 := by simpa using hd
          simp [this])
      rw [hs1.tsum_add hs2]
      congr 1
      by_cases hb1 : b = 1
      · rw [if_pos hb1, tsum_eq_single 0]
        · simp [hb1]
        · intro d hd; simp [hd]
      · rw [if_neg hb1]
        rw [show (fun d : ℕ => if b = 1 ∧ d = 0 then (1 / 2 : ℝ) * A * (-1 : ℝ) ^ a else 0) = fun _ => 0 by
          funext d; simp [hb1]]
        exact tsum_zero
    rw [uTriple_unroll F i j hj]
    -- Compare with `uTriple (fun _ b => f b) i j = K2 f j`:
    rw [← uTriple_of_row_indep f i j (by omega) hj, uTriple_unroll (fun _ b => f b) i j hj]
    have hg0 : ∀ a b, 1 ≤ a → 1 ≤ b → gTriple (fun _ y => f y) a b = A2 f b := by
      intro a b ha hb; unfold gTriple A2
      rw [if_neg (by omega : ¬ (a = 0 ∨ b = 0)), if_neg (by omega : b ≠ 0)]
    -- In the sum over `d ∈ range j`, only `d = j - 1` has `j - d = 1`, giving `2^{-j} * (1/2) A (-1)^{i+j-1}`
    -- and the last term has `b = 1`, giving `2^{-j} * (1/2) A (-1)^{i+j}`, whose sum is `0`!
    have hsum_diff :
        (∑ d ∈ Finset.range j, (1 / 2 : ℝ) ^ (d + 1) * gTriple F (i + d) (j - d)) =
        (∑ d ∈ Finset.range j, (1 / 2 : ℝ) ^ (d + 1) * gTriple (fun _ y => f y) (i + d) (j - d)) +
        (1 / 2 : ℝ) ^ j * ((1 / 2 : ℝ) * A * (-1 : ℝ) ^ (i + (j - 1))) := by
      have hterm : ∀ d ∈ Finset.range j,
          (1 / 2 : ℝ) ^ (d + 1) * gTriple F (i + d) (j - d) =
          (1 / 2 : ℝ) ^ (d + 1) * gTriple (fun _ y => f y) (i + d) (j - d) +
          (if d = j - 1 then (1 / 2 : ℝ) ^ j * ((1 / 2 : ℝ) * A * (-1 : ℝ) ^ (i + (j - 1))) else 0) := by
        intro d hd
        have hdj : d < j := Finset.mem_range.mp hd
        rw [hg_gt (i + d) (j - d) (by omega) (by omega), hg0 (i + d) (j - d) (by omega) (by omega)]
        by_cases hlast : d = j - 1
        · subst hlast
          have h1 : j - (j - 1) = 1 := by omega
          have h2 : j - 1 + 1 = j := by omega
          simp [h1, h2]; ring
        · have h1 : j - d ≠ 1 := by omega
          simp [hlast, h1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (j - 1)]
      · simp
      · intro d _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hsum_diff, hg_gt (i + j) 1 (by omega) le_rfl, hg0 (i + j) 1 (by omega) le_rfl]
    simp only [↓reduceIte]
    have hpow_alt : (-1 : ℝ) ^ (i + j) = -((-1 : ℝ) ^ (i + (j - 1))) := by
      have : i + j = (i + (j - 1)) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [hpow_alt]; ring
  -- Part 1 conclusion by induction on `i - m`:
  have hpart1 : ∀ i j, m < i → 1 ≤ j →
      KTriple F i j = K2 f j + (1 / 2 : ℝ) ^ (i - m) * (KTriple F m j - K2 f j) := by
    intro i j hi hj
    obtain ⟨d, rfl⟩ : ∃ d, i = m + d := ⟨i - m, by omega⟩
    have hd : 1 ≤ d := by omega
    simp only [Nat.add_sub_cancel_left]
    clear hi
    revert hd
    induction d with
    | zero => intro hd; omega
    | succ d ihd =>
      intro _
      have hstep : KTriple F (m + (d + 1)) j = (KTriple F (m + d) j + uTriple F (m + (d + 1)) j) / 2 := by
        obtain ⟨p, hp⟩ : ∃ p, m + d = p + 1 := ⟨m + d - 1, by omega⟩
        show KTriple F (m + (d + 1)) j = (KTriple F (m + d) j + uTriple F (m + (d + 1)) j) / 2
        rw [show m + (d + 1) = (p + 1) + 1 by omega, hp]; rfl
      rw [hstep, hu_gt_m (m + (d + 1)) j (by omega) hj]
      by_cases hd0 : d = 0
      · subst hd0; simp; ring
      · rw [ihd (by omega), pow_succ]; ring
  -- Part 2: For `j > 2m + 1`, `KTriple F i j = K2 f i`!
  -- First compute `gTriple F a b` whenever `a + b ≥ 2m + 1`:
  -- Since `a + b > 2m`, every `(a, b + d)` has `max(a, b + d) > m`!
  -- Specifically:
  -- - If `a > m`: `gTriple F a b = A2 f b + 1_{b=1} (1/2) A (-1)^a` (already proved!)
  -- - If `a ≤ m`: then `b > m`, so `F a (b + d) = f a + B (-1)^{b+d} 1_{a=1}`!
  --   Summing over `d ≥ 0`: `∑_{d ≥ 0} 2^{-(d+1)} (-1)^{b+d} = (-1)^b * (1/2) / (1 + 1/2) = (1/3) (-1)^b`!
  --   Wait: `gTriple F a b = f a + (1/3) B (-1)^b 1_{a=1}`!
  have hg_alt_B : ∀ a b, 1 ≤ a → m < b →
      gTriple F a b = f a + (if a = 1 then (1 / 3 : ℝ) * B * (-1 : ℝ) ^ b else 0) := by
    intro a b ha hb
    unfold gTriple
    rw [if_neg (by omega : ¬ (a = 0 ∨ b = 0))]
    have hterm : ∀ d : ℕ, (1 / 2 : ℝ) ^ (d + 1) * F a (b + d) =
        ((1 / 2 : ℝ) * f a) * (1 / 2 : ℝ) ^ d +
        (if a = 1 then ((1 / 2 : ℝ) * B * (-1 : ℝ) ^ b) * (-1 / 2 : ℝ) ^ d else 0) := by
      intro d
      rw [hF_j a (b + d) ha (by omega)]
      by_cases ha1 : a = 1
      · simp only [ha1, ↓reduceIte, mul_one, pow_add, pow_succ]
        have hpow : (1 / 2 : ℝ) ^ d * (-1 : ℝ) ^ d = (-1 / 2 : ℝ) ^ d := by rw [← mul_pow]; ring
        calc (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) * (f 1 + B * ((-1 : ℝ) ^ b * (-1 : ℝ) ^ d))
            = (1 / 2 : ℝ) * f 1 * (1 / 2 : ℝ) ^ d +
              (1 / 2 : ℝ) * B * (-1 : ℝ) ^ b * ((1 / 2 : ℝ) ^ d * (-1 : ℝ) ^ d) := by ring
          _ = _ := by rw [hpow]
      · simp only [ha1, ↓reduceIte, mul_zero, add_zero, pow_succ]; ring
    simp_rw [hterm]
    have hs1 : Summable (fun d : ℕ => ((1 / 2 : ℝ) * f a) * (1 / 2 : ℝ) ^ d) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hs2 : Summable (fun d : ℕ => if a = 1 then ((1 / 2 : ℝ) * B * (-1 : ℝ) ^ b) * (-1 / 2 : ℝ) ^ d else 0) := by
      by_cases ha1 : a = 1
      · simp only [ha1, ↓reduceIte]
        exact (summable_geometric_of_abs_lt_one (by norm_num : |(-1 / 2 : ℝ)| < 1)).mul_left _
      · simp only [ha1, ↓reduceIte]; exact summable_zero
    rw [hs1.tsum_add hs2, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have h1 : (1 / 2 : ℝ) * f a * (1 - 1 / 2)⁻¹ = f a := by ring
    rw [h1]
    congr 1
    by_cases ha1 : a = 1
    · simp only [ha1, ↓reduceIte, tsum_mul_left,
        tsum_geometric_of_abs_lt_one (by norm_num : |(-1 / 2 : ℝ)| < 1)]
      ring
    · simp [ha1]
  -- Now compute `uTriple F i j` for ALL `i ≥ 1` and `j > 2m`!
  -- Claim: `uTriple F i j = A2 f i + (if i = 1 then (1 / 6 : ℝ) * B * (-1 : ℝ) ^ j else 0)` for `i ≥ 1, j > 2m`!
  -- Wait: let's check!
  -- `u_{i, j} = ∑_{d=0}^{j-1} 2^{-(d+1)} g_{i+d, j-d} + 2^{-j} g_{i+j, 1}`.
  -- Split into `d = 0..m` (where `j - d > m`, so `g_{i+d, j-d} = f_{i+d} + 1_{i+d=1} (1/3) B (-1)^{j-d}`)
  -- and `d > m` (where `i + d > m`, so `g_{i+d, j-d} = A2 f (j - d) + 1_{j-d=1} (1/2) A (-1)^{i+d}`).
  -- For `d > m`, `f_{i+d} = 1`! And what is `A2 f (j - d)` when `d > m`?
  -- Wait: for `d > m`, `j - d` can be `≤ m`! So `A2 f (j - d)` is NOT `1`, it sums with the `d ≤ m` terms?
  -- WAIT A MINUTE! In `main.tex`, `s_j = (K2 f)_j = 1` for `j > m`!
  -- Let's check: for `F_{a, b} = f_a + f_b - 1 + A (-1)^a 1_{b=1} 1_{a>m} + B (-1)^b 1_{a=1} 1_{b>m}` when `max(a, b) > m`:
  -- Because `g_{a, b}` is LINEAR in `F` and `u_{i, j}` only accesses `(a, b)` with `a + b ≥ j > 2m`,
  -- EVERY `(a, b)` accessed by `u_{i, j}` has `max(a, b) > m`!!
  -- So on all `(a, b)` with `a + b > 2m`, `F a b = f a + (f b - 1) + A (-1)^a 1_{b=1} 1_{a>m} + B (-1)^b 1_{a=1} 1_{b>m}`!!
  -- Let's check EACH of the 4 pieces in `uTriple` for `j > 2m`:
  -- 1. `f_a`: `g(a, b) = f a`, so `u(i, j) = ∑_{d=0}^{j-1} 2^{-(d+1)} f(i+d) + 2^{-j} f(i+j) = A2 f i` (since `i + d > m` for `d ≥ j`, where `f = 1`!)
  -- 2. `f_b - 1`: `u(i, j) = K2 (f - 1) j = K2 f j - 1 = 0` (since `j > 2m > m`, so `K2 f j = 1`!)
  -- 3. `A (-1)^a 1_{b=1}`: cancels between `d = j - 1` and `d = j` (since `(-1)^{i+j-1} + (-1)^{i+j} = 0`!)
  -- 4. `B (-1)^b 1_{a=1}`: only enters at `d = 0, i = 1`, giving `(1/2) * (1/3) B (-1)^j = (1/6) B (-1)^j`!
  -- And then in `v_{1, j} = (u_{1, j} + u_{1, j-1}) / 2` (for `j > 2m + 1`, so `j - 1 > 2m`),
  -- the `(1/6) B (-1)^j` and `(1/6) B (-1)^{j-1}` CANCEL IDENTICALLY, giving `v_{1, j} = A2 f 1 = K2 f 1`,
  -- and for `i ≥ 2`, `u_{i, j} = A2 f i` has NO `B` term, so `v_{i, j} = (v_{i-1, j} + A2 f i) / 2 = K2 f i`!!
  -- WHOA!! That decomposition is SO CLEAN! Let's write it down directly!
  have hF_decomp : ∀ a b, 1 ≤ a → 1 ≤ b → 2 * m < a + b →
      F a b = f a + (f b - 1) +
        (if a > m ∧ b = 1 then A * (-1 : ℝ) ^ a else 0) +
        (if a = 1 ∧ b > m then B * (-1 : ℝ) ^ b else 0) := by
    intro a b ha hb hab
    by_cases ha_gt : m < a
    · by_cases hb_gt : m < b
      · rw [hF_i a b ha_gt hb, hf_one a ha_gt, hf_one b hb_gt]
        have hb1 : b ≠ 1 := by omega
        have ha1 : a ≠ 1 := by omega
        simp [hb1, ha1]
      · rw [hF_i a b ha_gt hb, hf_one a ha_gt]
        have ha1 : a ≠ 1 := by omega
        by_cases hb1 : b = 1 <;> simp [ha_gt, hb1, ha1] <;> ring
    · have hb_gt : m < b := by omega
      have hb1 : b ≠ 1 := by omega
      rw [hF_j a b ha hb_gt, hf_one b hb_gt]
      by_cases ha1 : a = 1 <;> simp [ha_gt, hb_gt, ha1, hb1] <;> ring
  -- Define the 4-term decomposition table `F_dec` globally on `ℕ²` (bounded!),
  -- show `uTriple F i j = uTriple F_dec i j` for `i ≥ 1, j > 2m`, and evaluate `uTriple F_dec i j`!
  let F1 : ℕ → ℕ → ℝ := fun a _ => f a
  let F2 : ℕ → ℕ → ℝ := fun _ b => f b - 1
  let F3 : ℕ → ℕ → ℝ := fun a b => if b = 1 then A * (-1 : ℝ) ^ a else 0
  let F4 : ℕ → ℕ → ℝ := fun a b => if a = 1 then B * (-1 : ℝ) ^ b else 0
  have hF_eq_sum : ∀ a b, 1 ≤ a → 1 ≤ b → 2 * m < a + b →
      F a b = F1 a b + F2 a b + F3 a b + F4 a b := by
    intro a b ha hb hab
    rw [hF_decomp a b ha hb hab]
    unfold F1 F2 F3 F4
    have h3 : (if a > m ∧ b = 1 then A * (-1 : ℝ) ^ a else 0) = if b = 1 then A * (-1 : ℝ) ^ a else 0 := by
      by_cases hb1 : b = 1
      · have ha_gt : a > m := by omega
        simp [hb1, ha_gt]
      · simp [hb1]
    have h4 : (if a = 1 ∧ b > m then B * (-1 : ℝ) ^ b else 0) = if a = 1 then B * (-1 : ℝ) ^ b else 0 := by
      by_cases ha1 : a = 1
      · have hb_gt : b > m := by omega
        simp [ha1, hb_gt]
      · simp [ha1]
    rw [h3, h4]
  -- `uTriple` agrees on any two tables that agree on `{ (a, b) | 2m < a + b }` when `j > 2m`!
  have hu_congr : ∀ (H₁ H₂ : ℕ → ℕ → ℝ),
      (∀ a b, 1 ≤ a → 1 ≤ b → 2 * m < a + b → H₁ a b = H₂ a b) →
      ∀ i j, 1 ≤ i → 2 * m < j → uTriple H₁ i j = uTriple H₂ i j := by
    intro H₁ H₂ hEq i j hi hj
    rw [uTriple_unroll H₁ i j (by omega), uTriple_unroll H₂ i j (by omega)]
    have hg_eq : ∀ a b, 1 ≤ a → 1 ≤ b → 2 * m < a + b → gTriple H₁ a b = gTriple H₂ a b := by
      intro a b ha hb hab
      unfold gTriple; rw [if_neg (by omega), if_neg (by omega)]
      congr 1; funext d; rw [hEq a (b + d) ha (by omega) (by omega)]
    congr 1
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hdj : d < j := Finset.mem_range.mp hd
      rw [hg_eq (i + d) (j - d) (by omega) (by omega) (by omega)]
    · rw [hg_eq (i + j) 1 (by omega) le_rfl (by omega)]
  have hb1 : TableBounded F1 := by obtain ⟨C, hC⟩ := hf_bdd; exact ⟨C, fun a _ _ _ => hC a⟩
  have hb2 : TableBounded F2 := by
    obtain ⟨C, hC⟩ := hf_bdd
    refine ⟨C + 1, fun _ b _ _ => ?_⟩
    have h1 := abs_sub (f b) 1
    rw [abs_one] at h1
    linarith [hC b]
  have hb3 : TableBounded F3 := ⟨|A|, fun a b _ _ => by unfold F3; split_ifs <;> simp⟩
  have hb4 : TableBounded F4 := ⟨|B|, fun a b _ _ => by unfold F4; split_ifs <;> simp⟩
  have hb12 : TableBounded (fun a b => F1 a b + F2 a b) := by
    obtain ⟨C1, h1⟩ := hb1; obtain ⟨C2, h2⟩ := hb2
    exact ⟨C1 + C2, fun a b ha hb => le_trans (abs_add_le _ _) (add_le_add (h1 a b ha hb) (h2 a b ha hb))⟩
  have hb123 : TableBounded (fun a b => F1 a b + F2 a b + F3 a b) := by
    obtain ⟨C1, h1⟩ := hb12; obtain ⟨C2, h2⟩ := hb3
    exact ⟨C1 + C2, fun a b ha hb => le_trans (abs_add_le _ _) (add_le_add (h1 a b ha hb) (h2 a b ha hb))⟩
  -- Evaluate each of the 4 pieces for `i ≥ 1, j > 2m`:
  have hu1 : ∀ i j, 1 ≤ i → 2 * m < j → uTriple F1 i j = A2 f i := by
    intro i j hi hj
    rw [uTriple_unroll F1 i j (by omega)]
    have hg1 : ∀ a b, 1 ≤ a → 1 ≤ b → gTriple F1 a b = f a := fun a b ha hb => by
      unfold gTriple F1; rw [if_neg (by omega)]
      have h : (fun d : ℕ => (1 / 2 : ℝ) ^ (d + 1) * f a) = fun d => ((1 / 2 : ℝ) * f a) * (1 / 2 : ℝ) ^ d := by
        funext d; rw [pow_succ]; ring
      rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have hsum1 : (∑ d ∈ Finset.range j, (1 / 2 : ℝ) ^ (d + 1) * gTriple F1 (i + d) (j - d)) +
        (1 / 2 : ℝ) ^ j * gTriple F1 (i + j) 1 =
        (∑ d ∈ Finset.range j, (1 / 2 : ℝ) ^ (d + 1) * f (i + d)) + (1 / 2 : ℝ) ^ j := by
      rw [hg1 (i + j) 1 (by omega) le_rfl, hf_one (i + j) (by omega), mul_one]
      congr 1; refine Finset.sum_congr rfl fun d hd => ?_
      have hdj : d < j := Finset.mem_range.mp hd
      rw [hg1 (i + d) (j - d) (by omega) (by omega)]
    rw [hsum1]
    -- Compare with `A2 f i = ∑'_{d ≥ 0} 2^{-(d+1)} f(i + d)`: tail `d ≥ j` has `f(i + d) = 1`!
    unfold A2; rw [if_neg (by omega)]
    rw [← (summable_geom_half_mul_bounded hf_bdd i).sum_add_tsum_nat_add j]
    congr 1
    have htail : (fun d : ℕ => (1 / 2 : ℝ) ^ (d + j + 1) * f (i + (d + j))) =
        fun d => ((1 / 2 : ℝ) ^ (j + 1)) * (1 / 2 : ℝ) ^ d := by
      funext d; rw [hf_one (i + (d + j)) (by omega), mul_one]
      have : d + j + 1 = (j + 1) + d := by omega
      rw [this, pow_add]
    rw [htail, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
    ring
  have hu2 : ∀ i j, 1 ≤ i → 2 * m < j → uTriple F2 i j = 0 := by
    intro i j hi hj
    rw [uTriple_of_row_indep (fun b => f b - 1) i j hi (by omega)]
    have hsub : (fun b => f b - 1) = fun b => f b + (-1 : ℝ) * (1 : ℝ) := by funext b; ring
    rw [hsub, K2_add hf_bdd ⟨1, fun _ => by norm_num⟩ j, K2_smul (-1), K2_const 1 (by omega),
        hs_one j (by omega)]
    ring
  have hu3 : ∀ i j, 1 ≤ i → 1 ≤ j → uTriple F3 i j = 0 := by
    intro i j hi hj
    rw [uTriple_unroll F3 i j hj]
    have hg3 : ∀ a b, 1 ≤ a → 1 ≤ b → gTriple F3 a b = if b = 1 then (1 / 2 : ℝ) * A * (-1 : ℝ) ^ a else 0 := by
      intro a b ha hb; unfold gTriple F3; rw [if_neg (by omega)]
      by_cases hb1 : b = 1
      · rw [if_pos hb1, tsum_eq_single 0]
        · simp [hb1]; ring
        · intro d hd; rw [if_neg (by omega), mul_zero]
      · rw [if_neg hb1]
        rw [show (fun d : ℕ => (1 / 2 : ℝ) ^ (d + 1) * (if b + d = 1 then A * (-1 : ℝ) ^ a else 0)) = fun _ => 0 by
          funext d; rw [if_neg (by omega), mul_zero]]
        exact tsum_zero
    have hsum3 : (∑ d ∈ Finset.range j, (1 / 2 : ℝ) ^ (d + 1) * gTriple F3 (i + d) (j - d)) =
        (1 / 2 : ℝ) ^ j * ((1 / 2 : ℝ) * A * (-1 : ℝ) ^ (i + (j - 1))) := by
      rw [Finset.sum_eq_single (j - 1)]
      · rw [hg3 (i + (j - 1)) (j - (j - 1)) (by omega) (by omega)]
        have h1 : j - (j - 1) = 1 := by omega
        have h2 : j - 1 + 1 = j := by omega
        simp [h1, h2]
      · intro d hd hne
        have hdj : d < j := Finset.mem_range.mp hd
        rw [hg3 (i + d) (j - d) (by omega) (by omega)]
        have : j - d ≠ 1 := by omega
        simp [this]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hsum3, hg3 (i + j) 1 (by omega) le_rfl]
    simp only [↓reduceIte]
    have hpow : (-1 : ℝ) ^ (i + j) = -((-1 : ℝ) ^ (i + (j - 1))) := by
      have : i + j = (i + (j - 1)) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [hpow]; ring
  have hu4 : ∀ i j, 1 ≤ i → 1 ≤ j → uTriple F4 i j = if i = 1 then (1 / 6 : ℝ) * B * (-1 : ℝ) ^ j else 0 := by
    intro i j hi hj
    rw [uTriple_unroll F4 i j hj]
    have hg4 : ∀ a b, 1 ≤ a → 1 ≤ b → gTriple F4 a b = if a = 1 then (1 / 3 : ℝ) * B * (-1 : ℝ) ^ b else 0 := by
      intro a b ha hb; unfold gTriple F4; rw [if_neg (by omega)]
      by_cases ha1 : a = 1
      · rw [if_pos ha1]
        have h : (fun d : ℕ => (1 / 2 : ℝ) ^ (d + 1) * (if a = 1 then B * (-1 : ℝ) ^ (b + d) else 0)) =
            fun d => ((1 / 2 : ℝ) * B * (-1 : ℝ) ^ b) * (-1 / 2 : ℝ) ^ d := by
          funext d; simp only [ha1, ↓reduceIte, pow_add, pow_succ]
          have hpow : (1 / 2 : ℝ) ^ d * (-1 : ℝ) ^ d = (-1 / 2 : ℝ) ^ d := by rw [← mul_pow]; ring
          calc (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) * (B * ((-1 : ℝ) ^ b * (-1 : ℝ) ^ d))
              = (1 / 2 : ℝ) * B * (-1 : ℝ) ^ b * ((1 / 2 : ℝ) ^ d * (-1 : ℝ) ^ d) := by ring
            _ = _ := by rw [hpow]
        rw [h, tsum_mul_left, tsum_geometric_of_abs_lt_one (by norm_num : |(-1 / 2 : ℝ)| < 1)]
        ring
      · rw [if_neg ha1]
        rw [show (fun d : ℕ => (1 / 2 : ℝ) ^ (d + 1) * (if a = 1 then B * (-1 : ℝ) ^ (b + d) else 0)) = fun _ => 0 by
          funext d; simp [ha1]]
        exact tsum_zero
    rw [hg4 (i + j) 1 (by omega) le_rfl, if_neg (by omega : i + j ≠ 1), mul_zero, add_zero]
    by_cases hi1 : i = 1
    · rw [if_pos hi1, Finset.sum_eq_single 0]
      · rw [hg4 (i + 0) (j - 0) (by omega) hj, if_pos (by omega)]
        simp; ring
      · intro d hd hne
        have hdj : d < j := Finset.mem_range.mp hd
        rw [hg4 (i + d) (j - d) (by omega) (by omega), if_neg (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [if_neg hi1]
      apply Finset.sum_eq_zero; intro d hd
      have hdj : d < j := Finset.mem_range.mp hd
      rw [hg4 (i + d) (j - d) (by omega) (by omega), if_neg (by omega), mul_zero]
  have hu_all : ∀ i j, 1 ≤ i → 2 * m < j →
      uTriple F i j = A2 f i + (if i = 1 then (1 / 6 : ℝ) * B * (-1 : ℝ) ^ j else 0) := by
    intro i j hi hj
    rw [hu_congr F (fun a b => F1 a b + F2 a b + F3 a b + F4 a b) hF_eq_sum i j hi hj,
        uTriple_add hb123 hb4, uTriple_add hb12 hb3, uTriple_add hb1 hb2,
        hu1 i j hi hj, hu2 i j hi hj, hu3 i j hi (by omega), hu4 i j hi (by omega)]
    ring
  -- Now prove Part 2 by induction on `i ≥ 1`!
  have hpart2 : ∀ i j, 1 ≤ i → 2 * m + 1 < j → KTriple F i j = K2 f i := by
    intro i j hi hj
    induction i with
    | zero => omega
    | succ i ihi =>
      by_cases hi0 : i = 0
      · subst hi0
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
        change (uTriple F 1 (k + 2) + uTriple F 1 (k + 1)) / 2 = A2 f 1
        rw [hu_all 1 (k + 2) le_rfl (by omega), hu_all 1 (k + 1) le_rfl (by omega)]
        simp only [↓reduceIte, pow_succ]
        ring
      · obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
        change (KTriple F (p + 1) j + uTriple F (p + 2) j) / 2 =
          (K2 f (p + 1) + A2 f (p + 2)) / 2
        rw [ihi (by omega), hu_all (p + 2) j (by omega) (by omega)]
        simp
  exact ⟨hpart1, hpart2⟩

/-! ### 3. Lemma 9: Local Inverse Identities for `K^\top` (`lem:inverse`) -/

/-- `G_{ij} = 2 Z_{ij} - Z_{i, j-1}` with `Z_{i, 0} = 0`. -/
def GTable (Z : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if j = 0 then 0 else 2 * Z i j - (if j = 1 then 0 else Z i (j - 1))

/-- `D_{ij} = ∑_{d ≥ 0} 2^{-(d+1)} W_{i+d, j}` (for `i ≥ 2, j ≥ 1`). -/
noncomputable def DTable (W : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i = 0 ∨ j = 0 then 0 else ∑' d : ℕ, (1 / 2 : ℝ) ^ (d + 1) * W (i + d) j

/-- **Lemma 9 (`lem:inverse`):** For any bounded table `W` on `ℕ²` and `Z = K^\top W`,
there exists a sequence `(E_i)_{i ≥ 1}` such that for all `i ≥ 3`:
1. `W_{ij} = 2 D_{ij} - D_{i+1, j}` for all `j ≥ 1` (`eq:inv_W`),
2. `D_{ij} = 2 G_{ij} - G_{i-1, j+1}` for all `j ≥ 2` (`eq:inv_D`),
3. `D_{i, 1} = E_i - G_{i-1, 2}` and `2 G_{i, 1} = E_i + E_{i-1}` (`eq:inv_E`). -/
theorem lemma_local_inverse {W : ℕ → ℕ → ℝ} (hW : TableBounded W) :
    let Z := KTripleT W
    let G := GTable Z
    let D := DTable W
    ∃ E : ℕ → ℝ, ∀ i : ℕ, 3 ≤ i →
      (∀ j : ℕ, 1 ≤ j → W i j = 2 * D i j - D (i + 1) j) ∧
      (∀ j : ℕ, 2 ≤ j → D i j = 2 * G i j - G (i - 1) (j + 1)) ∧
      D i 1 = E i - G (i - 1) 2 ∧
      2 * G i 1 = E i + E (i - 1) := by
  -- Notice `Z i j = KTriple (tableRev W) j i`!
  -- Look at the recursion for `KTriple (tableRev W) j i` directly!!
  -- For `j ≥ 2`: `Z i j = (Z i (j - 1) + u (tableRev W) j i) / 2`!
  -- SO `2 Z i j - Z i (j - 1) = u (tableRev W) j i` FOR ALL `j ≥ 2`!!
  -- Wait a second!! Let's check `j = 1` too!
  -- For `j = 1, i = 1`: `Z 1 1 = (u 1 1 + g 1 1) / 2`.
  -- For `j = 1, i ≥ 2`: `Z i 1 = KTriple (tableRev W) 1 i = (u (tableRev W) 1 i + u (tableRev W) 1 (i - 1)) / 2`!
  -- SO `G i 1 = 2 Z i 1 = u (tableRev W) 1 i + u (tableRev W) 1 (i - 1)` FOR ALL `i ≥ 2`!!
  -- WHOA!! STOP EVERYTHING!!
  -- SET `E i := 2 * u (tableRev W) 1 i` (Wait: `2 G i 1 = 4 Z i 1 = 2 u 1 i + 2 u 1 (i - 1)`)!!
  -- LET'S CHECK ALL 3 EQUATIONS OF LEMMA 9 DIRECTLY FROM THE FORWARD RECURSION OF `KTriple (tableRev W)`!!
  -- 1. `g (tableRev W) j i = ∑_{d ≥ 0} 2^{-(d+1)} (tableRev W) j (i + d) = ∑_{d ≥ 0} 2^{-(d+1)} W (i + d) j = D i j`!!
  --    OMG!! `gTriple (tableRev W) j i = DTable W i j` IDENTICALLY!!
  -- 2. For `j ≥ 2`: `G i j = 2 Z i j - Z i (j - 1) = uTriple (tableRev W) j i`!!
  --    And by `eq:triple_gu`: for `i ≥ 2, j ≥ 2`, `u (tableRev W) j i = (g (tableRev W) j i + u (tableRev W) (j + 1) (i - 1)) / 2`,
  --    which is `G i j = (D i j + G (i - 1) (j + 1)) / 2`, i.e., `D i j = 2 G i j - G (i - 1) (j + 1)`!!
  -- 3. For `j = 1, i ≥ 3`:
  --    `u (tableRev W) 1 i = (g (tableRev W) 1 i + u (tableRev W) 2 (i - 1)) / 2`?
  --    Wait: `i ≥ 3` means `i ≥ 2` in the second argument of `u (tableRev W) 1 i`!
  --    So `u (tableRev W) 1 i = (g (tableRev W) 1 i + u (tableRev W) 2 (i - 1)) / 2 = (D i 1 + G (i - 1) 2) / 2`!
  --    Setting `E i := 2 * uTriple (tableRev W) 1 i`:
  --    - `E i = D i 1 + G (i - 1) 2`, so `D i 1 = E i - G (i - 1) 2`!!
  --    - `2 * G i 1 = 4 * Z i 1 = 4 * (u 1 i + u 1 (i - 1)) / 2 = 2 u 1 i + 2 u 1 (i - 1) = E i + E (i - 1)`!!
  -- OH MY GOODNESS!! Lemma 9 is a 15-LINE DIRECT ALGEBRAIC CONSEQUENCE of `KTripleT W i j = KTriple (tableRev W) j i`!!
  intro Z G D
  refine ⟨fun i => 2 * uTriple (tableRev W) 1 i, fun i hi => ?_⟩
  have hg_eq_D : ∀ a b, 1 ≤ a → 1 ≤ b → gTriple (tableRev W) b a = D a b := by
    intro a b ha hb
    unfold D; unfold gTriple DTable tableRev
    rw [if_neg (by omega : ¬ (b = 0 ∨ a = 0)), if_neg (by omega : ¬ (a = 0 ∨ b = 0))]
  have hG_eq_u : ∀ a b, 1 ≤ a → 2 ≤ b → G a b = uTriple (tableRev W) b a := by
    intro a b ha hb
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 2 := ⟨b - 2, by omega⟩
    have hZ : Z a (m + 2) = (Z a (m + 1) + uTriple (tableRev W) (m + 2) a) / 2 := rfl
    unfold G GTable
    rw [if_neg (by omega : m + 2 ≠ 0), if_neg (by omega : m + 2 ≠ 1),
        show m + 2 - 1 = m + 1 by omega]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) `W i j = 2 D i j - D (i + 1) j`
    intro j hj
    unfold D DTable
    rw [if_neg (by omega : ¬ (i = 0 ∨ j = 0)), if_neg (by omega : ¬ (i + 1 = 0 ∨ j = 0))]
    have hs : Summable (fun d : ℕ => (1 / 2 : ℝ) ^ (d + 1) * W (i + d) j) := by
      have hrev : TableBounded (tableRev W) := by
        obtain ⟨B, hB⟩ := hW; exact ⟨B, fun a b ha hb => hB b a hb ha⟩
      exact summable_gTriple hrev hj (by omega)
    rw [hs.tsum_eq_zero_add]
    have hshift : (∑' d : ℕ, (1 / 2 : ℝ) ^ (d + 1 + 1) * W (i + (d + 1)) j) =
        (1 / 2 : ℝ) * ∑' d : ℕ, (1 / 2 : ℝ) ^ (d + 1) * W (i + 1 + d) j := by
      rw [← tsum_mul_left]; congr 1; funext d
      have : i + (d + 1) = i + 1 + d := by omega
      rw [this, pow_succ]; ring
    rw [hshift]; simp only [Nat.add_zero, pow_one]; ring
  · -- (2) `D i j = 2 G i j - G (i - 1) (j + 1)` for `j ≥ 2`
    intro j hj
    rw [hG_eq_u i j (by omega) hj, hG_eq_u (i - 1) (j + 1) (by omega) (by omega),
        ← hg_eq_D i j (by omega) (by omega)]
    obtain ⟨p, rfl⟩ : ∃ p, i = p + 2 := ⟨i - 2, by omega⟩
    have hu : uTriple (tableRev W) j (p + 2) =
        (gTriple (tableRev W) j (p + 2) + uTriple (tableRev W) (j + 1) (p + 1)) / 2 := rfl
    rw [show p + 2 - 1 = p + 1 by omega]
    linarith
  · -- (3a) `D i 1 = E i - G (i - 1) 2`
    rw [hG_eq_u (i - 1) 2 (by omega) le_rfl, ← hg_eq_D i 1 (by omega) le_rfl]
    obtain ⟨p, rfl⟩ : ∃ p, i = p + 2 := ⟨i - 2, by omega⟩
    have hu : uTriple (tableRev W) 1 (p + 2) =
        (gTriple (tableRev W) 1 (p + 2) + uTriple (tableRev W) 2 (p + 1)) / 2 := rfl
    rw [show p + 2 - 1 = p + 1 by omega]
    linarith
  · -- (3b) `2 G i 1 = E i + E (i - 1)`
    obtain ⟨p, rfl⟩ : ∃ p, i = p + 2 := ⟨i - 2, by omega⟩
    have hZ : Z (p + 2) 1 = (uTriple (tableRev W) 1 (p + 2) + uTriple (tableRev W) 1 (p + 1)) / 2 := rfl
    unfold G GTable
    simp only [one_ne_zero, ↓reduceIte, sub_zero]
    rw [show p + 2 - 1 = p + 1 by omega]
    linarith

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
