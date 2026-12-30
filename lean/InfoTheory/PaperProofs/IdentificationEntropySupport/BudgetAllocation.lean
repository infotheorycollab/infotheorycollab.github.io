import InfoTheory.PaperProofs.IdentificationEntropySupport.Packing
import Mathlib.Data.Finset.Sort

/-!
# Budget Allocation and Truncation (Section III, lower bound preparation)

Proves:
1. Elementary 2-point LP / Carathéodory reduction for finite distributions under one linear
   budget constraint.
2. Level truncation at `L = log m` with `O(1)` loss in the cost envelope.
3. Floor rounding of two-point counts + free-letter fill, yielding coordinate `t`-packings
   `S_i` with `|S_i| ≤ m^{B'}`, total cost `≤ n Γ`, and `n⁻¹ ∑_i log |S_i| ≥ F(t, Γ) - O(1)`.
4. Unconstrained truncation to `⌊m^B⌋` for any fixed `B > 0`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.IdentificationEntropy

section TwoPointLP

/-- Elementary 2-point LP reduction: any finite probability vector `(w, b, u)` satisfying
`∑ w_j b_j ≤ Γ` can be replaced by a 2-point convex combination of two of its indices
with no increase in average cost and no decrease in average utility. -/
lemma exists_two_point_of_finite_dist :
    ∀ (k : ℕ) (w b u : Fin k → ℝ) (Γ : ℝ),
      (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → (∑ j, w j * b j ≤ Γ) →
      ∃ (j₁ j₂ : Fin k) (p₁ p₂ : ℝ),
        0 ≤ p₁ ∧ 0 ≤ p₂ ∧ p₁ + p₂ = 1 ∧
        p₁ * b j₁ + p₂ * b j₂ ≤ Γ ∧
        ∑ j, w j * u j ≤ p₁ * u j₁ + p₂ * u j₂ := by
  intro k
  induction k with
  | zero =>
    intro w _ _ _ _ hw1 _
    simp at hw1
  | succ k ih =>
    intro w b u Γ hw0 hw1 hwb
    cases k with
    | zero =>
      refine ⟨0, 0, 1, 0, zero_le_one, le_rfl, by norm_num, ?_, ?_⟩
      · have hw0_eq : w 0 = 1 := by simpa [Fin.sum_univ_one] using hw1
        rw [Fin.sum_univ_one, hw0_eq, one_mul] at hwb
        linarith
      · have hw0_eq : w 0 = 1 := by simpa [Fin.sum_univ_one] using hw1
        rw [Fin.sum_univ_one, hw0_eq]; linarith
    | succ k' =>
      cases k' with
      | zero =>
        refine ⟨0, 1, w 0, w 1, hw0 0, hw0 1, ?_, ?_, ?_⟩
        · simpa [Fin.sum_univ_two] using hw1
        · simpa [Fin.sum_univ_two] using hwb
        · rw [Fin.sum_univ_two]
      | succ k'' =>
        -- We have `k + 1 = k'' + 3 ≥ 3` points. Helper: if some index `j₀` has `w j₀ = 0`,
        -- drop `j₀` via `j₀.succAbove` and apply `ih`.
        have hdrop : ∀ (w' : Fin (k'' + 3) → ℝ),
            (∀ j, 0 ≤ w' j) → (∑ j, w' j = 1) → (∑ j, w' j * b j ≤ Γ) →
            (∑ j, w j * u j ≤ ∑ j, w' j * u j) →
            (∃ j₀ : Fin (k'' + 3), w' j₀ = 0) →
            ∃ (j₁ j₂ : Fin (k'' + 3)) (p₁ p₂ : ℝ),
              0 ≤ p₁ ∧ 0 ≤ p₂ ∧ p₁ + p₂ = 1 ∧
              p₁ * b j₁ + p₂ * b j₂ ≤ Γ ∧
              ∑ j, w j * u j ≤ p₁ * u j₁ + p₂ * u j₂ := by
          rintro w' hw'0 hw'1 hw'b hw'u ⟨j₀, hj₀⟩
          let w'' : Fin (k'' + 2) → ℝ := fun i => w' (j₀.succAbove i)
          let b'' : Fin (k'' + 2) → ℝ := fun i => b (j₀.succAbove i)
          let u'' : Fin (k'' + 2) → ℝ := fun i => u (j₀.succAbove i)
          have hsum_drop : ∀ f : Fin (k'' + 3) → ℝ,
              f j₀ = 0 → ∑ i : Fin (k'' + 2), f (j₀.succAbove i) = ∑ j : Fin (k'' + 3), f j := by
            intro f hf0
            have h := Fin.sum_univ_succAbove f j₀
            linarith
          have hw''1 : ∑ i, w'' i = 1 := by
            rw [hsum_drop w' hj₀, hw'1]
          have hw''b : ∑ i, w'' i * b'' i ≤ Γ := by
            have h := hsum_drop (fun j => w' j * b j) (by simp [hj₀])
            linarith
          have hw''u : ∑ i, w'' i * u'' i = ∑ j, w' j * u j :=
            hsum_drop (fun j => w' j * u j) (by simp [hj₀])
          rcases ih w'' b'' u'' Γ (fun i => hw'0 _) hw''1 hw''b with
            ⟨i₁, i₂, p₁, p₂, hp1, hp2, hp12, hpb, hpu⟩
          exact ⟨j₀.succAbove i₁, j₀.succAbove i₂, p₁, p₂, hp1, hp2, hp12, hpb, by linarith⟩
        -- If any of `0, 1, 2` already has weight 0, drop it immediately.
        let i0 : Fin (k'' + 3) := ⟨0, by omega⟩
        let i1 : Fin (k'' + 3) := ⟨1, by omega⟩
        let i2 : Fin (k'' + 3) := ⟨2, by omega⟩
        by_cases hz : w i0 = 0 ∨ w i1 = 0 ∨ w i2 = 0
        · rcases hz with h0 | h1 | h2
          · exact hdrop w hw0 hw1 hwb le_rfl ⟨i0, h0⟩
          · exact hdrop w hw0 hw1 hwb le_rfl ⟨i1, h1⟩
          · exact hdrop w hw0 hw1 hwb le_rfl ⟨i2, h2⟩
        push_neg at hz
        -- Sort the three distinct indices `{i0, i1, i2}` by their `b`-values into `a₁, a₂, a₃`
        -- with `b a₁ ≤ b a₂ ≤ b a₃` and `a₁, a₂, a₃` pairwise distinct.
        have hsort : ∃ a₁ a₂ a₃ : Fin (k'' + 3),
            a₁ ≠ a₂ ∧ a₂ ≠ a₃ ∧ a₁ ≠ a₃ ∧
            b a₁ ≤ b a₂ ∧ b a₂ ≤ b a₃ ∧
            0 < w a₁ ∧ 0 < w a₂ ∧ 0 < w a₃ := by
          have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
          have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this
          have h02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i0, i2] at this
          have hw0' : 0 < w i0 := lt_of_le_of_ne (hw0 i0) (Ne.symm hz.1)
          have hw1' : 0 < w i1 := lt_of_le_of_ne (hw0 i1) (Ne.symm hz.2.1)
          have hw2' : 0 < w i2 := lt_of_le_of_ne (hw0 i2) (Ne.symm hz.2.2)
          rcases le_total (b i0) (b i1) with h01b | h10b
          · rcases le_total (b i1) (b i2) with h12b | h21b
            · exact ⟨i0, i1, i2, h01, h12, h02, h01b, h12b, hw0', hw1', hw2'⟩
            · rcases le_total (b i0) (b i2) with h02b | h20b
              · exact ⟨i0, i2, i1, h02, h12.symm, h01, h02b, h21b, hw0', hw2', hw1'⟩
              · exact ⟨i2, i0, i1, h02.symm, h01, h12.symm, h20b, h01b, hw2', hw0', hw1'⟩
          · rcases le_total (b i0) (b i2) with h02b | h20b
            · exact ⟨i1, i0, i2, h01.symm, h02, h12, h10b, h02b, hw1', hw0', hw2'⟩
            · rcases le_total (b i1) (b i2) with h12b | h21b
              · exact ⟨i1, i2, i0, h12, h02.symm, h01.symm, h12b, h20b, hw1', hw2', hw0'⟩
              · exact ⟨i2, i1, i0, h12.symm, h01.symm, h02.symm, h21b, h10b, hw2', hw1', hw0'⟩
        rcases hsort with ⟨a₁, a₂, a₃, h12, h23, h13, hb12, hb23, hw1p, hw2p, hw3p⟩
        -- Helper to merge two distinct indices `x ≠ y` with `b x = b y` and `u x ≤ u y` (moving weight `x ↦ y`).
        have hmerge : ∀ (x y : Fin (k'' + 3)), x ≠ y → b x = b y → u x ≤ u y →
            ∃ (j₁ j₂ : Fin (k'' + 3)) (p₁ p₂ : ℝ),
              0 ≤ p₁ ∧ 0 ≤ p₂ ∧ p₁ + p₂ = 1 ∧
              p₁ * b j₁ + p₂ * b j₂ ≤ Γ ∧
              ∑ j, w j * u j ≤ p₁ * u j₁ + p₂ * u j₂ := by
          intro x y hxy hbxy huxy
          classical
          let w' : Fin (k'' + 3) → ℝ := fun j =>
            if j = x then 0 else if j = y then w y + w x else w j
          have hw'0 : ∀ j, 0 ≤ w' j := by
            intro j; simp only [w']; split_ifs
            · exact le_rfl
            · exact add_nonneg (hw0 y) (hw0 x)
            · exact hw0 j
          have hdiff_sum : ∀ f : Fin (k'' + 3) → ℝ,
              ∑ j, w' j * f j - ∑ j, w j * f j = w x * (f y - f x) := by
            intro f
            rw [← Finset.sum_sub_distrib]
            have hterm : ∀ j : Fin (k'' + 3), w' j * f j - w j * f j =
                (if j = x then -w x * f x else 0) + (if j = y then w x * f y else 0) := by
              intro j
              by_cases hjx : j = x
              · subst hjx; simp [w', hxy]
              · by_cases hjy : j = y
                · subst hjy; simp [w', Ne.symm hxy]; ring
                · simp [w', hjx, hjy]
            simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp [Finset.mem_univ]; ring
          have hw'1 : ∑ j, w' j = 1 := by
            have h := hdiff_sum (fun _ => 1)
            simp only [mul_one, sub_self, mul_zero] at h
            linarith
          have hw'b : ∑ j, w' j * b j ≤ Γ := by
            have h := hdiff_sum b
            rw [hbxy, sub_self, mul_zero] at h
            linarith
          have hw'u : ∑ j, w j * u j ≤ ∑ j, w' j * u j := by
            have h := hdiff_sum u
            have hnn : 0 ≤ w x * (u y - u x) := mul_nonneg (hw0 x) (by linarith)
            linarith
          exact hdrop w' hw'0 hw'1 hw'b hw'u ⟨x, by simp [w']⟩
        by_cases heq12 : b a₁ = b a₂
        · rcases le_total (u a₁) (u a₂) with hu | hu
          · exact hmerge a₁ a₂ h12 heq12 hu
          · exact hmerge a₂ a₁ h12.symm heq12.symm hu
        by_cases heq23 : b a₂ = b a₃
        · rcases le_total (u a₂) (u a₃) with hu | hu
          · exact hmerge a₂ a₃ h23 heq23 hu
          · exact hmerge a₃ a₂ h23.symm heq23.symm hu
        -- Strict case `b a₁ < b a₂ < b a₃`: write `b a₂ = α b a₁ + (1 - α) b a₃`.
        have hlt12 : b a₁ < b a₂ := lt_of_le_of_ne hb12 heq12
        have hlt23 : b a₂ < b a₃ := lt_of_le_of_ne hb23 heq23
        have hlt13 : b a₁ < b a₃ := lt_trans hlt12 hlt23
        set α : ℝ := (b a₃ - b a₂) / (b a₃ - b a₁)
        have hα0 : 0 < α := div_pos (by linarith) (by linarith)
        have hα1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have h1α0 : 0 < 1 - α := by linarith
        have hb_comb : α * b a₁ + (1 - α) * b a₃ = b a₂ := by
          simp only [α]; field_simp [(by linarith : b a₃ - b a₁ ≠ 0)]; ring
        -- General shift `w_δ` adding `α δ` to `a₁`, `-δ` to `a₂`, `(1-α) δ` to `a₃`.
        classical
        let shift (δ : ℝ) : Fin (k'' + 3) → ℝ := fun j =>
          w j + (if j = a₁ then α * δ else 0) + (if j = a₂ then -δ else 0) +
            (if j = a₃ then (1 - α) * δ else 0)
        have hshift_diff : ∀ (δ : ℝ) (f : Fin (k'' + 3) → ℝ),
            ∑ j, shift δ j * f j - ∑ j, w j * f j =
            δ * (α * f a₁ + (1 - α) * f a₃ - f a₂) := by
          intro δ f
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ j, shift δ j * f j - w j * f j =
              (if j = a₁ then α * δ * f a₁ else 0) +
              (if j = a₂ then -δ * f a₂ else 0) +
              (if j = a₃ then (1 - α) * δ * f a₃ else 0) := by
            intro j; simp only [shift]
            split_ifs <;> subst_vars <;> ring
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [Finset.mem_univ]; ring
        have hshift_sum1 : ∀ δ, ∑ j, shift δ j = 1 := by
          intro δ
          have h := hshift_diff δ (fun _ => 1)
          simp only [mul_one] at h
          linarith
        have hshift_b : ∀ δ, ∑ j, shift δ j * b j ≤ Γ := by
          intro δ
          have h := hshift_diff δ b
          rw [hb_comb, sub_self, mul_zero] at h
          linarith
        by_cases hcase : u a₂ ≤ α * u a₁ + (1 - α) * u a₃
        · -- Choose `δ = w a₂ > 0`: zeroes out `a₂`.
          refine hdrop (shift (w a₂)) ?_ (hshift_sum1 _) (hshift_b _) ?_ ⟨a₂, ?_⟩
          · intro j; simp only [shift]
            by_cases h1 : j = a₁
            · subst h1; simp [h12, h13]; nlinarith
            · by_cases h2 : j = a₂
              · subst h2; simp [h12.symm, h23]
              · by_cases h3 : j = a₃
                · subst h3; simp [h13.symm, h23.symm]; nlinarith
                · simp [h1, h2, h3, hw0 j]
          · have h := hshift_diff (w a₂) u
            have hnn : 0 ≤ w a₂ * (α * u a₁ + (1 - α) * u a₃ - u a₂) :=
              mul_nonneg hw2p.le (by linarith)
            linarith
          · simp [shift, h12.symm, h23]
        · -- Choose `δ = -min (w a₁ / α) (w a₃ / (1 - α)) < 0`: zeroes out `a₁` or `a₃`.
          push_neg at hcase
          set d₁ : ℝ := w a₁ / α
          set d₃ : ℝ := w a₃ / (1 - α)
          set δ : ℝ := -min d₁ d₃
          have hδ_neg : δ ≤ 0 := by
            have : 0 ≤ min d₁ d₃ := le_min (div_nonneg hw1p.le hα0.le) (div_nonneg hw3p.le h1α0.le)
            linarith
          have hαδ : w a₁ + α * δ ≥ 0 := by
            have hle : min d₁ d₃ ≤ d₁ := min_le_left _ _
            have hmul := mul_le_mul_of_nonneg_left hle hα0.le
            have hcancel : α * d₁ = w a₁ := mul_div_cancel₀ _ hα0.ne'
            linarith
          have h1αδ : w a₃ + (1 - α) * δ ≥ 0 := by
            have hle : min d₁ d₃ ≤ d₃ := min_le_right _ _
            have hmul := mul_le_mul_of_nonneg_left hle h1α0.le
            have hcancel : (1 - α) * d₃ = w a₃ := mul_div_cancel₀ _ h1α0.ne'
            linarith
          have hzero : ∃ j₀, shift δ j₀ = 0 := by
            rcases le_total d₁ d₃ with hle | hle
            · refine ⟨a₁, ?_⟩
              simp only [shift, ↓reduceIte, h12, h13, add_zero]
              have hmin : min d₁ d₃ = d₁ := min_eq_left hle
              simp only [δ, hmin, d₁]
              field_simp [hα0.ne']; ring
            · refine ⟨a₃, ?_⟩
              simp only [shift, ↓reduceIte, h13.symm, h23.symm, add_zero]
              have hmin : min d₁ d₃ = d₃ := min_eq_right hle
              simp only [δ, hmin, d₃]
              field_simp [h1α0.ne']; ring
          refine hdrop (shift δ) ?_ (hshift_sum1 _) (hshift_b _) ?_ hzero
          · intro j; simp only [shift]
            by_cases h1 : j = a₁
            · subst h1; simp [h12, h13]; linarith
            · by_cases h2 : j = a₂
              · subst h2; simp [h12.symm, h23]; linarith
              · by_cases h3 : j = a₃
                · subst h3; simp [h13.symm, h23.symm]; linarith
                · simp [h1, h2, h3, hw0 j]
          · have h := hshift_diff δ u
            have hnn : 0 ≤ δ * (α * u a₁ + (1 - α) * u a₃ - u a₂) :=
              mul_nonneg_of_nonpos_of_nonpos hδ_neg (by linarith)
            linarith

end TwoPointLP

section BudgetAllocation

variable {X : Type*}

/-- Cost-model budget allocation (Section III, lower bound preparation):
given `HasPolyPackingGrowth h c C D`, a free letter `c x₀ = 0`, budget `Γ > 0`, and `n ≥ m`
sufficiently large with `t = (log m)^10 / √m`, there exist coordinate `t`-packings `S i`
with sizes `1 ≤ |S i| ≤ m^{D + 2}`, total word cost `≤ n Γ`, and
`n⁻¹ ∑_i log |S i| ≥ F(t, Γ) - C_alloc`. -/
theorem cost_budget_allocation (h : X → X → ℝ) (c : X → ℝ)
    {x₀ : X} (hx₀ : c x₀ = 0)
    {C D Γ : ℝ} (hG : HasPolyPackingGrowth h c C D) (hΓ : 0 < Γ)
    {n : ℕ} {m : ℝ} (hm_le_n : m ≤ (n : ℝ))
    (hm_large : max (Real.exp 2) ((C * (2 : ℝ) ^ D) ^ (1 : ℝ)) ≤ m)
    (ht_lt1 : (Real.log m) ^ 10 / Real.sqrt m < 1)
    (hsize_bound : C * (1 + Real.log m) ^ D * ((Real.log m) ^ 10 / Real.sqrt m) ^ (-D) ≤ m ^ (D + 2)) :
    ∃ (S : Fin n → Finset X),
      (∀ i, (S i).Nonempty) ∧
      (∀ i, IsPacking h ((Real.log m) ^ 10 / Real.sqrt m) (S i)) ∧
      (∀ i, ((S i).card : ℝ) ≤ m ^ (D + 2)) ∧
      (∀ w : Fin n → X, (∀ i, w i ∈ S i) → ∑ i : Fin n, c (w i) ≤ (n : ℝ) * Γ) ∧
      costEnvelope h c ((Real.log m) ^ 10 / Real.sqrt m) Γ -
        (1 + Γ * (Real.log C + 2 * D) + 2 * (D + 2)) ≤
        (1 / (n : ℝ)) * ∑ i : Fin n, Real.log ((S i).card : ℝ) := by
  set L : ℝ := Real.log m
  set t : ℝ := L ^ 10 / Real.sqrt m
  have hm_ge_e2 : Real.exp 2 ≤ m := le_trans (le_max_left _ _) hm_large
  have hm_pos : 0 < m := lt_of_lt_of_le (Real.exp_pos 2) hm_ge_e2
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hm_pos hm_le_n
  have hL_ge2 : 2 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 2) hm_ge_e2
    rwa [Real.log_exp] at this
  have hL_pos : 0 < L := by linarith
  have ht0 : 0 < t := div_pos (pow_pos hL_pos 10) (Real.sqrt_pos.mpr hm_pos)
  have hC_pos : 0 < C := by linarith [hG.1]
  have hD_pos : 0 < D := by linarith [hG.2.1]
  -- Pick a finite distribution within `1` of `F(t, Γ)`.
  have hne : {v : ℝ | ∃ (k : ℕ) (w b : Fin k → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, 0 ≤ b j) ∧
      (∑ j, w j * b j ≤ Γ) ∧
      v = ∑ j, w j * Real.log (costPackingReal h c t (b j))}.Nonempty :=
    ⟨Real.log (costPackingReal h c t 0), 1, fun _ => 1, fun _ => 0, fun _ => zero_le_one,
      by simp, fun _ => le_rfl, by simpa using hΓ.le, by simp⟩
  have hlt_sup : costEnvelope h c t Γ - 1 < costEnvelope h c t Γ := by linarith
  rcases exists_lt_of_lt_csSup hne hlt_sup with ⟨v₀, ⟨k, w, b, hw0, hw1, hb0, hwb, rfl⟩, hv₀⟩
  -- Truncate levels `b j > L` to `0`.
  let b' : Fin k → ℝ := fun j => if b j ≤ L then b j else 0
  have hb'0 : ∀ j, 0 ≤ b' j := fun j => by
    simp only [b']; split_ifs
    · exact hb0 j
    · exact le_rfl
  have hb'_le_L : ∀ j, b' j ≤ L := fun j => by
    simp only [b']; split_ifs with hle
    · exact hle
    · exact hL_pos.le
  have hwb' : ∑ j, w j * b' j ≤ Γ := by
    refine le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw0 j)) hwb
    simp only [b']; split_ifs
    · exact le_rfl
    · exact hb0 j
  -- Bound the loss from replacing `b j > L` by `0`.
  have htrunc_loss :
      ∑ j, w j * Real.log (costPackingReal h c t (b j)) -
      ∑ j, w j * Real.log (costPackingReal h c t (b' j)) ≤
      Γ * (Real.log C + 2 * D) := by
    rw [← Finset.sum_sub_distrib]
    have hlog_inv_t : Real.log (1 / t) ≤ L / 2 := by
      have h1 : 1 / t = Real.sqrt m / L ^ 10 := by simp [t]
      have hL10 : 1 ≤ L ^ 10 := one_le_pow₀ (by linarith)
      have hle : Real.sqrt m / L ^ 10 ≤ Real.sqrt m := div_le_self (Real.sqrt_nonneg _) hL10
      calc
        Real.log (1 / t) = Real.log (Real.sqrt m / L ^ 10) := by rw [h1]
        _ ≤ Real.log (Real.sqrt m) := Real.log_le_log (div_pos (Real.sqrt_pos.mpr hm_pos) (pow_pos hL_pos 10)) hle
        _ = L / 2 := Real.log_sqrt hm_pos.le
    have hterm : ∀ j : Fin k,
        w j * Real.log (costPackingReal h c t (b j)) -
        w j * Real.log (costPackingReal h c t (b' j)) ≤
        w j * (b j / L) * (Real.log C + D * L) + w j * (D * b j) := by
      intro j
      by_cases hle : b j ≤ L
      · simp only [b', if_pos hle, sub_self]
        have hlogC : 0 ≤ Real.log C := Real.log_nonneg hG.1
        have h1 : 0 ≤ w j * (b j / L) * (Real.log C + D * L) :=
          mul_nonneg (mul_nonneg (hw0 j) (div_nonneg (hb0 j) hL_pos.le)) (by positivity)
        have h2 : 0 ≤ w j * (D * b j) := mul_nonneg (hw0 j) (mul_nonneg hD_pos.le (hb0 j))
        linarith
      · push_neg at hle
        simp only [b', if_neg (not_le.mpr hle)]
        have hlog0 : 0 ≤ Real.log (costPackingReal h c t 0) :=
          Real.log_nonneg (one_le_costPackingReal hG hx₀ ht0 ht_lt1 le_rfl)
        have hpos_bj : 0 < costPackingReal h c t (b j) :=
          lt_of_lt_of_le zero_lt_one (one_le_costPackingReal hG hx₀ ht0 ht_lt1 (hb0 j))
        have hgrowth_bj : Real.log (costPackingReal h c t (b j)) ≤
            Real.log C + D * Real.log (1 + b j) + D * Real.log (1 / t) := by
          have hle_g := costPackingReal_le_of_growth hG ht0 ht_lt1 (hb0 j)
          calc
            Real.log (costPackingReal h c t (b j))
              ≤ Real.log (C * (1 + b j) ^ D * t ^ (-D)) := Real.log_le_log hpos_bj hle_g
            _ = Real.log C + D * Real.log (1 + b j) + (-D) * Real.log t := by
                have h1b_pos : 0 < 1 + b j := by linarith [hb0 j]
                rw [Real.log_mul (mul_pos hC_pos (Real.rpow_pos_of_pos h1b_pos D)).ne' (Real.rpow_pos_of_pos ht0 (-D)).ne',
                  Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos h1b_pos D).ne',
                  Real.log_rpow h1b_pos, Real.log_rpow ht0]
            _ = Real.log C + D * Real.log (1 + b j) + D * Real.log (1 / t) := by
                rw [one_div, Real.log_inv]; ring
        have hlog1b : Real.log (1 + b j) ≤ b j := by
          have h := Real.log_le_sub_one_of_pos (by linarith [hb0 j] : 0 < 1 + b j)
          linarith
        have h1_le_bL : 1 ≤ b j / L := (one_le_div hL_pos).mpr hle.le
        have hlogC : 0 ≤ Real.log C := Real.log_nonneg hG.1
        have hstep : Real.log (costPackingReal h c t (b j)) ≤
            (b j / L) * (Real.log C + D * L) + D * b j := by
          have h1 : Real.log C + D * Real.log (1 / t) ≤ Real.log C + D * L := by nlinarith
          have h2 : Real.log C + D * L ≤ (b j / L) * (Real.log C + D * L) :=
            le_mul_of_one_le_left (by positivity) h1_le_bL
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hstep (hw0 j)
        have hsub0 : 0 ≤ w j * Real.log (costPackingReal h c t 0) := mul_nonneg (hw0 j) hlog0
        linarith
    calc
      ∑ j, (w j * Real.log (costPackingReal h c t (b j)) -
          w j * Real.log (costPackingReal h c t (b' j)))
        ≤ ∑ j, (w j * (b j / L) * (Real.log C + D * L) + w j * (D * b j)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = ((∑ j, w j * b j) / L) * (Real.log C + D * L) + D * (∑ j, w j * b j) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (Γ / L) * (Real.log C + D * L) + D * Γ := by
          have hlogC : 0 ≤ Real.log C := Real.log_nonneg hG.1
          have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hwb hL_pos.le) (by positivity : 0 ≤ Real.log C + D * L)
          have h2 := mul_le_mul_of_nonneg_left hwb hD_pos.le
          linarith
      _ = Γ * (Real.log C / L + 2 * D) := by field_simp [hL_pos.ne']; ring
      _ ≤ Γ * (Real.log C + 2 * D) := by
          have hlogC : 0 ≤ Real.log C := Real.log_nonneg hG.1
          have hdiv : Real.log C / L ≤ Real.log C := div_le_self hlogC (by linarith)
          nlinarith
  -- Apply 2-point LP reduction to `(w, b', log P(t, b'))`.
  rcases exists_two_point_of_finite_dist k w b' (fun j => Real.log (costPackingReal h c t (b' j)))
      Γ hw0 hw1 hwb' with ⟨j₁, j₂, p₁, p₂, hp1, hp2, hp12, hpb, hpu⟩
  -- Realize optimal packings `T₁, T₂` for levels `b' j₁` and `b' j₂`.
  rcases exists_costPacking_of_growth hG hx₀ ht0 ht_lt1 (hb'0 j₁) with ⟨T₁, hT₁_pack, hT₁_card⟩
  rcases exists_costPacking_of_growth hG hx₀ ht0 ht_lt1 (hb'0 j₂) with ⟨T₂, hT₂_pack, hT₂_card⟩
  -- Round counts `n₁ = ⌊n p₁⌋`, `n₂ = ⌊n p₂⌋` down; fill leftovers with `{x₀}`.
  set n₁ : ℕ := Nat.floor ((n : ℝ) * p₁)
  set n₂ : ℕ := Nat.floor ((n : ℝ) * p₂)
  have hn12 : n₁ + n₂ ≤ n := by
    have h1 : (n₁ : ℝ) ≤ (n : ℝ) * p₁ := Nat.floor_le (mul_nonneg hn_pos.le hp1)
    have h2 : (n₂ : ℝ) ≤ (n : ℝ) * p₂ := Nat.floor_le (mul_nonneg hn_pos.le hp2)
    have hsum : ((n₁ + n₂ : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast; nlinarith
    exact Nat.cast_le.mp hsum
  let S : Fin n → Finset X := fun i =>
    if (i : ℕ) < n₁ then T₁
    else if (i : ℕ) < n₁ + n₂ then T₂
    else {x₀}
  have hT₁_size : (T₁.card : ℝ) ≤ m ^ (D + 2) := by
    rw [hT₁_card]
    have h1 := costPackingReal_le_of_growth hG ht0 ht_lt1 (hb'0 j₁)
    have h2 : (1 + b' j₁) ^ D ≤ (1 + L) ^ D :=
      Real.rpow_le_rpow (by linarith [hb'0 j₁]) (by linarith [hb'_le_L j₁]) hD_pos.le
    have h3 : C * (1 + b' j₁) ^ D * t ^ (-D) ≤ C * (1 + L) ^ D * t ^ (-D) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC_pos.le) (Real.rpow_nonneg ht0.le _)
    exact le_trans h1 (le_trans h3 hsize_bound)
  have hT₂_size : (T₂.card : ℝ) ≤ m ^ (D + 2) := by
    rw [hT₂_card]
    have h1 := costPackingReal_le_of_growth hG ht0 ht_lt1 (hb'0 j₂)
    have h2 : (1 + b' j₂) ^ D ≤ (1 + L) ^ D :=
      Real.rpow_le_rpow (by linarith [hb'0 j₂]) (by linarith [hb'_le_L j₂]) hD_pos.le
    have h3 : C * (1 + b' j₂) ^ D * t ^ (-D) ≤ C * (1 + L) ^ D * t ^ (-D) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC_pos.le) (Real.rpow_nonneg ht0.le _)
    exact le_trans h1 (le_trans h3 hsize_bound)
  have h1_le_m : (1 : ℝ) ≤ m ^ (D + 2) := by
    have hm1 : 1 ≤ m := le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hm_ge_e2
    exact Real.one_le_rpow hm1 (by linarith)
  -- Helper for counting the two index intervals in `Fin n`.
  have hc1 : (Finset.univ.filter fun i : Fin n => (i : ℕ) < n₁).card = n₁ := by
    have hbij : (Finset.univ.filter fun i : Fin n => (i : ℕ) < n₁).card = (Finset.range n₁).card := by
      refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro a _ b _ h; exact Fin.ext h
      · intro k hk
        have hkn : k < n₁ := Finset.mem_range.mp hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkn⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hc2 : (Finset.univ.filter fun i : Fin n => ¬ (i : ℕ) < n₁ ∧ (i : ℕ) < n₁ + n₂).card = n₂ := by
    have hbij : (Finset.univ.filter fun i : Fin n => ¬ (i : ℕ) < n₁ ∧ (i : ℕ) < n₁ + n₂).card =
        (Finset.range n₂).card := by
      refine Finset.card_bij (fun i _ => (i : ℕ) - n₁) ?_ ?_ ?_
      · intro i hi
        have := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      · intro k hk
        have hkn : k < n₂ := Finset.mem_range.mp hk
        refine ⟨⟨n₁ + k, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only
          omega
        · dsimp only; omega
    rw [hbij, Finset.card_range]
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp only [S]; split_ifs
    · exact Finset.card_pos.mp (Nat.cast_pos.mp (by rw [hT₁_card]; linarith [one_le_costPackingReal hG hx₀ ht0 ht_lt1 (hb'0 j₁)]))
    · exact Finset.card_pos.mp (Nat.cast_pos.mp (by rw [hT₂_card]; linarith [one_le_costPackingReal hG hx₀ ht0 ht_lt1 (hb'0 j₂)]))
    · exact Finset.singleton_nonempty x₀
  · intro i; simp only [S]; split_ifs
    · exact hT₁_pack.1
    · exact hT₂_pack.1
    · intro x hx y hy hne; simp only [Finset.mem_singleton] at hx hy; exact absurd (hx.trans hy.symm) hne
  · intro i; simp only [S]; split_ifs
    · exact hT₁_size
    · exact hT₂_size
    · simpa using h1_le_m
  · -- Total cost of any word `w` with `w i ∈ S i` is `≤ n₁ b' j₁ + n₂ b' j₂ ≤ n Γ`.
    intro w hw
    have hcoord : ∀ i : Fin n, c (w i) ≤
        if (i : ℕ) < n₁ then b' j₁ else if (i : ℕ) < n₁ + n₂ then b' j₂ else 0 := by
      intro i
      have hwi := hw i
      simp only [S] at hwi
      split_ifs with h1 h2
      · exact hT₁_pack.2 _ (by simpa [h1] using hwi)
      · exact hT₂_pack.2 _ (by simpa [h1, h2] using hwi)
      · have : w i = x₀ := Finset.mem_singleton.mp (by simpa [h1, h2] using hwi)
        rw [this, hx₀]
    have hsum_ite :
        ∑ i : Fin n, (if (i : ℕ) < n₁ then b' j₁ else if (i : ℕ) < n₁ + n₂ then b' j₂ else 0) =
        (n₁ : ℝ) * b' j₁ + (n₂ : ℝ) * b' j₂ := by
      have hsplit : ∀ i : Fin n,
          (if (i : ℕ) < n₁ then b' j₁ else if (i : ℕ) < n₁ + n₂ then b' j₂ else 0) =
          (if (i : ℕ) < n₁ then b' j₁ else 0) +
          (if ¬ (i : ℕ) < n₁ ∧ (i : ℕ) < n₁ + n₂ then b' j₂ else 0) := by
        intro i; split_ifs <;> simp_all
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, hc1, hc2]
    have h1 : (n₁ : ℝ) ≤ (n : ℝ) * p₁ := Nat.floor_le (mul_nonneg hn_pos.le hp1)
    have h2 : (n₂ : ℝ) ≤ (n : ℝ) * p₂ := Nat.floor_le (mul_nonneg hn_pos.le hp2)
    calc
      ∑ i : Fin n, c (w i)
        ≤ (n₁ : ℝ) * b' j₁ + (n₂ : ℝ) * b' j₂ := le_trans (Finset.sum_le_sum fun i _ => hcoord i) hsum_ite.le
      _ ≤ (n : ℝ) * (p₁ * b' j₁ + p₂ * b' j₂) := by
          have := mul_le_mul_of_nonneg_right h1 (hb'0 j₁)
          have := mul_le_mul_of_nonneg_right h2 (hb'0 j₂)
          linarith
      _ ≤ (n : ℝ) * Γ := mul_le_mul_of_nonneg_left hpb hn_pos.le
  · -- Lower bound on `n⁻¹ ∑_i log |S i|`.
    have hsum_log :
        ∑ i : Fin n, Real.log ((S i).card : ℝ) =
        (n₁ : ℝ) * Real.log (costPackingReal h c t (b' j₁)) +
        (n₂ : ℝ) * Real.log (costPackingReal h c t (b' j₂)) := by
      have hsplit : ∀ i : Fin n, Real.log ((S i).card : ℝ) =
          (if (i : ℕ) < n₁ then Real.log (costPackingReal h c t (b' j₁)) else 0) +
          (if ¬ (i : ℕ) < n₁ ∧ (i : ℕ) < n₁ + n₂ then Real.log (costPackingReal h c t (b' j₂)) else 0) := by
        intro i
        by_cases h1 : (i : ℕ) < n₁
        · simp [S, h1, hT₁_card]
        · by_cases h2 : (i : ℕ) < n₁ + n₂
          · simp [S, h1, h2, hT₂_card]
          · simp [S, h1, h2]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, hc1, hc2]
    rw [hsum_log]
    have hlog1_le : Real.log (costPackingReal h c t (b' j₁)) ≤ (D + 2) * L := by
      have hpos : 0 < costPackingReal h c t (b' j₁) :=
        lt_of_lt_of_le zero_lt_one (one_le_costPackingReal hG hx₀ ht0 ht_lt1 (hb'0 j₁))
      calc
        Real.log (costPackingReal h c t (b' j₁))
          = Real.log (T₁.card : ℝ) := by rw [hT₁_card]
        _ ≤ Real.log (m ^ (D + 2)) := Real.log_le_log (by rwa [hT₁_card]) hT₁_size
        _ = (D + 2) * L := Real.log_rpow hm_pos (D + 2)
    have hlog2_le : Real.log (costPackingReal h c t (b' j₂)) ≤ (D + 2) * L := by
      have hpos : 0 < costPackingReal h c t (b' j₂) :=
        lt_of_lt_of_le zero_lt_one (one_le_costPackingReal hG hx₀ ht0 ht_lt1 (hb'0 j₂))
      calc
        Real.log (costPackingReal h c t (b' j₂))
          = Real.log (T₂.card : ℝ) := by rw [hT₂_card]
        _ ≤ Real.log (m ^ (D + 2)) := Real.log_le_log (by rwa [hT₂_card]) hT₂_size
        _ = (D + 2) * L := Real.log_rpow hm_pos (D + 2)
    have hlog1_nn : 0 ≤ Real.log (costPackingReal h c t (b' j₁)) :=
      Real.log_nonneg (one_le_costPackingReal hG hx₀ ht0 ht_lt1 (hb'0 j₁))
    have hlog2_nn : 0 ≤ Real.log (costPackingReal h c t (b' j₂)) :=
      Real.log_nonneg (one_le_costPackingReal hG hx₀ ht0 ht_lt1 (hb'0 j₂))
    have hn1_ge : (n : ℝ) * p₁ - 1 ≤ (n₁ : ℝ) := le_of_lt (Nat.sub_one_lt_floor _)
    have hn2_ge : (n : ℝ) * p₂ - 1 ≤ (n₂ : ℝ) := le_of_lt (Nat.sub_one_lt_floor _)
    have hL_div_n : L / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      have hLm : L ≤ m := by linarith [Real.log_le_sub_one_of_pos hm_pos]
      linarith
    have hfloor_loss :
        (1 / (n : ℝ)) * ((n₁ : ℝ) * Real.log (costPackingReal h c t (b' j₁)) +
          (n₂ : ℝ) * Real.log (costPackingReal h c t (b' j₂))) ≥
        p₁ * Real.log (costPackingReal h c t (b' j₁)) +
          p₂ * Real.log (costPackingReal h c t (b' j₂)) - 2 * (D + 2) := by
      have h1 := mul_le_mul_of_nonneg_right hn1_ge hlog1_nn
      have h2 := mul_le_mul_of_nonneg_right hn2_ge hlog2_nn
      have hsum_ge :
          (n : ℝ) * (p₁ * Real.log (costPackingReal h c t (b' j₁)) +
            p₂ * Real.log (costPackingReal h c t (b' j₂))) - 2 * (D + 2) * L ≤
          (n₁ : ℝ) * Real.log (costPackingReal h c t (b' j₁)) +
            (n₂ : ℝ) * Real.log (costPackingReal h c t (b' j₂)) := by
        linarith
      have hdiv := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 1 / (n : ℝ))
      have hsimp : (1 / (n : ℝ)) * ((n : ℝ) * (p₁ * Real.log (costPackingReal h c t (b' j₁)) +
            p₂ * Real.log (costPackingReal h c t (b' j₂))) - 2 * (D + 2) * L) =
          p₁ * Real.log (costPackingReal h c t (b' j₁)) +
            p₂ * Real.log (costPackingReal h c t (b' j₂)) - 2 * (D + 2) * (L / (n : ℝ)) := by
        field_simp [hn_pos.ne']
      rw [hsimp] at hdiv
      have hL_term : 2 * (D + 2) * (L / (n : ℝ)) ≤ 2 * (D + 2) :=
        mul_le_of_le_one_right (by linarith) hL_div_n
      linarith [hdiv, hL_term]
    have hfinal : costEnvelope h c t Γ - (1 + Γ * (Real.log C + 2 * D) + 2 * (D + 2)) ≤
        (1 / (n : ℝ)) * ((n₁ : ℝ) * Real.log (costPackingReal h c t (b' j₁)) +
          (n₂ : ℝ) * Real.log (costPackingReal h c t (b' j₂))) := by
      linarith [hv₀, htrunc_loss, hpu, hfloor_loss]
    exact hfinal

/-- Unconstrained packing truncation: for any fixed `B > 0` and `m^B ≥ 2`, there exists a
nonempty `t`-packing `S` of size `|S| ≤ m^B` with
`(log |S| : EReal) ≥ min (logENat (packingNumber h t)) (B * log m) - log 2`. -/
theorem unconstrained_packing_truncation [Nonempty X] (h : X → X → ℝ)
    {B m t : ℝ} (hB : 0 < B) (hm : 1 < m) (hmB : 2 ≤ m ^ B) :
    ∃ S : Finset X, S.Nonempty ∧ IsPacking h t S ∧ (S.card : ℝ) ≤ m ^ B ∧
      min (logENat (packingNumber h t)) ((B * Real.log m : ℝ) : EReal) - (Real.log 2 : EReal) ≤
        ((Real.log (S.card : ℝ) : ℝ) : EReal) := by
  set K : ℕ := Nat.floor (m ^ B)
  have hK_ge2 : 2 ≤ K := Nat.le_floor hmB
  have hK_le : (K : ℝ) ≤ m ^ B := Nat.floor_le (by positivity)
  have hK_gt : m ^ B / 2 ≤ (K : ℝ) := by
    have h1 : m ^ B - 1 < (K : ℝ) := Nat.sub_one_lt_floor (m ^ B)
    linarith
  by_cases hbig : (K : ENat) ≤ packingNumber h t
  · -- There exists a `t`-packing `S₀` with `S₀.card ≥ K`; take a subset `S ⊆ S₀` of card `K`.
    have hex : ∃ S₀ : Finset X, IsPacking h t S₀ ∧ K ≤ S₀.card := by
      by_contra hnone
      push_neg at hnone
      have hle : packingNumber h t ≤ ((K - 1 : ℕ) : ENat) := by
        refine iSup₂_le fun S₀ hS₀ => ?_
        exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt (hnone S₀ hS₀))
      have hK_le' : K ≤ K - 1 := Nat.cast_le.mp (le_trans hbig hle)
      omega
    rcases hex with ⟨S₀, hS₀_pack, hS₀_card⟩
    rcases Finset.exists_subset_card_eq hS₀_card with ⟨S, hS_sub, hS_card⟩
    refine ⟨S, Finset.card_pos.mp (by omega),
      fun x hx y hy hne => hS₀_pack x (hS_sub hx) y (hS_sub hy) hne,
      by rw [hS_card]; exact hK_le, ?_⟩
    have hmin_le : min (logENat (packingNumber h t)) ((B * Real.log m : ℝ) : EReal) ≤
        ((B * Real.log m : ℝ) : EReal) := min_le_right _ _
    have hlogK : B * Real.log m - Real.log 2 ≤ Real.log (S.card : ℝ) := by
      rw [hS_card]
      have hm_pos : 0 < m := by linarith
      have h1 : Real.log (m ^ B / 2) ≤ Real.log (K : ℝ) :=
        Real.log_le_log (by positivity) hK_gt
      rw [Real.log_div (Real.rpow_pos_of_pos hm_pos B).ne' (by norm_num),
        Real.log_rpow hm_pos B] at h1
      exact h1
    calc
      min (logENat (packingNumber h t)) ((B * Real.log m : ℝ) : EReal) - (Real.log 2 : EReal)
        ≤ ((B * Real.log m : ℝ) : EReal) - (Real.log 2 : EReal) :=
          EReal.sub_le_sub hmin_le le_rfl
      _ = ((B * Real.log m - Real.log 2 : ℝ) : EReal) := rfl
      _ ≤ ((Real.log (S.card : ℝ) : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hlogK
  · -- `packingNumber h t < K < ⊤`, so it is finite and attained by some `S`.
    push_neg at hbig
    have hlt_top : packingNumber h t < ⊤ := lt_trans hbig (WithTop.coe_lt_top K)
    set P : ℕ := (packingNumber h t).toNat
    have hP_eq : (P : ENat) = packingNumber h t := ENat.natCast_toNat hlt_top.ne
    have hP_pos : 1 ≤ P := by
      have h1 := one_le_packingNumber h t
      rw [← hP_eq] at h1
      exact Nat.cast_le.mp h1
    have hP_lt_K : P < K := by
      rw [← hP_eq] at hbig
      exact Nat.cast_lt.mp hbig
    have hex : ∃ S : Finset X, IsPacking h t S ∧ S.card = P := by
      by_contra hnone
      have hle : packingNumber h t ≤ ((P - 1 : ℕ) : ENat) := by
        refine iSup₂_le fun S hS => ?_
        have hS_le : S.card ≤ P := by
          have : (S.card : ENat) ≤ (P : ENat) := by rw [hP_eq]; exact le_iSup₂_of_le S hS le_rfl
          exact Nat.cast_le.mp this
        have hS_ne : S.card ≠ P := fun heq => hnone ⟨S, hS, heq⟩
        exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt (lt_of_le_of_ne hS_le hS_ne))
      rw [← hP_eq] at hle
      have : P ≤ P - 1 := Nat.cast_le.mp hle
      omega
    rcases hex with ⟨S, hS_pack, hS_card⟩
    refine ⟨S, Finset.card_pos.mp (by omega), hS_pack,
      le_trans (Nat.cast_le.mpr (by omega)) hK_le, ?_⟩
    have hmin_le : min (logENat (packingNumber h t)) ((B * Real.log m : ℝ) : EReal) ≤
        ((Real.log (S.card : ℝ) : ℝ) : EReal) := by
      calc
        min (logENat (packingNumber h t)) ((B * Real.log m : ℝ) : EReal)
          ≤ logENat (packingNumber h t) := min_le_left _ _
        _ = ((Real.log (P : ℝ) : ℝ) : EReal) := by rw [← hP_eq, logENat_coe]
        _ = ((Real.log (S.card : ℝ) : ℝ) : EReal) := by rw [hS_card]
    have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc
      min (logENat (packingNumber h t)) ((B * Real.log m : ℝ) : EReal) - (Real.log 2 : EReal)
        ≤ ((Real.log (S.card : ℝ) : ℝ) : EReal) - (Real.log 2 : EReal) :=
          EReal.sub_le_sub hmin_le le_rfl
      _ = ((Real.log (S.card : ℝ) - Real.log 2 : ℝ) : EReal) := rfl
      _ ≤ ((Real.log (S.card : ℝ) : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)

end BudgetAllocation

end InfoTheory.PaperProofs.IdentificationEntropy
