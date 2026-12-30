import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Defs

/-!
# Binomial inversion and independence of binomial functions
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Finset

lemma ch_nonneg (a b : ℕ) : 0 ≤ ch a b := by unfold ch; positivity

lemma ch_eq_zero {a b : ℕ} (h : a < b) : ch a b = 0 := by
  unfold ch; simp [Nat.choose_eq_zero_of_lt h]

lemma ch_pos {a b : ℕ} (h : b ≤ a) : 0 < ch a b := by
  unfold ch; exact_mod_cast Nat.choose_pos h

lemma alt_sum_ch (m : ℕ) :
    ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ch m i = if m = 0 then 1 else 0 := by
  have h := Int.alternating_sum_range_choose (n := m)
  have h' : ((∑ i ∈ range (m + 1), ((-1 : ℤ) ^ i * (m.choose i : ℤ)) : ℤ) : ℝ) =
      ((if m = 0 then 1 else 0 : ℤ) : ℝ) := by rw [h]
  push_cast at h'
  simpa [ch] using h'

/-- Restrict a sum over `range (w+1)` to the window `[s, u]` written as `s + i`. -/
lemma sum_window (f : ℕ → ℝ) {s u w : ℕ} (hsu : s ≤ u) (huw : u ≤ w)
    (hlow : ∀ r, r < s → f r = 0) (hhigh : ∀ r, u < r → f r = 0) :
    ∑ r ∈ range (w + 1), f r = ∑ i ∈ range (u - s + 1), f (s + i) := by
  have h1 : ∑ r ∈ range (w + 1), f r = ∑ r ∈ range (u + 1), f r := by
    symm
    apply Finset.sum_subset
    · intro r hr; simp only [mem_range] at hr ⊢; omega
    · intro r hr hr'; simp only [mem_range, not_lt] at hr hr'
      exact hhigh r (by omega)
  rw [h1, ← Finset.sum_range_add_sum_Ico _ (show s ≤ u + 1 by omega)]
  rw [Finset.sum_eq_zero (fun r hr => hlow r (by simpa using hr)), zero_add,
    Finset.sum_Ico_eq_sum_range, show u + 1 - s = u - s + 1 by omega]

/-- `Σ_r (-1)^{r-s} C(r,s) C(u,r) = [u = s]`. -/
lemma inv_kernel {u s w : ℕ} (huw : u ≤ w) :
    ∑ r ∈ range (w + 1), (-1 : ℝ) ^ (r - s) * ch r s * ch u r = if u = s then 1 else 0 := by
  by_cases hsu : s ≤ u
  · rw [sum_window _ hsu huw]
    · have : ∀ i ∈ range (u - s + 1),
          (-1 : ℝ) ^ (s + i - s) * ch (s + i) s * ch u (s + i) =
            ch u s * ((-1 : ℝ) ^ i * ch (u - s) i) := by
        intro i hi
        simp only [mem_range] at hi
        have hc := Nat.choose_mul (n := u) (k := s + i) (s := s) (by omega)
        have hc' : (u.choose (s + i) : ℝ) * ((s + i).choose s : ℝ) =
            (u.choose s : ℝ) * ((u - s).choose (s + i - s) : ℝ) := by exact_mod_cast hc
        rw [show s + i - s = i by omega] at hc'
        simp only [ch, show s + i - s = i by omega]
        linear_combination (-1 : ℝ) ^ i * hc'
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, alt_sum_ch]
      by_cases h : u = s
      · subst h; simp [ch]
      · have : u - s ≠ 0 := by omega
        simp [this, h]
    · intro r hr; rw [ch_eq_zero hr]; ring
    · intro r hr; rw [ch_eq_zero hr]; ring
  · have hne : u ≠ s := by omega
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hrs : r < s
    · rw [ch_eq_zero hrs]; ring
    · rw [ch_eq_zero (show u < r by omega)]; ring

/-- `Σ_s (-1)^{r'-s} C(r',s) C(s,r) = [r' = r]`. -/
lemma inv_kernel' {r r' w : ℕ} (hr' : r' ≤ w) :
    ∑ s ∈ range (w + 1), (-1 : ℝ) ^ (r' - s) * ch r' s * ch s r = if r' = r then 1 else 0 := by
  by_cases hrr : r ≤ r'
  · rw [sum_window _ hrr hr']
    · have : ∀ i ∈ range (r' - r + 1),
          (-1 : ℝ) ^ (r' - (r + i)) * ch r' (r + i) * ch (r + i) r =
            (-1 : ℝ) ^ (r' - r) * ch r' r * ((-1 : ℝ) ^ i * ch (r' - r) i) := by
        intro i hi
        simp only [mem_range] at hi
        have hc := Nat.choose_mul (n := r') (k := r + i) (s := r) (by omega)
        have hc' : (r'.choose (r + i) : ℝ) * ((r + i).choose r : ℝ) =
            (r'.choose r : ℝ) * ((r' - r).choose (r + i - r) : ℝ) := by exact_mod_cast hc
        rw [show r + i - r = i by omega] at hc'
        simp only [ch]
        have hp : (-1 : ℝ) ^ (r' - r) = (-1 : ℝ) ^ (r' - (r + i)) * (-1 : ℝ) ^ i := by
          rw [← pow_add]; congr 1; omega
        have hsq : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        rw [hp]
        linear_combination (-1 : ℝ) ^ (r' - (r + i)) * hc' -
          (-1 : ℝ) ^ (r' - (r + i)) * (r'.choose r : ℝ) * ((r' - r).choose i : ℝ) * hsq
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, alt_sum_ch]
      by_cases h : r' = r
      · subst h; simp [ch]
      · have : r' - r ≠ 0 := by omega
        simp [this, h]
    · intro s hs; rw [ch_eq_zero hs]; ring
    · intro s hs; rw [ch_eq_zero hs]; ring
  · have hne : r' ≠ r := by omega
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : s < r
    · rw [ch_eq_zero hs]; ring
    · rw [ch_eq_zero (show r' < s by omega)]; ring

/-- Binomial functions `s ↦ C(s,r)`, `r ≤ w`, are linearly independent on `{0,…,w}`. -/
lemma binom_indep {w : ℕ} (g : ℕ → ℝ)
    (h : ∀ s, s ≤ w → ∑ r ∈ range (w + 1), g r * ch s r = 0) :
    ∀ r, r ≤ w → g r = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    have hs := h r hr
    rw [Finset.sum_eq_single r] at hs
    · simpa [ch] using hs
    · intro b hb hbr
      simp only [mem_range] at hb
      rcases lt_or_gt_of_ne hbr with hlt | hgt
      · rw [ih b hlt (by omega)]; ring
      · rw [ch_eq_zero hgt]; ring
    · intro hr'; simp at hr'; omega

end InfoTheory.PaperProofs.JohnsonLpTransition
