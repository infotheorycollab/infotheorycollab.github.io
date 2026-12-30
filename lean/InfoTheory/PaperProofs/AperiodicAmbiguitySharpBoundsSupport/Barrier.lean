module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Parabolic

/-! A triangular majorant of the positive part of the quartic kernel.
It bounds every row on arbitrary finite supports, including supports
longer than the sequence, with no Fourier approximation. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset

variable {N L K : ℕ}

def hat (N d : ℕ) : ℝ := N * ((N - 1 - 2*d : ℕ) : ℝ)

theorem hat_nonneg (N d : ℕ) : 0 ≤ hat N d := by unfold hat; positivity

theorem hat_kernel (N d : ℕ) :
    P 2 (N-d) - N * ((N-d : ℕ) : ℝ) ≤ hat N d := by
  rw [P_two]
  by_cases h : N ≤ d
  · simpa [Nat.sub_eq_zero_of_le h] using hat_nonneg N d
  rw [Nat.cast_sub (by omega : d ≤ N)]
  have h₁ : (d : ℝ) < N := by exact_mod_cast lt_of_not_ge h
  by_cases he : 2*d ≤ N-1
  · have hh : 2*(d : ℝ) ≤ N-1 := by
      have hh : 2*(d : ℝ)+1 ≤ N := by exact_mod_cast (by omega : 2*d+1 ≤ N)
      linarith
    unfold hat
    rw [Nat.cast_sub he,Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr hh)]
  · apply le_trans _ (hat_nonneg N d)
    have hh : (N : ℝ) ≤ 2*d := by exact_mod_cast (by omega : N ≤ 2*d)
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁.le)
      (show 0 ≤ 2*(d : ℝ)+1-N by linarith)]

theorem hat_sum (hn : 2 ≤ N) :
    hat N 0 + 2 * (∑ d ∈ range ((N-1)/2), hat N (d+1)) ≤ (N : ℝ)^2 * (N-1) / 2 := by
  let m := (N-1)/2
  have hs (b : ℕ) (hb : b ≤ m) :
      (∑ d ∈ range b, hat N (d+1)) = N * (b : ℝ) * (N-2-b : ℝ) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [sum_range_succ, ih (by omega)]
      unfold hat
      rw [Nat.cast_sub (show 2*(b+1) ≤ N-1 by unfold m at hb; omega), Nat.cast_sub (by omega : 1 ≤ N)]
      push_cast
      ring
  rw [hs m le_rfl]
  unfold hat
  simp only [mul_zero, Nat.sub_zero, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hh : 2 ≤ (N : ℝ) := by exact_mod_cast hn
  have hh' : 0 ≤ (N : ℝ) * ((N-2*m-2 : ℝ)^2 + 2*N) := by positivity
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
    (show 0 ≤ (N-2*m-2 : ℝ)^2 + 2*N-4 by nlinarith [sq_nonneg (N-2*m-2 : ℝ)])]

def distN (a b : Fin L) := ((a.val : ℤ) - b.val).natAbs

theorem distN_sym (a b : Fin L) : distN a b = distN b a := by
  unfold distN
  omega

theorem hat_side (N : ℕ) (a : Fin L) (s : Finset (Fin L))
    (h : (∀ b ∈ s, b < a) ∨ (∀ b ∈ s, a < b)) :
    ∑ b ∈ s, hat N (distN a b) ≤ ∑ d ∈ range ((N-1)/2), hat N (d+1) := by
  let m := (N-1)/2
  have hh (b : Fin L) (hb : b ∈ s) : b < a ∨ a < b := h.imp (fun he => he b hb) (fun he => he b hb)
  rw [← sum_filter_of_ne (p := fun b => distN a b ≤ m) (by
    intro b _ he
    by_contra ht
    apply he
    simp [hat, Nat.sub_eq_zero_of_le (show N-1 ≤ 2*distN a b by unfold m at ht; omega)])]
  apply sum_le_sum_of_injOn (fun b => distN a b - 1)
  · intro b hb c hc he
    have hb' := (mem_filter.mp hb).1
    have hc' := (mem_filter.mp hc).1
    dsimp only [distN] at he
    rcases h with h|h <;> have hb₀ := h b hb' <;> have hc₀ := h c hc' <;> omega
  · intro d hd
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
    have h₁ := (mem_filter.mp hb).2
    have h₂ := hh b (mem_filter.mp hb).1
    rw [mem_range]
    unfold m distN at *
    omega
  · intro b hb
    have h₂ := hh b (mem_filter.mp hb).1
    rw [show distN a b - 1 + 1 = distN a b by unfold distN; omega]
  · exact fun _ _ _ => hat_nonneg _ _

theorem hat_row (hn : 2 ≤ N) (a : Fin L) :
    ∑ b, hat N (distN a b) ≤ (N : ℝ)^2 * (N-1) / 2 := by
  have h₁ := hat_side N a (univ.filter (fun b => b < a)) (Or.inl fun b h => (mem_filter.mp h).2)
  have h₂ := hat_side N a (univ.filter (fun b => a < b)) (Or.inr fun b h => (mem_filter.mp h).2)
  apply le_trans _ (hat_sum hn)
  have he : ∑ b, hat N (distN a b) =
      (∑ b ∈ univ.filter (fun b => b < a), hat N (distN a b)) +
      (∑ b ∈ univ.filter (fun b => a < b), hat N (distN a b)) + hat N 0 := by
    rw [sum_filter, sum_filter]
    conv_rhs => rhs; rw [show hat N 0 = ∑ b : Fin L, if b = a then hat N 0 else 0 by simp]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy b a with h|h|h
    · simp [h,h.ne,h.not_gt]
    · subst b; simp [distN]
    · simp [h,h.ne',h.not_gt]
  linarith

theorem finite_barrier (hn : 2 ≤ N) (hk : K ≤ 2) {w : Fin L → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hd : 0 < K * weighted w N (fun n => n) - N * squares w) :
    (K * weighted w N (P 2) - (N : ℝ)^3 * squares w) /
      (K * weighted w N (fun n => n) - N * squares w) ≤ N := by
  let H := fun a b : Fin L => hat N (distN a b)
  have hrow : (∑ a, ∑ b, w a ^ 2 * H a b) ≤ squares w * ((N : ℝ)^2 * (N-1) / 2) := by
    rw [squares, sum_mul]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hat_row hn a) (sq_nonneg _)
  have hcol : (∑ a, ∑ b, w b ^ 2 * H a b) ≤ squares w * ((N : ℝ)^2 * (N-1) / 2) := by
    rw [sum_comm]
    simpa only [H, distN_sym] using hrow
  have he : 2 * (weighted w N (P 2) - N * weighted w N (fun n => n)) ≤
      (∑ a, ∑ b, w a ^ 2 * H a b) + (∑ a, ∑ b, w b ^ 2 * H a b) := by
    simp only [weighted, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    have h₁ := mul_le_mul_of_nonneg_left (hat_kernel N (distN a b)) (mul_nonneg (hw a) (hw b))
    have h₂ := mul_nonneg (sq_nonneg (w a-w b)) (hat_nonneg N (distN a b))
    unfold H overlap distN at *
    linarith only [h₁,h₂]
  have ht : weighted w N (P 2) - N * weighted w N (fun n => n) ≤
      squares w * ((N : ℝ)^2 * (N-1) / 2) := by linarith only [he,hrow,hcol]
  have hN : 2 ≤ (N : ℝ) := by exact_mod_cast hn
  have hw' : 0 ≤ squares w := sum_nonneg fun _ _ => sq_nonneg _
  have hu := mul_le_mul (show (K : ℝ) ≤ 2 by exact_mod_cast hk)
    (le_refl (squares w * ((N : ℝ)^2 * (N-1) / 2)))
    (mul_nonneg hw' (by
      have hpos : 0 ≤ (N : ℝ)-1 := by linarith
      positivity)) (by norm_num)
  apply (div_le_iff₀ hd).mpr
  linarith only [hu,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) K)]

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
