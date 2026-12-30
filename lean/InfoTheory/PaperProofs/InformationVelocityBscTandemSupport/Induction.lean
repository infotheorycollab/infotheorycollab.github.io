import Mathlib

/-!
# Theorem 1, Steps 2–3: exponential induction and the choice of `λ`

Pure real analysis, independent of the channel model.
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

open Finset

/-- `Σ_{j<n} b_j (c_{j+1} - c_j) = Σ_{j<n} (b_j - b_{j+1}) c_{j+1} + b_n c_n - b_0 c_0`. -/
theorem abel_sum' (b c : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, b j * (c (j + 1) - c j) =
      ∑ j ∈ range n, (b j - b (j + 1)) * c (j + 1) + b n * c n - b 0 * c 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

/-- **Step 2** (exponential induction). `Ψ i t` stands for `ψ(i, t)` (node `i`, `ψ(0, ·) = 1`). -/
theorem exp_induction {B T K : ℕ} (hB : 1 ≤ B) (b : ℕ → ℝ) (Ψ : ℕ → ℕ → ℝ) {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (h0 : ∀ t, Ψ 0 t ≤ 1) (hle1 : ∀ i t, Ψ i t ≤ 1)
    (hzero : ∀ i t, 1 ≤ i → t < i → Ψ i t ≤ 0)
    (hrec : ∀ i t, 1 ≤ i → i ≤ K → t + B ≤ T →
      Ψ i (t + B) ≤ (1 - b 0) * Ψ i t +
        ∑ j ∈ range B, (b j - b (j + 1)) * Ψ (i - 1) (t + j))
    (hb0 : 0 ≤ 1 - b 0) (hα : ∀ j ∈ range B, 0 ≤ b j - b (j + 1))
    (hΦ : (1 - b 0) * Real.exp (-((B : ℝ) * mu)) +
      ∑ j ∈ range B, (b j - b (j + 1)) * Real.exp (lam - ((B : ℝ) - j) * mu) ≤ 1) :
    ∀ t, t ≤ T → ∀ i, i ≤ K →
      Ψ i t ≤ Real.exp (((B : ℝ) - 1) * lam - lam * i + mu * t) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro htT i hiK
  by_cases hi0 : i = 0
  · subst hi0
    refine (h0 t).trans (Real.one_le_exp ?_)
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    push_cast
    nlinarith
  by_cases hti : t < i
  · exact (hzero i t (Nat.one_le_iff_ne_zero.mpr hi0) hti).trans (Real.exp_pos _).le
  by_cases htB : t < B
  · refine (hle1 i t).trans (Real.one_le_exp ?_)
    have h1 : (i : ℝ) ≤ (B : ℝ) - 1 := by
      have : i + 1 ≤ B := by omega
      have : ((i + 1 : ℕ) : ℝ) ≤ B := by exact_mod_cast this
      push_cast at this; linarith
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith
  push_neg at hti htB
  obtain ⟨t0, rfl⟩ := Nat.exists_eq_add_of_le' htB
  have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
  have hrec' := hrec i t0 hi1 hiK htT
  have ih1 := ih t0 (by omega) (by omega) i hiK
  have ih2 : ∀ j ∈ range B, Ψ (i - 1) (t0 + j) ≤
      Real.exp (((B : ℝ) - 1) * lam - lam * ((i - 1 : ℕ) : ℝ) + mu * ((t0 + j : ℕ) : ℝ)) := by
    intro j hj
    have := Finset.mem_range.mp hj
    exact ih (t0 + j) (by omega) (by omega) (i - 1) (by omega)
  set E := Real.exp (((B : ℝ) - 1) * lam - lam * i + mu * ((t0 + B : ℕ) : ℝ)) with hE
  have hF1 : Real.exp (((B : ℝ) - 1) * lam - lam * i + mu * t0) = E * Real.exp (-((B : ℝ) * mu)) := by
    rw [hE, ← Real.exp_add]; congr 1; push_cast; ring
  have hF2 : ∀ j : ℕ, Real.exp (((B : ℝ) - 1) * lam - lam * ((i - 1 : ℕ) : ℝ) + mu * ((t0 + j : ℕ) : ℝ)) =
      E * Real.exp (lam - ((B : ℝ) - j) * mu) := by
    intro j
    rw [hE, ← Real.exp_add]; congr 1; rw [Nat.cast_sub hi1]; push_cast; ring
  rw [hF1] at ih1
  have hsum : ∑ j ∈ range B, (b j - b (j + 1)) * Ψ (i - 1) (t0 + j) ≤
      ∑ j ∈ range B, (b j - b (j + 1)) * (E * Real.exp (lam - ((B : ℝ) - j) * mu)) := by
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hα j hj)
    rw [← hF2 j]; exact ih2 j hj
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  calc Ψ i (t0 + B) ≤ (1 - b 0) * Ψ i t0 + ∑ j ∈ range B, (b j - b (j + 1)) * Ψ (i - 1) (t0 + j) :=
        hrec'
    _ ≤ (1 - b 0) * (E * Real.exp (-((B : ℝ) * mu))) +
          ∑ j ∈ range B, (b j - b (j + 1)) * (E * Real.exp (lam - ((B : ℝ) - j) * mu)) :=
        add_le_add (mul_le_mul_of_nonneg_left ih1 hb0) hsum
    _ = E * ((1 - b 0) * Real.exp (-((B : ℝ) * mu)) +
          ∑ j ∈ range B, (b j - b (j + 1)) * Real.exp (lam - ((B : ℝ) - j) * mu)) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ E * 1 := mul_le_mul_of_nonneg_left hΦ hE0
    _ = E := mul_one E

theorem exp_le_quad {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le hx
  have := (abs_le.mp h).2
  linarith

theorem sum_alpha_weight_gen (b : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    ∑ j ∈ range n, (b j - b (j + 1)) * (c - j) =
      c * (b 0 - b n) - (∑ j ∈ range n, b j - b 0) + ((n : ℝ) - 1) * b n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; push_cast; ring

/-- `Σ_{j<B} (b_j - b_{j+1}) (B - j) = B b_0 - Σ_{1 ≤ j < B} b_j` when `b_B = 0`. -/
theorem sum_alpha_weight (B : ℕ) (b : ℕ → ℝ) (hbB : b B = 0) :
    ∑ j ∈ range B, (b j - b (j + 1)) * ((B : ℝ) - j) =
      (B : ℝ) * b 0 - (∑ j ∈ range B, b j - b 0) := by
  rw [sum_alpha_weight_gen, hbB]; ring

theorem sum_alpha (B : ℕ) (b : ℕ → ℝ) (hbB : b B = 0) :
    ∑ j ∈ range B, (b j - b (j + 1)) = b 0 := by
  rw [Finset.sum_range_sub', hbB, sub_zero]

/-- **Step 3**: for `v_0 > v_B` there is `λ > 0` with `Φ(λ, v_0 λ) ≤ 1`. -/
theorem exists_lam {B : ℕ} (b : ℕ → ℝ) (hbB : b B = 0) (hb0 : 0 ≤ 1 - b 0)
    (hα : ∀ j ∈ range B, 0 ≤ b j - b (j + 1)) {v0 : ℝ} (hv0 : 0 < v0)
    (hL : b 0 < v0 * ((B : ℝ) - (∑ j ∈ range B, b j - b 0))) :
    ∃ lam : ℝ, 0 < lam ∧ (1 - b 0) * Real.exp (-((B : ℝ) * (v0 * lam))) +
      ∑ j ∈ range B, (b j - b (j + 1)) * Real.exp (lam - ((B : ℝ) - j) * (v0 * lam)) ≤ 1 := by
  set L := b 0 - v0 * ((B : ℝ) - (∑ j ∈ range B, b j - b 0)) with hLdef
  have hLneg : L < 0 := by rw [hLdef]; linarith
  set Q := (1 - b 0) * ((B : ℝ) * v0) ^ 2 +
    ∑ j ∈ range B, (b j - b (j + 1)) * (1 - ((B : ℝ) - j) * v0) ^ 2 with hQdef
  have hQ : 0 ≤ Q := add_nonneg (mul_nonneg hb0 (sq_nonneg _))
    (Finset.sum_nonneg fun j hj => mul_nonneg (hα j hj) (sq_nonneg _))
  have hBv : 0 ≤ (B : ℝ) * v0 := mul_nonneg (Nat.cast_nonneg B) hv0.le
  set lam := min (1 / (1 + (B : ℝ) * v0)) (-L / (Q + 1)) with hlam
  have hlam1 : lam ≤ 1 / (1 + (B : ℝ) * v0) := min_le_left _ _
  have hlam2 : lam ≤ -L / (Q + 1) := min_le_right _ _
  have hpos : 0 < lam := lt_min (by positivity) (div_pos (by linarith) (by linarith))
  refine ⟨lam, hpos, ?_⟩
  have hlamB : lam * (1 + (B : ℝ) * v0) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hlam1; linarith
  -- the quadratic upper bounds
  have hq0 : Real.exp (-((B : ℝ) * (v0 * lam))) ≤
      1 + lam * (-((B : ℝ) * v0)) + lam ^ 2 * ((B : ℝ) * v0) ^ 2 := by
    have hx : |lam * (-((B : ℝ) * v0))| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [mul_nonneg hpos.le hBv, hlamB]
    have := exp_le_quad hx
    have e : -((B : ℝ) * (v0 * lam)) = lam * (-((B : ℝ) * v0)) := by ring
    rw [e]; nlinarith [this]
  have hqj : ∀ j ∈ range B, Real.exp (lam - ((B : ℝ) - j) * (v0 * lam)) ≤
      1 + lam * (1 - ((B : ℝ) - j) * v0) + lam ^ 2 * (1 - ((B : ℝ) - j) * v0) ^ 2 := by
    intro j hj
    have hjB : (j : ℝ) < B := by exact_mod_cast Finset.mem_range.mp hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hc1 : 0 ≤ ((B : ℝ) - j) * v0 := mul_nonneg (by linarith) hv0.le
    have hc2 : ((B : ℝ) - j) * v0 ≤ (B : ℝ) * v0 := by nlinarith
    have hx : |lam * (1 - ((B : ℝ) - j) * v0)| ≤ 1 := by
      rw [abs_le]; constructor <;>
        nlinarith [mul_nonneg hpos.le hc1, mul_le_mul_of_nonneg_left hc2 hpos.le, hlamB,
          mul_nonneg hpos.le hBv]
    have := exp_le_quad hx
    have e : lam - ((B : ℝ) - j) * (v0 * lam) = lam * (1 - ((B : ℝ) - j) * v0) := by ring
    rw [e]; nlinarith [this]
  have hsumq : ∑ j ∈ range B, (b j - b (j + 1)) * Real.exp (lam - ((B : ℝ) - j) * (v0 * lam)) ≤
      ∑ j ∈ range B, (b j - b (j + 1)) *
        (1 + lam * (1 - ((B : ℝ) - j) * v0) + lam ^ 2 * (1 - ((B : ℝ) - j) * v0) ^ 2) :=
    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hqj j hj) (hα j hj)
  have hexp : ∑ j ∈ range B, (b j - b (j + 1)) *
        (1 + lam * (1 - ((B : ℝ) - j) * v0) + lam ^ 2 * (1 - ((B : ℝ) - j) * v0) ^ 2) =
      b 0 + lam * (b 0 - v0 * ((B : ℝ) * b 0 - (∑ j ∈ range B, b j - b 0))) +
        lam ^ 2 * ∑ j ∈ range B, (b j - b (j + 1)) * (1 - ((B : ℝ) - j) * v0) ^ 2 := by
    have e : ∀ j ∈ range B, (b j - b (j + 1)) *
        (1 + lam * (1 - ((B : ℝ) - j) * v0) + lam ^ 2 * (1 - ((B : ℝ) - j) * v0) ^ 2) =
        (1 + lam) * (b j - b (j + 1)) - lam * v0 * ((b j - b (j + 1)) * ((B : ℝ) - j)) +
          lam ^ 2 * ((b j - b (j + 1)) * (1 - ((B : ℝ) - j) * v0) ^ 2) := fun j _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_alpha B b hbB,
      sum_alpha_weight B b hbB]
    ring
  have hfin : lam * L + lam ^ 2 * Q ≤ 0 := by
    have h1 : lam * Q ≤ -L := by
      have := mul_le_mul_of_nonneg_right hlam2 (by linarith : (0 : ℝ) ≤ Q + 1)
      rw [div_mul_cancel₀ _ (by linarith : Q + 1 ≠ 0)] at this
      nlinarith
    have h2 : 0 ≤ -L - lam * Q := by linarith
    nlinarith [mul_nonneg hpos.le h2]
  have hcalc : (1 - b 0) * (1 + lam * (-((B : ℝ) * v0)) + lam ^ 2 * ((B : ℝ) * v0) ^ 2) +
      (b 0 + lam * (b 0 - v0 * ((B : ℝ) * b 0 - (∑ j ∈ range B, b j - b 0))) +
        lam ^ 2 * ∑ j ∈ range B, (b j - b (j + 1)) * (1 - ((B : ℝ) - j) * v0) ^ 2) =
      1 + (lam * L + lam ^ 2 * Q) := by
    rw [hLdef, hQdef]; ring
  have := mul_le_mul_of_nonneg_left hq0 hb0
  linarith [hsumq, hexp, hcalc, hfin]

end InfoTheory.PaperProofs.InformationVelocityBscTandem
