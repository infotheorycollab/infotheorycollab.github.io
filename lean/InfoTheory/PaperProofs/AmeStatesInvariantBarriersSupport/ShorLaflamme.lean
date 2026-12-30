import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Theorem 1 & Appendix A: Shor–Laflamme Weight Enumerator Equivalence to Scott's Bound

Formalizes Theorem 1 (`thm:sl-scott`) and the corrected odd-`n` proof of Appendix A (`app:sl-odd`)
of `paper/ame-states-invariant-barriers/main.tex`:
For all integers `n, d ≥ 2`, non-negativity of all Shor–Laflamme weight enumerators
`A_m(n, d)` (`0 ≤ m ≤ n`) holds if and only if `(n, d)` satisfies Scott's 2004 bound:
- `n ≤ 2 * (d^2 - 1)` when `n` is even,
- `n ≤ 2 * d * (d + 1) - 1` when `n` is odd.
-/

namespace InfoTheory.PaperProofs.AmeStatesInvariantBarriers

open scoped BigOperators

/-- Eq. (4): Shor–Laflamme weight enumerator `A_m(n, d)` of an `AME(n, d)` candidate. -/
def shorLaflammeA (n d m : ℕ) : ℚ :=
  (n.choose m : ℚ) *
    ∑ j ∈ Finset.range (m + 1),
      (-1 : ℚ) ^ (m - j) * (m.choose j : ℚ) * (d : ℚ) ^ j *
        ((d : ℚ) ^ min j (n - j))⁻¹

/-- Eq. (7): Normalized higher weight `f_r(k, d, ε) = A_{k+r}(2k+ε, d) / C(2k+ε, k+r)`. -/
def slF (k d ε r : ℕ) : ℚ :=
  ∑ s ∈ Finset.Icc 1 r,
    (-1 : ℚ) ^ (r - s) * ((k + r).choose (k + s) : ℚ) * ((d : ℚ) ^ (2 * s - ε) - 1)

/-- Helper: `(n + 1) * C(n, k) = C(n + 1, k + 1) * (k + 1)`. -/
lemma succ_mul_choose_eq (n k : ℕ) : (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  simpa [mul_comm] using Nat.add_one_mul_choose_eq n k

/-- Alternating binomial sum identity:
`∑ j ∈ range r, (-1)^j * C(k + r - 1, j) = (-1)^(r - 1) * C(k + r - 2, r - 1)` for `r ≥ 1`, `k ≥ 1`. -/
lemma alt_choose_sum (k : ℕ) (hk : 1 ≤ k) :
    ∀ r : ℕ, 1 ≤ r →
      ∑ j ∈ Finset.range r, (-1 : ℚ) ^ j * ((k + r - 1).choose j : ℚ) =
        (-1 : ℚ) ^ (r - 1) * ((k + r - 2).choose (r - 1) : ℚ) := by
  intro r hr
  have hgen : ∀ N m : ℕ, 1 ≤ N → 1 ≤ m →
      ∑ j ∈ Finset.range m, (-1 : ℚ) ^ j * (N.choose j : ℚ) =
        (-1 : ℚ) ^ (m - 1) * ((N - 1).choose (m - 1) : ℚ) := by
    intro N m hN hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => norm_num [Nat.choose]
      | succ m' =>
        rw [Finset.sum_range_succ, ih (by omega)]
        have hN1 : N = (N - 1) + 1 := by omega
        have hchoose : (N.choose (m' + 1) : ℚ) =
            ((N - 1).choose m' : ℚ) + ((N - 1).choose (m' + 1) : ℚ) := by
          conv_lhs => rw [hN1]
          rw [Nat.choose_succ_succ]
          push_cast
          ring
        rw [hchoose]
        simp only [Nat.add_sub_cancel]
        ring
  have h := hgen (k + r - 1) r (by omega) hr
  have hsub : k + r - 1 - 1 = k + r - 2 := by omega
  rw [hsub] at h
  exact h

/-- Re-indexed alternating binomial sum used in the recurrence for `slF`. -/
lemma alt_choose_sum_rev (k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ∑ u ∈ Finset.range r, (-1 : ℚ) ^ (r - 1 - u) * ((k + r - 1).choose (k + u) : ℚ) =
      (-1 : ℚ) ^ (r - 1) * ((k + r - 2).choose (r - 1) : ℚ) := by
  have h1 : ∑ u ∈ Finset.range r, (-1 : ℚ) ^ (r - 1 - u) * ((k + r - 1).choose (k + u) : ℚ) =
      ∑ j ∈ Finset.range r, (-1 : ℚ) ^ j * ((k + r - 1).choose j : ℚ) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hsub : r - 1 - (r - 1 - j) = j := by omega
    have hsym : (k + r - 1).choose (k + (r - 1 - j)) = (k + r - 1).choose j := by
      have hle : j ≤ k + r - 1 := by omega
      rw [← Nat.choose_symm hle]
      congr 1
      omega
    rw [hsub, hsym]
  rw [h1, alt_choose_sum k hk r hr]

/-- `A_0(n, d) = 1`. -/
lemma shorLaflammeA_zero (n d : ℕ) : shorLaflammeA n d 0 = 1 := by
  unfold shorLaflammeA
  simp

/-- `A_m(n, d) = 0` for `1 ≤ m ≤ n / 2`. -/
lemma shorLaflammeA_low (n d m : ℕ) (hd : 2 ≤ d) (hm1 : 1 ≤ m) (hm2 : m ≤ n / 2) :
    shorLaflammeA n d m = 0 := by
  unfold shorLaflammeA
  have hd0 : (d : ℚ) ≠ 0 := by positivity
  have hsum : ∑ j ∈ Finset.range (m + 1),
      (-1 : ℚ) ^ (m - j) * (m.choose j : ℚ) * (d : ℚ) ^ j *
        ((d : ℚ) ^ min j (n - j))⁻¹ = 0 := by
    have hsimp : ∑ j ∈ Finset.range (m + 1),
        (-1 : ℚ) ^ (m - j) * (m.choose j : ℚ) * (d : ℚ) ^ j *
          ((d : ℚ) ^ min j (n - j))⁻¹ =
        ∑ j ∈ Finset.range (m + 1), (-1 : ℚ) ^ (m - j) * (m.choose j : ℚ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have hmin : min j (n - j) = j := Nat.min_eq_left (by omega)
      rw [hmin]
      have hpow : (d : ℚ) ^ j ≠ 0 := pow_ne_zero j hd0
      field_simp [hpow]
    rw [hsimp]
    have hbin := add_pow (1 : ℚ) (-1 : ℚ) m
    have h0 : (1 : ℚ) + (-1 : ℚ) = 0 := by norm_num
    rw [h0, zero_pow (by omega : m ≠ 0)] at hbin
    rw [hbin]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum, mul_zero]

/-- Relation Eq. (7): `A_{k+r}(2k+ε, d) = C(2k+ε, k+r) * slF k d ε r` for `ε ∈ {0, 1}`, `1 ≤ r ≤ k + ε`. -/
lemma shorLaflammeA_eq_choose_mul_slF (k d ε r : ℕ) (hd : 2 ≤ d) (hε : ε ≤ 1)
    (hr1 : 1 ≤ r) (hr2 : r ≤ k + ε) :
    shorLaflammeA (2 * k + ε) d (k + r) =
      ((2 * k + ε).choose (k + r) : ℚ) * slF k d ε r := by
  unfold shorLaflammeA slF
  congr 1
  have hd0 : (d : ℚ) ≠ 0 := by positivity
  have hzero : ∑ j ∈ Finset.range (k + r + 1),
      (-1 : ℚ) ^ (k + r - j) * ((k + r).choose j : ℚ) = 0 := by
    have hbin := add_pow (1 : ℚ) (-1 : ℚ) (k + r)
    have h0 : (1 : ℚ) + (-1 : ℚ) = 0 := by norm_num
    rw [h0, zero_pow (by omega)] at hbin
    rw [hbin]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsub : ∑ j ∈ Finset.range (k + r + 1),
      (-1 : ℚ) ^ (k + r - j) * ((k + r).choose j : ℚ) * (d : ℚ) ^ j *
        ((d : ℚ) ^ min j (2 * k + ε - j))⁻¹ =
      ∑ j ∈ Finset.range (k + r + 1),
        (-1 : ℚ) ^ (k + r - j) * ((k + r).choose j : ℚ) *
          ((d : ℚ) ^ j * ((d : ℚ) ^ min j (2 * k + ε - j))⁻¹ - 1) := by
    calc _ = (∑ j ∈ Finset.range (k + r + 1),
              (-1 : ℚ) ^ (k + r - j) * ((k + r).choose j : ℚ) *
                ((d : ℚ) ^ j * ((d : ℚ) ^ min j (2 * k + ε - j))⁻¹)) -
              ∑ j ∈ Finset.range (k + r + 1),
                (-1 : ℚ) ^ (k + r - j) * ((k + r).choose j : ℚ) := by
            rw [hzero, sub_zero]
            apply Finset.sum_congr rfl; intro j _; ring
      _ = _ := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro j _; ring
  rw [hsub]
  have hsplit : k + r + 1 = (k + 1) + r := by omega
  rw [hsplit, Finset.sum_range_add]
  have hlow : ∑ j ∈ Finset.range (k + 1),
      (-1 : ℚ) ^ (k + r - j) * ((k + r).choose j : ℚ) *
        ((d : ℚ) ^ j * ((d : ℚ) ^ min j (2 * k + ε - j))⁻¹ - 1) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    have hmin : min j (2 * k + ε - j) = j := Nat.min_eq_left (by omega)
    rw [hmin, mul_inv_cancel₀ (pow_ne_zero j hd0), sub_self, mul_zero]
  rw [hlow, zero_add]
  refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_range] at hx
    rw [Finset.mem_Icc]
    omega
  · intro x₁ _ x₂ _ h
    omega
  · intro s hs
    rw [Finset.mem_Icc] at hs
    exact ⟨s - 1, by rw [Finset.mem_range]; omega, by omega⟩
  · intro x hx
    rw [Finset.mem_range] at hx
    have h1 : k + r - (k + 1 + x) = r - (x + 1) := by omega
    have h2 : k + 1 + x = k + (x + 1) := by omega
    have hmin : min (k + (x + 1)) (2 * k + ε - (k + (x + 1))) = 2 * k + ε - (k + (x + 1)) :=
      Nat.min_eq_right (by omega)
    rw [h1, h2, hmin]
    have hexp : k + (x + 1) = (2 * k + ε - (k + (x + 1))) + (2 * (x + 1) - ε) := by omega
    have hpow : (d : ℚ) ^ (k + (x + 1)) * ((d : ℚ) ^ (2 * k + ε - (k + (x + 1))))⁻¹ =
        (d : ℚ) ^ (2 * (x + 1) - ε) := by
      have hne : (d : ℚ) ^ (2 * k + ε - (k + (x + 1))) ≠ 0 := pow_ne_zero _ hd0
      have hnum : (d : ℚ) ^ (k + (x + 1)) =
          (d : ℚ) ^ (2 * (x + 1) - ε) * (d : ℚ) ^ (2 * k + ε - (k + (x + 1))) := by
        rw [← pow_add]; congr 1; omega
      rw [hnum, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    rw [hpow]

/-- Evaluation at `r = 1`: `slF k d ε 1 = d^(2 - ε) - 1`. -/
lemma slF_one (k d ε : ℕ) : slF k d ε 1 = (d : ℚ) ^ (2 - ε) - 1 := by
  unfold slF
  simp

/-- Evaluation at `r = 2` for even `n` (`ε = 0`): `slF k d 0 2 = (d^2 - 1) * (d^2 - 1 - k)`. -/
lemma slF_two_even (k d : ℕ) :
    slF k d 0 2 = ((d : ℚ) ^ 2 - 1) * ((d : ℚ) ^ 2 - 1 - (k : ℚ)) := by
  unfold slF
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have hc1 : (k + 2).choose (k + 1) = k + 2 := by
    have : k + 2 = (k + 1) + 1 := by omega
    rw [this, Nat.choose_succ_self_right]
  have hc2 : (k + 2).choose (k + 2) = 1 := Nat.choose_self _
  rw [hc1, hc2]
  push_cast
  ring

/-- Evaluation at `r = 2` for odd `n` (`ε = 1`): `slF k d 1 2 = (d - 1) * (d^2 + d - 1 - k)`. -/
lemma slF_two_odd (k d : ℕ) :
    slF k d 1 2 = ((d : ℚ) - 1) * ((d : ℚ) ^ 2 + (d : ℚ) - 1 - (k : ℚ)) := by
  unfold slF
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have hc1 : (k + 2).choose (k + 1) = k + 2 := by
    have : k + 2 = (k + 1) + 1 := by omega
    rw [this, Nat.choose_succ_self_right]
  have hc2 : (k + 2).choose (k + 2) = 1 := Nat.choose_self _
  rw [hc1, hc2]
  push_cast
  ring

/-- Exact recurrence Eq. (8) for `slF` at `ε = 0` (even `n`). -/
lemma slF_rec_even (k d r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    slF k d 0 r = ((d : ℚ) ^ 2 - 1) * slF k d 0 (r - 1) +
      (-1 : ℚ) ^ (r - 1) * ((d : ℚ) ^ 2 - 1) * ((k + r - 2).choose (r - 1) : ℚ) := by
  unfold slF
  have hpascal : ∀ s ∈ Finset.Icc 1 r,
      ((k + r).choose (k + s) : ℚ) =
        ((k + r - 1).choose (k + s - 1) : ℚ) + ((k + r - 1).choose (k + s) : ℚ) := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    have h1 : k + r = (k + r - 1) + 1 := by omega
    have h2 : k + s = (k + s - 1) + 1 := by omega
    have hnat : (k + r).choose (k + s) =
        (k + r - 1).choose (k + s - 1) + (k + r - 1).choose (k + s) := by
      conv_lhs => rw [h1, h2]
      rw [Nat.choose_succ_succ]
      congr 1; congr 1; omega
    exact_mod_cast hnat
  have hsplit : ∑ s ∈ Finset.Icc 1 r,
      (-1 : ℚ) ^ (r - s) * ((k + r).choose (k + s) : ℚ) * ((d : ℚ) ^ (2 * s) - 1) =
      (∑ s ∈ Finset.Icc 1 r,
        (-1 : ℚ) ^ (r - s) * ((k + r - 1).choose (k + s - 1) : ℚ) * ((d : ℚ) ^ (2 * s) - 1)) +
      (∑ s ∈ Finset.Icc 1 r,
        (-1 : ℚ) ^ (r - s) * ((k + r - 1).choose (k + s) : ℚ) * ((d : ℚ) ^ (2 * s) - 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    rw [hpascal s hs]
    ring
  simp only [Nat.sub_zero]
  rw [hsplit]
  have hS2 : ∑ s ∈ Finset.Icc 1 r,
      (-1 : ℚ) ^ (r - s) * ((k + r - 1).choose (k + s) : ℚ) * ((d : ℚ) ^ (2 * s) - 1) =
      - ∑ s ∈ Finset.Icc 1 (r - 1),
          (-1 : ℚ) ^ (r - 1 - s) * ((k + (r - 1)).choose (k + s) : ℚ) * ((d : ℚ) ^ (2 * s) - 1) := by
    have hIcc : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega)]
    have htop : (k + r - 1).choose (k + r) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [htop, Nat.cast_zero, mul_zero, zero_mul, zero_add, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hsub1 : r - s = (r - 1 - s) + 1 := by omega
    have hsub2 : k + r - 1 = k + (r - 1) := by omega
    rw [hsub1, hsub2, pow_succ]
    ring
  have hS1 : ∑ s ∈ Finset.Icc 1 r,
      (-1 : ℚ) ^ (r - s) * ((k + r - 1).choose (k + s - 1) : ℚ) * ((d : ℚ) ^ (2 * s) - 1) =
      (d : ℚ) ^ 2 * (∑ s ∈ Finset.Icc 1 (r - 1),
        (-1 : ℚ) ^ (r - 1 - s) * ((k + (r - 1)).choose (k + s) : ℚ) * ((d : ℚ) ^ (2 * s) - 1)) +
      ((d : ℚ) ^ 2 - 1) *
        (∑ u ∈ Finset.range r, (-1 : ℚ) ^ (r - 1 - u) * ((k + r - 1).choose (k + u) : ℚ)) := by
    have hreidx : ∑ s ∈ Finset.Icc 1 r,
        (-1 : ℚ) ^ (r - s) * ((k + r - 1).choose (k + s - 1) : ℚ) * ((d : ℚ) ^ (2 * s) - 1) =
        ∑ u ∈ Finset.range r,
          (-1 : ℚ) ^ (r - 1 - u) * ((k + r - 1).choose (k + u) : ℚ) *
            ((d : ℚ) ^ 2 * ((d : ℚ) ^ (2 * u) - 1) + ((d : ℚ) ^ 2 - 1)) := by
      refine Finset.sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
      · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Icc] at hs₁ hs₂; omega
      · intro u hu; rw [Finset.mem_range] at hu; exact ⟨u + 1, by rw [Finset.mem_Icc]; omega, by omega⟩
      · intro s hs
        rw [Finset.mem_Icc] at hs
        have h1 : r - s = r - 1 - (s - 1) := by omega
        have h2 : k + s - 1 = k + (s - 1) := by omega
        have h3 : 2 * s = 2 * (s - 1) + 2 := by omega
        rw [h1, h2, h3, pow_add]
        ring
    rw [hreidx]
    have hdist : ∑ u ∈ Finset.range r,
        (-1 : ℚ) ^ (r - 1 - u) * ((k + r - 1).choose (k + u) : ℚ) *
          ((d : ℚ) ^ 2 * ((d : ℚ) ^ (2 * u) - 1) + ((d : ℚ) ^ 2 - 1)) =
        (d : ℚ) ^ 2 * (∑ u ∈ Finset.range r,
          (-1 : ℚ) ^ (r - 1 - u) * ((k + r - 1).choose (k + u) : ℚ) * ((d : ℚ) ^ (2 * u) - 1)) +
        ((d : ℚ) ^ 2 - 1) * (∑ u ∈ Finset.range r,
          (-1 : ℚ) ^ (r - 1 - u) * ((k + r - 1).choose (k + u) : ℚ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _; ring
    rw [hdist]
    congr 1
    congr 1
    have hrange : Finset.range r = insert 0 (Finset.Icc 1 (r - 1)) := by
      ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [mul_zero, pow_zero, sub_self, mul_zero, zero_add]
    apply Finset.sum_congr rfl
    intro u _
    have hk' : k + r - 1 = k + (r - 1) := by omega
    rw [hk']
  rw [hS1, hS2, alt_choose_sum_rev k r hk (by omega)]
  ring

/-- Exact recurrence Eq. (8) for `slF` at `ε = 1` (odd `n`). -/
lemma slF_rec_odd (k d r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    slF k d 1 r = ((d : ℚ) ^ 2 - 1) * slF k d 1 (r - 1) +
      (-1 : ℚ) ^ (r - 1) * ((d : ℚ) - 1) *
        (((k + r - 2).choose (r - 1) : ℚ) - (d : ℚ) * ((k + r - 2).choose (r - 2) : ℚ)) := by
  unfold slF
  have hpascal : ∀ s ∈ Finset.Icc 1 r,
      ((k + r).choose (k + s) : ℚ) =
        ((k + r - 1).choose (k + s - 1) : ℚ) + ((k + r - 1).choose (k + s) : ℚ) := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    have h1 : k + r = (k + r - 1) + 1 := by omega
    have h2 : k + s = (k + s - 1) + 1 := by omega
    have hnat : (k + r).choose (k + s) =
        (k + r - 1).choose (k + s - 1) + (k + r - 1).choose (k + s) := by
      conv_lhs => rw [h1, h2]
      rw [Nat.choose_succ_succ]
      congr 1; congr 1; omega
    exact_mod_cast hnat
  have hsplit : ∑ s ∈ Finset.Icc 1 r,
      (-1 : ℚ) ^ (r - s) * ((k + r).choose (k + s) : ℚ) * ((d : ℚ) ^ (2 * s - 1) - 1) =
      (∑ s ∈ Finset.Icc 1 r,
        (-1 : ℚ) ^ (r - s) * ((k + r - 1).choose (k + s - 1) : ℚ) * ((d : ℚ) ^ (2 * s - 1) - 1)) +
      (∑ s ∈ Finset.Icc 1 r,
        (-1 : ℚ) ^ (r - s) * ((k + r - 1).choose (k + s) : ℚ) * ((d : ℚ) ^ (2 * s - 1) - 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    rw [hpascal s hs]
    ring
  rw [hsplit]
  have hS2 : ∑ s ∈ Finset.Icc 1 r,
      (-1 : ℚ) ^ (r - s) * ((k + r - 1).choose (k + s) : ℚ) * ((d : ℚ) ^ (2 * s - 1) - 1) =
      - ∑ s ∈ Finset.Icc 1 (r - 1),
          (-1 : ℚ) ^ (r - 1 - s) * ((k + (r - 1)).choose (k + s) : ℚ) * ((d : ℚ) ^ (2 * s - 1) - 1) := by
    have hIcc : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega)]
    have htop : (k + r - 1).choose (k + r) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [htop, Nat.cast_zero, mul_zero, zero_mul, zero_add, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hsub1 : r - s = (r - 1 - s) + 1 := by omega
    have hsub2 : k + r - 1 = k + (r - 1) := by omega
    rw [hsub1, hsub2, pow_succ]
    ring
  have hS1 : ∑ s ∈ Finset.Icc 1 r,
      (-1 : ℚ) ^ (r - s) * ((k + r - 1).choose (k + s - 1) : ℚ) * ((d : ℚ) ^ (2 * s - 1) - 1) =
      (d : ℚ) ^ 2 * (∑ s ∈ Finset.Icc 1 (r - 1),
        (-1 : ℚ) ^ (r - 1 - s) * ((k + (r - 1)).choose (k + s) : ℚ) * ((d : ℚ) ^ (2 * s - 1) - 1)) +
      ((d : ℚ) ^ 2 - 1) *
        (∑ u ∈ Finset.range r, (-1 : ℚ) ^ (r - 1 - u) * ((k + r - 1).choose (k + u) : ℚ)) +
      (-1 : ℚ) ^ (r - 1) * ((k + r - 1).choose k : ℚ) * ((d : ℚ) - (d : ℚ) ^ 2) := by
    have hIcc1 : Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc1, Finset.sum_insert (by simp)]
    have h1term : (-1 : ℚ) ^ (r - 1) * ((k + r - 1).choose (k + 1 - 1) : ℚ) * ((d : ℚ) ^ (2 * 1 - 1) - 1) =
        (-1 : ℚ) ^ (r - 1) * ((k + r - 1).choose k : ℚ) * ((d : ℚ) ^ 2 - 1) +
        (-1 : ℚ) ^ (r - 1) * ((k + r - 1).choose k : ℚ) * ((d : ℚ) - (d : ℚ) ^ 2) := by
      simp only [Nat.add_sub_cancel, mul_one, Nat.reduceSub, pow_one]
      ring
    rw [h1term]
    have hrest : ∑ s ∈ Finset.Icc 2 r,
        (-1 : ℚ) ^ (r - s) * ((k + r - 1).choose (k + s - 1) : ℚ) * ((d : ℚ) ^ (2 * s - 1) - 1) =
        (d : ℚ) ^ 2 * (∑ u ∈ Finset.Icc 1 (r - 1),
          (-1 : ℚ) ^ (r - 1 - u) * ((k + (r - 1)).choose (k + u) : ℚ) * ((d : ℚ) ^ (2 * u - 1) - 1)) +
        ((d : ℚ) ^ 2 - 1) * (∑ u ∈ Finset.Icc 1 (r - 1),
          (-1 : ℚ) ^ (r - 1 - u) * ((k + r - 1).choose (k + u) : ℚ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_Icc] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Icc] at hs₁ hs₂; omega
      · intro u hu; rw [Finset.mem_Icc] at hu; exact ⟨u + 1, by rw [Finset.mem_Icc]; omega, by omega⟩
      · intro s hs
        rw [Finset.mem_Icc] at hs
        have h1 : r - s = r - 1 - (s - 1) := by omega
        have h2 : k + s - 1 = k + (s - 1) := by omega
        have h3 : k + r - 1 = k + (r - 1) := by omega
        have h4 : 2 * s - 1 = 2 * (s - 1) - 1 + 2 := by omega
        rw [h1, h2, h3, h4, pow_add]
        ring
    rw [hrest]
    have hrange : Finset.range r = insert 0 (Finset.Icc 1 (r - 1)) := by
      ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [Nat.sub_zero, add_zero]
    ring
  rw [hS1, hS2, alt_choose_sum_rev k r hk (by omega)]
  have hsym : (k + r - 1).choose k = (k + r - 1).choose (r - 1) := by
    rw [← Nat.choose_symm (by omega : r - 1 ≤ k + r - 1)]
    congr 1; omega
  have hpas : ((k + r - 1).choose (r - 1) : ℚ) =
      ((k + r - 2).choose (r - 1) : ℚ) + ((k + r - 2).choose (r - 2) : ℚ) := by
    have h1 : k + r - 1 = (k + r - 2) + 1 := by omega
    have h2 : r - 1 = (r - 2) + 1 := by omega
    have hnat : (k + r - 1).choose (r - 1) =
        (k + r - 2).choose (r - 2) + (k + r - 2).choose (r - 1) := by
      conv_lhs => rw [h1, h2]
      rw [Nat.choose_succ_succ]
      congr 1; congr 1; omega
    have hq : ((k + r - 1).choose (r - 1) : ℚ) =
        ((k + r - 2).choose (r - 2) : ℚ) + ((k + r - 2).choose (r - 1) : ℚ) := by
      exact_mod_cast hnat
    linarith
  rw [hsym, hpas]
  ring

/-! ### Even-`n` sufficiency -/

/-- Case 1 (even `n = 2k`): for `1 ≤ k ≤ d^2 - 1` and `d ≥ 2`, `slF k d 0 r ≥ 0` for all `r ≥ 1`. -/
lemma slF_even_nonneg (k d : ℕ) (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hk2 : k ≤ d ^ 2 - 1) :
    ∀ r : ℕ, 1 ≤ r → 0 ≤ slF k d 0 r := by
  have hd2 : (1 : ℚ) ≤ (d : ℚ) ^ 2 - 1 := by
    have : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    nlinarith
  have hk_le : (k : ℚ) ≤ (d : ℚ) ^ 2 - 1 := by
    have : (k : ℚ) ≤ ((d ^ 2 - 1 : ℕ) : ℚ) := by exact_mod_cast hk2
    have h1 : 1 ≤ d ^ 2 := by nlinarith
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at this
    exact this
  -- Prove `0 ≤ slF k d 0 (2 * j)` for all `j ≥ 1` by induction on `j`
  have heven : ∀ j : ℕ, 1 ≤ j → 0 ≤ slF k d 0 (2 * j) := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero =>
        change 0 ≤ slF k d 0 2
        rw [slF_two_even]
        nlinarith
      | succ j' =>
        have hprev : 0 ≤ slF k d 0 (2 * (j' + 1)) := ih (by omega)
        have hstep1 := slF_rec_even k d (2 * (j' + 1) + 1) hk1 (by omega)
        have hstep2 := slF_rec_even k d (2 * (j' + 2)) hk1 (by omega)
        have heq1 : 2 * (j' + 2) - 1 = 2 * (j' + 1) + 1 := by omega
        have heq2 : 2 * (j' + 1) + 1 - 1 = 2 * (j' + 1) := by omega
        rw [heq1, hstep1, heq2] at hstep2
        rw [hstep2]
        have hpow_even : (-1 : ℚ) ^ (2 * (j' + 1)) = 1 := by
          rw [pow_mul]; norm_num
        have hpow_odd : (-1 : ℚ) ^ (2 * (j' + 1) + 1) = -1 := by
          rw [pow_succ, hpow_even]; norm_num
        have hsub1 : k + (2 * (j' + 1) + 1) - 2 = k + 2 * j' + 1 := by omega
        have hsub2 : k + 2 * (j' + 2) - 2 = k + 2 * j' + 2 := by omega
        have hsub3 : 2 * (j' + 1) + 1 = 2 * j' + 3 := by omega
        have hsub4 : 2 * (j' + 1) = 2 * j' + 2 := by omega
        rw [hpow_even, hpow_odd, hsub1, hsub2]
        -- Use `(2*j' + 3) * C(k + 2*j' + 2, 2*j' + 3) = (k + 2*j' + 2) * C(k + 2*j' + 1, 2*j' + 2)`
        have hch : ((k + 2 * j' + 2).choose (2 * j' + 3) : ℚ) * (2 * j' + 3 : ℚ) =
            (k + 2 * j' + 2 : ℚ) * ((k + 2 * j' + 1).choose (2 * j' + 2) : ℚ) := by
          have hnat2 := succ_mul_choose_eq (k + 2 * j' + 1) (2 * j' + 2)
          have hq : ((k + 2 * j' + 1 + 1) * (k + 2 * j' + 1).choose (2 * j' + 2) : ℚ) =
              ((k + 2 * j' + 2).choose (2 * j' + 3) * (2 * j' + 3) : ℚ) := by
            exact_mod_cast hnat2
          push_cast at hq
          linarith
        have hpos_den : (0 : ℚ) < (2 * j' + 3 : ℚ) := by positivity
        have hchoose_nn : (0 : ℚ) ≤ ((k + 2 * j' + 1).choose (2 * j' + 2) : ℚ) := by positivity
        have hcoeff_nn : (0 : ℚ) ≤ ((d : ℚ) ^ 2 - 1) * (2 * j' + 3 : ℚ) - (k + 2 * j' + 2 : ℚ) := by
          have hk1q : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
          have hj'q : (0 : ℚ) ≤ (j' : ℚ) := by positivity
          nlinarith
        have hcomb : ((d : ℚ) ^ 2 - 1) * ((k + 2 * j' + 1).choose (2 * j' + 2) : ℚ) -
            ((k + 2 * j' + 2).choose (2 * j' + 3) : ℚ) ≥ 0 := by
          have : (((d : ℚ) ^ 2 - 1) * ((k + 2 * j' + 1).choose (2 * j' + 2) : ℚ) -
              ((k + 2 * j' + 2).choose (2 * j' + 3) : ℚ)) * (2 * j' + 3 : ℚ) =
              (((d : ℚ) ^ 2 - 1) * (2 * j' + 3 : ℚ) - (k + 2 * j' + 2 : ℚ)) *
                ((k + 2 * j' + 1).choose (2 * j' + 2) : ℚ) := by
            linarith [hch]
          nlinarith
        rw [hsub3, hsub4]
        have h1_nn : (0 : ℚ) ≤ ((d : ℚ) ^ 2 - 1) ^ 2 * slF k d 0 (2 * j' + 2) :=
          mul_nonneg (sq_nonneg _) (by simpa [hsub4] using hprev)
        have h2_nn : (0 : ℚ) ≤ ((d : ℚ) ^ 2 - 1) *
            (((d : ℚ) ^ 2 - 1) * ((k + 2 * j' + 1).choose (2 * j' + 2) : ℚ) -
              ((k + 2 * j' + 2).choose (2 * j' + 3) : ℚ)) :=
          mul_nonneg (by linarith) hcomb
        linarith
  intro r hr
  rcases Nat.even_or_odd r with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hj : 1 ≤ j := by omega
    have h2 : j + j = 2 * j := by omega
    rw [h2]
    exact heven j hj
  · cases j with
    | zero =>
      simp only [mul_zero, zero_add, slF_one]
      have : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      have : (d : ℚ) ^ 2 - 1 ≥ 0 := by nlinarith
      simpa using this
    | succ j' =>
      have hrec := slF_rec_even k d (2 * (j' + 1) + 1) hk1 (by omega)
      rw [hrec]
      have hsub : 2 * (j' + 1) + 1 - 1 = 2 * (j' + 1) := by omega
      rw [hsub]
      have hpow : (-1 : ℚ) ^ (2 * (j' + 1)) = 1 := by rw [pow_mul]; norm_num
      rw [hpow]
      have hprev := heven (j' + 1) (by omega)
      have hch : (0 : ℚ) ≤ ((k + (2 * (j' + 1) + 1) - 2).choose (2 * (j' + 1)) : ℚ) := by positivity
      nlinarith

/-! ### Odd-`n` sufficiency (Appendix A) -/

/-- Normalized odd-`n` sequence `q_r = f_r(k, d, 1) / (d - 1)`. -/
def slQ (k d r : ℕ) : ℚ := slF k d 1 r / ((d : ℚ) - 1)

/-- Combined binomial coefficient `D_u = M * C(k + u - 1, u) + d * C(k + u, u)`. -/
def slD (k d u : ℕ) : ℚ :=
  ((d : ℚ) ^ 2 - 1) * ((k + u - 1).choose u : ℚ) + (d : ℚ) * ((k + u).choose u : ℚ)

/-- Exact closed form of `slQ k d r` for `r ≥ 2`, `k ≥ 1`, `d ≥ 2`:
`q_r = ∑_{u=0}^{r-2} (-1)^u M^{r-2-u} D_u + (-1)^{r-1} C(k + r - 2, r - 1)`. -/
lemma slQ_closed (k d : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ d) :
    ∀ r : ℕ, 2 ≤ r →
      slQ k d r =
        (∑ u ∈ Finset.range (r - 1),
          (-1 : ℚ) ^ u * ((d : ℚ) ^ 2 - 1) ^ (r - 2 - u) * slD k d u) +
        (-1 : ℚ) ^ (r - 1) * ((k + r - 2).choose (r - 1) : ℚ) := by
  have hd1 : (d : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    linarith
  have hrec : ∀ r : ℕ, 2 ≤ r →
      slQ k d r = ((d : ℚ) ^ 2 - 1) * slQ k d (r - 1) +
        (-1 : ℚ) ^ (r - 1) *
          (((k + r - 2).choose (r - 1) : ℚ) - (d : ℚ) * ((k + r - 2).choose (r - 2) : ℚ)) := by
    intro r hr
    unfold slQ
    rw [slF_rec_odd k d r hk hr]
    field_simp [hd1]
  have hq1 : slQ k d 1 = 1 := by
    unfold slQ
    rw [slF_one]
    simp only [Nat.reduceSub, pow_one]
    exact div_self hd1
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => omega
    | succ r' =>
      cases r' with
      | zero =>
        -- r = 2
        change slQ k d 2 = (∑ u ∈ Finset.range 1, (-1 : ℚ) ^ u * ((d : ℚ) ^ 2 - 1) ^ (0 - u) * slD k d u) +
          (-1 : ℚ) ^ 1 * ((k + 2 - 2).choose 1 : ℚ)
        rw [hrec 2 (by omega)]
        simp only [Nat.reduceSub, hq1, mul_one, pow_one, Finset.range_one, Finset.sum_singleton,
          pow_zero, one_mul, slD, add_zero, Nat.choose_zero_right, Nat.cast_one]
        have hk0 : k + 2 - 2 = k := by omega
        rw [hk0, Nat.choose_one_right]
        ring
      | succ r'' =>
        -- r = r'' + 3
        change slQ k d (r'' + 3) =
          (∑ u ∈ Finset.range (r'' + 2), (-1 : ℚ) ^ u * ((d : ℚ) ^ 2 - 1) ^ (r'' + 1 - u) * slD k d u) +
          (-1 : ℚ) ^ (r'' + 2) * ((k + r'' + 1).choose (r'' + 2) : ℚ)
        rw [hrec (r'' + 3) (by omega)]
        have hsub : r'' + 3 - 1 = r'' + 2 := by omega
        rw [hsub, ih (by omega)]
        have hrange : Finset.range (r'' + 2) = Finset.range (r'' + 1) ∪ {r'' + 1} := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton]; omega
        rw [hrange, Finset.sum_union (by simp), Finset.sum_singleton]
        rw [mul_add, Finset.mul_sum]
        have hsub1 : r'' + 2 - 1 = r'' + 1 := by omega
        have hsub2 : r'' + 2 - 2 = r'' := by omega
        have hsub3 : r'' + 3 - 2 = r'' + 1 := by omega
        have hsub4 : k + (r'' + 3) - 2 = k + r'' + 1 := by omega
        have hsub5 : k + (r'' + 2) - 2 = k + r'' := by omega
        rw [hsub1, hsub2, hsub3, hsub4, hsub5]
        have hsum_eq : ∑ u ∈ Finset.range (r'' + 1),
            ((d : ℚ) ^ 2 - 1) * ((-1 : ℚ) ^ u * ((d : ℚ) ^ 2 - 1) ^ (r'' - u) * slD k d u) =
            ∑ u ∈ Finset.range (r'' + 1),
              (-1 : ℚ) ^ u * ((d : ℚ) ^ 2 - 1) ^ (r'' + 1 - u) * slD k d u := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [Finset.mem_range] at hu
          have hexp : r'' + 1 - u = (r'' - u) + 1 := by omega
          rw [hexp, pow_succ]
          ring
        rw [hsum_eq]
        have hexp0 : r'' + 1 - (r'' + 1) = 0 := by omega
        have hsub_e : k + (r'' + 1) - 1 = k + r'' := by omega
        rw [hexp0, pow_zero, mul_one, slD, hsub_e]
        have hpow : (-1 : ℚ) ^ (r'' + 2) = - (-1 : ℚ) ^ (r'' + 1) := by rw [pow_succ]; ring
        rw [hpow]
        ring

/-- Four-term leading block `B_4(k, d) = M^3 D_0 - M^2 D_1 + M D_2 - D_3`. -/
def slB4 (k d : ℕ) : ℚ :=
  let M : ℚ := (d : ℚ) ^ 2 - 1
  M ^ 3 * slD k d 0 - M ^ 2 * slD k d 1 + M * slD k d 2 - slD k d 3

/-- Helper binomial formulas for `u = 1, 2, 3`. -/
lemma choose_two_rat (n : ℕ) : (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  have h := Nat.choose_two_right n
  cases n with
  | zero => simp
  | succ n' =>
    have hq : ((n' + 1).choose 2 * 2 : ℚ) = ((n' + 1) * n' : ℚ) := by
      have : (n' + 1).choose 2 * 2 = (n' + 1) * n' := by
        rw [Nat.choose_two_right]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self (n' + 1)).two_dvd
      exact_mod_cast this
    push_cast at hq ⊢
    linarith

lemma choose_three_rat (n : ℕ) :
    (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
  cases n with
  | zero => simp
  | succ n' =>
    cases n' with
    | zero => norm_num [Nat.choose]
    | succ n'' =>
      have h1 : (n'' + 2).choose 3 * 3 = (n'' + 2).choose 2 * n'' := by
        have := Nat.choose_succ_right_eq (n'' + 2) 2
        simpa [Nat.add_sub_cancel] using this
      have hq : ((n'' + 2).choose 3 : ℚ) * 3 = ((n'' + 2).choose 2 : ℚ) * (n'' : ℚ) := by
        exact_mod_cast h1
      rw [choose_two_rat (n'' + 2)] at hq
      push_cast at hq ⊢
      linarith

/-- Explicit algebraic formula for `6 * slB4 k d`. -/
lemma six_mul_slB4_eq (k d : ℕ) (hk : 1 ≤ k) :
    6 * slB4 k d =
      let M : ℚ := (d : ℚ) ^ 2 - 1
      let kq : ℚ := k
      let dq : ℚ := d
      6 * M ^ 3 * (M + dq) - 6 * M ^ 2 * (M * kq + dq * (kq + 1)) +
      3 * M * (M * (kq + 1) * kq + dq * (kq + 2) * (kq + 1)) -
      (M * (kq + 2) * (kq + 1) * kq + dq * (kq + 3) * (kq + 2) * (kq + 1)) := by
  unfold slB4 slD
  have h1 : k + 1 - 1 = k := by omega
  have h2 : k + 2 - 1 = k + 1 := by omega
  have h3 : k + 3 - 1 = k + 2 := by omega
  rw [h1, h2, h3]
  simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right,
    choose_two_rat, choose_three_rat]
  push_cast
  ring

/-- `slB4 k d` is strictly decreasing in `k` for `k ≥ 1`, `d ≥ 3`. -/
lemma slB4_antitone (k d : ℕ) (hk : 1 ≤ k) (hd : 3 ≤ d) :
    slB4 (k + 1) d < slB4 k d := by
  have h1 := six_mul_slB4_eq k d hk
  have h2 := six_mul_slB4_eq (k + 1) d (by omega)
  have hdiff : 6 * slB4 k d - 6 * slB4 (k + 1) d =
      3 * ((d : ℚ) ^ 2 - 1) * (((k : ℚ) + 1 - ((d : ℚ) ^ 2 - 1)) ^ 2 + ((d : ℚ) ^ 2 - 1) ^ 2 + ((k : ℚ) + 1)) +
      3 * (d : ℚ) * (((k : ℚ) + 2 - ((d : ℚ) ^ 2 - 1)) ^ 2 + ((d : ℚ) ^ 2 - 1) ^ 2 + ((k : ℚ) + 2)) := by
    rw [h1, h2]
    push_cast
    ring
  have hdq : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hkq : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hpos : 0 < 6 * slB4 k d - 6 * slB4 (k + 1) d := by
    rw [hdiff]
    nlinarith [sq_nonneg ((k : ℚ) + 1 - ((d : ℚ) ^ 2 - 1)),
               sq_nonneg ((k : ℚ) + 2 - ((d : ℚ) ^ 2 - 1))]
  linarith

/-- `slB4 k d > 0` for all `1 ≤ k ≤ d^2 + d - 1` and `d ≥ 3`. -/
lemma slB4_pos (k d : ℕ) (hd : 3 ≤ d) (hk1 : 1 ≤ k) (hk2 : k ≤ d ^ 2 + d - 1) :
    0 < slB4 k d := by
  -- First show `slB4 (d^2 + d - 1) d > 0` via shifted expansion in `t = d - 3 ≥ 0`
  have hL_pos : 0 < slB4 (d ^ 2 + d - 1) d := by
    have hL1 : 1 ≤ d ^ 2 + d - 1 := by nlinarith
    have h6 := six_mul_slB4_eq (d ^ 2 + d - 1) d hL1
    have hLcast : ((d ^ 2 + d - 1 : ℕ) : ℚ) = (d : ℚ) ^ 2 + (d : ℚ) - 1 := by
      have : 1 ≤ d ^ 2 + d := by nlinarith
      rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    rw [hLcast] at h6
    set t : ℚ := (d : ℚ) - 3
    have ht : 0 ≤ t := by
      have : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      linarith
    have hd_eq : (d : ℚ) = t + 3 := by ring
    have hpoly : 6 * slB4 (d ^ 2 + d - 1) d =
        2472 + 13046 * t + 21723 * t ^ 2 + 18186 * t ^ 3 +
        8859 * t ^ 4 + 2633 * t ^ 5 + 472 * t ^ 6 + 47 * t ^ 7 + 2 * t ^ 8 := by
      rw [h6, hd_eq]
      ring
    have hpos6 : 0 < 6 * slB4 (d ^ 2 + d - 1) d := by
      rw [hpoly]
      positivity
    linarith
  -- Induct down from `L = d^2 + d - 1` to `k`
  have hstep : ∀ m : ℕ, k + m ≤ d ^ 2 + d - 1 → slB4 (k + m) d ≤ slB4 k d := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hlt := slB4_antitone (k + m) d (by omega) hd
      have hle := ih (by omega)
      have hadd : k + (m + 1) = (k + m) + 1 := by omega
      rw [hadd]
      linarith
  have := hstep (d ^ 2 + d - 1 - k) (by omega)
  have heq : k + (d ^ 2 + d - 1 - k) = d ^ 2 + d - 1 := by omega
  rw [heq] at this
  linarith

/-- Uniform ratio bound for `j ≥ 2`, `1 ≤ k ≤ d^2 + d - 1`, `d ≥ 3`:
`M * C_{2j} > C_{2j+1}` and `M * E_{2j} > E_{2j+1}`, hence `M * slD k d (2j) > slD k d (2j+1)`. -/
lemma slD_pair_pos (k d j : ℕ) (hd : 3 ≤ d) (hk1 : 1 ≤ k) (hk2 : k ≤ d ^ 2 + d - 1) (hj : 2 ≤ j) :
    0 < ((d : ℚ) ^ 2 - 1) * slD k d (2 * j) - slD k d (2 * j + 1) := by
  have hC : ((k + (2 * j + 1) - 1).choose (2 * j + 1) : ℚ) <
      ((d : ℚ) ^ 2 - 1) * ((k + 2 * j - 1).choose (2 * j) : ℚ) := by
    have hnat := succ_mul_choose_eq (k + 2 * j - 1) (2 * j)
    have h1 : k + 2 * j - 1 + 1 = k + 2 * j := by omega
    have h2 : k + (2 * j + 1) - 1 = k + 2 * j := by omega
    rw [h1] at hnat
    rw [h2]
    have hq : ((k + 2 * j : ℕ) : ℚ) * ((k + 2 * j - 1).choose (2 * j) : ℚ) =
        ((k + 2 * j).choose (2 * j + 1) : ℚ) * ((2 * j + 1 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hpos_ch : (0 : ℚ) < ((k + 2 * j - 1).choose (2 * j) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hpos_den : (0 : ℚ) < ((2 * j + 1 : ℕ) : ℚ) := by positivity
    have hbound : ((k + 2 * j : ℕ) : ℚ) < ((d : ℚ) ^ 2 - 1) * ((2 * j + 1 : ℕ) : ℚ) := by
      have hk_le : (k : ℚ) ≤ (d : ℚ) ^ 2 + (d : ℚ) - 1 := by
        have : (k : ℚ) ≤ ((d ^ 2 + d - 1 : ℕ) : ℚ) := by exact_mod_cast hk2
        have h1' : 1 ≤ d ^ 2 + d := by nlinarith
        rw [Nat.cast_sub h1', Nat.cast_add, Nat.cast_pow, Nat.cast_one] at this
        exact this
      have hdq : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      have hjq : (2 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
      have hM : (8 : ℚ) ≤ (d : ℚ) ^ 2 - 1 := by nlinarith
      push_cast
      nlinarith
    nlinarith
  have hE : ((k + (2 * j + 1)).choose (2 * j + 1) : ℚ) <
      ((d : ℚ) ^ 2 - 1) * ((k + 2 * j).choose (2 * j) : ℚ) := by
    have hnat := succ_mul_choose_eq (k + 2 * j) (2 * j)
    have hq : ((k + 2 * j + 1 : ℕ) : ℚ) * ((k + 2 * j).choose (2 * j) : ℚ) =
        ((k + 2 * j + 1).choose (2 * j + 1) : ℚ) * ((2 * j + 1 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hpos_ch : (0 : ℚ) < ((k + 2 * j).choose (2 * j) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hpos_den : (0 : ℚ) < ((2 * j + 1 : ℕ) : ℚ) := by positivity
    have hbound : ((k + 2 * j + 1 : ℕ) : ℚ) < ((d : ℚ) ^ 2 - 1) * ((2 * j + 1 : ℕ) : ℚ) := by
      have hk_le : (k : ℚ) ≤ (d : ℚ) ^ 2 + (d : ℚ) - 1 := by
        have : (k : ℚ) ≤ ((d ^ 2 + d - 1 : ℕ) : ℚ) := by exact_mod_cast hk2
        have h1' : 1 ≤ d ^ 2 + d := by nlinarith
        rw [Nat.cast_sub h1', Nat.cast_add, Nat.cast_pow, Nat.cast_one] at this
        exact this
      have hdq : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      have hjq : (2 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
      have hM : (8 : ℚ) ≤ (d : ℚ) ^ 2 - 1 := by nlinarith
      push_cast
      nlinarith
    have hadd : k + (2 * j + 1) = k + 2 * j + 1 := by omega
    rw [hadd]
    nlinarith
  unfold slD
  have hMpos : (0 : ℚ) < (d : ℚ) ^ 2 - 1 := by
    have : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    nlinarith
  have hdpos : (0 : ℚ) < (d : ℚ) := by positivity
  nlinarith

/-- For `m ≥ 3`, `slD k d (2*m - 2) - C(k + 2*m - 2, 2*m - 1) > 0`. -/
lemma slD_tail_pos (k d m : ℕ) (hd : 3 ≤ d) (hk1 : 1 ≤ k) (hk2 : k ≤ d ^ 2 + d - 1) (hm : 3 ≤ m) :
    0 < slD k d (2 * m - 2) - ((k + 2 * m - 2).choose (2 * m - 1) : ℚ) := by
  have hj : 2 ≤ m - 1 := by omega
  have hC : ((k + 2 * m - 2).choose (2 * m - 1) : ℚ) <
      ((d : ℚ) ^ 2 - 1) * ((k + (2 * m - 2) - 1).choose (2 * m - 2) : ℚ) := by
    have hnat := succ_mul_choose_eq (k + (2 * m - 2) - 1) (2 * m - 2)
    have h1 : k + (2 * m - 2) - 1 + 1 = k + 2 * m - 2 := by omega
    have h2 : 2 * m - 2 + 1 = 2 * m - 1 := by omega
    rw [h1, h2] at hnat
    have hq : ((k + 2 * m - 2 : ℕ) : ℚ) * ((k + (2 * m - 2) - 1).choose (2 * m - 2) : ℚ) =
        ((k + 2 * m - 2).choose (2 * m - 1) : ℚ) * ((2 * m - 1 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hpos_ch : (0 : ℚ) < ((k + (2 * m - 2) - 1).choose (2 * m - 2) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hpos_den : (0 : ℚ) < ((2 * m - 1 : ℕ) : ℚ) := by
      have : 1 ≤ 2 * m - 1 := by omega
      exact_mod_cast this
    have hbound : ((k + 2 * m - 2 : ℕ) : ℚ) < ((d : ℚ) ^ 2 - 1) * ((2 * m - 1 : ℕ) : ℚ) := by
      have hk_le : (k : ℚ) ≤ (d : ℚ) ^ 2 + (d : ℚ) - 1 := by
        have : (k : ℚ) ≤ ((d ^ 2 + d - 1 : ℕ) : ℚ) := by exact_mod_cast hk2
        have h1' : 1 ≤ d ^ 2 + d := by nlinarith
        rw [Nat.cast_sub h1', Nat.cast_add, Nat.cast_pow, Nat.cast_one] at this
        exact this
      have hdq : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      have hmq : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
      have hM : (8 : ℚ) ≤ (d : ℚ) ^ 2 - 1 := by nlinarith
      have hc1 : ((k + 2 * m - 2 : ℕ) : ℚ) = (k : ℚ) + 2 * (m : ℚ) - 2 := by
        have : 2 ≤ k + 2 * m := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      have hc2 : ((2 * m - 1 : ℕ) : ℚ) = 2 * (m : ℚ) - 1 := by
        have : 1 ≤ 2 * m := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      rw [hc1, hc2]
      nlinarith
    nlinarith
  unfold slD
  have hE_nn : (0 : ℚ) ≤ (d : ℚ) * ((k + (2 * m - 2)).choose (2 * m - 2) : ℚ) := by positivity
  linarith

/-- Grouping helper: for `n ≥ 2`,
`∑ u ∈ range (2 * n), (-1)^u M^{2n - 1 - u} D_u = M^{2n - 4} B4 + ∑ j ∈ Ico 2 n, M^{2n - 2 - 2j} (M D_{2j} - D_{2j+1})`. -/
lemma sum_even_pairs (k d : ℕ) :
    ∀ n : ℕ, 2 ≤ n →
      ∑ u ∈ Finset.range (2 * n),
        (-1 : ℚ) ^ u * ((d : ℚ) ^ 2 - 1) ^ (2 * n - 1 - u) * slD k d u =
      ((d : ℚ) ^ 2 - 1) ^ (2 * n - 4) * slB4 k d +
      ∑ j ∈ Finset.Ico 2 n,
        ((d : ℚ) ^ 2 - 1) ^ (2 * n - 2 - 2 * j) *
          (((d : ℚ) ^ 2 - 1) * slD k d (2 * j) - slD k d (2 * j + 1)) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ n' =>
      cases n' with
      | zero =>
        -- n = 2: range 4
        simp only [Nat.reduceMul, Finset.Ico_self, Finset.sum_empty, add_zero, Nat.sub_self, pow_zero,
          one_mul]
        have hr4 : Finset.range 4 = {0, 1, 2, 3} := by decide
        rw [hr4]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
          slB4]
        norm_num
        ring
      | succ n'' =>
        -- n = n'' + 3
        have hsplit : 2 * (n'' + 3) = 2 * (n'' + 2) + 2 := by omega
        rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
        have hpull : ∑ u ∈ Finset.range (2 * (n'' + 2)),
            (-1 : ℚ) ^ u * ((d : ℚ) ^ 2 - 1) ^ (2 * (n'' + 2) + 2 - 1 - u) * slD k d u =
            ((d : ℚ) ^ 2 - 1) ^ 2 * ∑ u ∈ Finset.range (2 * (n'' + 2)),
              (-1 : ℚ) ^ u * ((d : ℚ) ^ 2 - 1) ^ (2 * (n'' + 2) - 1 - u) * slD k d u := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u hu
          rw [Finset.mem_range] at hu
          have hexp : 2 * (n'' + 2) + 2 - 1 - u = (2 * (n'' + 2) - 1 - u) + 2 := by omega
          rw [hexp, pow_add]
          ring
        rw [hpull, ih (by omega)]
        rw [mul_add, Finset.mul_sum]
        have hIco : Finset.Ico 2 (n'' + 3) = insert (n'' + 2) (Finset.Ico 2 (n'' + 2)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        have hsum_eq : ∑ j ∈ Finset.Ico 2 (n'' + 2),
            ((d : ℚ) ^ 2 - 1) ^ 2 *
              (((d : ℚ) ^ 2 - 1) ^ (2 * (n'' + 2) - 2 - 2 * j) *
                (((d : ℚ) ^ 2 - 1) * slD k d (2 * j) - slD k d (2 * j + 1))) =
            ∑ j ∈ Finset.Ico 2 (n'' + 2),
              ((d : ℚ) ^ 2 - 1) ^ (2 * (n'' + 3) - 2 - 2 * j) *
                (((d : ℚ) ^ 2 - 1) * slD k d (2 * j) - slD k d (2 * j + 1)) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_Ico] at hj
          have hexp : 2 * (n'' + 3) - 2 - 2 * j = (2 * (n'' + 2) - 2 - 2 * j) + 2 := by omega
          rw [hexp, pow_add]
          ring
        rw [hsum_eq]
        have hexpB : 2 * (n'' + 3) - 4 = (2 * (n'' + 2) - 4) + 2 := by omega
        have hexp1 : 2 * (n'' + 2) + 2 - 1 - 2 * (n'' + 2) = 1 := by omega
        have hexp2 : 2 * (n'' + 2) + 2 - 1 - (2 * (n'' + 2) + 1) = 0 := by omega
        have hexp3 : 2 * (n'' + 2) + 2 - 2 - 2 * (n'' + 2) = 0 := by omega
        have hp1 : (-1 : ℚ) ^ (2 * (n'' + 2)) = 1 := by rw [pow_mul]; norm_num
        have hp2 : (-1 : ℚ) ^ (2 * (n'' + 2) + 1) = -1 := by rw [pow_succ, hp1]; norm_num
        have h3 : n'' + 1 + 1 + 1 = n'' + 3 := by omega
        have h2 : n'' + 1 + 1 = n'' + 2 := by omega
        have hgoal : (↑d ^ 2 - 1 : ℚ) ^ 2 * ((↑d ^ 2 - 1 : ℚ) ^ (2 * (n'' + 2) - 4) * slB4 k d) =
            (↑d ^ 2 - 1 : ℚ) ^ (2 * (n'' + 3) - 4) * slB4 k d := by
          rw [hexpB, pow_add]; ring
        have hIco_exp : 2 * (n'' + 3) - 2 - 2 * (n'' + 2) = 0 := by omega
        rw [h3, h2, hgoal, hexp1, hexp2, hp1, hp2]
        try rw [hexp3]
        try rw [hIco_exp]
        ring

/-- Case 2a (odd `n = 2k + 1`, `d ≥ 3`): `slF k d 1 r ≥ 0` for all `r ≥ 1` and `1 ≤ k ≤ d^2 + d - 1`. -/
lemma slF_odd_nonneg_ge3 (k d : ℕ) (hd : 3 ≤ d) (hk1 : 1 ≤ k) (hk2 : k ≤ d ^ 2 + d - 1) :
    ∀ r : ℕ, 1 ≤ r → 0 ≤ slF k d 1 r := by
  have hd1pos : (0 : ℚ) < (d : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    linarith
  have hMpos : (0 : ℚ) < (d : ℚ) ^ 2 - 1 := by
    have : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    nlinarith
  suffices hq : ∀ r : ℕ, 1 ≤ r → 0 ≤ slQ k d r by
    intro r hr
    have h := hq r hr
    unfold slQ at h
    have : slF k d 1 r = slQ k d r * ((d : ℚ) - 1) := by
      unfold slQ; field_simp [ne_of_gt hd1pos]
    rw [this]
    exact mul_nonneg h (le_of_lt hd1pos)
  intro r hr
  have hB4 := slB4_pos k d hd hk1 hk2
  rcases lt_or_ge r 5 with hr5 | hr5
  · -- r ∈ {1, 2, 3, 4}
    interval_cases r
    · -- r = 1
      unfold slQ; rw [slF_one]; simp only [Nat.reduceSub, pow_one, div_self (ne_of_gt hd1pos)]; norm_num
    · -- r = 2
      unfold slQ; rw [slF_two_odd]
      have : ((d : ℚ) - 1) * ((d : ℚ) ^ 2 + (d : ℚ) - 1 - (k : ℚ)) / ((d : ℚ) - 1) =
          (d : ℚ) ^ 2 + (d : ℚ) - 1 - (k : ℚ) := by field_simp [ne_of_gt hd1pos]
      rw [this]
      have hk_le : (k : ℚ) ≤ (d : ℚ) ^ 2 + (d : ℚ) - 1 := by
        have : (k : ℚ) ≤ ((d ^ 2 + d - 1 : ℕ) : ℚ) := by exact_mod_cast hk2
        have h1' : 1 ≤ d ^ 2 + d := by nlinarith
        rw [Nat.cast_sub h1', Nat.cast_add, Nat.cast_pow, Nat.cast_one] at this
        exact this
      linarith
    · -- r = 3
      rw [slQ_closed k d hk1 (by omega) 3 (by omega)]
      have hr2 : Finset.range 2 = {0, 1} := by decide
      rw [hr2]
      simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat, not_false_eq_true,
        Finset.sum_singleton, slD, add_zero, Nat.choose_zero_right, Nat.cast_one,
        Nat.add_sub_cancel, Nat.choose_one_right]
      have h32 : k + 3 - 2 = k + 1 := by omega
      rw [h32, choose_two_rat]
      -- Show `q_3(k) ≥ 0` directly using `k ≤ L = d^2 + d - 1`:
      -- `2 * q_3(k) = (k - L)^2 + (k - L) + (L + 1) * (L - 2*d)`? Let's check:
      -- `2*(M*(M+d) - (M*k + d*(k+1)) + (k+1)*k/2) = (L - k)^2 - (L - k) + (L + 1)*(L - 2*d)`
      -- Since `L - k` is a natural number, `(L - k)^2 - (L - k) ≥ 0` and `L - 2*d = d^2 - d - 1 ≥ 5 > 0`!
      have hk_le : (k : ℚ) ≤ (d : ℚ) ^ 2 + (d : ℚ) - 1 := by
        have : (k : ℚ) ≤ ((d ^ 2 + d - 1 : ℕ) : ℚ) := by exact_mod_cast hk2
        have h1' : 1 ≤ d ^ 2 + d := by nlinarith
        rw [Nat.cast_sub h1', Nat.cast_add, Nat.cast_pow, Nat.cast_one] at this
        exact this
      have hdq : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      have hdiff_nat : ((d ^ 2 + d - 1 - k : ℕ) : ℚ) = (d : ℚ) ^ 2 + (d : ℚ) - 1 - (k : ℚ) := by
        rw [Nat.cast_sub hk2, Nat.cast_sub (by nlinarith : 1 ≤ d ^ 2 + d),
          Nat.cast_add, Nat.cast_pow, Nat.cast_one]
      have hsq_ge : (0 : ℚ) ≤ ((d ^ 2 + d - 1 - k : ℕ) : ℚ) * (((d ^ 2 + d - 1 - k : ℕ) : ℚ) - 1) := by
        cases h : (d ^ 2 + d - 1 - k) with
        | zero => norm_num [Nat.choose]
        | succ m =>
          have : (1 : ℚ) ≤ ((m + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos m
          nlinarith
      rw [hdiff_nat] at hsq_ge
      have h1 : (0 : ℚ) < (d : ℚ) ^ 2 + (d : ℚ) := by nlinarith
      have h2 : (0 : ℚ) < (d : ℚ) ^ 2 - (d : ℚ) - 1 := by nlinarith
      have hrem : (0 : ℚ) < ((d : ℚ) ^ 2 + (d : ℚ)) * ((d : ℚ) ^ 2 - (d : ℚ) - 1) := mul_pos h1 h2
      have h_id : 2 * ((-1 : ℚ) ^ 0 * ((d : ℚ) ^ 2 - 1) ^ (3 - 2 - 0) * slD k d 0 +
          (-1 : ℚ) ^ 1 * ((d : ℚ) ^ 2 - 1) ^ (3 - 2 - 1) * slD k d 1 +
          (-1 : ℚ) ^ (3 - 1) * (((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) - 1) / 2)) =
          ((d : ℚ) ^ 2 + (d : ℚ) - 1 - (k : ℚ)) * (((d : ℚ) ^ 2 + (d : ℚ) - 1 - (k : ℚ)) - 1) +
          ((d : ℚ) ^ 2 + (d : ℚ)) * ((d : ℚ) ^ 2 - (d : ℚ) - 1) := by
        unfold slD
        simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, Nat.add_sub_cancel, Nat.choose_one_right]
        push_cast; ring
      have hsimp_goal : 0 ≤ (-1 : ℚ) ^ 0 * ((d : ℚ) ^ 2 - 1) ^ (3 - 2 - 0) * slD k d 0 +
          (-1 : ℚ) ^ 1 * ((d : ℚ) ^ 2 - 1) ^ (3 - 2 - 1) * slD k d 1 +
          (-1 : ℚ) ^ (3 - 1) * (((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) - 1) / 2) := by
        linarith
      simpa [slD] using hsimp_goal
    · -- r = 4: `M * q_4 = slB4 k d + d * C(k + 3, 3) > 0`
      rw [slQ_closed k d hk1 (by omega) 4 (by omega)]
      have hr3 : Finset.range 3 = {0, 1, 2} := by decide
      rw [hr3]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
      have hrel : ((d : ℚ) ^ 2 - 1) *
          ((-1 : ℚ) ^ 0 * ((d : ℚ) ^ 2 - 1) ^ (4 - 2 - 0) * slD k d 0 +
           ((-1 : ℚ) ^ 1 * ((d : ℚ) ^ 2 - 1) ^ (4 - 2 - 1) * slD k d 1 +
            (-1 : ℚ) ^ 2 * ((d : ℚ) ^ 2 - 1) ^ (4 - 2 - 2) * slD k d 2) +
           (-1 : ℚ) ^ (4 - 1) * ((k + 4 - 2).choose (4 - 1) : ℚ)) =
          slB4 k d + (d : ℚ) * ((k + 3).choose 3 : ℚ) := by
        unfold slB4 slD
        have h1 : k + 4 - 2 = k + 3 - 1 := by omega
        rw [h1]
        ring
      have hE3 : (0 : ℚ) ≤ (d : ℚ) * ((k + 3).choose 3 : ℚ) := by positivity
      nlinarith
  · -- r ≥ 5: split into odd `r = 2*m + 1` (`m ≥ 2`) and even `r = 2*m` (`m ≥ 3`)
    rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · -- r = m + m = 2*m, m ≥ 3
      have hm : 3 ≤ m := by omega
      have h2m : m + m = 2 * m := by omega
      rw [h2m, slQ_closed k d hk1 (by omega) (2 * m) (by omega)]
      have hsplit : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
      rw [hsplit, Finset.sum_range_succ]
      have hpull : ∑ u ∈ Finset.range (2 * (m - 1)),
          (-1 : ℚ) ^ u * ((d : ℚ) ^ 2 - 1) ^ (2 * m - 2 - u) * slD k d u =
          ((d : ℚ) ^ 2 - 1) * ∑ u ∈ Finset.range (2 * (m - 1)),
            (-1 : ℚ) ^ u * ((d : ℚ) ^ 2 - 1) ^ (2 * (m - 1) - 1 - u) * slD k d u := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.mem_range] at hu
        have hexp : 2 * m - 2 - u = (2 * (m - 1) - 1 - u) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hpull, sum_even_pairs k d (m - 1) (by omega)]
      have hp1 : (-1 : ℚ) ^ (2 * (m - 1)) = 1 := by rw [pow_mul]; norm_num
      have hp2 : (-1 : ℚ) ^ (2 * (m - 1) + 1) = -1 := by rw [pow_succ, hp1]; norm_num
      have hexp0 : 2 * m - 2 - 2 * (m - 1) = 0 := by omega
      have h2m2 : 2 * (m - 1) = 2 * m - 2 := by omega
      have h2m1 : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
      rw [hp1, hp2, hexp0, pow_zero, one_mul, one_mul, h2m1]
      have htail := slD_tail_pos k d m hd hk1 hk2 hm
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico 2 (m - 1),
          ((d : ℚ) ^ 2 - 1) ^ (2 * (m - 1) - 2 - 2 * j) *
            (((d : ℚ) ^ 2 - 1) * slD k d (2 * j) - slD k d (2 * j + 1)) := by
        apply Finset.sum_nonneg
        intro j hj
        rw [Finset.mem_Ico] at hj
        exact mul_nonneg (pow_nonneg (le_of_lt hMpos) _) (le_of_lt (slD_pair_pos k d j hd hk1 hk2 hj.1))
      have hlead_nn : 0 ≤ ((d : ℚ) ^ 2 - 1) ^ (2 * (m - 1) - 4) * slB4 k d :=
        mul_nonneg (pow_nonneg (le_of_lt hMpos) _) (le_of_lt hB4)
      rw [h2m2] at hsum_nn hlead_nn ⊢
      nlinarith
    · -- r = 2*m + 1, m ≥ 2
      have hm : 2 ≤ m := by omega
      rw [slQ_closed k d hk1 (by omega) (2 * m + 1) (by omega)]
      have hsub1 : 2 * m + 1 - 1 = 2 * m := by omega
      have hsub2 : 2 * m + 1 - 2 = 2 * m - 1 := by omega
      rw [hsub1, hsub2, sum_even_pairs k d m hm]
      have hp : (-1 : ℚ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      rw [hp, one_mul]
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico 2 m,
          ((d : ℚ) ^ 2 - 1) ^ (2 * m - 2 - 2 * j) *
            (((d : ℚ) ^ 2 - 1) * slD k d (2 * j) - slD k d (2 * j + 1)) := by
        apply Finset.sum_nonneg
        intro j hj
        rw [Finset.mem_Ico] at hj
        exact mul_nonneg (pow_nonneg (le_of_lt hMpos) _) (le_of_lt (slD_pair_pos k d j hd hk1 hk2 hj.1))
      have hlead_nn : 0 ≤ ((d : ℚ) ^ 2 - 1) ^ (2 * m - 4) * slB4 k d :=
        mul_nonneg (pow_nonneg (le_of_lt hMpos) _) (le_of_lt hB4)
      have hch_nn : (0 : ℚ) ≤ ((k + (2 * m + 1) - 2).choose (2 * m) : ℚ) := by positivity
      linarith

/-- Computable integer version of `shorLaflammeA` for fast kernel evaluation of the `d = 2` base cases. -/
def shorLaflammeAInt (n d m : ℕ) : ℤ :=
  (n.choose m : ℤ) *
    ((List.range (m + 1)).map fun j =>
      (-1 : ℤ) ^ (m - j) * (m.choose j : ℤ) * (d : ℤ) ^ (j - min j (n - j))).sum

lemma shorLaflammeA_eq_int (n d m : ℕ) (hd : 1 ≤ d) :
    shorLaflammeA n d m = (shorLaflammeAInt n d m : ℚ) := by
  unfold shorLaflammeA shorLaflammeAInt
  push_cast
  congr 1
  have hsum_list : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, (-1 : ℚ) ^ (m - j) * (m.choose j : ℚ) * (d : ℚ) ^ j * ((d : ℚ) ^ min j (n - j))⁻¹ =
      ((List.range k).map (fun j => ((-1 : ℤ) ^ (m - j) * (m.choose j : ℤ) * (d : ℤ) ^ (j - min j (n - j)) : ℚ))).sum := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_singleton, List.sum_singleton]
      congr 1
      push_cast
      have hd0 : (d : ℚ) ≠ 0 := by positivity
      have hle : min k (n - k) ≤ k := Nat.min_le_left _ _
      have hpow : (d : ℚ) ^ k * ((d : ℚ) ^ min k (n - k))⁻¹ = (d : ℚ) ^ (k - min k (n - k)) := by
        have hne : (d : ℚ) ^ min k (n - k) ≠ 0 := pow_ne_zero _ hd0
        have hnum : (d : ℚ) ^ k = (d : ℚ) ^ (k - min k (n - k)) * (d : ℚ) ^ min k (n - k) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [hnum, mul_assoc, mul_inv_cancel₀ hne, mul_one]
      rw [mul_assoc, hpow]
  rw [hsum_list (m + 1), List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp

/-- Case 2b (odd `n`, `d = 2`): direct exact verification for `n ∈ {3, 5, 7, 9, 11}`. -/
lemma shorLaflammeA_odd_d2 (n : ℕ) (hn : n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11) :
    ∀ m ≤ n, 0 ≤ shorLaflammeA n 2 m := by
  have hlist : ∀ n ∈ ([3, 5, 7, 9, 11] : List ℕ), ∀ m ∈ List.range (n + 1), 0 ≤ shorLaflammeAInt n 2 m := by
    decide
  intro m hm
  rw [shorLaflammeA_eq_int n 2 m (by omega)]
  have hmem : n ∈ ([3, 5, 7, 9, 11] : List ℕ) := by
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> simp
  exact_mod_cast hlist n hmem m (by rw [List.mem_range]; omega)

/-- **Theorem 1 (`thm:sl-scott`)**: For all integers `n, d ≥ 2`, non-negativity of all
Shor–Laflamme weight enumerators `A_m(n, d)` (`0 ≤ m ≤ n`) holds if and only if `(n, d)`
satisfies Scott's 2004 bound. -/
theorem shorLaflamme_iff_scott (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    (∀ m ≤ n, 0 ≤ shorLaflammeA n d m) ↔
      if Even n then n ≤ 2 * (d ^ 2 - 1) else n ≤ 2 * d * (d + 1) - 1 := by
  constructor
  · -- Necessity (→)
    intro hall
    by_cases hev : Even n
    · simp only [hev, ↓reduceIte]
      rcases hev with ⟨k, rfl⟩
      by_contra hlt
      push Not at hlt
      have hk_ge : d ^ 2 ≤ k := by omega
      have h2k : k + k = 2 * k + 0 := by omega
      have hm_le : k + 2 ≤ 2 * k + 0 := by nlinarith
      have hA := hall (k + 2) (by omega)
      rw [h2k, shorLaflammeA_eq_choose_mul_slF k d 0 2 hd (by omega) (by omega) (by omega),
        slF_two_even] at hA
      have hch_pos : (0 : ℚ) < ((2 * k + 0).choose (k + 2) : ℚ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have hdq : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      have hkq : (d : ℚ) ^ 2 ≤ (k : ℚ) := by exact_mod_cast hk_ge
      have hneg : ((d : ℚ) ^ 2 - 1) * ((d : ℚ) ^ 2 - 1 - (k : ℚ)) < 0 := by
        have h1 : (0 : ℚ) < (d : ℚ) ^ 2 - 1 := by nlinarith
        have h2 : (d : ℚ) ^ 2 - 1 - (k : ℚ) < 0 := by linarith
        exact mul_neg_of_pos_of_neg h1 h2
      nlinarith
    · simp only [hev, ↓reduceIte]
      rw [Nat.not_even_iff_odd] at hev
      rcases hev with ⟨k, rfl⟩
      by_contra hlt
      push Not at hlt
      have hk_ge : d * (d + 1) ≤ k := by
        have h1 : 2 * d * (d + 1) = 2 * (d * (d + 1)) := by ring
        omega
      have hm_le : k + 2 ≤ 2 * k + 1 := by nlinarith
      have hA := hall (k + 2) (by omega)
      rw [shorLaflammeA_eq_choose_mul_slF k d 1 2 hd (by omega) (by omega) (by omega),
        slF_two_odd] at hA
      have hch_pos : (0 : ℚ) < ((2 * k + 1).choose (k + 2) : ℚ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have hdq : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      have hkq : (d : ℚ) * ((d : ℚ) + 1) ≤ (k : ℚ) := by exact_mod_cast hk_ge
      have hneg : ((d : ℚ) - 1) * ((d : ℚ) ^ 2 + (d : ℚ) - 1 - (k : ℚ)) < 0 := by
        have h1 : (0 : ℚ) < (d : ℚ) - 1 := by linarith
        have h2 : (d : ℚ) ^ 2 + (d : ℚ) - 1 - (k : ℚ) < 0 := by nlinarith
        exact mul_neg_of_pos_of_neg h1 h2
      nlinarith
  · -- Sufficiency (←)
    intro hscott m hm
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [shorLaflammeA_zero]; norm_num
    · by_cases hlow : m ≤ n / 2
      · rw [shorLaflammeA_low n d m hd (by omega) hlow]
      · by_cases hev : Even n
        · simp only [hev, ↓reduceIte] at hscott
          rcases hev with ⟨k, rfl⟩
          have h2k : k + k = 2 * k + 0 := by omega
          have hk1 : 1 ≤ k := by omega
          have hk2 : k ≤ d ^ 2 - 1 := by omega
          have hm_gt : k < m := by omega
          set r := m - k
          have hm_eq : m = k + r := by omega
          rw [h2k, hm_eq, shorLaflammeA_eq_choose_mul_slF k d 0 r hd (by omega) (by omega) (by omega)]
          exact mul_nonneg (by positivity) (slF_even_nonneg k d hd hk1 hk2 r (by omega))
        · simp only [hev, ↓reduceIte] at hscott
          rw [Nat.not_even_iff_odd] at hev
          rcases hev with ⟨k, rfl⟩
          by_cases hd2 : d = 2
          · subst hd2
            have hn_cases : 2 * k + 1 = 3 ∨ 2 * k + 1 = 5 ∨ 2 * k + 1 = 7 ∨
                2 * k + 1 = 9 ∨ 2 * k + 1 = 11 := by omega
            exact shorLaflammeA_odd_d2 (2 * k + 1) hn_cases m hm
          · have hd3 : 3 ≤ d := by omega
            have hk1 : 1 ≤ k := by omega
            have hk2 : k ≤ d ^ 2 + d - 1 := by
              have h1 : 2 * d * (d + 1) = 2 * (d ^ 2 + d) := by ring
              omega
            have hm_gt : k < m := by omega
            set r := m - k
            have hm_eq : m = k + r := by omega
            rw [hm_eq, shorLaflammeA_eq_choose_mul_slF k d 1 r hd (by omega) (by omega) (by omega)]
            exact mul_nonneg (by positivity) (slF_odd_nonneg_ge3 k d hd3 hk1 hk2 r (by omega))

end InfoTheory.PaperProofs.AmeStatesInvariantBarriers
