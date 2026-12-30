import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.CitedInputs
import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Closed

/-!
# The Hahn change of basis in the Johnson scheme, proved

This module proves the two change-of-basis identities `HahnExpansion` and
`InclusionExpansion` (stated in `CitedInputs.lean`), so that Theorem 1 holds unconditionally.

* `hahnExpansion_holds`: write `C(w-s,i)` in the binomial basis of `s`
  (`hb_choose_sub_expand`), exchange the sums, and evaluate the coefficient of `C(s,r)` by the
  falling-factorial Chu–Vandermonde identity `hb_chu`; the result is the closed form `c_{jr}`
  (`hb_coef_id`).
* `inclusionExpansion_holds`: the matrix `(e_{ri})` is the inverse of the lower-triangular
  matrix `(c_{ik})` (`hb_inc_inv`); each entry of the product reduces to the alternating sum
  `Σ_m (-1)^m C(J,m) (P-2m)/(P-m)_{J+1} = [J = 0]` (`hb_inv_sum`), again a consequence of
  Chu–Vandermonde.
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Finset

/-- Real falling factorial `(x)_m = x (x-1) ⋯ (x-m+1)`. -/
noncomputable def hbFall (x : ℝ) (m : ℕ) : ℝ := ∏ q ∈ range m, (x - q)

lemma hb_fall_zero (x : ℝ) : hbFall x 0 = 1 := by simp [hbFall]

lemma hb_fall_succ (x : ℝ) (m : ℕ) : hbFall x (m + 1) = hbFall x m * (x - m) := by
  unfold hbFall; rw [prod_range_succ]

lemma hb_fall_succ' (x : ℝ) (m : ℕ) : hbFall x (m + 1) = x * hbFall (x - 1) m := by
  unfold hbFall
  rw [prod_range_succ']
  have h : ∏ q ∈ range m, (x - ((q + 1 : ℕ) : ℝ)) = ∏ q ∈ range m, (x - 1 - (q : ℝ)) := by
    apply prod_congr rfl; intro q _; push_cast; ring
  rw [h]
  simp only [Nat.cast_zero, sub_zero]
  ring

lemma hb_fall_add (x : ℝ) (a b : ℕ) : hbFall x (a + b) = hbFall x a * hbFall (x - a) b := by
  unfold hbFall
  rw [prod_range_add]
  congr 1
  apply prod_congr rfl
  intro q _
  push_cast
  ring

lemma hb_fall_ne_zero {x : ℝ} {m : ℕ} (h : ∀ q : ℕ, q < m → x - q ≠ 0) : hbFall x m ≠ 0 := by
  unfold hbFall
  rw [prod_ne_zero_iff]
  intro q hq
  exact h q (mem_range.1 hq)

lemma hb_fall_reflect (y : ℝ) (J : ℕ) : hbFall y J = (-1 : ℝ) ^ J * hbFall ((J : ℝ) - 1 - y) J := by
  unfold hbFall
  rw [← prod_range_reflect (fun q : ℕ => y - (q : ℝ)) J]
  rw [show (-1 : ℝ) ^ J = ∏ _q ∈ range J, (-1 : ℝ) by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intro q hq
  simp only [mem_range] at hq
  have hc : ((J - 1 - q : ℕ) : ℝ) = (J : ℝ) - 1 - q := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp only [Nat.cast_one]
  show y - ((J - 1 - q : ℕ) : ℝ) = -1 * ((J : ℝ) - 1 - y - q)
  rw [hc]
  ring

lemma hb_ch_succ (a i : ℕ) : ch a (i + 1) * ((i : ℝ) + 1) = ch a i * ((a : ℝ) - i) := by
  rcases le_or_gt i a with h | h
  · have := Nat.choose_succ_right_eq a i
    unfold ch
    have h' : ((a - i : ℕ) : ℝ) = (a : ℝ) - i := by rw [Nat.cast_sub h]
    rw [← h']; exact_mod_cast this
  · rw [ch_eq_zero h, ch_eq_zero (by omega)]; ring

/-- `C(a,b) · b! = (a)_b`. -/
lemma hb_ch_fall (a b : ℕ) : ch a b * (b.factorial : ℝ) = hbFall (a : ℝ) b := by
  induction b with
  | zero => simp [ch, hbFall]
  | succ b ih =>
    rw [Nat.factorial_succ, hb_fall_succ, ← ih]
    push_cast
    linear_combination (b.factorial : ℝ) * hb_ch_succ a b

/-- `a! = (a)_t (a-t)!`. -/
lemma hb_fact_fall (a t : ℕ) (h : t ≤ a) :
    (a.factorial : ℝ) = hbFall (a : ℝ) t * ((a - t).factorial : ℝ) := by
  rw [← hb_ch_fall]
  unfold ch
  rw [Nat.cast_choose ℝ h, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  ring

/-- Pascal's rule inside an alternating binomial sum. -/
lemma hb_pascal (J : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ range (J + 1 + 1), (-1 : ℝ) ^ m * ch (J + 1) m * f m =
      ∑ m ∈ range (J + 1), (-1 : ℝ) ^ m * ch J m * (f m - f (m + 1)) := by
  have hp : ∀ m, ch (J + 1) (m + 1) = ch J m + ch J (m + 1) := by
    intro m; unfold ch; rw [Nat.choose_succ_succ]; push_cast; ring
  have h2 : ∑ m ∈ range (J + 1), (-1 : ℝ) ^ m * ch J m * f m =
      ∑ m ∈ range (J + 1), (-1 : ℝ) ^ (m + 1) * ch J (m + 1) * f (m + 1) + f 0 := by
    rw [sum_range_succ', sum_range_succ]
    simp [ch]
  have h3 : ∑ m ∈ range (J + 1), (-1 : ℝ) ^ m * ch J m * (f m - f (m + 1)) =
      ∑ m ∈ range (J + 1), (-1 : ℝ) ^ m * ch J m * f m -
        ∑ m ∈ range (J + 1), (-1 : ℝ) ^ m * ch J m * f (m + 1) := by
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro m _; ring
  have h4 : ∑ m ∈ range (J + 1), (-1 : ℝ) ^ (m + 1) * ch (J + 1) (m + 1) * f (m + 1) =
      ∑ m ∈ range (J + 1), (-1 : ℝ) ^ (m + 1) * ch J (m + 1) * f (m + 1) -
        ∑ m ∈ range (J + 1), (-1 : ℝ) ^ m * ch J m * f (m + 1) := by
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro m _; rw [hp]; ring
  rw [sum_range_succ', h3, h2, h4]
  have h0 : ch (J + 1) 0 = 1 := by simp [ch]
  rw [h0]
  ring

/-- Falling-factorial Chu–Vandermonde:
`Σ_{m ≤ J} (-1)^m C(J,m) (B)_m/(A)_m = (A-B)_J/(A)_J` when `A ∉ {0,…,J-1}`. -/
theorem hb_chu (J : ℕ) : ∀ A B : ℝ, (∀ q : ℕ, q < J → A - q ≠ 0) →
    ∑ m ∈ range (J + 1), (-1 : ℝ) ^ m * ch J m * (hbFall B m / hbFall A m) =
      hbFall (A - B) J / hbFall A J := by
  induction J with
  | zero => intro A B _; simp [hbFall, ch]
  | succ J ih =>
    intro A B hA
    have hA0 : A ≠ 0 := by simpa using hA 0 (by omega)
    rw [hb_pascal J (fun m => hbFall B m / hbFall A m)]
    have hsplit : ∑ m ∈ range (J + 1), (-1 : ℝ) ^ m * ch J m *
        (hbFall B m / hbFall A m - hbFall B (m + 1) / hbFall A (m + 1)) =
        ∑ m ∈ range (J + 1), (-1 : ℝ) ^ m * ch J m * (hbFall B m / hbFall A m) -
          B / A * ∑ m ∈ range (J + 1), (-1 : ℝ) ^ m * ch J m *
            (hbFall (B - 1) m / hbFall (A - 1) m) := by
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro m _
      rw [hb_fall_succ' A, hb_fall_succ' B, mul_div_mul_comm]
      ring
    rw [hsplit, ih A B (fun q hq => hA q (by omega)),
      ih (A - 1) (B - 1) (fun q hq => by
        have := hA (q + 1) (by omega); push_cast at this; intro h; apply this; linarith)]
    rw [show A - 1 - (B - 1) = A - B by ring]
    have hY : hbFall A J ≠ 0 := hb_fall_ne_zero (fun q hq => hA q (by omega))
    have hAJ : A - J ≠ 0 := hA J (by omega)
    have e1 : hbFall A (J + 1) = hbFall A J * (A - J) := hb_fall_succ A J
    have e2 : hbFall A (J + 1) = A * hbFall (A - 1) J := hb_fall_succ' A J
    have hZ : hbFall (A - 1) J = hbFall A J * (A - J) / A := by
      rw [eq_div_iff hA0]
      linear_combination (-1 : ℝ) * (e1.symm.trans e2)
    rw [hZ, hb_fall_succ (A - B) J, e1]
    field_simp
    ring

/-- `Σ_{m ≤ J} (-1)^m C(J,m) / (X-m)_K = (-K)_J / (X)_{K+J}`. -/
theorem hb_recip_sum (J K : ℕ) (X : ℝ) (hX : ∀ t : ℕ, t < K + J → X - t ≠ 0) :
    ∑ m ∈ range (J + 1), (-1 : ℝ) ^ m * ch J m * (1 / hbFall (X - m) K) =
      hbFall (-(K : ℝ)) J / hbFall X (K + J) := by
  have hXK : hbFall X K ≠ 0 := hb_fall_ne_zero (fun q hq => hX q (by omega))
  have hterm : ∀ m ∈ range (J + 1), (-1 : ℝ) ^ m * ch J m * (1 / hbFall (X - m) K) =
      1 / hbFall X K * ((-1 : ℝ) ^ m * ch J m * (hbFall X m / hbFall (X - K) m)) := by
    intro m hm
    simp only [mem_range] at hm
    have hXm : hbFall X m ≠ 0 := hb_fall_ne_zero (fun q hq => hX q (by omega))
    have hW : hbFall (X - m) K ≠ 0 := hb_fall_ne_zero (fun q hq => by
      have := hX (m + q) (by omega); push_cast at this; intro h; apply this; linarith)
    have hV : hbFall (X - K) m ≠ 0 := hb_fall_ne_zero (fun q hq => by
      have := hX (K + q) (by omega); push_cast at this; intro h; apply this; linarith)
    have e : hbFall X m * hbFall (X - m) K = hbFall X K * hbFall (X - K) m := by
      rw [← hb_fall_add, ← hb_fall_add, Nat.add_comm m K]
    have h1 : 1 / hbFall (X - m) K = 1 / hbFall X K * (hbFall X m / hbFall (X - K) m) := by
      rw [div_mul_div_comm, one_mul, div_eq_div_iff hW (mul_ne_zero hXK hV)]
      linear_combination (-1 : ℝ) * e
    rw [h1]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, hb_chu J (X - K) X (fun q hq => by
    have := hX (K + q) (by omega); push_cast at this; intro h; apply this; linarith)]
  rw [show X - (K : ℝ) - X = -(K : ℝ) by ring, hb_fall_add X K J, div_mul_div_comm, one_mul]

/-- `Σ_{m ≤ J} (-1)^m C(J,m) (P-2m)/(P-m)_{J+1} = [J = 0]`. -/
theorem hb_inv_sum (J : ℕ) (P : ℝ) (hP : ∀ t : ℕ, t ≤ 2 * J → P - t ≠ 0) :
    ∑ m ∈ range (J + 1), (-1 : ℝ) ^ m * ch J m * ((P - 2 * m) / hbFall (P - m) (J + 1)) =
      if J = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ
    have h0 : P ≠ 0 := by simpa using hP 0 (by omega)
    simp [hbFall, ch, h0]
  · obtain ⟨J, rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
    rw [if_neg (by omega)]
    have hsplit : ∀ m ∈ range (J + 1 + 1), (-1 : ℝ) ^ m * ch (J + 1) m *
        ((P - 2 * m) / hbFall (P - m) (J + 1 + 1)) =
        (-1 : ℝ) ^ m * ch (J + 1) m * (1 / hbFall (P - 1 - m) (J + 1)) -
          (-1 : ℝ) ^ m * ch (J + 1) m * m * (1 / hbFall (P - m) (J + 1 + 1)) := by
      intro m hm
      simp only [mem_range] at hm
      have hPm : P - m ≠ 0 := hP m (by omega)
      have hW : hbFall (P - 1 - m) (J + 1) ≠ 0 := hb_fall_ne_zero (fun q hq => by
        have := hP (1 + m + q) (by omega); push_cast at this; intro h; apply this; linarith)
      rw [hb_fall_succ' (P - m) (J + 1), show P - m - 1 = P - 1 - m by ring]
      field_simp
      ring
    rw [sum_congr rfl hsplit, sum_sub_distrib]
    have h1 := hb_recip_sum (J + 1) (J + 1) (P - 1) (fun t ht => by
      have := hP (t + 1) (by omega); push_cast at this; intro h; apply this; linarith)
    have h2 : ∑ m ∈ range (J + 1 + 1), (-1 : ℝ) ^ m * ch (J + 1) m * m *
        (1 / hbFall (P - m) (J + 1 + 1)) =
        -((J : ℝ) + 1) * ∑ m ∈ range (J + 1), (-1 : ℝ) ^ m * ch J m *
          (1 / hbFall (P - 1 - m) (J + 1 + 1)) := by
      rw [sum_range_succ', mul_sum]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      apply sum_congr rfl
      intro m _
      have hc : ch (J + 1) (m + 1) * ((m : ℝ) + 1) = ((J : ℝ) + 1) * ch J m := by
        unfold ch
        have := Nat.add_one_mul_choose_eq J m
        exact_mod_cast this.symm
      rw [show P - ((m + 1 : ℕ) : ℝ) = P - 1 - m by push_cast; ring]
      push_cast
      linear_combination (-(-1 : ℝ) ^ m * (1 / hbFall (P - 1 - m) (J + 1 + 1))) * hc
    have h3 := hb_recip_sum J (J + 1 + 1) (P - 1) (fun t ht => by
      have := hP (t + 1) (by omega); push_cast at this; intro h; apply this; linarith)
    rw [h1, h2, h3, show J + 1 + 1 + J = J + 1 + (J + 1) by omega,
      hb_fall_succ' (-((J + 1 : ℕ) : ℝ)) J,
      show -((J + 1 : ℕ) : ℝ) - 1 = -((J + 1 + 1 : ℕ) : ℝ) by push_cast; ring]
    push_cast
    ring

/-- Drop the leading zero terms of a sum over `range N`. -/
lemma hb_sum_from (f : ℕ → ℝ) {r N : ℕ} (hr : r ≤ N) (h0 : ∀ i, i < r → f i = 0) :
    ∑ i ∈ range N, f i = ∑ m ∈ range (N - r), f (r + m) := by
  rw [← sum_range_add_sum_Ico f hr, sum_Ico_eq_sum_range,
    sum_eq_zero (s := range r) (fun i hi => h0 i (mem_range.1 hi)), zero_add]

/-- Exchange of a triangular double sum. -/
lemma hb_sum_tri (j : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ i ∈ range (j + 1), ∑ r ∈ range (i + 1), g i r =
      ∑ r ∈ range (j + 1), ∑ m ∈ range (j - r + 1), g (r + m) r := by
  have h1 : ∀ i ∈ range (j + 1), ∑ r ∈ range (i + 1), g i r =
      ∑ r ∈ range (j + 1), if r ≤ i then g i r else 0 := by
    intro i hi
    simp only [mem_range] at hi
    rw [← sum_range_add_sum_Ico _ (show i + 1 ≤ j + 1 by omega)]
    rw [sum_eq_zero (s := Ico (i + 1) (j + 1)) (fun r hr => by
      simp only [mem_Ico] at hr; simp [show ¬ r ≤ i by omega]), add_zero]
    apply sum_congr rfl
    intro r hr
    simp only [mem_range] at hr
    simp [show r ≤ i by omega]
  rw [sum_congr rfl h1, sum_comm]
  apply sum_congr rfl
  intro r hr
  simp only [mem_range] at hr
  rw [hb_sum_from (fun i => if r ≤ i then g i r else 0) (show r ≤ j + 1 by omega)
    (fun i hi => by simp [show ¬ r ≤ i by omega]), show j + 1 - r = j - r + 1 by omega]
  apply sum_congr rfl
  intro m _
  simp

/-- `C(w-s,i) = Σ_{r ≤ i} (-1)^r C(s,r) C(w-r,i-r)` for `s ≤ w`. -/
lemma hb_choose_sub_expand : ∀ s w i : ℕ, s ≤ w →
    ch (w - s) i = ∑ r ∈ range (i + 1), (-1 : ℝ) ^ r * ch s r * ch (w - r) (i - r) := by
  intro s
  induction s with
  | zero =>
    intro w i _
    rw [sum_range_succ']
    simp [ch]
  | succ s ih =>
    intro w i hs
    rcases i with _ | i
    · simp [ch]
    · rw [sum_range_succ']
      have e1 := ih w (i + 1) (by omega)
      rw [sum_range_succ'] at e1
      have e2 := ih (w - 1) i (by omega)
      rw [show w - 1 - s = w - (s + 1) by omega] at e2
      have hP : ch (w - s) (i + 1) = ch (w - (s + 1)) (i + 1) + ch (w - (s + 1)) i := by
        unfold ch
        rw [show w - s = (w - (s + 1)) + 1 by omega, Nat.choose_succ_succ]
        push_cast; ring
      have key : ∑ r ∈ range (i + 1), (-1 : ℝ) ^ (r + 1) * ch (s + 1) (r + 1) *
          ch (w - (r + 1)) (i + 1 - (r + 1)) =
          ∑ r ∈ range (i + 1), (-1 : ℝ) ^ (r + 1) * ch s (r + 1) *
            ch (w - (r + 1)) (i + 1 - (r + 1)) -
          ∑ r ∈ range (i + 1), (-1 : ℝ) ^ r * ch s r * ch (w - 1 - r) (i - r) := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro r _
        have hpas : ch (s + 1) (r + 1) = ch s r + ch s (r + 1) := by
          unfold ch; rw [Nat.choose_succ_succ]; push_cast; ring
        rw [hpas, show w - 1 - r = w - (r + 1) by omega, show i - r = i + 1 - (r + 1) by omega]
        ring
      rw [key]
      have c1 : ch (s + 1) 0 = 1 := by simp [ch]
      have c0 : ch s 0 = 1 := by simp [ch]
      rw [c1]
      rw [c0] at e1
      simp only [pow_zero, one_mul] at e1 ⊢
      linarith

/-- `mult_j (n+1-j) = C(n,j) (n+1-2j)`. -/
lemma hb_mult_rel {n j : ℕ} (hj : j ≤ n) :
    mult n j * ((n : ℝ) + 1 - j) = ch n j * ((n : ℝ) + 1 - 2 * j) := by
  unfold mult
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; simp [ch]
  · rw [if_neg (by omega)]
    have hc := Nat.choose_succ_right_eq n (j - 1)
    rw [show j - 1 + 1 = j by omega] at hc
    have hc' : ch n j * (j : ℝ) = ch n (j - 1) * ((n : ℝ) + 1 - j) := by
      unfold ch
      have h' : ((n - (j - 1) : ℕ) : ℝ) = (n : ℝ) + 1 - j := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp only [Nat.cast_one]; ring
      rw [← h']; exact_mod_cast hc
    linear_combination hc'

/-- The closed form `c_{jr}` equals the evaluated coefficient (cross-multiplied). -/
lemma hb_coef_id {n w j r : ℕ} (hn : 2 * w ≤ n) (hrj : r ≤ j) (hjw : j ≤ w) :
    ch j r * ch (n + 1 - j) r * (mult n j * ch (n - 2 * j) (w - j) * ch (n + 1 - j - r) (j - r)) =
      ch n w * ch (w - r) (j - r) * (ch w r * ch (n - w) r * ch (n - w - r) (j - r)) := by
  have hd : ((n : ℝ) + 1 - j) ≠ 0 := by
    have : (j : ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
    intro h; linarith
  have hd2 : ((n : ℝ) + 1 - 2 * j) ≠ 0 := by
    have : ((2 * j : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * j ≤ n by omega)
    push_cast at this
    intro h; linarith
  have key : ch j r * ch (n + 1 - j) r *
      (ch n j * ((n : ℝ) + 1 - 2 * j) * ch (n - 2 * j) (w - j) * ch (n + 1 - j - r) (j - r)) =
      ((n : ℝ) + 1 - j) *
        (ch n w * ch (w - r) (j - r) * (ch w r * ch (n - w) r * ch (n - w - r) (j - r))) := by
    have hf1 : ((n + 1 - j).factorial : ℝ) = ((n : ℝ) + 1 - j) * ((n - j).factorial : ℝ) := by
      rw [show n + 1 - j = (n - j) + 1 by omega, Nat.factorial_succ]
      push_cast [Nat.cast_sub (show j ≤ n by omega)]
      ring
    have hf2 : ((n + 1 - 2 * j).factorial : ℝ) =
        ((n : ℝ) + 1 - 2 * j) * ((n - 2 * j).factorial : ℝ) := by
      rw [show n + 1 - 2 * j = (n - 2 * j) + 1 by omega, Nat.factorial_succ]
      push_cast [Nat.cast_sub (show 2 * j ≤ n by omega)]
      ring
    simp only [ch]
    rw [Nat.cast_choose ℝ (show r ≤ j by omega), Nat.cast_choose ℝ (show r ≤ n + 1 - j by omega),
      Nat.cast_choose ℝ (show j ≤ n by omega),
      Nat.cast_choose ℝ (show w - j ≤ n - 2 * j by omega),
      Nat.cast_choose ℝ (show j - r ≤ n + 1 - j - r by omega),
      Nat.cast_choose ℝ (show w ≤ n by omega),
      Nat.cast_choose ℝ (show j - r ≤ w - r by omega), Nat.cast_choose ℝ (show r ≤ w by omega),
      Nat.cast_choose ℝ (show r ≤ n - w by omega),
      Nat.cast_choose ℝ (show j - r ≤ n - w - r by omega)]
    rw [show n - 2 * j - (w - j) = n - w - j by omega,
      show n + 1 - j - r - (j - r) = n + 1 - 2 * j by omega,
      show w - r - (j - r) = w - j by omega, show n - w - r - (j - r) = n - w - j by omega, hf1]
    field_simp
    rw [hf2]
    ring
  apply mul_left_cancel₀ hd
  rw [← key, ← hb_mult_rel (show j ≤ n by omega)]
  ring

/-- One term of the coefficient of `C(s,r)` in `q_j`. -/
lemma hb_hcoef_term {n w j r m : ℕ} (hn : 2 * w ≤ n) (hrj : r ≤ j) (hjw : j ≤ w)
    (hm : m ≤ j - r) :
    (-1 : ℝ) ^ (r + m) * ch j (r + m) * ch (n + 1 - j) (r + m) /
        (ch w (r + m) * ch (n - w) (r + m)) * ((-1 : ℝ) ^ r * ch (w - r) m) =
      ch j r * ch (n + 1 - j) r / (ch w r * ch (n - w) r) *
        ((-1 : ℝ) ^ m * ch (j - r) m *
          (hbFall ((n + 1 - j - r : ℕ) : ℝ) m / hbFall ((n - w - r : ℕ) : ℝ) m)) := by
  have hR : ch (r + m) r ≠ 0 := (ch_pos (by omega)).ne'
  have ce : ∀ a : ℕ, ch a (r + m) = ch a r * ch (a - r) m / ch (r + m) r := by
    intro a
    rw [eq_div_iff hR]
    have h := Nat.choose_mul (n := a) (k := r + m) (s := r) (by omega)
    rw [Nat.add_sub_cancel_left] at h
    unfold ch; exact_mod_cast h
  have hsign : (-1 : ℝ) ^ (r + m) * (-1 : ℝ) ^ r = (-1 : ℝ) ^ m := by
    rw [← pow_add, show r + m + r = m + 2 * r by ring, pow_add, pow_mul]; norm_num
  have h1 := (ch_pos (a := w) (b := r) (by omega)).ne'
  have h2 := (ch_pos (a := n - w) (b := r) (by omega)).ne'
  have h3 := (ch_pos (a := w - r) (b := m) (by omega)).ne'
  have h4 := (ch_pos (a := n - w - r) (b := m) (by omega)).ne'
  have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
  have core : ch j (r + m) * ch (n + 1 - j) (r + m) / (ch w (r + m) * ch (n - w) (r + m)) *
      ch (w - r) m = ch j r * ch (n + 1 - j) r / (ch w r * ch (n - w) r) *
        (ch (j - r) m * (hbFall ((n + 1 - j - r : ℕ) : ℝ) m / hbFall ((n - w - r : ℕ) : ℝ) m)) := by
    rw [← hb_ch_fall (n + 1 - j - r) m, ← hb_ch_fall (n - w - r) m, ce j, ce (n + 1 - j), ce w,
      ce (n - w)]
    field_simp
    try ring
  calc _ = ((-1 : ℝ) ^ (r + m) * (-1 : ℝ) ^ r) *
        (ch j (r + m) * ch (n + 1 - j) (r + m) / (ch w (r + m) * ch (n - w) (r + m)) *
          ch (w - r) m) := by ring
    _ = _ := by rw [hsign, core]; ring

/-- The coefficient of `C(s,r)` in `q_j(s)` is `c_{jr}`. -/
theorem hb_hahn_coef {n w j r : ℕ} (hn : 2 * w ≤ n) (hrj : r ≤ j) (hjw : j ≤ w) :
    ∑ m ∈ range (j - r + 1), (-1 : ℝ) ^ (r + m) * ch j (r + m) * ch (n + 1 - j) (r + m) /
      (ch w (r + m) * ch (n - w) (r + m)) * ((-1 : ℝ) ^ r * ch (w - r) m) = cc n w j r := by
  rw [sum_congr (s₂ := range (j - r + 1)) rfl (fun m hm => hb_hcoef_term hn hrj hjw (by simp only [mem_range] at hm; omega)),
    ← mul_sum]
  have hA : ∀ q : ℕ, q < j - r → ((n - w - r : ℕ) : ℝ) - q ≠ 0 := by
    intro q hq h
    have h2 : (q : ℝ) < ((n - w - r : ℕ) : ℝ) := by exact_mod_cast (show q < n - w - r by omega)
    linarith
  rw [hb_chu (j - r) _ _ hA]
  have c1 : ((n - w - r : ℕ) : ℝ) = (n : ℝ) - w - r := by
    rw [show n - w - r = n - (w + r) by omega, Nat.cast_sub (show w + r ≤ n by omega)]
    simp only [Nat.cast_add]; ring
  have c2 : ((n + 1 - j - r : ℕ) : ℝ) = (n : ℝ) + 1 - j - r := by
    rw [show n + 1 - j - r = n + 1 - (j + r) by omega, Nat.cast_sub (show j + r ≤ n + 1 by omega)]
    simp only [Nat.cast_add, Nat.cast_one]; ring
  have c3 : ((j - r : ℕ) : ℝ) = (j : ℝ) - r := by rw [Nat.cast_sub hrj]
  have c4 : ((w - r : ℕ) : ℝ) = (w : ℝ) - r := by rw [Nat.cast_sub (show r ≤ w by omega)]
  rw [show ((n - w - r : ℕ) : ℝ) - ((n + 1 - j - r : ℕ) : ℝ) = (j : ℝ) - w - 1 by rw [c1, c2]; ring]
  rw [hb_fall_reflect ((j : ℝ) - w - 1) (j - r),
    show ((j - r : ℕ) : ℝ) - 1 - ((j : ℝ) - w - 1) = ((w - r : ℕ) : ℝ) by rw [c3, c4]; ring]
  rw [← hb_ch_fall (w - r) (j - r), ← hb_ch_fall (n - w - r) (j - r),
    ← mul_assoc ((-1 : ℝ) ^ (j - r)),
    mul_div_mul_right _ _ (by positivity : (((j - r).factorial : ℕ) : ℝ) ≠ 0)]
  have key := hb_coef_id hn hrj hjw
  have hD1 : ch w r * ch (n - w) r * ch (n - w - r) (j - r) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ch_pos (by omega)).ne' (ch_pos (by omega)).ne') (ch_pos (by omega)).ne'
  have hD2 : mult n j * ch (n - 2 * j) (w - j) * ch (n + 1 - j - r) (j - r) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mult_pos (by omega)).ne' (ch_pos (by omega)).ne') (ch_pos (by omega)).ne'
  calc _ = ((-1 : ℝ) ^ (j - r) * ch (w - r) (j - r)) * (ch j r * ch (n + 1 - j) r) /
        (ch w r * ch (n - w) r * ch (n - w - r) (j - r)) := by ring
    _ = ((-1 : ℝ) ^ (j - r) * ch (w - r) (j - r)) * (ch n w * ch (w - r) (j - r)) /
        (mult n j * ch (n - 2 * j) (w - j) * ch (n + 1 - j - r) (j - r)) := by
      rw [div_eq_div_iff hD1 hD2]
      linear_combination ((-1 : ℝ) ^ (j - r) * ch (w - r) (j - r)) * key
    _ = cc n w j r := by unfold cc; rw [if_pos hrj]; ring

/-- **Hahn expansion, proved.** `q_j(s) = Σ_{r ≤ j} c_{jr} C(s,r)`. -/
theorem hahnExpansion_holds : HahnExpansion := by
  intro n w j s hn hjw hsw
  unfold qD
  have h1 : ∀ i ∈ range (j + 1), (-1 : ℝ) ^ i * ch j i * ch (n + 1 - j) i /
      (ch w i * ch (n - w) i) * ch (w - s) i =
      ∑ r ∈ range (i + 1), (-1 : ℝ) ^ i * ch j i * ch (n + 1 - j) i /
        (ch w i * ch (n - w) i) * ((-1 : ℝ) ^ r * ch s r * ch (w - r) (i - r)) := by
    intro i _
    rw [hb_choose_sub_expand s w i hsw, mul_sum]
  rw [sum_congr rfl h1, hb_sum_tri j (fun i r => (-1 : ℝ) ^ i * ch j i * ch (n + 1 - j) i /
      (ch w i * ch (n - w) i) * ((-1 : ℝ) ^ r * ch s r * ch (w - r) (i - r)))]
  apply sum_congr rfl
  intro r hr
  simp only [mem_range] at hr
  rw [← hb_hahn_coef hn (by omega : r ≤ j) hjw, sum_mul]
  apply sum_congr rfl
  intro m _
  simp only [Nat.add_sub_cancel_left]
  ring

/-- One entry of the product `e · c`. -/
lemma hb_inc_term {n w r k m : ℕ} (hn : 2 * w ≤ n) (hkr : k ≤ r) (hrw : r ≤ w) (hm : m ≤ r - k) :
    ee n w r (k + m) * cc n w (k + m) k =
      ch (w - k) (r - k) ^ 2 * ((r - k).factorial : ℝ) *
        ((-1 : ℝ) ^ m * ch (r - k) m *
          (((n : ℝ) + 1 - 2 * k - 2 * m) / hbFall ((n : ℝ) + 1 - 2 * k - m) (r - k + 1))) := by
  unfold ee cc
  rw [if_pos (by omega : k + m ≤ r), if_pos (by omega : k ≤ k + m), Nat.add_sub_cancel_left]
  have hmult := (mult_pos (n := n) (i := k + m) (by omega)).ne'
  have hnw : ((n.choose w : ℕ) : ℝ) ≠ 0 := by
    have := ch_pos (a := n) (b := w) (by omega); unfold ch at this; exact this.ne'
  have hcast : (n : ℝ) + 1 - 2 * k - m = ((n + 1 - (k + m) - k : ℕ) : ℝ) := by
    rw [show n + 1 - (k + m) - k = n + 1 - (2 * k + m) by omega,
      Nat.cast_sub (by omega : 2 * k + m ≤ n + 1)]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]; ring
  rw [hcast]
  have hff := hb_fact_fall (n + 1 - (k + m) - k) (r - k + 1) (by omega)
  rw [show n + 1 - (k + m) - k - (r - k + 1) = n - r - (k + m) by omega] at hff
  have hfnz : ((n - r - (k + m)).factorial : ℝ) ≠ 0 := by positivity
  have hfall : hbFall ((n + 1 - (k + m) - k : ℕ) : ℝ) (r - k + 1) =
      ((n + 1 - (k + m) - k).factorial : ℝ) / ((n - r - (k + m)).factorial : ℝ) := by
    rw [eq_div_iff hfnz]; exact hff.symm
  rw [hfall]
  have hf : ((n + 1 - 2 * (k + m)).factorial : ℝ) =
      ((n : ℝ) + 1 - 2 * k - 2 * m) * ((n - 2 * (k + m)).factorial : ℝ) := by
    rw [show n + 1 - 2 * (k + m) = (n - 2 * (k + m)) + 1 by omega, Nat.factorial_succ]
    push_cast [Nat.cast_sub (show 2 * (k + m) ≤ n by omega)]
    ring
  simp only [ch]
  rw [Nat.cast_choose ℝ (show r - (k + m) ≤ w - (k + m) by omega),
    Nat.cast_choose ℝ (show w - r ≤ n - r - (k + m) by omega),
    Nat.cast_choose ℝ (show w - (k + m) ≤ n - 2 * (k + m) by omega),
    Nat.cast_choose ℝ (show m ≤ w - k by omega),
    Nat.cast_choose ℝ (show m ≤ n + 1 - (k + m) - k by omega),
    Nat.cast_choose ℝ (show r - k ≤ w - k by omega),
    Nat.cast_choose ℝ (show m ≤ r - k by omega)]
  rw [show w - (k + m) - (r - (k + m)) = w - r by omega,
    show n - r - (k + m) - (w - r) = n - w - (k + m) by omega,
    show n - 2 * (k + m) - (w - (k + m)) = n - w - (k + m) by omega,
    show w - k - m = w - (k + m) by omega,
    show n + 1 - (k + m) - k - m = n + 1 - 2 * (k + m) by omega,
    show w - k - (r - k) = w - r by omega,
    show r - k - m = r - (k + m) by omega, hf]
  field_simp
  try ring

/-- `Σ_i e_{ri} c_{ik} = [r = k]`. -/
theorem hb_inc_inv {n w r k : ℕ} (hn : 2 * w ≤ n) (hkr : k ≤ r) (hrw : r ≤ w) :
    ∑ i ∈ range (r + 1), ee n w r i * cc n w i k = if r = k then 1 else 0 := by
  rw [hb_sum_from (fun i => ee n w r i * cc n w i k) (show k ≤ r + 1 by omega) (fun i hi => by
    show ee n w r i * cc n w i k = 0
    rw [show cc n w i k = 0 by unfold cc; exact if_neg (by omega)]; ring),
    show r + 1 - k = r - k + 1 by omega]
  rw [sum_congr (s₂ := range (r - k + 1)) rfl (fun m hm => hb_inc_term hn hkr hrw (by simp only [mem_range] at hm; omega)),
    ← mul_sum]
  have hP : ∀ t : ℕ, t ≤ 2 * (r - k) → (n : ℝ) + 1 - 2 * k - t ≠ 0 := by
    intro t ht h
    have h2 : ((t + 2 * k : ℕ) : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (show t + 2 * k ≤ 2 * r by omega)
    have h3 : ((2 * r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * r ≤ n by omega)
    push_cast at h2 h3
    linarith
  rw [hb_inv_sum (r - k) ((n : ℝ) + 1 - 2 * k) hP]
  by_cases h : r = k
  · subst h; simp [ch]
  · rw [if_neg (by omega), if_neg h, mul_zero]

/-- **Inclusion expansion, proved.** `C(s,r) = Σ_{i ≤ r} e_{ri} q_i(s)`. -/
theorem inclusionExpansion_holds : InclusionExpansion := by
  intro n w r s hn hrw hsw
  have step : ∀ i ∈ range (r + 1), ee n w r i * qD n w i s =
      ∑ k ∈ range (r + 1), ee n w r i * cc n w i k * ch s k := by
    intro i hi
    simp only [mem_range] at hi
    rw [hahnExpansion_holds n w i s hn (by omega) hsw, mul_sum,
      ← sum_range_add_sum_Ico _ (show i + 1 ≤ r + 1 by omega)]
    rw [sum_eq_zero (s := Ico (i + 1) (r + 1)) (fun k hk => by
      simp only [mem_Ico] at hk
      rw [show cc n w i k = 0 by unfold cc; exact if_neg (by omega)]; ring), add_zero]
    apply sum_congr rfl
    intro k _
    ring
  symm
  rw [sum_congr rfl step, sum_comm]
  rw [sum_congr (s₂ := range (r + 1)) rfl (fun k hk => by
    rw [← sum_mul, hb_inc_inv hn (by simp only [mem_range] at hk; omega) hrw])]
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq]
  simp

end InfoTheory.PaperProofs.JohnsonLpTransition
