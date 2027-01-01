module
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.SmallDistancePhase
public import Mathlib.Tactic.LinearCombination

/-!
# Theorem 4, Case II-B: `m = 4` and `m = 5` at distance `5`

Proves `n_min^PI(5; 4) = 27` and `n_min^PI(5; 5) = 33`. The lower bounds need no case list over
`(n, r₀)`. Moment matching is translation invariant, so only the shape of the two residue classes
matters, and the conditions `⟨1|J₊³|0⟩ = ⟨1|J₊³W|0⟩ = 0` on three equally spaced weights
give `Z₁ = 4 Z₀` and `Z₂ = Z₀`. Each shape contradicts one of these equalities.
-/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open Finset

/-! ### The squared matrix elements of `J₊³` -/

private lemma shiftElemSq_three {n w : ℕ} (h : w + 3 ≤ n) :
    shiftElemSq n w 3 = (((w : ℝ) + 1) * ((n : ℝ) - w)) * (((w : ℝ) + 2) * ((n : ℝ) - w - 1)) *
      (((w : ℝ) + 3) * ((n : ℝ) - w - 2)) := by
  have h1 : ((n - w - 1 + 1 : ℕ) : ℝ) = (n : ℝ) - w := by
    rw [show n - w - 1 + 1 = n - w by omega, Nat.cast_sub (by omega)]
  have h2 : ((n - w - 2 + 1 : ℕ) : ℝ) = (n : ℝ) - w - 1 := by
    rw [show n - w - 2 + 1 = n - (w + 1) by omega, Nat.cast_sub (by omega)]; push_cast; ring
  have h3 : ((n - w - 3 + 1 : ℕ) : ℝ) = (n : ℝ) - w - 2 := by
    rw [show n - w - 3 + 1 = n - (w + 2) by omega, Nat.cast_sub (by omega)]; push_cast; ring
  unfold shiftElemSq
  simp only [Finset.prod_Icc_succ_top (by omega : 1 ≤ 3), Finset.prod_Icc_succ_top (by omega : 1 ≤ 2),
    Finset.Icc_self, Finset.prod_singleton, Nat.reduceAdd]
  rw [h1, h2, h3]
  push_cast
  ring

private lemma three_mul_lt {a b c a' b' c' : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : a < a') (h2 : b < b') (h3 : c < c') : a * b * c < a' * b' * c' :=
  mul_lt_mul'' (mul_lt_mul'' h1 h2 ha.le hb.le) h3 (mul_pos ha hb).le hc.le

private lemma shiftElemSq_lt_right {n u v : ℕ} (huv : u < v) (hv : v + 3 ≤ n)
    (h : u + v + 6 ≤ n) : shiftElemSq n u 3 < shiftElemSq n v 3 := by
  have h1 : (u : ℝ) + 1 ≤ v := by exact_mod_cast huv
  have h2 : (v : ℝ) + 3 ≤ n := by exact_mod_cast hv
  have h3 : (u : ℝ) + v + 6 ≤ n := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  rw [shiftElemSq_three (by omega), shiftElemSq_three hv]
  refine three_mul_lt ?_ ?_ ?_ ?_ ?_ ?_
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos (by linarith) (by linarith)
  · nlinarith [mul_pos (by linarith : (0 : ℝ) < v - u) (by linarith : (0 : ℝ) < n - 1 - u - v)]
  · nlinarith [mul_pos (by linarith : (0 : ℝ) < v - u) (by linarith : (0 : ℝ) < n - 3 - u - v)]
  · nlinarith [mul_pos (by linarith : (0 : ℝ) < v - u) (by linarith : (0 : ℝ) < n - 5 - u - v)]

private lemma shiftElemSq_lt_left {n u v : ℕ} (huv : u < v) (hv : v + 3 ≤ n)
    (h : n ≤ u + v) : shiftElemSq n v 3 < shiftElemSq n u 3 := by
  have h1 : (u : ℝ) + 1 ≤ v := by exact_mod_cast huv
  have h2 : (v : ℝ) + 3 ≤ n := by exact_mod_cast hv
  have h3 : (n : ℝ) ≤ u + v := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  rw [shiftElemSq_three hv, shiftElemSq_three (by omega)]
  refine three_mul_lt ?_ ?_ ?_ ?_ ?_ ?_
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos (by linarith) (by linarith)
  · nlinarith [mul_pos (by linarith : (0 : ℝ) < v - u) (by linarith : (0 : ℝ) < u + v + 1 - n)]
  · nlinarith [mul_pos (by linarith : (0 : ℝ) < v - u) (by linarith : (0 : ℝ) < u + v + 3 - n)]
  · nlinarith [mul_pos (by linarith : (0 : ℝ) < v - u) (by linarith : (0 : ℝ) < u + v + 5 - n)]

/-! ### Weight distributions indexed by natural numbers -/

/-- A sum over weights supported on one residue class with at most four members. -/
private lemma sum_class {M : Type*} [AddCommMonoid M] {n N r : ℕ} (f : ℕ → M) (hr : r < N)
    (hn : n < 4 * N) (hf : ∀ w, f w ≠ 0 → w % N = r ∧ w ≤ n) :
    ∑ w : Fin (n + 1), f w.val = f r + f (r + N) + f (r + 2 * N) + f (r + 3 * N) := by
  have h1 : ∑ w : Fin (n + 1), f w.val = ∑ w ∈ range (5 * N), f w := by
    rw [Fin.sum_univ_eq_sum_range f (n + 1)]
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun w _ hw => ?_
    by_contra h
    exact hw (Finset.mem_range.mpr (by have := (hf w h).2; omega))
  have h2 : ∑ k ∈ range 4, f (r + k * N) = ∑ w ∈ range (5 * N), f w := by
    rw [← Finset.sum_image (s := range 4) (g := fun k => r + k * N) (f := f)]
    · refine Finset.sum_subset ?_ fun w _ hw => ?_
      · intro w hw
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
        have hk' := Finset.mem_range.mp hk
        rw [Finset.mem_range]
        have : k * N ≤ 3 * N := Nat.mul_le_mul_right N (by omega)
        omega
      · by_contra h
        obtain ⟨hmod, hle⟩ := hf w h
        refine hw (Finset.mem_image.mpr ⟨w / N, ?_, ?_⟩)
        · rw [Finset.mem_range]
          exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
        · have := Nat.mod_add_div w N
          rw [hmod, mul_comm] at this
          exact this
    · intro a _ b _ hab
      have : a * N = b * N := by simpa using hab
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
  rw [h1, ← h2]
  simp [Finset.sum_range_succ]

variable {n N : ℕ}

private def wp (C : ResiduePICode n 5 N 3) (w : ℕ) : ℝ :=
  if h : w < n + 1 then C.p ⟨w, h⟩ else 0
private def wq (C : ResiduePICode n 5 N 3) (w : ℕ) : ℝ :=
  if h : w < n + 1 then C.q ⟨w, h⟩ else 0
private def wz (C : ResiduePICode n 5 N 3) (w : ℕ) : ℂ :=
  if h : w + 3 ≤ n then
    star (C.y ⟨w + 3, by omega⟩) * C.x ⟨w, by omega⟩ * (shiftElem n w 3 : ℂ) else 0

private lemma wp_nonneg (C : ResiduePICode n 5 N 3) (w : ℕ) : 0 ≤ wp C w := by
  unfold wp; split_ifs; exacts [C.p_nonneg _, le_rfl]
private lemma wq_nonneg (C : ResiduePICode n 5 N 3) (w : ℕ) : 0 ≤ wq C w := by
  unfold wq; split_ifs; exacts [C.q_nonneg _, le_rfl]
private lemma wp_zero (C : ResiduePICode n 5 N 3) {w : ℕ} (h : n < w) : wp C w = 0 := by
  rw [wp, dif_neg (by omega)]
private lemma wq_zero (C : ResiduePICode n 5 N 3) {w : ℕ} (h : n < w) : wq C w = 0 := by
  rw [wq, dif_neg (by omega)]
private lemma wp_supp (C : ResiduePICode n 5 N 3) (w : ℕ) (h : wp C w ≠ 0) :
    w % N = C.r0 ∧ w ≤ n := by
  unfold wp at h
  split_ifs at h with hw
  · exact ⟨C.supp_x _ ((C.p_pos_iff _).mp (lt_of_le_of_ne (C.p_nonneg _) (Ne.symm h))), by omega⟩
  · exact absurd rfl h
private lemma wq_supp (C : ResiduePICode n 5 N 3) (w : ℕ) (h : wq C w ≠ 0) :
    w % N = (C.r0 + 3) % N ∧ w ≤ n := by
  unfold wq at h
  split_ifs at h with hw
  · exact ⟨C.supp_y _ ((C.q_pos_iff _).mp (lt_of_le_of_ne (C.q_nonneg _) (Ne.symm h))), by omega⟩
  · exact absurd rfl h
private lemma wz_supp (C : ResiduePICode n 5 N 3) (w : ℕ) (h : wz C w ≠ 0) :
    w % N = C.r0 ∧ w ≤ n := by
  unfold wz at h
  split_ifs at h with hw
  · refine ⟨C.supp_x ⟨w, by omega⟩ fun h0 => h ?_, by omega⟩
    rw [h0]; simp
  · exact absurd rfl h

private lemma wz_norm (C : ResiduePICode n 5 N 3) (w : ℕ) :
    Complex.normSq (wz C w) = wp C w * wq C (w + 3) * shiftElemSq n w 3 := by
  unfold wz
  split_ifs with h
  · rw [wp, dif_pos (by omega), wq, dif_pos (by omega), ← shiftElem_sq h]
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
    have hn (a : ℂ) : (star a * a).re = Complex.normSq a := by
      rw [Complex.star_def, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [ResiduePICode.p, ResiduePICode.q, hn, hn, Complex.star_def, Complex.normSq_conj]
    ring
  · rw [wq_zero C (by omega)]; simp

/-- Moments about an arbitrary centre `c`. -/
private lemma centered_moment (C : ResiduePICode n 5 N 3) (hn : n < 4 * N) {t : ℕ}
    (ht : (C.r0 + 3) % N = t) (c : ℝ) {e : ℕ} (he : e < 5) :
    wp C C.r0 * ((C.r0 : ℝ) - c) ^ e + wp C (C.r0 + N) * ((C.r0 : ℝ) + N - c) ^ e +
      wp C (C.r0 + 2 * N) * ((C.r0 : ℝ) + 2 * N - c) ^ e +
      wp C (C.r0 + 3 * N) * ((C.r0 : ℝ) + 3 * N - c) ^ e =
    wq C t * ((t : ℝ) - c) ^ e + wq C (t + N) * ((t : ℝ) + N - c) ^ e +
      wq C (t + 2 * N) * ((t : ℝ) + 2 * N - c) ^ e +
      wq C (t + 3 * N) * ((t : ℝ) + 3 * N - c) ^ e := by
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) C.hr0
  have h := moment_poly_zero (f := fun w => C.p w - C.q w) (fun r hr => by
    simp only [sub_mul, Finset.sum_sub_distrib]
    dsimp only [ResiduePICode.p, ResiduePICode.q]
    linarith [C.moments r hr]) ((Polynomial.X - Polynomial.C c) ^ e) (by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]; omega)
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_mul, Finset.sum_sub_distrib] at h
  have hp : ∑ w : Fin (n + 1), C.p w * ((w.val : ℝ) - c) ^ e =
      ∑ w : Fin (n + 1), (fun w : ℕ => wp C w * ((w : ℝ) - c) ^ e) w.val :=
    Finset.sum_congr rfl fun w _ => by simp only [wp]; rw [dif_pos w.isLt]
  have hq : ∑ w : Fin (n + 1), C.q w * ((w.val : ℝ) - c) ^ e =
      ∑ w : Fin (n + 1), (fun w : ℕ => wq C w * ((w : ℝ) - c) ^ e) w.val :=
    Finset.sum_congr rfl fun w _ => by simp only [wq]; rw [dif_pos w.isLt]
  rw [hp, hq, sum_class (fun w : ℕ => wp C w * ((w : ℝ) - c) ^ e) C.hr0 hn
      fun w hw => wp_supp C w (left_ne_zero_of_mul hw),
    sum_class (fun w : ℕ => wq C w * ((w : ℝ) - c) ^ e) (Nat.mod_lt _ hNpos) hn
      fun w hw => wq_supp C w (left_ne_zero_of_mul hw), ht] at h
  beta_reduce at h
  push_cast at h
  linarith

private lemma total_one (C : ResiduePICode n 5 N 3) (hn : n < 4 * N) :
    wp C C.r0 + wp C (C.r0 + N) + wp C (C.r0 + 2 * N) + wp C (C.r0 + 3 * N) = 1 := by
  rw [← sum_class (wp C) C.hr0 hn (wp_supp C), ← C.norm_x]
  exact Finset.sum_congr rfl fun w _ => by rw [wp, dif_pos w.isLt]; rfl

/-- `⟨1|J₊³|0⟩ = ⟨1|J₊³W|0⟩ = 0` gives `Z₁ = 4 Z₀` and `Z₂ = Z₀`. -/
private lemma rigidity (C : ResiduePICode n 5 N 3) (hn : n ≤ 3 * N + 2) (hN : 3 ≤ N) :
    wp C (C.r0 + N) * wq C (C.r0 + N + 3) * shiftElemSq n (C.r0 + N) 3 =
      4 * (wp C C.r0 * wq C (C.r0 + 3) * shiftElemSq n C.r0 3) ∧
    wp C (C.r0 + 2 * N) * wq C (C.r0 + 2 * N + 3) * shiftElemSq n (C.r0 + 2 * N) 3 =
      wp C C.r0 * wq C (C.r0 + 3) * shiftElemSq n C.r0 3 := by
  have hz (e : ℕ) (he : 3 + e < 5) :
      wz C C.r0 * ((C.r0 : ℕ) : ℂ) ^ e + wz C (C.r0 + N) * ((C.r0 + N : ℕ) : ℂ) ^ e +
        wz C (C.r0 + 2 * N) * ((C.r0 + 2 * N : ℕ) : ℂ) ^ e +
        wz C (C.r0 + 3 * N) * ((C.r0 + 3 * N : ℕ) : ℂ) ^ e = 0 := by
    rw [← sum_class (fun w : ℕ => wz C w * (w : ℂ) ^ e) C.hr0 (by omega)
      fun w hw => wz_supp C w (left_ne_zero_of_mul hw), ← C.shift_xy 3 e (by omega) he]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [wz]
    split_ifs
    · rw [Complex.ofReal_natCast]
    · rw [zero_mul]
  have h3 : wz C (C.r0 + 3 * N) = 0 := by rw [wz, dif_neg (by omega)]
  have h0 := hz 0 (by omega)
  have h1 := hz 1 (by omega)
  simp only [pow_zero, pow_one, mul_one, h3, zero_mul, add_zero] at h0 h1
  push_cast at h1
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h12 : wz C (C.r0 + N) + 2 * wz C (C.r0 + 2 * N) = 0 := by
    refine (mul_eq_zero.mp (?_ : (N : ℂ) * _ = 0)).resolve_left hNc
    linear_combination h1 - (C.r0 : ℂ) * h0
  have e1 : wz C (C.r0 + N) = (-2 : ℝ) * wz C C.r0 := by
    push_cast; linear_combination 2 * h0 - h12
  have e2 : wz C (C.r0 + 2 * N) = wz C C.r0 := by linear_combination h12 - h0
  constructor
  · rw [← wz_norm, ← wz_norm, e1, Complex.normSq_mul, Complex.normSq_ofReal]; norm_num
  · rw [← wz_norm, ← wz_norm, e2]

/-! ### Elimination -/

/-- No residue-class code with period `8` or `10`, shift `3` and distance `5` has
`n ≤ 3N + 2`. -/
theorem no_shift_three_code (hN : N = 8 ∨ N = 10) (hn : n ≤ 3 * N + 2)
    (C : ResiduePICode n 5 N 3) : False := by
  have hN8 : 8 ≤ N := by omega
  have hr := C.hr0
  obtain ⟨hZ1, hZ2⟩ := rigidity C hn (by omega)
  have htot := total_one C (by omega)
  have p0 := wp_nonneg C C.r0
  have p1 := wp_nonneg C (C.r0 + N)
  have p2 := wp_nonneg C (C.r0 + 2 * N)
  have p3 := wp_nonneg C (C.r0 + 3 * N)
  by_cases hwrap : C.r0 + 3 < N
  · -- `S₁ = {r₀ + 3 + kN : k ≤ 2}`
    have hmom (e : ℕ) (he : e < 5) := centered_moment C (by omega) (Nat.mod_eq_of_lt hwrap)
      (C.r0 : ℝ) he
    have q0 := wq_nonneg C (C.r0 + 3)
    have q1 := wq_nonneg C (C.r0 + 3 + N)
    have q2 := wq_nonneg C (C.r0 + 3 + 2 * N)
    have q3 : wq C (C.r0 + 3 + 3 * N) = 0 := wq_zero C (by omega)
    have m0 := hmom 0 (by omega)
    have m1 := hmom 1 (by omega)
    have m2 := hmom 2 (by omega)
    have m3 := hmom 3 (by omega)
    have m4 := hmom 4 (by omega)
    push_cast at m0 m1 m2 m3 m4
    simp only [q3, add_sub_cancel_left, sub_self, add_assoc, pow_zero, mul_one, zero_mul,
      add_zero] at m0 m1 m2 m3 m4
    rw [show C.r0 + N + 3 = C.r0 + 3 + N by ring] at hZ1
    rw [show C.r0 + 2 * N + 3 = C.r0 + 3 + 2 * N by ring] at hZ2
    simp only [add_assoc] at hZ1 hZ2 htot p0 p1 p2 p3 q0 q1 q2
    by_cases h3 : C.r0 + 3 * N ≤ n
    · -- four weights in `S₀`, three in `S₁`: `Z₂ > Z₀`
      have hlin : ∃ c : ℝ, 0 < c ∧ c * wp C C.r0 ≤ wp C (C.r0 + 2 * N) ∧
          wq C (C.r0 + 3) ≤ c * wq C (C.r0 + (3 + 2 * N)) ∧ 0 < wp C (C.r0 + 2 * N) ∧
          0 < wq C (C.r0 + (3 + 2 * N)) := by
        rcases hN with rfl | rfl
        · refine ⟨209 / 65, by norm_num, ?_, ?_, ?_, ?_⟩ <;> norm_num at * <;> linarith
        · refine ⟨299 / 119, by norm_num, ?_, ?_, ?_, ?_⟩ <;> norm_num at * <;> linarith
      obtain ⟨c, hc, hp, hq, hp2, hq2⟩ := hlin
      have hL := shiftElemSq_lt_right (n := n) (u := C.r0) (v := C.r0 + 2 * N) (by omega)
        (by omega) (by omega)
      have hL0 : 0 < shiftElemSq n C.r0 3 := shiftElemSq_pos (by omega)
      have hpq : wp C C.r0 * wq C (C.r0 + 3) ≤
          wp C (C.r0 + 2 * N) * wq C (C.r0 + (3 + 2 * N)) := by
        calc wp C C.r0 * wq C (C.r0 + 3) ≤ wp C C.r0 * (c * wq C (C.r0 + (3 + 2 * N))) :=
              mul_le_mul_of_nonneg_left hq p0
          _ = (c * wp C C.r0) * wq C (C.r0 + (3 + 2 * N)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hp hq2.le
      have h1 := mul_le_mul_of_nonneg_right hpq hL0.le
      have h2 := mul_lt_mul_of_pos_left hL (mul_pos hp2 hq2)
      linarith
    · -- three weights in each class: `Z₁ > 16 Z₀`
      have p3' : wp C (C.r0 + 3 * N) = 0 := wp_zero C (by omega)
      have hlin : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ 16 < a * b ∧ wp C (C.r0 + N) = a * wp C C.r0 ∧
          wq C (C.r0 + (3 + N)) = b * wq C (C.r0 + 3) ∧ 0 < wp C C.r0 ∧ 0 < wq C (C.r0 + 3) ∧
          0 < wq C (C.r0 + (3 + 2 * N)) := by
        rcases hN with rfl | rfl
        · refine ⟨38 / 5, 26 / 11, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩ <;>
            norm_num at * <;> linarith
        · refine ⟨46 / 7, 34 / 13, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩ <;>
            norm_num at * <;> linarith
      obtain ⟨a, b, ha, hb, hab, hp, hq, hp0, hq0, hq2⟩ := hlin
      have hlen : C.r0 + (3 + 2 * N) ≤ n := by
        by_contra h
        rw [wq_zero C (by omega)] at hq2
        exact lt_irrefl 0 hq2
      have hL := shiftElemSq_lt_right (n := n) (u := C.r0) (v := C.r0 + N) (by omega)
        (by omega) (by omega)
      have hL0 : 0 < shiftElemSq n C.r0 3 := shiftElemSq_pos (by omega)
      have hpos := mul_pos hp0 hq0
      rw [hp, hq] at hZ1
      have h1 : 16 * (wp C C.r0 * wq C (C.r0 + 3)) < a * wp C C.r0 * (b * wq C (C.r0 + 3)) := by
        nlinarith
      have h2 := mul_lt_mul'' h1 hL (by positivity) hL0.le
      nlinarith [mul_pos hpos hL0]
  · -- `S₁ = {t + kN}` with `t = r₀ + 3 - N ≤ 2`: `Z₂ < Z₀`
    obtain ⟨t, ht⟩ : ∃ t, C.r0 + 3 = t + N := ⟨C.r0 + 3 - N, by omega⟩
    have hmod : (C.r0 + 3) % N = t := by rw [ht, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hmom (e : ℕ) (he : e < 5) := centered_moment C (by omega) hmod (t : ℝ) he
    have q0 := wq_nonneg C t
    have q1 := wq_nonneg C (t + N)
    have q2 := wq_nonneg C (t + 2 * N)
    have q3 := wq_nonneg C (t + 3 * N)
    have p3' : wp C (C.r0 + 3 * N) = 0 := wp_zero C (by omega)
    have hr0 : (C.r0 : ℝ) = (t : ℝ) + N - 3 := by
      have : (C.r0 : ℝ) + 3 = (t : ℝ) + N := by exact_mod_cast ht
      linarith
    have hc (k : ℝ) : (t : ℝ) + N - 3 + k - t = N - 3 + k := by ring
    have hc0 : (t : ℝ) + N - 3 - t = N - 3 := by ring
    have hd (k : ℝ) : (t : ℝ) + k - t = k := by ring
    have m0 := hmom 0 (by omega)
    have m1 := hmom 1 (by omega)
    have m2 := hmom 2 (by omega)
    have m3 := hmom 3 (by omega)
    have m4 := hmom 4 (by omega)
    simp only [p3', hr0, hc, hc0, hd, sub_self, pow_zero, mul_one, zero_mul, add_zero]
      at m0 m1 m2 m3 m4
    rw [show C.r0 + 2 * N + 3 = t + 3 * N by omega, ht] at hZ2
    have hlin : ∃ c : ℝ, 0 < c ∧ wp C (C.r0 + 2 * N) ≤ c * wp C C.r0 ∧
        c * wq C (t + 3 * N) ≤ wq C (t + N) ∧ 0 < wp C C.r0 ∧ 0 < wq C (t + N) := by
      rcases hN with rfl | rfl
      · refine ⟨209 / 65, by norm_num, ?_, ?_, ?_, ?_⟩ <;> norm_num at * <;> linarith
      · refine ⟨299 / 119, by norm_num, ?_, ?_, ?_, ?_⟩ <;> norm_num at * <;> linarith
    obtain ⟨c, hc', hp, hq, hp0, hq1⟩ := hlin
    have hL0 : 0 < shiftElemSq n C.r0 3 := shiftElemSq_pos (by
      by_contra h
      rw [wq_zero C (by omega)] at hq1
      exact lt_irrefl 0 hq1)
    have hZ0 := mul_pos (mul_pos hp0 hq1) hL0
    by_cases h3 : C.r0 + 2 * N + 3 ≤ n
    · have hL := shiftElemSq_lt_left (n := n) (u := C.r0) (v := C.r0 + 2 * N) (by omega) h3
        (by omega)
      have hL2 : 0 < shiftElemSq n (C.r0 + 2 * N) 3 := shiftElemSq_pos h3
      have hpq : wp C (C.r0 + 2 * N) * wq C (t + 3 * N) ≤ wp C C.r0 * wq C (t + N) := by
        calc wp C (C.r0 + 2 * N) * wq C (t + 3 * N) ≤ c * wp C C.r0 * wq C (t + 3 * N) :=
              mul_le_mul_of_nonneg_right hp q3
          _ = wp C C.r0 * (c * wq C (t + 3 * N)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hq hp0.le
      have h1 := mul_le_mul_of_nonneg_right hpq hL2.le
      have h2 := mul_lt_mul_of_pos_left hL (mul_pos hp0 hq1)
      linarith
    · rw [wq_zero C (by omega : n < t + 3 * N), mul_zero, zero_mul] at hZ2
      linarith

/-- **Theorem 4, Case II-B, `m = 4`:** `n_min^PI(5; 4) = 27`. -/
theorem thm_small_d_d5_m4 : nMinPIPhase 5 4 = 27 := by
  refine nMinPIPhase_eq (fun n h => ?_) exists_code_d5_m4
  by_contra hlt
  obtain ⟨C⟩ := thm_small_d_d5_m4_reduction (by omega) h
  exact no_shift_three_code (Or.inl rfl) (by omega) C

/-- **Theorem 4, Case II-B, `m = 5`:** `n_min^PI(5; 5) = 33`. -/
theorem thm_small_d_d5_m5 : nMinPIPhase 5 5 = 33 := by
  refine nMinPIPhase_eq (fun n h => ?_) exists_code_d5_m5
  by_contra hlt
  obtain ⟨C⟩ := thm_small_d_d5_m5_reduction (by omega) h
  exact no_shift_three_code (Or.inr rfl) (by omega) C

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
