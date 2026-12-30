import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Binomial

/-!
# Closed-form coefficient facts: positivity and consecutive ratios
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Finset

lemma mult_pos {n i : ℕ} (hi : 2 * i ≤ n) : 0 < mult n i := by
  unfold mult
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; simp [ch]
  · rw [if_neg (by omega)]
    have hc := Nat.choose_succ_right_eq n (i - 1)
    rw [show i - 1 + 1 = i by omega] at hc
    have hc' : (n.choose i : ℝ) * (i : ℝ) = (n.choose (i - 1) : ℝ) * ((n - (i - 1) : ℕ) : ℝ) := by
      exact_mod_cast hc
    have hp : (0 : ℝ) < (n.choose (i - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hcast : ((n - (i - 1) : ℕ) : ℝ) ≥ (i : ℝ) + 1 := by
      have : n - (i - 1) ≥ i + 1 := by omega
      exact_mod_cast this
    have hipos : (0 : ℝ) < i := by exact_mod_cast h
    unfold ch
    nlinarith

lemma ee_pos {n w r i : ℕ} (hn : 2 * w ≤ n) (hir : i ≤ r) (hrw : r ≤ w) : 0 < ee n w r i := by
  unfold ee
  rw [if_pos hir]
  have h1 := mult_pos (n := n) (i := i) (by omega)
  have h2 := ch_pos (a := w - i) (b := r - i) (by omega)
  have h3 := ch_pos (a := n - r - i) (b := w - r) (by omega)
  have h4 := ch_pos (a := n) (b := w) (by omega)
  positivity

lemma ee_succ {n w r i : ℕ} (hn : 2 * w ≤ n) (hir : i ≤ r) (hrw : r + 1 ≤ w) :
    ee n w (r + 1) i * (((r + 1 - i : ℕ) : ℝ) * ((n - r - i : ℕ) : ℝ)) =
      ee n w r i * ((w - r : ℕ) : ℝ) ^ 2 := by
  unfold ee
  rw [if_pos (by omega), if_pos hir]
  have hA := Nat.choose_succ_right_eq (w - i) (r - i)
  rw [show w - i - (r - i) = w - r by omega] at hA
  have hA' : (ch (w - i) (r - i + 1)) * ((r - i + 1 : ℕ) : ℝ) =
      ch (w - i) (r - i) * ((w - r : ℕ) : ℝ) := by unfold ch; exact_mod_cast hA
  have hB := Nat.add_one_mul_choose_eq (n - r - i - 1) (w - r - 1)
  rw [show n - r - i - 1 + 1 = n - r - i by omega, show w - r - 1 + 1 = w - r by omega] at hB
  have hB' : ((n - r - i : ℕ) : ℝ) * ch (n - r - i - 1) (w - r - 1) =
      ch (n - r - i) (w - r) * ((w - r : ℕ) : ℝ) := by unfold ch; exact_mod_cast hB
  rw [show r + 1 - i = r - i + 1 by omega, show n - (r + 1) - i = n - r - i - 1 by omega,
    show w - (r + 1) = w - r - 1 by omega]
  linear_combination (mult n i / ch n w * ch (n - r - i - 1) (w - r - 1) *
      ((n - r - i : ℕ) : ℝ)) * hA' +
    (mult n i / ch n w * ch (w - i) (r - i) * ((w - r : ℕ) : ℝ)) * hB'

lemma ee_k0 {n w k : ℕ} (hkw : k ≤ w) (hwn : w ≤ n) : ee n w k 0 = ch w k ^ 2 / ch n k := by
  unfold ee
  rw [if_pos (Nat.zero_le _)]
  have hc := Nat.choose_mul (n := n) (k := w) (s := k) hkw
  have hc' : ch n w * ch w k = ch n k * ch (n - k) (w - k) := by unfold ch; exact_mod_cast hc
  have h1 : ch n w ≠ 0 := (ch_pos hwn).ne'
  have h2 : ch n k ≠ 0 := (ch_pos (hkw.trans hwn)).ne'
  have hm0 : mult n 0 = 1 := by simp [mult, ch]
  rw [hm0]
  simp only [Nat.sub_zero]
  rw [one_mul, div_eq_div_iff h1 h2]
  linear_combination (-ch w k) * hc'

lemma qD_zero (n w s : ℕ) : qD n w 0 s = 1 := by
  simp [qD, ch]

lemma cc_diag {n w j : ℕ} : cc n w j j = ch n w / (mult n j * ch (n - 2 * j) (w - j)) := by
  unfold cc; rw [if_pos le_rfl]; simp [ch]

lemma cc_diag_pos {n w j : ℕ} (hn : 2 * w ≤ n) (hj : j ≤ w) : 0 < cc n w j j := by
  rw [cc_diag]
  have h1 := mult_pos (n := n) (i := j) (by omega)
  have h2 := ch_pos (a := n - 2 * j) (b := w - j) (by omega)
  have h4 := ch_pos (a := n) (b := w) (by omega)
  positivity

lemma cc_succ {n w j r : ℕ} (hn : 2 * w ≤ n) (hrj : r < j) (hjw : j ≤ w) :
    cc n w j r * (((j - r : ℕ) : ℝ) * ((n + 1 - j - r : ℕ) : ℝ)) =
      -(cc n w j (r + 1) * ((w - r : ℕ) : ℝ) ^ 2) := by
  unfold cc
  rw [if_pos hrj.le, if_pos (show r + 1 ≤ j by omega)]
  have hA := Nat.add_one_mul_choose_eq (w - r - 1) (j - r - 1)
  rw [show w - r - 1 + 1 = w - r by omega, show j - r - 1 + 1 = j - r by omega] at hA
  have hA' : ch (w - r) (j - r) = ((w - r : ℕ) : ℝ) * ch (w - r - 1) (j - r - 1) /
      ((j - r : ℕ) : ℝ) := by
    have hjr : ((j - r : ℕ) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < ((j - r : ℕ) : ℝ) := by exact_mod_cast (show 0 < j - r by omega)
      exact this.ne'
    rw [eq_div_iff hjr]; unfold ch; exact_mod_cast hA.symm
  have hB := Nat.add_one_mul_choose_eq (n - j - r) (j - r - 1)
  rw [show n - j - r + 1 = n + 1 - j - r by omega, show j - r - 1 + 1 = j - r by omega] at hB
  have hB' : ch (n + 1 - j - r) (j - r) = ((n + 1 - j - r : ℕ) : ℝ) *
      ch (n - j - r) (j - r - 1) / ((j - r : ℕ) : ℝ) := by
    have hjr : ((j - r : ℕ) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < ((j - r : ℕ) : ℝ) := by exact_mod_cast (show 0 < j - r by omega)
      exact this.ne'
    rw [eq_div_iff hjr]; unfold ch; exact_mod_cast hB.symm
  rw [show w - (r + 1) = w - r - 1 by omega, show j - (r + 1) = j - r - 1 by omega,
    show n + 1 - j - (r + 1) = n - j - r by omega, hA', hB']
  have hs : (-1 : ℝ) ^ (j - r) = -(-1 : ℝ) ^ (j - r - 1) := by
    obtain ⟨d, hd⟩ : ∃ d, j - r = d + 1 := ⟨j - r - 1, by omega⟩
    rw [hd, show d + 1 - 1 = d by omega, pow_succ]; ring
  rw [hs]
  have hjr : (0 : ℝ) < ((j - r : ℕ) : ℝ) := by exact_mod_cast (show 0 < j - r by omega)
  have hN : (0 : ℝ) < ((n + 1 - j - r : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 1 - j - r by omega)
  have hC : 0 < ch (n - j - r) (j - r - 1) := ch_pos (by omega)
  have hm := mult_pos (n := n) (i := j) (by omega)
  have hC2 := ch_pos (a := n - 2 * j) (b := w - j) (by omega)
  field_simp
  try ring

end InfoTheory.PaperProofs.JohnsonLpTransition
