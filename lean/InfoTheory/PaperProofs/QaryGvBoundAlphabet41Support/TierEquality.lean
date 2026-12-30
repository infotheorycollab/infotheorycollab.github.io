import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

private theorem entropyTangent {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) :
    0 ≤ (x * Real.log (1 / s) + s - x) - x * Real.log (1 / x) ∧
    ((x * Real.log (1 / s) + s - x) - x * Real.log (1 / x) = 0 ↔ x = s) := by
  rcases eq_or_lt_of_le hx with h | hx
  · subst x
    simp [hs.ne', hs.ne, hs.le]
  by_cases h : x = s
  · subst x
    simp
  have hrat : s / x ≠ 1 := by
    intro hr
    apply h
    exact (by simpa using (div_eq_iff hx.ne').mp hr : s = x).symm
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hs hx) hrat
  have hmul := mul_lt_mul_of_pos_left hlog hx
  have hl : x * (s / x - 1) = s - x := by field_simp
  have hr : Real.log (s / x) = Real.log (1 / x) - Real.log (1 / s) := by
    rw [Real.log_div hs.ne' hx.ne', Real.log_div one_ne_zero hx.ne',
      Real.log_div one_ne_zero hs.ne']
    ring
  rw [hl, hr, mul_sub] at hmul
  have hgap : 0 < (x * Real.log (1 / s) + s - x) - x * Real.log (1 / x) := by
    linarith
  exact ⟨hgap.le, iff_of_false hgap.ne' h⟩

/-- For positive total mass, attaining the tier entropy ceiling requires all
available leaves and a common mass on every leaf, including across letters. -/
theorem tierEntropy_eq_ceiling_iff {ι X : Type*} [Fintype ι] (tier : ι → Finset X)
    (p : ι → X → ℝ) (hp : ∀ a, ∀ x ∈ tier a, 0 ≤ p a x)
    (M : ℕ) (hM : (∑ a, (tier a).card) ≤ M)
    (hT : 0 < (∑ a, ∑ x ∈ tier a, p a x)) :
    let T := ∑ a, ∑ x ∈ tier a, p a x
    (∑ a, ∑ x ∈ tier a, p a x * Real.log (1 / p a x)) = T * Real.log (M / T) ↔
      (∑ a, (tier a).card) = M ∧ ∀ a x, x ∈ tier a → p a x = T / M := by
  classical
  dsimp only
  let T := ∑ a, ∑ x ∈ tier a, p a x
  let N : ℕ := ∑ a, (tier a).card
  change 0 < T at hT
  change N ≤ M at hM
  have hN : N ≠ 0 := by
    intro h
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun a (_ : a ∈ Finset.univ) =>
      Nat.zero_le (tier a).card)).mp h
    have hzero : T = 0 := by
      unfold T
      apply Finset.sum_eq_zero
      intro a ha
      rw [Finset.card_eq_zero.mp (he a ha), Finset.sum_empty]
    exact hT.ne' hzero
  have hMp : 0 < (M : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero hN).trans_le hM
  let s : ℝ := T / M
  have hs : 0 < s := div_pos hT hMp
  let gap (a : ι) (x : X) :=
    (p a x * Real.log (1 / s) + s - p a x) - p a x * Real.log (1 / p a x)
  have hgs (a : ι) (x : X) (hx : x ∈ tier a) : 0 ≤ gap a x :=
    (entropyTangent (hp a x hx) hs).1
  have hg : 0 ≤ ∑ a, ∑ x ∈ tier a, gap a x :=
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (hgs a))
  have hcount : 0 ≤ ((M : ℝ) - N) * s :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hM)) hs.le
  have hunits : (M : ℝ) * s = T := by
    dsimp [s]
    field_simp
  have hlog : 1 / s = M / T := by
    rw [one_div]
    exact inv_div T M
  have hsumLog : (∑ a, ∑ x ∈ tier a, p a x * Real.log (1 / s)) =
      T * Real.log (1 / s) := by
    dsimp only [T]
    simp_rw [Finset.sum_mul]
  have hsumConst : (∑ a, ∑ _x ∈ tier a, s) = (N : ℝ) * s := by
    dsimp only [N]
    simp_rw [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_mul, Nat.cast_sum]
  have hidentity : T * Real.log (M / T) -
      (∑ a, ∑ x ∈ tier a, p a x * Real.log (1 / p a x)) =
      ((M : ℝ) - N) * s + ∑ a, ∑ x ∈ tier a, gap a x := by
    rw [← hlog]
    dsimp only [gap]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsumLog, hsumConst]
    change T * Real.log (1 / s) - _ = ((M : ℝ) - N) * s + (T * Real.log (1 / s) + (N : ℝ) * s - T - _)
    rw [sub_mul, hunits]
    ring
  constructor
  · intro he
    have hzero : ((M : ℝ) - N) * s + ∑ a, ∑ x ∈ tier a, gap a x = 0 := by
      rw [← hidentity, he, sub_self]
    have hcountzero : ((M : ℝ) - N) * s = 0 := by linarith
    have hgapzero : ∑ a, ∑ x ∈ tier a, gap a x = 0 := by linarith
    have heq : (M : ℝ) = N :=
      sub_eq_zero.mp ((mul_eq_zero.mp hcountzero).resolve_right hs.ne')
    refine ⟨(by exact_mod_cast heq.symm), fun a x hx => ?_⟩
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun a (_ : a ∈ Finset.univ) =>
      Finset.sum_nonneg (hgs a))).mp hgapzero a (Finset.mem_univ a)
    exact (entropyTangent (hp a x hx) hs).2.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (hgs a)).mp ha x hx)
  · rintro ⟨hN_eq, hall⟩
    have heq : (N : ℝ) = M := by exact_mod_cast hN_eq
    have hzero : (∑ a, ∑ x ∈ tier a, gap a x) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro x hx
      exact (entropyTangent (hp a x hx) hs).2.mpr (hall a x hx)
    have hdiff := hidentity
    rw [heq, sub_self, zero_mul, zero_add, hzero] at hdiff
    exact (sub_eq_zero.mp hdiff).symm

/-- If the total mass in a tier vanishes, all three expressions in the
log-sum comparison are zero. -/
theorem tierEntropy_zero {ι X : Type*} [Fintype ι] (tier : ι → Finset X)
    (p : ι → X → ℝ) (hp : ∀ a, ∀ x ∈ tier a, 0 ≤ p a x) (M : ℕ)
    (hT : ∑ a, ∑ x ∈ tier a, p a x = 0) :
    let t (a : ι) := ∑ x ∈ tier a, p a x
    let T := ∑ a, t a
    (∑ a, ∑ x ∈ tier a, p a x * Real.log (1 / p a x)) = 0 ∧
      (∑ a, t a * Real.log ((tier a).card / t a)) = 0 ∧
        T * Real.log (M / T) = 0 := by
  dsimp only
  have hmass : ∀ a, (∑ x ∈ tier a, p a x) = 0 := fun a =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun b (_ : b ∈ Finset.univ) =>
      Finset.sum_nonneg (hp b))).mp hT a (Finset.mem_univ a)
  have hleaf (a : ι) (x : X) (hx : x ∈ tier a) : p a x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (hp a)).mp (hmass a) x hx
  refine ⟨Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun x hx => ?_, ?_, ?_⟩
  · rw [hleaf a x hx, zero_mul]
  · exact Finset.sum_eq_zero fun a _ => by rw [hmass a, zero_mul]
  · rw [hT, zero_mul]

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
