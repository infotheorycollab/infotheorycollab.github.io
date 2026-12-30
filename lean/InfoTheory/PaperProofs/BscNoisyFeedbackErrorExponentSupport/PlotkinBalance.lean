import Mathlib.Tactic

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

/-- The two parts of a balanced partition maximize the cross count. -/
theorem binary_partition_balanced (M k : ℕ) (hk : k ≤ M) :
    k * (M-k) ≤ (M/2) * (M-M/2) := by
  have hd : M/2 ≤ M := by omega
  have h : (k : ℤ) * (M-k) ≤ (↑(M/2 : ℕ) : ℤ) * (M-↑(M/2 : ℕ)) := by
    let d : ℤ := ↑(M/2 : ℕ)
    change (k : ℤ) * (M-k) ≤ d * (M-d)
    rcases le_or_gt (k : ℤ) d with hl|hr
    · have ha : 0 ≤ (M : ℤ)-d-k := by dsimp [d] at *; omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) ha]
    · have ha : 0 ≤ d+k-(M : ℤ) := by dsimp [d] at *; omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) ha]
  rw [← Int.ofNat_sub hk, ← Int.ofNat_sub hd] at h
  exact_mod_cast h

/-- Round signs one at a time, retaining an arbitrary offset for the
unrounded coordinates. The objective is affine in the last sign. -/
theorem round_signs {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i, -1 ≤ x i ∧ x i ≤ 1) (b : ℝ) :
    ∃ k : ℕ, k ≤ s.card ∧
      (∑ i ∈ s, x i ^ 2) - ((∑ i ∈ s, x i) + b)^2 ≤
      s.card - (2 * (k : ℝ) - s.card + b)^2 := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    rcases le_total 0 ((∑ i ∈ s, x i) + b) with hp | hn
    · obtain ⟨k,hk,h⟩ := ih (b-1)
      refine ⟨k,by omega,?_⟩
      push_cast
      nlinarith [mul_nonneg hp (show 0 ≤ x a + 1 by linarith [(hx a).1])]
    · obtain ⟨k,hk,h⟩ := ih (b+1)
      refine ⟨k+1,by omega,?_⟩
      push_cast
      nlinarith [mul_nonneg (neg_nonneg.mpr hn) (sub_nonneg.mpr (hx a).2)]

/-- Sharp sum of disagreement probabilities over the ordered distinct pairs. -/
theorem plotkin_disagreement_sum {M : ℕ} (x : Fin M → ℝ)
    (hx : ∀ i, -1 ≤ x i ∧ x i ≤ 1) :
    (∑ i, ∑ j, if i = j then (0 : ℝ) else (1-x i*x j)/2) ≤
      2 * (↑(M/2 : ℕ) : ℝ) * ↑(M-M/2 : ℕ) := by
  obtain ⟨k,hk,h⟩ := round_signs Finset.univ x hx 0
  simp only [Finset.card_univ, Fintype.card_fin, add_zero] at hk h
  have hb := binary_partition_balanced M k hk
  have hc : (k : ℝ) * ↑(M-k : ℕ) ≤ (↑(M/2 : ℕ) : ℝ) * ↑(M-M/2 : ℕ) := by
    exact_mod_cast hb
  rw [Nat.cast_sub hk, Nat.cast_sub (show M/2 ≤ M by omega)] at hc
  rw [Nat.cast_sub (show M/2 ≤ M by omega)]
  have row (i : Fin M) :
      (∑ j, if i = j then (0 : ℝ) else (1-x i*x j)/2) =
      ((M : ℝ) - x i * (∑ j, x j) - (1 - x i ^ 2))/2 := by
    simp_rw [show ∀ j, (if i = j then (0 : ℝ) else (1-x i*x j)/2) =
      (1-x i*x j)/2 - (if i = j then (1-x i^2)/2 else 0) from by
        intro j; by_cases hij : i = j <;> simp [hij, pow_two]]
    simp [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  simp_rw [row]
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [h,hc]

open Lean Elab Command in
run_cmd do
  for result in #[``binary_partition_balanced, ``round_signs, ``plotkin_disagreement_sum] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

/-- Ordered messages drawn independently from an arbitrary prior have
off-diagonal mass one minus its collision probability. -/
theorem prior_distinct_mass {M : ℕ} (π : Fin M → ℝ) (hp : ∑ i, π i = 1) :
    (∑ i, ∑ j, if i = j then (0 : ℝ) else π i * π j) =
      1 - ∑ i, π i ^ 2 := by
  have h (i j : Fin M) : (if i = j then (0 : ℝ) else π i * π j) =
      π i * π j - if i = j then π i ^ 2 else 0 := by
    by_cases e : i = j <;> simp [e, pow_two]
  simp_rw [h]
  simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hp]

/-- The two distinct messages are sampled by conditioning an independent
pair. Their independent binary input laws may depend on the message. -/
theorem prior_disagreement {M : ℕ} (π x : Fin M → ℝ)
    (hp : ∑ i, π i = 1) (hs : ∑ i, π i ^ 2 < 1)
    (hx : ∀ i, -1 ≤ x i ∧ x i ≤ 1) :
    (∑ i, ∑ j, if i = j then (0 : ℝ) else
      π i * π j * ((1 - x i * x j)/2)) / (1 - ∑ i, π i ^ 2) ≤
      1 / (2 * (1 - ∑ i, π i ^ 2)) := by
  have hd : 0 < 1 - ∑ i, π i ^ 2 := sub_pos.mpr hs
  rw [← div_div]
  apply (div_le_div_iff_of_pos_right hd).mpr
  calc
    _ ≤ ∑ i, ∑ j, (π i * π j - π i * x i * (π j * x j))/2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with e
      · subst j
        have hi := mul_nonneg (sq_nonneg (π i))
          (mul_nonneg (sub_nonneg.mpr (hx i).2) (show 0 ≤ 1 + x i by linarith [(hx i).1]))
        nlinarith only [hi]
      · exact le_of_eq (by ring)
    _ = (1 - (∑ i, π i * x i)^2)/2 := by
      simp only [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hp, pow_two, one_mul]
    _ ≤ _ := by linarith [sq_nonneg (∑ i, π i * x i)]

open Lean Elab Command in
run_cmd do
  for result in #[``prior_distinct_mass, ``prior_disagreement] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
