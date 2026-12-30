import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Concavity of the carry-length interpolation and its perspective
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

private noncomputable def carryLengthLine (g : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  g n + (x - (n : ℝ)) * (g (n + 1) - g n)

/-- Linear interpolation of a sequence at the nonnegative integer lengths. -/
noncomputable def carryLengthInterpolate (g : ℕ → ℝ) (x : ℝ) : ℝ :=
  carryLengthLine g ⌊x⌋₊ x

@[simp] theorem carryLengthInterpolate_natCast (g : ℕ → ℝ) (n : ℕ) :
    carryLengthInterpolate g (n : ℝ) = g n := by
  simp [carryLengthInterpolate, carryLengthLine]

private theorem carryLength_sum_slopes (g : ℕ → ℝ) (n j : ℕ) :
    (∑ i ∈ Finset.range j, (g (n + i + 1) - g (n + i))) = g (n + j) - g n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    change g (n + j) - g n + (g (n + j + 1) - g (n + j)) = g (n + j + 1) - g n
    ring

private theorem carryLength_le_line_at_nat (g : ℕ → ℝ)
    (h : Antitone (fun n => g (n + 1) - g n)) (n j : ℕ) :
    g j ≤ carryLengthLine g n (j : ℝ) := by
  unfold carryLengthLine
  rcases le_total n j with hnj | hjn
  · have hs : (∑ i ∈ Finset.range (j - n), (g (n + i + 1) - g (n + i))) ≤
        ∑ _ ∈ Finset.range (j - n), (g (n + 1) - g n) :=
      Finset.sum_le_sum fun i _ => h (Nat.le_add_right n i)
    rw [carryLength_sum_slopes, Nat.add_sub_of_le hnj, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_sub hnj] at hs
    linarith only [hs]
  · have hs : (∑ _ ∈ Finset.range (n - j), (g (n + 1) - g n)) ≤
        ∑ i ∈ Finset.range (n - j), (g (j + i + 1) - g (j + i)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply h
      have := Finset.mem_range.mp hi
      omega
    rw [carryLength_sum_slopes, Nat.add_sub_of_le hjn, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_sub hjn] at hs
    linarith only [hs]

private theorem carryLengthInterpolate_le_line (g : ℕ → ℝ)
    (h : Antitone (fun n => g (n + 1) - g n)) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    carryLengthInterpolate g x ≤ carryLengthLine g n x := by
  let j := ⌊x⌋₊
  let w := x - (j : ℝ)
  have hw₀ : 0 ≤ w := sub_nonneg.mpr (Nat.floor_le hx)
  have hw₁ : 0 ≤ 1 - w := by
    dsimp [w, j]
    linarith only [Nat.lt_floor_add_one x]
  calc
    carryLengthInterpolate g x = (1 - w) * g j + w * g (j + 1) := by
      change g j + (x - (j : ℝ)) * (g (j + 1) - g j) = _
      dsimp [w]
      ring
    _ ≤ (1 - w) * carryLengthLine g n (j : ℝ) + w * carryLengthLine g n (↑(j + 1) : ℝ) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (carryLength_le_line_at_nat g h n j) hw₁)
        (mul_le_mul_of_nonneg_left (carryLength_le_line_at_nat g h n (j + 1)) hw₀)
    _ = carryLengthLine g n x := by
      dsimp [carryLengthLine, w]
      push_cast
      ring

/-- Concavity of the linear interpolation of a discretely concave sequence. -/
theorem carryLengthInterpolate_concave (g : ℕ → ℝ)
    (h : ∀ n, g (n + 2) + g n ≤ 2 * g (n + 1)) :
    ConcaveOn ℝ (Set.Ici 0) (carryLengthInterpolate g) := by
  have ha : Antitone (fun n => g (n + 1) - g n) := by
    apply antitone_nat_of_succ_le
    intro n
    linarith only [h n]
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b hax hby hab
  simp only [smul_eq_mul]
  let z := a * x + b * y
  let n := ⌊z⌋₊
  calc
    a * carryLengthInterpolate g x + b * carryLengthInterpolate g y ≤
        a * carryLengthLine g n x + b * carryLengthLine g n y :=
      add_le_add (mul_le_mul_of_nonneg_left (carryLengthInterpolate_le_line g ha hx n) hax)
        (mul_le_mul_of_nonneg_left (carryLengthInterpolate_le_line g ha hy n) hby)
    _ = carryLengthLine g n z := by
      have he : (a + b) * (g n - ↑n * (g (n + 1) - g n)) =
          g n - ↑n * (g (n + 1) - g n) := by rw [hab, one_mul]
      dsimp only [carryLengthLine, z]
      linear_combination he
    _ = carryLengthInterpolate g z := rfl

/-- The carry-jitter candidate maximum, as the perspective of the interpolation. -/
noncomputable def carryLengthPerspective (g : ℕ → ℝ) (t : ℝ) : ℝ :=
  t * carryLengthInterpolate g (1 / t)

/-- The perspective preserves concavity on the positive shift distances. -/
theorem carryLengthPerspective_concave (g : ℕ → ℝ)
    (h : ∀ n, g (n + 2) + g n ≤ 2 * g (n + 1)) :
    ConcaveOn ℝ (Set.Ioi 0) (carryLengthPerspective g) := by
  have hg := carryLengthInterpolate_concave g h
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 < x at hx
  change 0 < y at hy
  simp only [smul_eq_mul]
  let z := a * x + b * y
  have hz : 0 < z := by
    change 0 < a * x + b * y
    rcases ha.eq_or_lt with ha₀ | ha₁
    · have hb₁ : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos hb₁ hy)
    · exact add_pos_of_pos_of_nonneg (mul_pos ha₁ hx) (mul_nonneg hb hy.le)
  let u := a * x / z
  let v := b * y / z
  have hu : 0 ≤ u := div_nonneg (mul_nonneg ha hx.le) hz.le
  have hv : 0 ≤ v := div_nonneg (mul_nonneg hb hy.le) hz.le
  have huv : u + v = 1 := by
    change a * x / z + b * y / z = 1
    rw [← add_div]
    exact div_self hz.ne'
  have hu_arg : u * (1 / x) = a / z := by
    dsimp only [u]
    field_simp [hx.ne', hz.ne'] <;> ring
  have hv_arg : v * (1 / y) = b / z := by
    dsimp only [v]
    field_simp [hy.ne', hz.ne'] <;> ring
  have harg : u * (1 / x) + v * (1 / y) = 1 / z := by
    rw [hu_arg, hv_arg, ← add_div, hab]
  have hi := hg.2 (show 1 / x ∈ Set.Ici (0 : ℝ) from (one_div_pos.mpr hx).le)
    (show 1 / y ∈ Set.Ici (0 : ℝ) from (one_div_pos.mpr hy).le) hu hv huv
  simp only [smul_eq_mul, harg] at hi
  have hzu : z * u = a * x := mul_div_cancel₀ (a * x) hz.ne'
  have hzv : z * v = b * y := mul_div_cancel₀ (b * y) hz.ne'
  calc
    a * carryLengthPerspective g x + b * carryLengthPerspective g y =
        z * (u * carryLengthInterpolate g (1 / x) + v * carryLengthInterpolate g (1 / y)) := by
      unfold carryLengthPerspective
      rw [mul_add, ← mul_assoc z u, ← mul_assoc z v, hzu, hzv, mul_assoc a x, mul_assoc b y]
    _ ≤ z * carryLengthInterpolate g (1 / z) := mul_le_mul_of_nonneg_left hi hz.le
    _ = carryLengthPerspective g z := rfl

/-- Saturation of the integer sequence gives saturation of the real interpolation. -/
theorem carryLengthInterpolate_eq_of_constant_tail (g : ℕ → ℝ) {m : ℕ} {c x : ℝ}
    (h : ∀ n, m ≤ n → g n = c) (hx : (m : ℝ) ≤ x) :
    carryLengthInterpolate g x = c := by
  have hfloor : m ≤ ⌊x⌋₊ := by
    simpa only [Nat.floor_natCast] using Nat.floor_mono hx
  change g ⌊x⌋₊ + (x - (⌊x⌋₊ : ℝ)) * (g (⌊x⌋₊ + 1) - g ⌊x⌋₊) = c
  rw [h _ hfloor, h _ (by omega), sub_self, mul_zero, add_zero]

private theorem carryLengthInterpolate_eq_line_on_segment (g : ℕ → ℝ) {n : ℕ} {x : ℝ}
    (hx₀ : (n : ℝ) ≤ x) (hx₁ : x ≤ (n : ℝ) + 1) :
    carryLengthInterpolate g x = carryLengthLine g n x := by
  rcases eq_or_lt_of_le hx₁ with he | hlt
  · have he' : x = ((n + 1 : ℕ) : ℝ) := by simpa only [Nat.cast_add, Nat.cast_one] using he
    rw [he', carryLengthInterpolate_natCast]
    unfold carryLengthLine
    push_cast
    ring
  · have hx : 0 ≤ x := le_trans (Nat.cast_nonneg n) hx₀
    rw [carryLengthInterpolate, (Nat.floor_eq_iff hx).mpr ⟨hx₀, hlt⟩]

/-- The perspective is affine between adjacent reciprocal lengths, with the
values at the two endpoints giving the uniform-interval mixture weights. -/
theorem carryLengthPerspective_on_reciprocal_segment (g : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht₀ : 1 / ((n : ℝ) + 1) ≤ t) (ht₁ : t ≤ 1 / (n : ℝ)) :
    carryLengthPerspective g t =
      (((n : ℝ) + 1) * t - 1) * g n + (1 - (n : ℝ) * t) * g (n + 1) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn₁ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ht : 0 < t := (one_div_pos.mpr hn₁).trans_le ht₀
  have hleft : (n : ℝ) ≤ 1 / t :=
    (le_div_iff₀ ht).mpr (by simpa [mul_comm] using (le_div_iff₀ hn').mp ht₁)
  have hright : 1 / t ≤ (n : ℝ) + 1 :=
    (div_le_iff₀ ht).mpr (by simpa [mul_comm] using (div_le_iff₀ hn₁).mp ht₀)
  unfold carryLengthPerspective
  rw [carryLengthInterpolate_eq_line_on_segment g hleft hright]
  unfold carryLengthLine
  field_simp [ht.ne']
  ring

run_cmd do
  for result in #[``carryLengthInterpolate, ``carryLengthInterpolate_natCast,
      ``carryLengthInterpolate_concave, ``carryLengthPerspective, ``carryLengthPerspective_concave,
      ``carryLengthInterpolate_eq_of_constant_tail, ``carryLengthPerspective_on_reciprocal_segment] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
