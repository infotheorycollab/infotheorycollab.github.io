module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
noncomputable section
open Real Finset

def corr (a : ℕ → ℝ) (M m : ℕ) := ∑ j ∈ range (M+1-m), a j * a (j+m)

def harmonic (a : ℕ → ℝ) (M : ℕ) (θ : ℝ) :=
  ∑ r ∈ range M, corr a M (r+1) * cos (((r:ℝ)+1)*θ)

lemma harmonic_step (a : ℕ → ℝ) (M : ℕ) (θ : ℝ) :
    harmonic a (M+1) θ = harmonic (fun j => a (j+1)) M θ +
    a 0 * ∑ r ∈ range (M+1), a (r+1) * cos (((r:ℝ)+1)*θ) := by
  let b := fun j => a (j+1)
  have he : harmonic b M θ =
      ∑ r ∈ range (M+1), corr b M (r+1) * cos (((r:ℝ)+1)*θ) := by
    rw [sum_range_succ]
    simp [harmonic, corr]
  change _ = harmonic b M θ + _
  rw [he, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  have hr' := mem_range.mp hr
  unfold corr
  rw [show M+1+1-(r+1) = M+1-(r+1)+1 by omega, sum_range_succ']
  simp only [b, zero_add, show ∀ j, j + 1 + (r+1) = j + (r+1) + 1 by intros; omega]
  ring

lemma harmonic_square (a : ℕ → ℝ) (M : ℕ) (θ : ℝ) :
    (∑ j ∈ range (M+1), a j ^ 2) + 2 * harmonic a M θ =
    (∑ j ∈ range (M+1), a j * cos (j * θ)) ^ 2 +
    (∑ j ∈ range (M+1), a j * sin (j * θ)) ^ 2 := by
  induction M generalizing a with
  | zero => simp [harmonic]
  | succ M ih =>
    let b := fun j => a (j+1)
    let u := ∑ j ∈ range (M+1), b j * cos (j * θ)
    let v := ∑ j ∈ range (M+1), b j * sin (j * θ)
    have hc : ∑ j ∈ range (M+1), a (j+1) * cos (((j:ℝ)+1)*θ) =
        u * cos θ - v * sin θ := by
      dsimp [u, v, b]
      rw [sum_mul, sum_mul, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      rw [add_mul, one_mul, cos_add]
      ring
    have hs : ∑ j ∈ range (M+1), a (j+1) * sin (((j:ℝ)+1)*θ) =
        v * cos θ + u * sin θ := by
      dsimp [u, v, b]
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [add_mul, one_mul, sin_add]
      ring
    rw [harmonic_step, sum_range_succ' (fun j => a j ^ 2),
      sum_range_succ' (fun j => a j * cos (j * θ)),
      sum_range_succ' (fun j => a j * sin (j * θ))]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, cos_zero, sin_zero, mul_one,
      mul_zero, add_zero, hc, hs]
    have hi : (∑ j ∈ range (M+1), b j ^ 2) + 2 * harmonic b M θ = u^2 + v^2 := ih b
    change ((∑ j ∈ range (M+1), b j ^ 2) + _) + 2 * (harmonic b M θ + _) = _
    linear_combination hi - (u^2 + v^2) * sin_sq_add_cos_sq θ

def angle (M : ℕ) : ℝ := π / (M + 2 : ℝ)
def weight (M j : ℕ) := √(2 / ((M : ℝ)+2)) * sin (((j:ℝ)+1) * angle M)

lemma angle_spec (M : ℕ) : 0 < angle M ∧ ((M:ℝ)+2) * angle M = π := by
  unfold angle
  exact ⟨by positivity, by field_simp⟩

lemma weight_pos {M j : ℕ} (hj : j ≤ M) : 0 < weight M j := by
  obtain ⟨h,h'⟩ := angle_spec M
  apply mul_pos (by positivity)
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  exact (mul_lt_mul_of_pos_right (by have : (j:ℝ) ≤ M := (by exact_mod_cast hj); linarith) h).trans_eq h'

lemma trig_sum (x t : ℝ) (n : ℕ) :
    2 * sin x * (∑ j ∈ range n, cos (2 * j * x + t)) =
      sin (2 * n * x + t - x) - sin (t-x) := by
  rw [mul_sum]
  let f (j : ℕ) := sin (2 * j * x + t - x)
  have h (j : ℕ) : 2 * sin x * cos (2 * j * x + t) = f (j+1) - f j := by
    rw [two_mul_sin_mul_cos]
    dsimp [f]
    push_cast
    rw [show x - (2 * j * x + t) = -(2 * j * x + t - x) by ring, sin_neg,
        show 2 * (j+1:ℝ) * x + t - x = x + (2 * j * x + t) by ring]
    ring
  simp_rw [h]
  rw [sum_range_sub]
  simp [f]

lemma angle_sin_pos (M : ℕ) : 0 < sin (angle M) := by
  obtain ⟨h,h'⟩ := angle_spec M
  apply sin_pos_of_pos_of_lt_pi h
  nlinarith [Nat.cast_nonneg (α := ℝ) M]

lemma weight_normal (M : ℕ) : ∑ j ∈ range (M+1), weight M j ^ 2 = 1 := by
  let x := angle M
  have hx : ((M:ℝ)+2)*x = π := (angle_spec M).2
  have ht := trig_sum x (2*x) (M+1)
  push_cast at ht
  rw [show 2 * ((M:ℝ)+1) * x + 2*x - x = 2*π - x by linarith,
    show 2*x-x=x by ring, sin_sub, sin_two_pi, cos_two_pi] at ht
  have hs : ∑ j ∈ range (M+1), cos (2*j*x+2*x) = -1 := by
    apply mul_left_cancel₀ (show 2 * sin x ≠ 0 from (mul_pos (by norm_num) (angle_sin_pos M)).ne')
    linarith
  have hw (j : ℕ) : weight M j ^ 2 = (1 - cos (2*j*x + 2*x)) / ((M:ℝ)+2) := by
    rw [weight, mul_pow, Real.sq_sqrt (by positivity),
      show 2*j*x+2*x = 2*(((j:ℝ)+1)*angle M) by dsimp [x]; ring, cos_two_mul_eq_one_sub]
    ring
  simp_rw [hw]
  rw [← sum_div, sum_sub_distrib, hs]
  simp
  field_simp
  ring

lemma corr_first (M : ℕ) : corr (weight M) M 1 = cos (angle M) := by
  let x := angle M
  have hx : ((M:ℝ)+2)*x = π := (angle_spec M).2
  have ht := trig_sum x (3*x) M
  rw [show 2 * (M:ℝ) * x + 3*x - x = 2*π - 2*x by linarith,
    show 3*x-x=2*x by ring, sin_sub, sin_two_pi, cos_two_pi, sin_two_mul] at ht
  have hs : ∑ j ∈ range M, cos (2*j*x+3*x) = -2*cos x := by
    apply mul_left_cancel₀ (show 2 * sin x ≠ 0 from (mul_pos (by norm_num) (angle_sin_pos M)).ne')
    linarith
  have hw (j : ℕ) : weight M j * weight M (j+1) =
      (cos x - cos (2*j*x+3*x)) / ((M:ℝ)+2) := by
    have h := two_mul_sin_mul_sin ((((j:ℝ)+1)+1)*x) (((j:ℝ)+1)*x)
    rw [show ((j+1:ℝ)+1)*x - (j+1:ℝ)*x = x by ring,
      show ((j+1:ℝ)+1)*x + (j+1:ℝ)*x = 2*j*x+3*x by ring] at h
    rw [weight,weight]
    push_cast
    rw [← h, mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity)]
    dsimp [x]
    ring
  unfold corr
  simp_rw [hw]
  rw [Nat.add_sub_cancel, ← sum_div, sum_sub_distrib, hs, sum_const, card_range, nsmul_eq_mul]
  change _ = cos x
  field_simp
  ring

lemma corr_last (M : ℕ) :
    corr (weight M) M M = 2 / ((M:ℝ)+2) * sin (angle M) ^ 2 := by
  have hx := (angle_spec M).2
  have h : ((M:ℝ)+1)*angle M = π-angle M := by linarith
  rw [corr, show M+1-M = 1 by omega, sum_range_one, zero_add, weight, weight,
    h, sin_pi_sub, Nat.cast_zero, zero_add, one_mul, ← sq, mul_pow, Real.sq_sqrt (by positivity)]

lemma corr_bound (M m : ℕ) (hm : m ≤ M) : 0 < corr (weight M) M m ∧ corr (weight M) M m ≤ 1 := by
  let a := weight M
  let n := M+1-m
  constructor
  · apply sum_pos
    · intro j hj
      have := mem_range.mp hj
      exact mul_pos (weight_pos (by omega)) (weight_pos (by omega))
    · exact ⟨0, mem_range.mpr (by omega)⟩
  have hs : ∑ j ∈ range n, a j ^ 2 ≤ 1 := by
    rw [← weight_normal M]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) (by intros; positivity)
  have hs' : ∑ j ∈ range n, a (j+m) ^ 2 ≤ 1 := by
    have he : ∑ j ∈ range m, a j ^ 2 + ∑ j ∈ range n, a (m+j) ^ 2 = 1 := by
      rw [← sum_range_add (fun j => a j ^ 2), show m+n=M+1 by unfold n; omega]
      exact weight_normal M
    simp_rw [Nat.add_comm _ m]
    have hn : 0 ≤ ∑ j ∈ range m, a j ^ 2 := by positivity
    linarith
  have h := (sum_mul_sq_le_sq_mul_sq (range n) a (fun j => a (j+m))).trans
    (mul_le_mul hs hs' (by positivity) (by norm_num))
  exact le_of_sq_le_sq (h.trans_eq (by norm_num)) (by norm_num)

/-- Lemma 4. Lags 1 through M are indexed by r = 0,...,M-1 in harmonic. -/
theorem fejer (M : ℕ) :
    (∑ j ∈ range (M+1), weight M j ^ 2) = 1 ∧
    (∀ m ≤ M, 0 < corr (weight M) M m ∧ corr (weight M) M m ≤ 1) ∧
    (∀ θ, 0 ≤ 1 + 2 * harmonic (weight M) M θ) ∧
    corr (weight M) M 1 = cos (angle M) ∧
    corr (weight M) M M = 2 / ((M:ℝ)+2) * sin (angle M) ^ 2 := by
  refine ⟨weight_normal M, corr_bound M, fun θ => ?_, corr_first M, corr_last M⟩
  have h := harmonic_square (weight M) M θ
  rw [weight_normal] at h
  rw [h]
  positivity

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
