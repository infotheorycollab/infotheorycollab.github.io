import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Multiplicative log-growth and its finite expected rescaled loss. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Sum of inverse prefix products before each actual update. -/
noncomputable def normalizedPathLoss {A : Type*} (a : A → ℝ) : List A → ℝ
  | [] => 0
  | i :: w => 1 + (a i)⁻¹ * normalizedPathLoss a w

/-- Rescaling by the product of the favorable multipliers absorbs the
    additive loss of each step. This form works for every finite path. -/
theorem normalizedPath_amplification {A State : Type*} (a : A → ℝ) (ha : ∀ i, 1 ≤ a i)
    (step : State → A → State) (Y : State → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hStep : ∀ u i, a i * Y u - d ≤ Y (step u i)) (u : State) (w : List A) :
    (w.map a).prod * (Y u - d * normalizedPathLoss a w) ≤ Y (w.foldl step u) := by
  induction w generalizing u with
  | nil => simp [normalizedPathLoss]
  | cons i w ih =>
    have hpos : 0 < a i := zero_lt_one.trans_le (ha i)
    have hp : 0 ≤ (w.map a).prod := List.prod_nonneg fun x hx => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact zero_le_one.trans (ha j)
    have hRewrite : a i * (Y u - d * (1 + (a i)⁻¹ * normalizedPathLoss a w)) =
        a i * Y u - a i * d - d * normalizedPathLoss a w := by
      field_simp [hpos.ne']
      ring
    simp only [List.map_cons, List.prod_cons, normalizedPathLoss, List.foldl_cons]
    rw [mul_comm (a i), mul_assoc, hRewrite]
    apply (mul_le_mul_of_nonneg_left ?_ hp).trans (ih (step u i))
    have hLoss : d ≤ a i * d := by simpa using mul_le_mul_of_nonneg_right (ha i) hd
    linarith only [hLoss, hStep u i]

/-- Under independent uniform letters the expected finite normalized loss
    is bounded by the same geometric-series constant at every depth. -/
theorem normalizedPath_expected_loss_le {A : Type*} [Fintype A] [Nonempty A]
    (a : A → ℝ) (ha : ∀ i, 1 ≤ a i) (m : ℕ)
    (h : (∑ i, (a i)⁻¹) / (Fintype.card A : ℝ) < 1) :
    (∑ w : Fin m → A, normalizedPathLoss a (List.ofFn w)) ≤
      (Fintype.card A : ℝ) ^ m / (1 - (∑ i, (a i)⁻¹) / (Fintype.card A : ℝ)) := by
  classical
  let n : ℝ := Fintype.card A
  let c := ∑ i, (a i)⁻¹
  let B := (1 - c / n)⁻¹
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (zero_le_one.trans (ha i))
  have hb : 0 < 1 - c / n := sub_pos.mpr h
  have hB₀ : 0 ≤ B := inv_nonneg.mpr hb.le
  have hB : n + c * B = n * B := by
    have hBmul : (1 - c / n) * B = 1 := mul_inv_cancel₀ hb.ne'
    have h := congrArg (n * ·) hBmul
    rw [← mul_assoc, mul_one] at h
    have hnScale : n * (1 - c / n) = n - c := by field_simp [hn.ne']
    rw [hnScale, sub_mul] at h
    linarith only [h]
  change _ ≤ n ^ m / (1 - c / n)
  rw [div_eq_mul_inv, ← show B = (1 - c / n)⁻¹ from rfl]
  induction m with
  | zero => simp [normalizedPathLoss, hB₀]
  | succ m ih =>
    let e := Fin.consEquiv (fun _ : Fin (m + 1) => A)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [e, Fin.consEquiv_apply, List.ofFn_cons, normalizedPathLoss,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_one]
    rw [← Finset.sum_mul]
    change (n * n ^ m + c * (∑ w : Fin m → A, normalizedPathLoss a (List.ofFn w))) ≤ n ^ (m + 1) * B
    calc
      _ ≤ n * n ^ m + c * (n ^ m * B) := add_le_add_right (mul_le_mul_of_nonneg_left ih hc) _
      _ = n ^ m * (n + c * B) := by ring
      _ = _ := by rw [hB, pow_succ, mul_assoc]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
