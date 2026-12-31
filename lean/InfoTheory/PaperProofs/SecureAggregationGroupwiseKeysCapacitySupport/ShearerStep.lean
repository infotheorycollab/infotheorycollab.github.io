import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Algebraic Scalar Bridge for the Master Inductive Shearer Converse (Theorem 2)

Provides the clean scalar induction step (`master_step`), binomial balance identities
(`balanced`, `balanced_base`), local Shearer covering combination (`local_from_cover`),
and Drop-`i` algebraic bound (`drop_bound`).
-/

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

open Finset

section ScalarBridge

variable {n : ℕ} {q S c Z W : ℝ}

/-- `q = a / (a - b)`. The coefficients `c = (a' - b) / a'` and `c = 0`
    cover the induction step and the `d = 1` base case respectively. -/
theorem shearer_master_step (w p z : Fin n → ℝ) (hS : 0 < S) (hn : S ≤ n)
    (hc : 0 ≤ c) (hq : 1 ≤ q)
    (hbalance : (S + c * (n - S)) * q = n + q - 1)
    (hsum : ∑ i, p i = S * Z) (hsub : W ≤ ∑ i, w i)
    (hlocal : ∀ i, q * w i + z i ≤ p i)
    (hres : ∀ i, W - w i - z i ≤ c * (Z - p i)) :
    q * W ≤ Z := by
  have hi (i : Fin n) :
      W + (q - 1) * w i ≤ p i + c * (Z - p i) := by
    linarith only [hlocal i, hres i]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, hsum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hpos : 0 < S + c * (n - S) :=
    add_pos_of_pos_of_nonneg hS (mul_nonneg hc (sub_nonneg.mpr hn))
  apply le_of_mul_le_mul_left _ hpos
  calc
    (S + c * (n - S)) * (q * W) = (n + q - 1) * W := by rw [← mul_assoc, hbalance]
    _ ≤ (n : ℝ) * W + (q - 1) * (∑ i, w i) := by
      linarith only [mul_le_mul_of_nonneg_left hsub (sub_nonneg.mpr hq)]
    _ ≤ S * Z + c * ((n : ℝ) * Z - S * Z) := hs
    _ = (S + c * (n - S)) * Z := by ring

theorem shearer_balanced {N S a b a' : ℝ} (h : b < a) (hp : 0 < a')
    (hbin : (N - 1) * a' = (N - S) * a) :
    (S + ((a' - b) / a') * (N - S)) * (a / (a - b)) = N + a / (a - b) - 1 := by
  have ha : 0 < a - b := sub_pos.mpr h
  field_simp
  linarith only [congrArg (fun z : ℝ => z * b) hbin]

theorem shearer_balanced_base {N S : ℝ} (hs : 1 < S) :
    (S + 0 * (N - S)) * ((N - 1) / (S - 1)) = N + (N - 1) / (S - 1) - 1 := by
  have hp : 0 < S - 1 := sub_pos.mpr hs
  field_simp
  ring

/-- Sum the local pointwise decoding inequalities with normalized weights. -/
theorem shearer_local_from_cover {ι : Type*} [Fintype ι] (w loss cost : ι → ℝ)
    {a b H P : ℝ} (hb : 0 ≤ b) (ha : b < a) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (hdec : ∀ i, W + loss i ≤ cost i)
    (hcover : ((a - b) / a) * H ≤ ∑ i, w i * loss i)
    (hcost : ∑ i, w i * cost i = ((a - b) / a) * P) :
    (a / (a - b)) * W + H ≤ P := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hdec i) (hw i))
  simp only [mul_add, sum_add_distrib, hcost] at h
  rw [← sum_mul, h1, one_mul] at h
  have hpos := lt_of_le_of_lt hb ha
  have hd := sub_pos.mpr ha
  have he : W + ((a - b) / a) * H ≤ ((a - b) / a) * P := by linarith
  field_simp at he ⊢
  linarith only [he]

theorem shearer_drop_bound {L R H a b : ℝ} (hL : 0 < L) (hb : 0 ≤ b) (h : b < a)
    (hl : L + b / a * H ≤ H) (hu : H ≤ R * L) : a / (a - b) ≤ R := by
  have ha := lt_of_le_of_lt hb h
  have hd := sub_pos.mpr h
  field_simp at hl
  apply (div_le_iff₀ hd).mpr
  apply le_of_mul_le_mul_right _ hL
  linarith only [hl, mul_le_mul_of_nonneg_left hu hd.le]

end ScalarBridge

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
