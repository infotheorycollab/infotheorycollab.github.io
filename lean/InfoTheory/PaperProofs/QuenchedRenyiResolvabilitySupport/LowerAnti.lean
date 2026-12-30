import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Channel
import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.LowerTools

/-!
# Single-row Hölder anti-cancellation
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

variable {X Y : Type*} [Fintype X] [Fintype Y]

section Anti

variable (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
  (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x, ∑ y, W x y = 1)
  (hν : ∀ y, 0 < outLaw P W y)

include hP hP1 hW hW1 hν

theorem anti_cancel {r : ℝ} (hr : 2 ≤ r) {M : ℕ} (hM : 0 < M) (x : X)
    (hA : (4:ℝ) ^ r ≤ lrMoment P W r x) :
    (2:ℝ) ^ (-r - 1) * min 1 (lrMoment P W r x / (M : ℝ) ^ r) ≤
      ∑ x', P x' * min 1 (∑ y, outLaw P W y * |(lr P W x y - lr P W x' y) / M| ^ r) := by
  classical
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hr0 : 0 < r := by linarith
  have hr1 : 1 < r := by linarith
  set ν := outLaw P W
  set L := fun y => lr P W x y
  have hL : ∀ y, 0 ≤ L y := fun y => lr_nonneg P W hW hν x y
  set A := lrMoment P W r x
  have hApos : 0 < A := lt_of_lt_of_le (rpow_pos_of_pos (by norm_num) r) hA
  have hν1 : ∑ y, ν y = 1 := outLaw_sum P hP hP1 W hW hW1
  have hconj : (r / (r - 1)).HolderConjugate r :=
    ((Real.holderConjugate_iff_eq_conjExponent hr1).mpr rfl).symm
  have hpow : ∀ y, (L y ^ (r - 1)) ^ (r / (r - 1)) = L y ^ r := by
    intro y; rw [← rpow_mul (hL y)]; congr 1; field_simp
  have hLL : ∀ y, L y ^ (r - 1) * L y = L y ^ r := by
    intro y
    rcases (hL y).lt_or_eq with h | h
    · rw [rpow_sub h, rpow_one]; field_simp
    · rw [← h, zero_rpow (by linarith), zero_rpow (by linarith)]; simp
  -- ∫ L^{r-1} ≤ A^{(r-1)/r}
  have hJ1 : ∑ y, ν y * L y ^ (r - 1) ≤ A ^ ((r - 1) / r) := by
    have := arith_mean_le_rpow_mean Finset.univ ν (fun y => L y ^ (r - 1)) (fun y _ => (hν y).le)
      hν1 (fun y _ => rpow_nonneg (hL y) _) (p := r / (r - 1))
      (by rw [le_div_iff₀ (by linarith)]; linarith)
    simp only [hpow] at this
    rwa [show 1 / (r / (r - 1)) = (r - 1) / r by field_simp] at this
  have hAr : A ^ ((r - 1) / r) = A / A ^ (1 / r) := by
    rw [show (r - 1) / r = 1 - 1 / r by field_simp, rpow_sub hApos, rpow_one]
  have hA4 : 4 ≤ A ^ (1 / r) := by
    have := rpow_le_rpow (rpow_nonneg (by norm_num : (0:ℝ) ≤ 4) r) hA (by positivity : 0 ≤ 1 / r)
    rwa [← rpow_mul (by norm_num), show r * (1 / r) = 1 by field_simp, rpow_one] at this
  have hA1r : 0 < A ^ (1 / r) := rpow_pos_of_pos hApos _
  have hJbound : A ^ ((r - 1) / r) ≤ A / 4 := by
    rw [hAr]; exact div_le_div_of_nonneg_left hApos.le (by norm_num) hA4
  -- J(x') and Markov
  set J := fun x' => ∑ y, ν y * L y ^ (r - 1) * lr P W x' y
  have hJ0 : ∀ x', 0 ≤ J x' := fun x' => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hν y).le (rpow_nonneg (hL y) _)) (lr_nonneg P W hW hν x' y)
  have hEJ : ∑ x', P x' * J x' = ∑ y, ν y * L y ^ (r - 1) := by
    simp only [J, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have := lr_mean P hP1 W hν y
    calc ∑ x', P x' * (ν y * L y ^ (r - 1) * lr P W x' y) =
        ν y * L y ^ (r - 1) * ∑ x', P x' * lr P W x' y := by
          rw [Finset.mul_sum]; congr 1; ext x'; ring
      _ = _ := by rw [this, mul_one]
  set good := fun x' => J x' ≤ A / 2
  have hgood : 1 / 2 ≤ ∑ x', P x' * (if good x' then 1 else 0) := by
    have hbad : ∑ x', P x' * (if good x' then 0 else 1) ≤ 1 / 2 := by
      have : ∀ x', P x' * (if good x' then 0 else 1) ≤ P x' * J x' / (A / 2) := by
        intro x'
        simp only [good]
        split_ifs with h
        · simp only [mul_zero]; exact div_nonneg (mul_nonneg (hP x') (hJ0 x')) (by linarith)
        · push_neg at h
          rw [mul_one, le_div_iff₀ (by linarith)]
          exact mul_le_mul_of_nonneg_left h.le (hP x')
      calc ∑ x', P x' * (if good x' then 0 else 1) ≤ ∑ x', P x' * J x' / (A / 2) :=
            Finset.sum_le_sum fun x' _ => this x'
        _ = (∑ x', P x' * J x') / (A / 2) := by rw [Finset.sum_div]
        _ ≤ (A / 4) / (A / 2) := by
            apply div_le_div_of_nonneg_right _ (by linarith)
            rw [hEJ]; exact hJ1.trans hJbound
        _ = 1 / 2 := by field_simp; ring
    have hsplit : ∑ x', P x' * (if good x' then 1 else 0) + ∑ x', P x' * (if good x' then 0 else 1) = 1 := by
      rw [← Finset.sum_add_distrib]
      have : ∀ x', P x' * (if good x' then (1:ℝ) else 0) + P x' * (if good x' then 0 else 1) = P x' := by
        intro x'; split_ifs <;> ring
      simp_rw [this]; exact hP1
    linarith
  -- for good x', ∫|L - L'|^r ≥ A/2^r
  have hrow : ∀ x', good x' → A / (2:ℝ) ^ r ≤ ∑ y, ν y * |L y - lr P W x' y| ^ r := by
    intro x' hx'
    set N := ∑ y, ν y * |L y - lr P W x' y| ^ r
    have hN0 : 0 ≤ N := Finset.sum_nonneg fun y _ => mul_nonneg (hν y).le (rpow_nonneg (abs_nonneg _) _)
    have hAJ : A - J x' = ∑ y, ν y * L y ^ (r - 1) * (L y - lr P W x' y) := by
      have : A = ∑ y, ν y * L y ^ (r - 1) * L y := by
        simp only [A, lrMoment]; congr 1; ext y; rw [mul_assoc, hLL]
      rw [this, ← Finset.sum_sub_distrib]; congr 1; ext y; ring
    have hhold := weighted_holder Finset.univ ν (fun y => L y ^ (r - 1)) (fun y => |L y - lr P W x' y|)
      (fun y => (hν y).le) (fun y => rpow_nonneg (hL y) _) (fun y => abs_nonneg _) hconj
    simp only [hpow] at hhold
    have hle : A - J x' ≤ A ^ ((r - 1) / r) * N ^ (1 / r) := by
      rw [hAJ]
      calc ∑ y, ν y * L y ^ (r - 1) * (L y - lr P W x' y)
          ≤ ∑ y, ν y * L y ^ (r - 1) * |L y - lr P W x' y| := Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (hν y).le (rpow_nonneg (hL y) _))
        _ ≤ _ := by
            convert hhold using 2
            rw [show 1 / (r / (r - 1)) = (r - 1) / r by field_simp]
            rfl
    have hA2 : A / 2 ≤ A ^ ((r - 1) / r) * N ^ (1 / r) := by
      have : A / 2 ≤ A - J x' := by simp only [good] at hx'; linarith
      linarith
    rw [hAr] at hA2
    have hN1 : A ^ (1 / r) / 2 ≤ N ^ (1 / r) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hA1r] at hA2
      nlinarith
    have := rpow_le_rpow (by positivity) hN1 hr0.le
    rw [← rpow_mul hN0, show 1 / r * r = 1 by field_simp, rpow_one, div_rpow hA1r.le (by norm_num),
      ← rpow_mul hApos.le, show 1 / r * r = 1 by field_simp, rpow_one] at this
    exact this
  -- assemble
  have hmin : ∀ x', good x' → (2:ℝ) ^ (-r) * min 1 (A / (M : ℝ) ^ r) ≤
      min 1 (∑ y, ν y * |(lr P W x y - lr P W x' y) / M| ^ r) := by
    intro x' hx'
    have e : ∑ y, ν y * |(lr P W x y - lr P W x' y) / M| ^ r =
        (∑ y, ν y * |L y - lr P W x' y| ^ r) / (M : ℝ) ^ r := by
      rw [Finset.sum_div]; congr 1; ext y
      rw [abs_div, abs_of_pos hMr, div_rpow (abs_nonneg _) hMr.le]; ring
    rw [e]
    have h1 := hrow x' hx'
    have h2r : (0:ℝ) < (2:ℝ) ^ r := rpow_pos_of_pos (by norm_num) r
    have hneg : (2:ℝ) ^ (-r) = 1 / (2:ℝ) ^ r := by rw [rpow_neg (by norm_num)]; ring
    have hle1 : (2:ℝ) ^ (-r) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hMr' : (0:ℝ) < (M : ℝ) ^ r := rpow_pos_of_pos hMr r
    have key : (2:ℝ) ^ (-r) * (A / (M : ℝ) ^ r) ≤ (∑ y, ν y * |L y - lr P W x' y| ^ r) / (M : ℝ) ^ r := by
      rw [hneg]
      rw [show 1 / (2:ℝ) ^ r * (A / (M : ℝ) ^ r) = (A / (2:ℝ) ^ r) / (M : ℝ) ^ r by ring]
      exact div_le_div_of_nonneg_right h1 hMr'.le
    rcases le_total (A / (M : ℝ) ^ r) 1 with h | h
    · rw [min_eq_right h]
      exact le_min (by nlinarith [div_nonneg hApos.le hMr'.le]) key
    · rw [min_eq_left h, mul_one]
      refine le_min hle1 ?_
      calc (2:ℝ) ^ (-r) ≤ (2:ℝ) ^ (-r) * (A / (M : ℝ) ^ r) := le_mul_of_one_le_right
            (rpow_nonneg (by norm_num) _) h
        _ ≤ _ := key
  have hc0 : 0 ≤ (2:ℝ) ^ (-r) * min 1 (A / (M : ℝ) ^ r) := mul_nonneg (rpow_nonneg (by norm_num) _)
    (le_min zero_le_one (div_nonneg hApos.le (rpow_nonneg hMr.le _)))
  calc (2:ℝ) ^ (-r - 1) * min 1 (A / (M : ℝ) ^ r)
      = 1 / 2 * ((2:ℝ) ^ (-r) * min 1 (A / (M : ℝ) ^ r)) := by
        rw [rpow_sub (by norm_num), rpow_one]; ring
    _ ≤ (∑ x', P x' * (if good x' then 1 else 0)) * ((2:ℝ) ^ (-r) * min 1 (A / (M : ℝ) ^ r)) :=
        mul_le_mul_of_nonneg_right hgood hc0
    _ = ∑ x', P x' * (if good x' then (2:ℝ) ^ (-r) * min 1 (A / (M : ℝ) ^ r) else 0) := by
        rw [Finset.sum_mul]; congr 1; ext x'; split_ifs <;> ring
    _ ≤ _ := Finset.sum_le_sum fun x' _ => by
        apply mul_le_mul_of_nonneg_left _ (hP x')
        split_ifs with h
        · exact hmin x' h
        · exact le_min zero_le_one (Finset.sum_nonneg fun y _ => mul_nonneg (hν y).le
            (rpow_nonneg (abs_nonneg _) _))

end Anti

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
