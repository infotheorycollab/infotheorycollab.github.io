import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.OneShotUpperFinal

/-!
# Theorem 1, upper bound: the case `α = 2` and the unified statement for `α ≥ 2`
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

variable {X Y : Type*} [Fintype X] [Fintype Y]

section Two

variable (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
  (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x, ∑ y, W x y = 1)
  (hν : ∀ y, 0 < outLaw P W y)

include hP hP1 hW hW1 hν

theorem C3_ge_one {α : ℝ} (hα : 2 ≤ α) : 1 ≤ C3 α :=
  le_trans (by linarith) (le_max_right _ _)

/-- Theorem 1 (upper bound), `α = 2`. -/
theorem oneshot_upper_two {m : ℝ} (hm : 0 < m) (hmν : ∀ y, m ≤ outLaw P W y)
    {M : ℕ} (hM : 0 < M) :
    quenched P W 2 M ≤ 2 / Real.log 2 * (1 + Real.logb 2 (1 / m)) * min 1 (Bfun P W 2 M) := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set cap := Real.logb 2 (1 / m)
  have hcap0 : 0 ≤ cap := by
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ hm, one_mul]
    obtain ⟨y⟩ : Nonempty Y := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := outLaw_sum P hP hP1 W hW hW1
      simp at this
    exact (hmν y).trans (outLaw_le_one P hP hP1 W hW hW1 hν y)
  have hCup1 : 1 ≤ 2 / Real.log 2 := by
    rw [le_div_iff₀ hln, one_mul]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  set B2 := Bfun P W 2 M
  have hcapE : quenched P W 2 M ≤ cap := by
    have := iidExp_mono P hP M (G := fun _ => cap)
      (renyiDiv_le_cap P hP hP1 W hW hW1 hν (by norm_num : (1:ℝ) < 2) hm hmν hM)
    rwa [iidExp_const P hP1] at this
  have hB2 : 0 ≤ B2 := mul_nonneg hMr.le (Finset.sum_nonneg fun x _ => mul_nonneg (hP x)
    (le_min zero_le_one (div_nonneg (lrMoment_nonneg P hP hP1 W hW hW1 hν _ x) (by positivity))))
  have hmain : quenched P W 2 M ≤ 2 / Real.log 2 * (1 + cap) * B2 := by
    let good : X → Prop := fun x => lrMoment P W 2 x / (M : ℝ) ^ (2:ℝ) ≤ 1
    have hgen := upper_generic P hP hP1 W hW hW1 hν (by norm_num : (1:ℝ) < 2) hm hmν hM good
    set pbad := ∑ x, P x * (if good x then 0 else 1)
    have hpbad : (M : ℝ) * pbad ≤ B2 := by
      simp only [B2, Bfun]
      apply mul_le_mul_of_nonneg_left _ hMr.le
      refine Finset.sum_le_sum fun x _ => ?_
      apply mul_le_mul_of_nonneg_left _ (hP x)
      have h0a := le_min zero_le_one (div_nonneg (lrMoment_nonneg P hP hP1 W hW hW1 hν 2 x)
        (by positivity : (0:ℝ) ≤ (M:ℝ) ^ (2:ℝ)))
      split_ifs with hg
      · exact h0a
      · simp only [good, not_le] at hg
        rw [min_eq_left hg.le]
    have hpbad0 : 0 ≤ pbad := Finset.sum_nonneg fun x _ => mul_nonneg (hP x)
      (by split_ifs <;> norm_num)
    have hMr1 : (1:ℝ) ≤ M := by exact_mod_cast hM
    have hpbad' : pbad ≤ B2 := by nlinarith
    have hy : ∀ y, iidExp P M (fun c => breg 2 ((∑ i, (if good (c i) then lr P W (c i) y else 0)) / M))
        ≤ (∑ x, P x * (if good x then lr P W x y else 0) ^ 2) / M +
          (1 - ∑ x, P x * (if good x then lr P W x y else 0)) := by
      intro y
      exact core_upper_two P hP hP1 (fun x => if good x then lr P W x y else 0)
        (fun x => by split_ifs; exacts [lr_nonneg P W hW hν x y, le_rfl]) hM
        (trunc_mean_le_one P hP hP1 W hW hW1 hν good y)
    have hint : ∑ y, outLaw P W y *
        iidExp P M (fun c => breg 2 ((∑ i, (if good (c i) then lr P W (c i) y else 0)) / M)) ≤
        B2 + pbad := by
      calc _ ≤ ∑ y, outLaw P W y * ((∑ x, P x * (if good x then lr P W x y else 0) ^ 2) / M +
            (1 - ∑ x, P x * (if good x then lr P W x y else 0))) :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hy y) (hν y).le
        _ = (∑ x, P x * (if good x then lrMoment P W 2 x else 0)) / M + pbad := by
            have e2 := trunc_moment_integral P hP hP1 W hW hW1 hν 2 (by norm_num) good
            have e1 := trunc_mean_integral P hP hP1 W hW hW1 hν good
            simp_rw [rpow_two] at e2
            rw [← e2, show pbad = _ from e1.symm, Finset.sum_div, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ => ?_
            ring
        _ ≤ B2 + pbad := by
            have h2 : (∑ x, P x * (if good x then lrMoment P W 2 x else 0)) / M ≤ B2 := by
              simp only [B2, Bfun]
              rw [div_le_iff₀ hMr, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_le_sum fun x _ => ?_
              split_ifs with hg
              · have hA := lrMoment_nonneg P hP hP1 W hW hW1 hν 2 x
                rw [min_eq_right hg]
                have : lrMoment P W 2 x = (lrMoment P W 2 x / (M:ℝ) ^ (2:ℝ)) * (M:ℝ) ^ (2:ℝ) := by
                  field_simp
                rw [rpow_two] at this ⊢
                nlinarith [hP x]
              · have := mul_nonneg (mul_nonneg hMr.le (mul_nonneg (hP x) (le_min zero_le_one
                  (div_nonneg (lrMoment_nonneg P hP hP1 W hW hW1 hν 2 x) (by positivity :
                    (0:ℝ) ≤ (M:ℝ) ^ (2:ℝ)))))) hMr.le
                simp only [mul_zero]; linarith
            linarith
    have hk : 0 ≤ 1 / ((2 - 1) * Real.log 2) := by
      apply div_nonneg zero_le_one; exact mul_nonneg (by norm_num) hln.le
    calc quenched P W 2 M ≤ cap * (M * pbad) + (1 / ((2 - 1) * Real.log 2)) *
          ∑ y, outLaw P W y * iidExp P M (fun c => breg 2
            ((∑ i, (if good (c i) then lr P W (c i) y else 0)) / M)) := hgen
      _ ≤ cap * B2 + (1 / ((2 - 1) * Real.log 2)) * (2 * B2) := by
          have h1 := mul_le_mul_of_nonneg_left hpbad hcap0
          have h2 := mul_le_mul_of_nonneg_left (hint.trans (by linarith : B2 + pbad ≤ 2 * B2)) hk
          linarith
      _ = (cap + 2 / Real.log 2) * B2 := by
          field_simp; ring
      _ ≤ 2 / Real.log 2 * (1 + cap) * B2 := by
          apply mul_le_mul_of_nonneg_right _ hB2
          nlinarith
  rcases le_total B2 1 with h | h
  · rw [min_eq_right h]; exact hmain
  · rw [min_eq_left h, mul_one]
    nlinarith

/-- Theorem 1 (upper bound), unified for `α ≥ 2`. -/
theorem oneshot_upper_ge_two {α : ℝ} (hα : 2 ≤ α) {m : ℝ} (hm : 0 < m)
    (hmν : ∀ y, m ≤ outLaw P W y) {M : ℕ} (hM : 0 < M) :
    quenched P W α M ≤
      Cup α * (1 + Real.logb 2 (1 / m)) * min 1 (Bfun P W 2 M + Bfun P W α M) := by
  rcases hα.lt_or_eq with h | h
  · exact oneshot_upper P hP hP1 W hW hW1 hν h hm hmν hM
  · subst h
    have hMr : (0:ℝ) < M := by exact_mod_cast hM
    have hB2 : 0 ≤ Bfun P W 2 M := mul_nonneg hMr.le (Finset.sum_nonneg fun x _ => mul_nonneg (hP x)
      (le_min zero_le_one (div_nonneg (lrMoment_nonneg P hP hP1 W hW hW1 hν _ x) (by positivity))))
    have hc : 0 ≤ Cup 2 * (1 + Real.logb 2 (1 / m)) := by
      have hcap0 : 0 ≤ Real.logb 2 (1 / m) := by
        apply Real.logb_nonneg (by norm_num)
        rw [le_div_iff₀ hm, one_mul]
        obtain ⟨y⟩ : Nonempty Y := by
          by_contra h
          rw [not_nonempty_iff] at h
          have := outLaw_sum P hP hP1 W hW hW1
          simp at this
        exact (hmν y).trans (outLaw_le_one P hP hP1 W hW hW1 hν y)
      exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (by linarith)
    have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hCup2 : 2 / Real.log 2 ≤ Cup 2 := by
      refine le_trans ?_ (le_max_right _ _)
      rw [show (2:ℝ) - 1 = 1 by norm_num, one_mul]
      exact div_le_div_of_nonneg_right (by linarith [C3_ge_one P hP hP1 W hW hW1 hν le_rfl]) hln.le
    have hm0 : 0 ≤ min 1 (Bfun P W 2 M) := le_min zero_le_one hB2
    have hcap0 : 0 ≤ 1 + Real.logb 2 (1 / m) := by
      have : 0 ≤ Cup 2 * (1 + Real.logb 2 (1 / m)) := hc
      have h1 : 0 < Cup 2 := lt_of_lt_of_le one_pos (le_max_left _ _)
      nlinarith
    calc quenched P W 2 M ≤ 2 / Real.log 2 * (1 + Real.logb 2 (1 / m)) * min 1 (Bfun P W 2 M) :=
          oneshot_upper_two P hP hP1 W hW hW1 hν hm hmν hM
      _ ≤ Cup 2 * (1 + Real.logb 2 (1 / m)) * min 1 (Bfun P W 2 M) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCup2 hcap0) hm0
      _ ≤ _ := mul_le_mul_of_nonneg_left (min_le_min le_rfl (by linarith)) hc

end Two

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
