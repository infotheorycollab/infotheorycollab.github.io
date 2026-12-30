import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.OneShotUpper

/-!
# Theorem 1, upper bound: assembly
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

variable {X Y : Type*} [Fintype X] [Fintype Y]

section Final

variable (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
  (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x, ∑ y, W x y = 1)
  (hν : ∀ y, 0 < outLaw P W y)

include hP hP1 hW hW1 hν

theorem lrMoment_nonneg (r : ℝ) (x : X) : 0 ≤ lrMoment P W r x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hν y).le (rpow_nonneg (lr_nonneg P W hW hν x y) _)

/-- Integral of the truncated second/α-th moments. -/
theorem trunc_moment_integral (r : ℝ) (hr : 0 < r) (good : X → Prop) [DecidablePred good] :
    ∑ y, outLaw P W y * ∑ x, P x * (if good x then lr P W x y else 0) ^ r =
      ∑ x, P x * (if good x then lrMoment P W r x else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold lrMoment
  split_ifs
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_; ring
  · simp [zero_rpow hr.ne']

theorem trunc_mean_integral (good : X → Prop) [DecidablePred good] :
    ∑ y, outLaw P W y * (1 - ∑ x, P x * (if good x then lr P W x y else 0)) =
      ∑ x, P x * (if good x then 0 else 1) := by
  have h1 := outLaw_sum P hP hP1 W hW hW1
  have hswap : ∑ y, outLaw P W y * ∑ x, P x * (if good x then lr P W x y else 0) =
      ∑ x, P x * (if good x then 1 else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · have e : ∀ y, outLaw P W y * (P x * lr P W x y) = P x * (outLaw P W y * lr P W x y) :=
        fun y => by ring
      rw [mul_one, Finset.sum_congr rfl fun y _ => e y, ← Finset.mul_sum,
        lr_integral P W hW1 hν x, mul_one]
    · simp
  have hsplit : ∑ y, outLaw P W y * (1 - ∑ x, P x * (if good x then lr P W x y else 0)) =
      ∑ y, outLaw P W y - ∑ y, outLaw P W y * ∑ x, P x * (if good x then lr P W x y else 0) := by
    rw [← Finset.sum_sub_distrib]; congr 1; ext y; ring
  rw [hsplit, hswap, h1]
  have : ∑ x, P x * (if good x then (1:ℝ) else 0) + ∑ x, P x * (if good x then 0 else 1) = 1 := by
    rw [← Finset.sum_add_distrib]
    have : ∀ x, P x * (if good x then (1:ℝ) else 0) + P x * (if good x then 0 else 1) = P x := by
      intro x; split_ifs <;> ring
    simp_rw [this]; exact hP1
  linarith

theorem trunc_mean_le_one (good : X → Prop) [DecidablePred good] (y : Y) :
    ∑ x, P x * (if good x then lr P W x y else 0) ≤ 1 := by
  rw [← lr_mean P hP1 W hν y]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hP x)
  split_ifs
  · exact le_rfl
  · exact lr_nonneg P W hW hν x y

/-- Theorem 1 (upper bound), `α > 2`. -/
theorem oneshot_upper {α : ℝ} (hα : 2 < α) {m : ℝ} (hm : 0 < m) (hmν : ∀ y, m ≤ outLaw P W y)
    {M : ℕ} (hM : 0 < M) :
    quenched P W α M ≤
      Cup α * (1 + Real.logb 2 (1 / m)) * min 1 (Bfun P W 2 M + Bfun P W α M) := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hMr1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα1 : 1 < α := by linarith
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
  have hCup1 : 1 ≤ Cup α := le_max_left _ _
  have hCupC : 2 * C3 α / ((α - 1) * Real.log 2) ≤ Cup α := le_max_right _ _
  have hC3 : 0 ≤ C3 α := le_trans (by linarith) (le_max_right _ _)
  set B2 := Bfun P W 2 M
  set Ba := Bfun P W α M
  -- capped part
  have hcapE : quenched P W α M ≤ cap := by
    have := iidExp_mono P hP M (G := fun _ => cap)
      (renyiDiv_le_cap P hP hP1 W hW hW1 hν hα1 hm hmν hM)
    rwa [iidExp_const P hP1] at this
  have hB2 : 0 ≤ B2 := mul_nonneg hMr.le (Finset.sum_nonneg fun x _ => mul_nonneg (hP x)
    (le_min zero_le_one (div_nonneg (lrMoment_nonneg P hP hP1 W hW hW1 hν _ x) (by positivity))))
  have hBa : 0 ≤ Ba := mul_nonneg hMr.le (Finset.sum_nonneg fun x _ => mul_nonneg (hP x)
    (le_min zero_le_one (div_nonneg (lrMoment_nonneg P hP hP1 W hW hW1 hν _ x) (by positivity))))
  -- main part
  have hmain : quenched P W α M ≤ Cup α * (1 + cap) * (B2 + Ba) := by
    let good : X → Prop := fun x => lrMoment P W 2 x / (M : ℝ) ^ (2:ℝ) ≤ 1 ∧
      lrMoment P W α x / (M : ℝ) ^ α ≤ 1
    have hgen := upper_generic P hP hP1 W hW hW1 hν hα1 hm hmν hM good
    set pbad := ∑ x, P x * (if good x then 0 else 1)
    have hpbad : (M : ℝ) * pbad ≤ B2 + Ba := by
      simp only [B2, Ba, Bfun]
      rw [← mul_add, ← Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ hMr.le
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hP x)
      have h0a := le_min zero_le_one (div_nonneg (lrMoment_nonneg P hP hP1 W hW hW1 hν 2 x)
        (by positivity : (0:ℝ) ≤ (M:ℝ) ^ (2:ℝ)))
      have h0b := le_min zero_le_one (div_nonneg (lrMoment_nonneg P hP hP1 W hW hW1 hν α x)
        (by positivity : (0:ℝ) ≤ (M:ℝ) ^ α))
      split_ifs with hg
      · linarith
      · simp only [good, not_and_or, not_le] at hg
        rcases hg with h | h
        · rw [min_eq_left h.le]; linarith
        · rw [min_eq_left h.le]; linarith
    have hpbad' : pbad ≤ B2 + Ba := by
      have : 0 ≤ pbad := Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (by split_ifs <;> norm_num)
      nlinarith
    -- per-output moment bound
    have hy : ∀ y, iidExp P M (fun c => breg α ((∑ i, (if good (c i) then lr P W (c i) y else 0)) / M))
        ≤ C3 α * ((∑ x, P x * (if good x then lr P W x y else 0) ^ 2) / M +
          (∑ x, P x * (if good x then lr P W x y else 0) ^ α) / (M : ℝ) ^ (α - 1) +
          (1 - ∑ x, P x * (if good x then lr P W x y else 0))) := by
      intro y
      exact core_upper P hP hP1 (fun x => if good x then lr P W x y else 0)
        (fun x => by split_ifs; exacts [lr_nonneg P W hW hν x y, le_rfl]) hα hM
        (trunc_mean_le_one P hP hP1 W hW hW1 hν good y)
    have hint : ∑ y, outLaw P W y *
        iidExp P M (fun c => breg α ((∑ i, (if good (c i) then lr P W (c i) y else 0)) / M)) ≤
        C3 α * (B2 + Ba + pbad) := by
      calc _ ≤ ∑ y, outLaw P W y * (C3 α * ((∑ x, P x * (if good x then lr P W x y else 0) ^ 2) / M +
            (∑ x, P x * (if good x then lr P W x y else 0) ^ α) / (M : ℝ) ^ (α - 1) +
            (1 - ∑ x, P x * (if good x then lr P W x y else 0)))) :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hy y) (hν y).le
        _ = C3 α * ((∑ x, P x * (if good x then lrMoment P W 2 x else 0)) / M +
              (∑ x, P x * (if good x then lrMoment P W α x else 0)) / (M : ℝ) ^ (α - 1) +
              pbad) := by
            have e2 := trunc_moment_integral P hP hP1 W hW hW1 hν 2 (by norm_num) good
            have ea := trunc_moment_integral P hP hP1 W hW hW1 hν α (by linarith) good
            have e1 := trunc_mean_integral P hP hP1 W hW hW1 hν good
            simp_rw [rpow_two] at e2
            rw [← e2, ← ea, show pbad = _ from e1.symm, Finset.sum_div, Finset.sum_div,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            ring
        _ ≤ C3 α * (B2 + Ba + pbad) := by
            apply mul_le_mul_of_nonneg_left _ hC3
            have h2 : (∑ x, P x * (if good x then lrMoment P W 2 x else 0)) / M ≤ B2 := by
              simp only [B2, Bfun]
              rw [div_le_iff₀ hMr, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_le_sum fun x _ => ?_
              split_ifs with hg
              · have hA := lrMoment_nonneg P hP hP1 W hW hW1 hν 2 x
                rw [min_eq_right hg.1]
                have : lrMoment P W 2 x = (lrMoment P W 2 x / (M:ℝ) ^ (2:ℝ)) * (M:ℝ) ^ (2:ℝ) := by
                  field_simp
                rw [rpow_two] at this ⊢
                nlinarith [hP x]
              · have := mul_nonneg (mul_nonneg hMr.le (mul_nonneg (hP x) (le_min zero_le_one
                  (div_nonneg (lrMoment_nonneg P hP hP1 W hW hW1 hν 2 x) (by positivity :
                    (0:ℝ) ≤ (M:ℝ) ^ (2:ℝ)))))) hMr.le
                simp only [mul_zero]; linarith
            have ha : (∑ x, P x * (if good x then lrMoment P W α x else 0)) / (M : ℝ) ^ (α - 1) ≤ Ba := by
              simp only [Ba, Bfun]
              have hMa : (0:ℝ) < (M:ℝ) ^ (α - 1) := rpow_pos_of_pos hMr _
              rw [div_le_iff₀ hMa, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_le_sum fun x _ => ?_
              split_ifs with hg
              · rw [min_eq_right hg.2]
                have e : (M:ℝ) * (P x * (lrMoment P W α x / (M:ℝ) ^ α)) * (M:ℝ) ^ (α - 1) =
                    P x * lrMoment P W α x := by
                  rw [rpow_sub hMr, rpow_one]; field_simp
                rw [e]
              · have := mul_nonneg (mul_nonneg hMr.le (mul_nonneg (hP x) (le_min zero_le_one
                  (div_nonneg (lrMoment_nonneg P hP hP1 W hW hW1 hν α x) (by positivity :
                    (0:ℝ) ≤ (M:ℝ) ^ α))))) hMa.le
                simp only [mul_zero]; linarith
            linarith
    have hk : 0 ≤ 1 / ((α - 1) * Real.log 2) := by
      apply div_nonneg zero_le_one; exact mul_nonneg (by linarith) hln.le
    calc quenched P W α M ≤ cap * (M * pbad) + (1 / ((α - 1) * Real.log 2)) *
          ∑ y, outLaw P W y * iidExp P M (fun c => breg α
            ((∑ i, (if good (c i) then lr P W (c i) y else 0)) / M)) := hgen
      _ ≤ cap * (B2 + Ba) + (1 / ((α - 1) * Real.log 2)) * (C3 α * (2 * (B2 + Ba))) := by
          have h1 := mul_le_mul_of_nonneg_left hpbad hcap0
          have h2 := mul_le_mul_of_nonneg_left hint hk
          have h3 : C3 α * (B2 + Ba + pbad) ≤ C3 α * (2 * (B2 + Ba)) :=
            mul_le_mul_of_nonneg_left (by linarith) hC3
          have h4 := mul_le_mul_of_nonneg_left h3 hk
          linarith
      _ = (cap + 2 * C3 α / ((α - 1) * Real.log 2)) * (B2 + Ba) := by
          field_simp
      _ ≤ Cup α * (1 + cap) * (B2 + Ba) := by
          apply mul_le_mul_of_nonneg_right _ (add_nonneg hB2 hBa)
          nlinarith
  rcases le_total (B2 + Ba) 1 with h | h
  · rw [min_eq_right h]; exact hmain
  · rw [min_eq_left h, mul_one]
    nlinarith

end Final

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
