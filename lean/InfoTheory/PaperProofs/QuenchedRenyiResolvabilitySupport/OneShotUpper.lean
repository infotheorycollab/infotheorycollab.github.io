import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Channel
import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.UpperMoment

/-!
# Theorem 1, upper bound
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- `C_up(α) = max(1, 2C₃(α)/((α-1) ln 2))`. -/
noncomputable def Cup (α : ℝ) : ℝ := max 1 (2 * C3 α / ((α - 1) * Real.log 2))

section Upper

variable (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
  (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x, ∑ y, W x y = 1)
  (hν : ∀ y, 0 < outLaw P W y)

include hP hP1 hW hW1 hν

/-- Generic upper bound through a set of good codewords. -/
theorem upper_generic {α : ℝ} (hα : 1 < α) {m : ℝ} (hm : 0 < m) (hmν : ∀ y, m ≤ outLaw P W y)
    {M : ℕ} (hM : 0 < M) (good : X → Prop) [DecidablePred good] :
    quenched P W α M ≤
      Real.logb 2 (1 / m) * (M * ∑ x, P x * (if good x then 0 else 1)) +
      (1 / ((α - 1) * Real.log 2)) * ∑ y, outLaw P W y *
        iidExp P M (fun c => breg α ((∑ i, (if good (c i) then lr P W (c i) y else 0)) / M)) := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcap0 : 0 ≤ Real.logb 2 (1 / m) := by
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ hm, one_mul]
    obtain ⟨y⟩ : Nonempty Y := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := outLaw_sum P hP hP1 W hW hW1
      simp at this
    exact (hmν y).trans (outLaw_le_one P hP hP1 W hW hW1 hν y)
  set T : (Fin M → X) → Y → ℝ := fun c y => (∑ i, (if good (c i) then lr P W (c i) y else 0)) / M
  have hT0 : ∀ c y, 0 ≤ T c y := fun c y => div_nonneg (Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact lr_nonneg P W hW hν _ _
    · exact le_rfl) hMr.le
  have hbreg0 : ∀ c y, 0 ≤ breg α (T c y) := fun c y => by
    rcases le_or_gt 2 α with h2 | h2
    · exact le_trans (mul_nonneg (by linarith) (sq_nonneg _)) (breg_ge_sq h2 (hT0 c y))
    · -- 1 < α < 2: tangent inequality
      unfold breg
      have := tangent_rpow (p := α) hα.le zero_le_one (hT0 c y)
      rw [one_rpow, show α - 1 = α - 1 from rfl, one_rpow] at this
      linarith
  have hpt : ∀ c : Fin M → X, renyiDiv α (codeOut W c) (outLaw P W) ≤
      Real.logb 2 (1 / m) * (if ∃ i, ¬ good (c i) then 1 else 0) +
        (1 / ((α - 1) * Real.log 2)) * ∑ y, outLaw P W y * breg α (T c y) := by
    intro c
    have hsum0 : 0 ≤ ∑ y, outLaw P W y * breg α (T c y) :=
      Finset.sum_nonneg fun y _ => mul_nonneg (hν y).le (hbreg0 c y)
    have hk : 0 ≤ 1 / ((α - 1) * Real.log 2) := by
      apply div_nonneg zero_le_one; exact mul_nonneg (by linarith) hln.le
    split_ifs with hbad
    · have := renyiDiv_le_cap P hP hP1 W hW hW1 hν hα hm hmν hM c
      nlinarith [mul_nonneg hk hsum0]
    · push_neg at hbad
      have hTS : ∀ y, T c y = codeOut W c y / outLaw P W y := by
        intro y
        rw [codeOut_div P W hν c y]
        simp only [T, hbad, if_true]
        ring
      have hZ := renyi_moment_ge_one P hP hP1 W hW hW1 hν hα.le hM c
      set Z := ∑ y, outLaw P W y * (codeOut W c y / outLaw P W y) ^ α
      have hZf : Z - 1 = ∑ y, outLaw P W y * breg α (T c y) := by
        simp only [hTS, breg]
        have h1 := avg_integral P hP hP1 W hW hW1 hν hM c
        have h2 := outLaw_sum P hP hP1 W hW hW1
        have : ∑ y, outLaw P W y * ((codeOut W c y / outLaw P W y) ^ α - 1 -
            α * (codeOut W c y / outLaw P W y - 1)) =
            Z - ∑ y, outLaw P W y - α * (∑ y, outLaw P W y * (codeOut W c y / outLaw P W y) -
              ∑ y, outLaw P W y) := by
          simp only [Z]
          have e : ∀ y, outLaw P W y * ((codeOut W c y / outLaw P W y) ^ α - 1 -
              α * (codeOut W c y / outLaw P W y - 1)) =
              outLaw P W y * (codeOut W c y / outLaw P W y) ^ α - outLaw P W y -
                α * (outLaw P W y * (codeOut W c y / outLaw P W y)) + α * outLaw P W y :=
            fun y => by ring
          rw [Finset.sum_congr rfl fun y _ => e y]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          ring
        rw [this, h1, h2]; ring
      have hlog : Real.logb 2 Z ≤ (Z - 1) / Real.log 2 := by
        unfold Real.logb
        exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos (by linarith)) hln.le
      unfold renyiDiv
      rw [mul_zero, zero_add, ← hZf]
      rw [div_le_iff₀ (by linarith)]
      calc Real.logb 2 Z ≤ (Z - 1) / Real.log 2 := hlog
        _ = 1 / ((α - 1) * Real.log 2) * (Z - 1) * (α - 1) := by
            field_simp
  calc quenched P W α M
      ≤ iidExp P M (fun c => Real.logb 2 (1 / m) * (if ∃ i, ¬ good (c i) then 1 else 0) +
          (1 / ((α - 1) * Real.log 2)) * ∑ y, outLaw P W y * breg α (T c y)) :=
        iidExp_mono P hP M hpt
    _ = Real.logb 2 (1 / m) * iidExp P M (fun c => if ∃ i, ¬ good (c i) then 1 else 0) +
          (1 / ((α - 1) * Real.log 2)) * ∑ y, outLaw P W y *
            iidExp P M (fun c => breg α (T c y)) := by
        rw [iidExp_add, iidExp_const_mul, iidExp_const_mul, iidExp_sum_comm]
        congr 2
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [iidExp_const_mul]
    _ ≤ _ := by
        have hu := iidExp_exists_le P hP hP1 M (fun x => ¬ good x)
        have e : ∑ x, P x * (if ¬ good x then (1:ℝ) else 0) =
            ∑ x, P x * (if good x then 0 else 1) := by
          congr 1; ext x; split_ifs <;> simp_all
        rw [e] at hu
        have := mul_le_mul_of_nonneg_left hu hcap0
        linarith

end Upper

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
