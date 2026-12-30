import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic

/-! Exponential concentration of one favorable branch among uniform kernel letters. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

def kernelBranchCount {l n : ℕ} (b : Fin l) (w : Fin n → Fin l) : ℕ :=
  ∑ j, if w j = b then 1 else 0

theorem kernelBranchCount_cons {l n : ℕ} (b c : Fin l) (w : Fin n → Fin l) :
    kernelBranchCount b (Fin.cons c w) = (if c = b then 1 else 0) + kernelBranchCount b w := by
  unfold kernelBranchCount
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

private theorem kernelBranchCount_half_moment {l : ℕ} (b : Fin l) (n : ℕ) :
    (∑ w : Fin n → Fin l, (1 / 2 : ℝ) ^ kernelBranchCount b w) = ((l : ℝ) - 1 / 2) ^ n := by
  classical
  have hSingle : (∑ i : Fin l, if i = b then (1 / 2 : ℝ) else 1) = (l : ℝ) - 1 / 2 := by
    have he (i : Fin l) : (if i = b then (1 / 2 : ℝ) else 1) = 1 - (if i = b then 1 / 2 else 0) := by
      split_ifs <;> norm_num
    simp_rw [he]
    simp [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have hTerm (w : Fin n → Fin l) : (1 / 2 : ℝ) ^ kernelBranchCount b w =
      ∏ j, if w j = b then 1 / 2 else 1 := by
    rw [kernelBranchCount, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : w j = b <;> simp [h]
  simp_rw [hTerm]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun i : Fin l => if i = b then (1 / 2 : ℝ) else 1)]
  simp only [hSingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For one designated favorable branch, the probability of at most n/(2ℓ)
    favorable steps decays at least as exp(−n/(8ℓ)). -/
theorem kernelBranchCount_small_fraction {l : ℕ} (b : Fin l) (n : ℕ) :
    (((Finset.univ.filter fun w : Fin n → Fin l => 2 * l * kernelBranchCount b w ≤ n).card : ℕ) : ℝ) /
      (l : ℝ) ^ n ≤ Real.exp (-(n : ℝ) / (8 * l)) := by
  classical
  let L : ℝ := l
  let q := Real.exp (Real.log 2 / (2 * L))
  let r : ℝ := 1 / 2
  have hl : 0 < l := (Nat.zero_le _).trans_lt b.isLt
  have hL : 0 < L := by dsimp [L]; exact_mod_cast hl
  have hL₁ : 1 ≤ L := by dsimp [L]; exact_mod_cast (show 1 ≤ l by omega)
  let cutoff (w : Fin n → Fin l) := 2 * l * kernelBranchCount b w ≤ n
  have hPoint (w : Fin n → Fin l) : (if cutoff w then (1 : ℝ) else 0) ≤
      q ^ n * r ^ kernelBranchCount b w := by
    split_ifs with hw
    · have hr : r = Real.exp (-Real.log 2) := by
        change 1 / 2 = _
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
      dsimp only [q]
      rw [hr, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hwR : 2 * L * (kernelBranchCount b w : ℝ) ≤ n := by
        dsimp [L]
        exact_mod_cast (show 2 * l * kernelBranchCount b w ≤ n from hw)
      have hCount : (kernelBranchCount b w : ℝ) ≤ n / (2 * L) := (le_div_iff₀ (by positivity)).mpr
        (by simpa only [mul_comm] using hwR)
      have hLog := mul_le_mul_of_nonneg_left hCount (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      calc
        0 ≤ Real.log 2 * (n / (2 * L)) - Real.log 2 * kernelBranchCount b w := sub_nonneg.mpr hLog
        _ = _ := by ring
    · exact mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (pow_nonneg (by norm_num [r]) _)
  have hFrac : (((Finset.univ.filter cutoff).card : ℕ) : ℝ) / L ^ n ≤
      (q * (1 - 1 / (2 * L))) ^ n := by
    have hCard : ((Finset.univ.filter cutoff).card : ℝ) =
        ∑ w : Fin n → Fin l, if cutoff w then (1 : ℝ) else 0 := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      simp [cutoff]
    have hSum := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => hPoint w)
    rw [← hCard, ← Finset.mul_sum, kernelBranchCount_half_moment b n] at hSum
    apply (div_le_div_of_nonneg_right hSum (by positivity : 0 ≤ L ^ n)).trans_eq
    rw [← mul_pow, ← div_pow]
    congr 1
    dsimp only [L]
    field_simp [hL.ne']
  have hFactor : q * (1 - 1 / (2 * L)) ≤ Real.exp (-(1 : ℝ) / (8 * L)) := by
    have hE := Real.add_one_le_exp (-(1 / (2 * L)))
    have h₁ : 1 - 1 / (2 * L) ≤ Real.exp (-(1 / (2 * L))) := by linarith only [hE]
    refine (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hLog : Real.log 2 ≤ 3 / 4 := Real.log_two_lt_d9.le.trans (by norm_num)
    have h := div_le_div_of_nonneg_right hLog (show 0 ≤ 2 * L by positivity)
    have he : (3 / 4 : ℝ) / (2 * L) - 1 / (2 * L) = -(1 : ℝ) / (8 * L) := by
      field_simp [hL.ne']
      ring
    linarith only [h, he]
  have hNonneg : 0 ≤ 1 - 1 / (2 * L) := sub_nonneg.mpr (
    (div_le_iff₀ (by positivity : 0 < 2 * L)).mpr (by linarith only [hL₁]))
  apply hFrac.trans ((pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hNonneg) hFactor n).trans_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  ring

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
