import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.Defs

/-! First-return occupation for a finite positive Markov source.
The killed chain keeps the initial visit and discards every later
transition into the target state. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The time-`n` row for paths which have yet to return to the initial
state. The row at zero is the initial point mass. -/
def returnSurvivor {s : ℕ} (M : PosMarkov s) (j : Fin s) : ℕ → Fin s → ℝ
  | 0 => fun i => if i = j then 1 else 0
  | n + 1 => fun i => if i = j then 0 else M.vecMul (returnSurvivor M j n) i

private theorem returnSurvivor_nonneg {s : ℕ} (M : PosMarkov s) (j : Fin s) :
    ∀ n i, 0 ≤ returnSurvivor M j n i := by
  intro n
  induction n with
  | zero => intro i; simp only [returnSurvivor]; split <;> norm_num
  | succ n ih =>
    intro i
    by_cases hij : i = j
    · simp [returnSurvivor, hij]
    · simp only [returnSurvivor, hij, ite_false, PosMarkov.vecMul]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih k) (M.pos k i).le

private theorem sum_vecMul_return {s : ℕ} (M : PosMarkov s) (v : Fin s → ℝ) :
    ∑ i, M.vecMul v i = ∑ i, v i := by
  simp only [PosMarkov.vecMul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, M.row_sum, mul_one]

private theorem returnSurvivor_succ_mass {s : ℕ} (M : PosMarkov s) (j : Fin s) (n : ℕ) :
    (∑ i, returnSurvivor M j (n + 1) i) =
      (∑ i, returnSurvivor M j n i) - M.vecMul (returnSurvivor M j n) j := by
  have hTerm (i : Fin s) :
      returnSurvivor M j (n + 1) i = M.vecMul (returnSurvivor M j n) i -
        (if i = j then M.vecMul (returnSurvivor M j n) i else 0) := by
    by_cases h : i = j <;> simp [returnSurvivor, h]
  simp_rw [hTerm, Finset.sum_sub_distrib, sum_vecMul_return, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Positive transition probabilities give a geometric survival bound. -/
theorem returnSurvivor_mass_bound {s : ℕ} (M : PosMarkov s) (j : Fin s) :
    ∀ n, (∑ i, returnSurvivor M j n i) ≤ (1 - M.eps) ^ n := by
  have hEpsLe : M.eps ≤ 1 := (M.eps_le j j).trans (M.P_lt_one j j).le
  intro n
  induction n with
  | zero => simp [returnSurvivor, Finset.sum_ite_eq']
  | succ n ih =>
    have hIncoming : M.eps * ∑ i, returnSurvivor M j n i ≤
        M.vecMul (returnSurvivor M j n) j := by
      rw [Finset.mul_sum, PosMarkov.vecMul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm M.eps]
      exact mul_le_mul_of_nonneg_left (M.eps_le i j) (returnSurvivor_nonneg M j n i)
    rw [returnSurvivor_succ_mass, pow_succ, mul_comm ((1 - M.eps) ^ n)]
    calc
      _ ≤ (1 - M.eps) * ∑ i, returnSurvivor M j n i := by linarith only [hIncoming]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hEpsLe)

theorem returnSurvivor_summable {s : ℕ} (M : PosMarkov s) (j i : Fin s) :
    Summable (fun n => returnSurvivor M j n i) := by
  have hEpsLe : M.eps ≤ 1 := (M.eps_le j j).trans (M.P_lt_one j j).le
  have hGeom : Summable (fun n : ℕ => (1 - M.eps) ^ n) :=
    summable_geometric_of_lt_one (sub_nonneg.mpr hEpsLe) (by linarith [M.eps_pos])
  exact hGeom.of_nonneg_of_le (fun n => returnSurvivor_nonneg M j n i) (fun n =>
      (Finset.single_le_sum (fun k _ => returnSurvivor_nonneg M j n k)
        (Finset.mem_univ i)).trans (returnSurvivor_mass_bound M j n))

/-- Expected visits to each state before the first positive return. -/
def returnOccupation {s : ℕ} (M : PosMarkov s) (j i : Fin s) : ℝ :=
  ∑' n, returnSurvivor M j n i

private theorem returnOccupation_self {s : ℕ} (M : PosMarkov s) (j : Fin s) :
    returnOccupation M j j = 1 := by
  rw [returnOccupation, (returnSurvivor_summable M j j).tsum_eq_zero_add]
  simp [returnSurvivor]

private theorem returnOccupation_nonneg {s : ℕ} (M : PosMarkov s) (j i : Fin s) :
    0 ≤ returnOccupation M j i :=
  tsum_nonneg (fun n => returnSurvivor_nonneg M j n i)

private theorem returnOccupation_stationary {s : ℕ} (M : PosMarkov s) (j : Fin s) :
    M.vecMul (returnOccupation M j) = returnOccupation M j := by
  have hOff (i : Fin s) (hi : i ≠ j) : M.vecMul (returnOccupation M j) i = returnOccupation M j i := by
    rw [returnOccupation, (returnSurvivor_summable M j i).tsum_eq_zero_add]
    simp only [returnSurvivor, hi, ite_false, zero_add, PosMarkov.vecMul, returnOccupation]
    simp_rw [← tsum_mul_right]
    exact (Summable.tsum_finsetSum fun k _ =>
      (returnSurvivor_summable M j k).mul_right (M.P k i)).symm
  have hSumOff : (∑ i ∈ (Finset.univ : Finset (Fin s)).erase j, M.vecMul (returnOccupation M j) i) =
      ∑ i ∈ (Finset.univ : Finset (Fin s)).erase j, returnOccupation M j i := by
    exact Finset.sum_congr rfl fun i hi => hOff i (Finset.ne_of_mem_erase hi)
  have hSum := sum_vecMul_return M (returnOccupation M j)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hSumOff] at hSum
  funext i
  by_cases hi : i = j
  · subst i
    exact add_right_cancel hSum
  · exact hOff i hi

/-- The occupation row is the stationary row divided by the stationary
mass of the recurrent state. -/
theorem returnOccupation_eq_stationary {s : ℕ} (M : PosMarkov s) (j i : Fin s) :
    returnOccupation M j i = M.pi i / M.pi j := by
  let u := returnOccupation M j
  let z := ∑ k, u k
  have hz : 0 < z := by
    have h₁ := Finset.single_le_sum (f := u) (fun k _ => returnOccupation_nonneg M j k)
      (Finset.mem_univ j)
    rw [show u j = 1 from returnOccupation_self M j] at h₁
    exact zero_lt_one.trans_le h₁
  let q : Fin s → ℝ := fun k => u k / z
  have hProb : PosMarkov.IsProbVec q := by
    refine ⟨fun k => div_nonneg (returnOccupation_nonneg M j k) hz.le, ?_⟩
    simp only [q, ← Finset.sum_div]
    exact div_self hz.ne'
  have hStat : M.vecMul q = q := by
    funext k
    simp only [q, PosMarkov.vecMul, div_mul_eq_mul_div, ← Finset.sum_div]
    exact congrArg (fun x : ℝ => x / z) (congrFun (returnOccupation_stationary M j) k)
  have hPi := M.pi_unique hProb hStat
  have hJ := congrFun hPi j
  change u j / z = M.pi j at hJ
  rw [show u j = 1 from returnOccupation_self M j] at hJ
  change u i = _
  rw [← hJ, ← congrFun hPi i]
  change u i = (u i / z) / (1 / z)
  field_simp

/-- The expected sum of transition costs up to first return is entropy
rate divided by the return state's stationary mass. -/
theorem returnOccupation_cost_mean {s : ℕ} (M : PosMarkov s) (j : Fin s) :
    (∑ i, returnOccupation M j i * M.rowEntropy i) = M.entropyRate / M.pi j := by
  simp_rw [returnOccupation_eq_stationary, div_mul_eq_mul_div, ← Finset.sum_div,
    PosMarkov.entropyRate]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
