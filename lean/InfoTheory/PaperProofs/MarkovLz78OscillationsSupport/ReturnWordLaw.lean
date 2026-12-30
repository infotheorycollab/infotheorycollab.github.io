import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovWordPath
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ReturnOccupation

/-! The first-return survivor row is the actual law on finite Markov
words restricted to paths which have yet to return. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Finite-word mass at a specified endpoint before first positive return. -/
def returnWordMass {s : ℕ} (M : PosMarkov s) (j : Fin s) (n : ℕ) (i : Fin s) : ℝ :=
  ∑ w : Fin n → Fin s, if (∀ k, w k ≠ j) ∧ (List.ofFn w).getLastD j = i then
    (markovSuffixPMF M n j w).toReal else 0

theorem snoc_avoids_iff {s n : ℕ} (w : Fin n → Fin s) (i j : Fin s) :
    (∀ k : Fin (n + 1), (Fin.snoc w i : Fin (n + 1) → Fin s) k ≠ j) ↔ i ≠ j ∧ ∀ k, w k ≠ j := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h k => ?_⟩
  · simpa only [Fin.snoc_last] using h (Fin.last n)
  · intro k
    simpa only [Fin.snoc_castSucc] using h k.castSucc
  · refine Fin.lastCases ?_ (fun k => ?_) k
    · simpa only [Fin.snoc_last] using h.1
    · simpa only [Fin.snoc_castSucc] using h.2 k

theorem snoc_getLastD {s n : ℕ} (w : Fin n → Fin s) (i j : Fin s) :
    (List.ofFn (Fin.snoc w i)).getLastD j = i := by
  rw [List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  simp

/-- The killed-matrix row is exactly the finite-word probability of
the surviving paths, with no abstract survival law hypothesis. -/
theorem returnWordMass_eq_survivor {s : ℕ} (M : PosMarkov s) (j : Fin s) (n : ℕ) (i : Fin s) :
    returnWordMass M j n i = returnSurvivor M j n i := by
  induction n generalizing i with
  | zero =>
    by_cases h : i = j
    · subst i
      have hUnique : ∀ w : Fin 0 → Fin s, w = Fin.elim0 := fun w => funext fun k => k.elim0
      simp [returnWordMass, returnSurvivor, hUnique, markovSuffixPMF]
    · simp [returnWordMass, returnSurvivor, h, Ne.symm h]
  | succ n ih =>
    unfold returnWordMass
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin s)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    simp only [Fin.snocEquiv_apply, snoc_avoids_iff, snoc_getLastD, markovSuffixPMF_snoc_real,
      returnSurvivor]
    by_cases hi : i = j
    · subst i
      simp only [ite_true]
      refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l = j <;> simp [hl]
    · rw [ite_eq_right hi, PosMarkov.vecMul]
      simp_rw [← ih, returnWordMass, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hv : ∀ k, w k ≠ j
      · let last := (List.ofFn w).getLastD j
        calc
          _ = (markovSuffixPMF M n j w).toReal * M.P last i := by
            rw [Finset.sum_eq_single i]
            · simp [hi, hv, last]
            · intro l _ hl
              simp [hl]
            · simp
          _ = _ := by
            symm
            rw [Finset.sum_eq_single last]
            · simp [last, hv]
            · intro l _ hl
              have hn : (List.ofFn w).getLastD j ≠ l := Ne.symm hl
              simp only [hn, and_false, ite_false, zero_mul]
            · simp
      · simp [hv]


/-- Probability of the first positive return at time `n+1`, expressed
by the actual finite path law. -/
def firstReturnAtMass {s : ℕ} (M : PosMarkov s) (j : Fin s) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin s, if ∀ k, w k ≠ j then
    (markovSuffixPMF M (n + 1) j (Fin.snoc w j)).toReal else 0

theorem firstReturnAtMass_eq_incoming {s : ℕ} (M : PosMarkov s) (j : Fin s) (n : ℕ) :
    firstReturnAtMass M j n = M.vecMul (returnSurvivor M j n) j := by
  unfold firstReturnAtMass PosMarkov.vecMul
  simp_rw [← returnWordMass_eq_survivor, returnWordMass, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  let last := (List.ofFn w).getLastD j
  by_cases h : ∀ k, w k ≠ j
  · rw [ite_eq_left h, markovSuffixPMF_snoc_real]
    symm
    rw [Finset.sum_eq_single last]
    · simp [last, h]
    · intro i _ hi
      have hn : (List.ofFn w).getLastD j ≠ i := Ne.symm hi
      simp only [hn, and_false, ite_false, zero_mul]
    · simp
  · simp [h]

/-- The first positive return is finite with probability one. -/
theorem firstReturnAtMass_total {s : ℕ} (M : PosMarkov s) (j : Fin s) :
    (∑' n, firstReturnAtMass M j n) = 1 := by
  simp only [firstReturnAtMass_eq_incoming, PosMarkov.vecMul]
  rw [Summable.tsum_finsetSum (fun i _ => (returnSurvivor_summable M j i).mul_right (M.P i j))]
  simp_rw [tsum_mul_right]
  change (∑ i, returnOccupation M j i * M.P i j) = 1
  simp_rw [returnOccupation_eq_stationary, div_mul_eq_mul_div, ← Finset.sum_div]
  have hStat := congrFun M.pi_stationary j
  change (∑ i, M.pi i * M.P i j) = M.pi j at hStat
  rw [hStat, div_self (M.pi_pos j).ne']

end InfoTheory.PaperProofs.MarkovLz78Oscillations
