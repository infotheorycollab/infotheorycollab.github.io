import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovWordPath

/-! Consistency of the finite Markov word laws under removing the final letter. -/

noncomputable section

open Finset
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

theorem markovSuffixPMF_snoc {s n : ℕ} (M : PosMarkov s) (i j : Fin s)
    (w : Fin n → Fin s) :
    markovSuffixPMF M (n + 1) i (Fin.snoc w j) =
      markovSuffixPMF M n i w * ENNReal.ofReal (M.P ((List.ofFn w).getLastD i) j) := by
  calc
    _ = ENNReal.ofReal ((markovSuffixPMF M (n + 1) i (Fin.snoc w j)).toReal) :=
      (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
    _ = _ := by rw [markovSuffixPMF_snoc_real, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

/-- Marginalizing over the last transition leaves the shorter source law. -/
theorem markovSuffixPMF_init {s n : ℕ} (M : PosMarkov s) (i : Fin s) :
    ((markovSuffixPMF M (n + 1) i).map (fun w => Fin.init w)) = markovSuffixPMF M n i := by
  classical
  ext w
  rw [PMF.map_apply, tsum_fintype,
    ← (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin s)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.snocEquiv_apply, Fin.init_snoc]
  have hSingle (j : Fin s) :
      (∑ v : Fin n → Fin s, if w = v then markovSuffixPMF M (n + 1) i (Fin.snoc v j) else 0) =
        markovSuffixPMF M (n + 1) i (Fin.snoc w j) := by simp
  simp_rw [hSingle, markovSuffixPMF_snoc, ← Finset.mul_sum]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (M.pos _ j).le), M.row_sum,
    ENNReal.ofReal_one, mul_one]


/-- Every prefix marginal has the shorter Markov source law. -/
theorem markovSuffixPMF_prefix {s : ℕ} (M : PosMarkov s) (i : Fin s)
    {n k : ℕ} (h : k ≤ n) :
    ((markovSuffixPMF M n i).map (fun w j => w (Fin.castLE h j))) =
      markovSuffixPMF M k i := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    have hId : (fun (w : Fin 0 → Fin s) j => w (Fin.castLE h j)) = id := by
      funext w j
      exact j.elim0
    rw [hId, PMF.map_id]
  | succ n ih =>
    by_cases h' : k ≤ n
    · have hCompose : (fun (w : Fin (n + 1) → Fin s) j => w (Fin.castLE h j)) =
          (fun (w : Fin n → Fin s) (j : Fin k) => w (Fin.castLE h' j)) ∘ Fin.init := by
        funext w j
        rfl
      rw [hCompose, ← PMF.map_comp, markovSuffixPMF_init, ih h']
    · obtain rfl : k = n + 1 := by omega
      have hId : (fun (w : Fin (n + 1) → Fin s) j => w (Fin.castLE h j)) = id := by
        funext w j
        rfl
      rw [hId, PMF.map_id]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
