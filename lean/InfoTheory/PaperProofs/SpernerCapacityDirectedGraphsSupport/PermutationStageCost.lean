import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationScanCost
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationSwappingProcess

/-! Polynomial scan and swap counts for a concrete degree-reduction stage. -/

noncomputable section

open scoped BigOperators Classical ENNReal
open InfoTheory

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The stage's threshold inequality also gives a linear bound on the
number of permutations required in the stage. -/
theorem coverStagePermCount_le {d k t : ℕ} {p : ℝ}
    (hd : 1 ≤ d) (ht : 1 ≤ t) (hp0 : 0 ≤ p) (hp : p ≤ 3 / 4)
    (hBudget : (t : ℝ) ≤ (d : ℝ) * p ^ k * (1 + 5 * (d : ℝ) ^ (-(1 / 8 : ℝ)))) :
    k ≤ 18 * d := by
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hE := Real.rpow_le_one_of_one_le_of_nonpos hD1 (by norm_num : -(1 / 8 : ℝ) ≤ 0)
  have hPow : (d : ℝ) * p ^ k ≤ (d : ℝ) * (3 / 4 : ℝ) ^ k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hp _) (Nat.cast_nonneg _)
  have hOne : 1 ≤ 6 * (d : ℝ) * (3 / 4 : ℝ) ^ k := by
    calc
      _ ≤ (t : ℝ) := by exact_mod_cast ht
      _ ≤ _ := hBudget
      _ ≤ (d : ℝ) * (3 / 4 : ℝ) ^ k * 6 :=
        mul_le_mul hPow (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hInv : (4 / 3 : ℝ) ^ k ≤ 6 * (d : ℝ) := by
    apply (mul_le_mul_iff_right₀ (pow_pos (by norm_num : 0 < (3 / 4 : ℝ)) k)).mp
    rw [← mul_pow]
    convert hOne using 1 <;> norm_num <;> ring
  have hBern := one_add_mul_sub_le_pow (by norm_num : (-1 : ℝ) ≤ 4 / 3) k
  have hNat : (k : ℝ) ≤ 18 * (d : ℝ) := by linarith only [hBern, hInv]
  exact_mod_cast hNat

/-- A full scan of a large-degree stage uses at most a cubic number of
demand and tournament lookups. -/
theorem coverStage_scanLookups_le {n d k t : ℕ} {p : ℝ} (T H : DiGraph (Fin n))
    [DecidableRel T.edge] [DecidableRel H.edge] (π : Fin k → Equiv.Perm (Fin n))
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hdN : d ≤ 2 * (n - 1))
    (ht : 1 ≤ t) (hp0 : 0 ≤ p) (hp : p ≤ 3 / 4)
    (hBudget : (t : ℝ) ≤ (d : ℝ) * p ^ k * (1 + 5 * (d : ℝ) ^ (-(1 / 8 : ℝ)))) :
    residualDegreeFullScanLookups T H π ≤ 74 * n ^ 3 := by
  have hCount := coverStagePermCount_le hd ht hp0 hp hBudget
  have hKn : k + 1 ≤ 37 * n := by omega
  calc
    _ ≤ 2 * n ^ 2 * (k + 1) := residualDegreeFullScanLookups_le T H π
    _ ≤ 2 * n ^ 2 * (37 * n) := Nat.mul_le_mul_left _ hKn
    _ = _ := by ring

/-- One atom resampling draws at most one label per listed domain. -/
theorem swapAtomDraws_le {n k : ℕ} (A : Finset (Fin k × Fin n × Fin n)) :
    (∑ i : Fin k, (swapAtomDomains A i).length) ≤ k * n := by
  calc
    _ ≤ ∑ _i : Fin k, n := Finset.sum_le_sum fun i _ => swapAtomDomains_length_le A i
    _ = _ := by simp


/-- The expected sum of lookup costs at the steps that resample an atom. -/
def permutationSwapExpectedActiveLookups {n k : ℕ} {ι : Type*}
    (P : ι → Finset (Fin k × Fin n × Fin n))
    (select : (Fin k → Equiv.Perm (Fin n)) → Option ι)
    (cost : (Fin k → Equiv.Perm (Fin n)) → ℕ) : ℝ≥0∞ :=
  ∑' t : ℕ, ∑ π : Fin k → Equiv.Perm (Fin n),
    if (select π).isSome then (cost π : ℝ≥0∞) * permutationSwapLaw P select t π else 0

/-- A uniform cost bound at each active state multiplies the expected
number of resampling iterations. -/
theorem permutationSwapExpectedActiveLookups_le {n k : ℕ} {ι : Type*}
    (P : ι → Finset (Fin k × Fin n × Fin n))
    (select : (Fin k → Equiv.Perm (Fin n)) → Option ι)
    (cost : (Fin k → Equiv.Perm (Fin n)) → ℕ) (budget : ℕ)
    (hCost : ∀ π, cost π ≤ budget) :
    permutationSwapExpectedActiveLookups P select cost ≤
      (budget : ℝ≥0∞) * permutationSwapExpectedIterations P select := by
  unfold permutationSwapExpectedActiveLookups permutationSwapExpectedIterations
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro t
  change (∑ π : Fin k → Equiv.Perm (Fin n),
    if (select π).isSome then (cost π : ℝ≥0∞) * permutationSwapLaw P select t π else 0) ≤
    (budget : ℝ≥0∞) * (permutationSwapLaw P select t).toOuterMeasure {π | (select π).isSome = true}
  rw [PMF.toOuterMeasure_apply_fintype, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro π _
  by_cases h : (select π).isSome = true
  · simp only [h, ite_true, Set.indicator_of_mem (show π ∈ {σ | (select σ).isSome = true} from h)]
    have hCast : (cost π : ℝ≥0∞) ≤ budget := by exact_mod_cast hCost π
    gcongr
  · simp [h]


/-- A sequence of positive degree bounds with a halving at each stage
uses fewer stages than its first degree bound. -/
theorem coverStageCount_lt_initialDegree {L : ℕ} (d : ℕ → ℕ)
    (hPositive : ∀ i ≤ L, 1 ≤ d i) (hHalve : ∀ i < L, 2 * d (i + 1) ≤ d i) :
    L < d 0 := by
  have h : ∀ i ≤ L, d i + i ≤ d 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hNext := hPositive (i + 1) hi
      have hHalf := hHalve i (by omega)
      have hPrev := ih (by omega)
      omega
  have hLast := h L le_rfl
  have hPos := hPositive L le_rfl
  omega

/-- Uniform bounds on conditional stage costs sum over a capped execution.
A loopless (n)-vertex demand graph can start at degree at most (2(n-1)). -/
theorem coverStageExpectedBudget_le {n L : ℕ} (d : ℕ → ℕ) (expected : ℕ → ℝ≥0∞)
    (hInitial : d 0 ≤ 2 * (n - 1)) (hPositive : ∀ i ≤ L, 1 ≤ d i)
    (hHalve : ∀ i < L, 2 * d (i + 1) ≤ d i) {budget : ℝ≥0∞}
    (hCost : ∀ i < L, expected i ≤ budget) :
    (∑ i ∈ Finset.range L, expected i) ≤ ((2 * n : ℕ) : ℝ≥0∞) * budget := by
  have hL := coverStageCount_lt_initialDegree d hPositive hHalve
  have hCap : L ≤ 2 * n := by omega
  calc
    _ ≤ ∑ _i ∈ Finset.range L, budget :=
      Finset.sum_le_sum fun i hi => hCost i (Finset.mem_range.mp hi)
    _ = (L : ℝ≥0∞) * budget := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
      have hCast : (L : ℝ≥0∞) ≤ ((2 * n : ℕ) : ℝ≥0∞) := by exact_mod_cast hCap
      gcongr

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
