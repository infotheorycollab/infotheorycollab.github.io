import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ReturnWordLaw
import Mathlib.Topology.Algebra.InfiniteSum.Real
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FirstReturnLaw
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovFirstHitBlocks

/-! The positive first-hit law of the Markov chain, normalized over
its finite path prefixes and excursion interiors. -/

noncomputable section

open Filter Finset
open scoped BigOperators ENNReal Topology
open scoped ENNReal

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Mass of the words which avoid the target in their first `n` transitions. -/
def hitAvoidanceMass {s : ℕ} (M : PosMarkov s) (start target : Fin s) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin s, if ∀ k, w k ≠ target then (markovSuffixPMF M n start w).toReal else 0

/-- Mass of the words whose first positive visit to the target occurs
after exactly `n+1` transitions. -/
def positiveHitAtMass {s : ℕ} (M : PosMarkov s) (start target : Fin s) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin s, if ∀ k, w k ≠ target then
    (markovSuffixPMF M (n + 1) start (Fin.snoc w target)).toReal else 0

private theorem hitAvoidanceMass_zero {s : ℕ} (M : PosMarkov s) (i j : Fin s) :
    hitAvoidanceMass M i j 0 = 1 := by
  have hUnique : ∀ w : Fin 0 → Fin s, w = Fin.elim0 := fun w => funext fun k => k.elim0
  simp [hitAvoidanceMass, hUnique, markovSuffixPMF]

private theorem hitAvoidanceMass_nonneg {s : ℕ} (M : PosMarkov s) (i j : Fin s) (n : ℕ) :
    0 ≤ hitAvoidanceMass M i j n := by
  exact Finset.sum_nonneg fun w _ => by split_ifs <;> positivity

private theorem positiveHitAtMass_nonneg {s : ℕ} (M : PosMarkov s) (i j : Fin s) (n : ℕ) :
    0 ≤ positiveHitAtMass M i j n := by
  exact Finset.sum_nonneg fun w _ => by split_ifs <;> positivity

/-- Surviving and hitting partition every surviving prefix's possible
next letters. -/
theorem hitAvoidanceMass_split {s : ℕ} (M : PosMarkov s) (i j : Fin s) (n : ℕ) :
    hitAvoidanceMass M i j (n + 1) + positiveHitAtMass M i j n = hitAvoidanceMass M i j n := by
  unfold hitAvoidanceMass positiveHitAtMass
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin s)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.snocEquiv_apply, snoc_avoids_iff]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hW : ∀ k, w k ≠ j
  · simp only [markovSuffixPMF_snoc_real]
    let p := (markovSuffixPMF M n i w).toReal
    let Q (l : Fin s) := p * M.P ((List.ofFn w).getLastD i) l
    let avoids := ∀ k : Fin n, w k ≠ j
    have hAvoids : avoids := hW
    change (∑ l, if l ≠ j ∧ avoids then Q l else 0) + (if avoids then Q j else 0) =
      (if avoids then p else 0)
    have hSelectAvoids (l : Fin s) : (if l ≠ j ∧ avoids then Q l else 0) =
        (if l ≠ j then Q l else 0) := by
      by_cases hl : l ≠ j
      · rw [ite_eq_left ⟨hl, hAvoids⟩, ite_eq_left hl]
      · rw [ite_eq_right (fun h => hl h.1), ite_eq_right hl]
    simp only [hSelectAvoids, ite_eq_left hAvoids]
    have hTerms (l : Fin s) : (if l ≠ j then Q l else 0) = Q l - (if l = j then Q l else 0) := by
      by_cases hl : l = j <;> simp [hl]
    simp_rw [hTerms, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      sub_add_cancel]
    dsimp [Q]
    rw [← Finset.mul_sum, M.row_sum, mul_one]
  · simp [hW]

/-- A positive entry in every row gives a geometric bound for avoiding
the target, uniformly over the initial state. -/
theorem hitAvoidanceMass_le_geometric {s : ℕ} (M : PosMarkov s) (i j : Fin s) (n : ℕ) :
    hitAvoidanceMass M i j n ≤ (1 - M.eps) ^ n := by
  have hEps : M.eps ≤ 1 := (M.eps_le j j).trans (M.P_lt_one j j).le
  induction n with
  | zero => simp [hitAvoidanceMass_zero]
  | succ n ih =>
    have hIncoming : M.eps * hitAvoidanceMass M i j n ≤ positiveHitAtMass M i j n := by
      unfold hitAvoidanceMass positiveHitAtMass
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases hw : ∀ k, w k ≠ j
      · rw [ite_eq_left hw, ite_eq_left hw, markovSuffixPMF_snoc_real, mul_comm M.eps]
        exact mul_le_mul_of_nonneg_left (M.eps_le _ _) ENNReal.toReal_nonneg
      · simp [hw]
    rw [pow_succ']
    calc
      _ ≤ (1 - M.eps) * hitAvoidanceMass M i j n := by
        nlinarith [hitAvoidanceMass_split M i j n]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hEps)

/-- Summing the finite first-hit law gives total mass one. -/
theorem positiveHitAtMass_hasSum {s : ℕ} (M : PosMarkov s) (i j : Fin s) :
    HasSum (positiveHitAtMass M i j) 1 := by
  have hEps : M.eps ≤ 1 := (M.eps_le j j).trans (M.P_lt_one j j).le
  have hDecay : Tendsto (hitAvoidanceMass M i j) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hEps) (by linarith [M.eps_pos]))
      (hitAvoidanceMass_nonneg M i j) (hitAvoidanceMass_le_geometric M i j)
  have hPart (n : ℕ) : ∑ k ∈ Finset.range n, positiveHitAtMass M i j k = 1 - hitAvoidanceMass M i j n := by
    induction n with
    | zero => simp [hitAvoidanceMass_zero]
    | succ n ih => rw [Finset.sum_range_succ, ih]; linarith [hitAvoidanceMass_split M i j n]
  apply (hasSum_iff_tendsto_nat_of_nonneg (positiveHitAtMass_nonneg M i j) 1).mpr
  simpa only [← hPart, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hDecay

/-- The complete positive first-hit word consists of its interior length
and letters. The ending letter is the chosen target. -/
abbrev PositiveHitWord (s : ℕ) := Σ n : ℕ, Fin n → Fin s

def positiveHitWordWeight {s : ℕ} (M : PosMarkov s) (i j : Fin s) (w : PositiveHitWord s) : ℝ≥0∞ :=
  if ∀ k, w.2 k ≠ j then markovSuffixPMF M (w.1 + 1) i (Fin.snoc w.2 j) else 0

theorem positiveHitWordWeight_total {s : ℕ} (M : PosMarkov s) (i j : Fin s) :
    (∑' w, positiveHitWordWeight M i j w) = 1 := by
  rw [tsum_sigma']
  have hSlice (n : ℕ) :
      (∑' w : Fin n → Fin s, positiveHitWordWeight M i j ⟨n, w⟩) =
        ENNReal.ofReal (positiveHitAtMass M i j n) := by
    rw [tsum_fintype, positiveHitAtMass, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun w _ => ?_
      unfold positiveHitWordWeight
      split_ifs
      · exact (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
      · simp
    · intro w _
      split_ifs <;> positivity
  simp_rw [hSlice]
  rw [← ENNReal.ofReal_tsum_of_nonneg (positiveHitAtMass_nonneg M i j)
    (positiveHitAtMass_hasSum M i j).summable, (positiveHitAtMass_hasSum M i j).tsum_eq,
    ENNReal.ofReal_one]

/-- Probability law of the full first-hit path from `i` to `j`. -/
def positiveHitWordPMF {s : ℕ} (M : PosMarkov s) (i j : Fin s) : PMF (PositiveHitWord s) :=
  ⟨positiveHitWordWeight M i j, by
    simpa only [positiveHitWordWeight_total] using
      (CompleteLattice.summable (f := positiveHitWordWeight M i j)).hasSum⟩

private theorem markovHitPathProduct_nonneg {s : ℕ} (M : PosMarkov s) (i : Fin s) (w : List (Fin s)) :
    0 ≤ transitionPathProduct M i w := by
  induction w generalizing i with
  | nil => simp [transitionPathProduct]
  | cons j w ih => exact mul_nonneg (M.pos i j).le (ih j)

private def hitInteriorWeight {s : ℕ} (M : PosMarkov s) (i j : Fin s) (w : List (Fin s)) : ℝ≥0∞ :=
  if j ∉ w then ENNReal.ofReal (transitionPathProduct M i (w ++ [j])) else 0

private theorem hitInteriorWeight_ofFn {s : ℕ} (M : PosMarkov s) (i j : Fin s)
    (w : PositiveHitWord s) : hitInteriorWeight M i j (List.ofFn w.2) = positiveHitWordWeight M i j w := by
  have hAvoid : j ∉ List.ofFn w.2 ↔ ∀ k, w.2 k ≠ j := by
    simp [List.mem_ofFn', Set.mem_range]
  rw [hitInteriorWeight, positiveHitWordWeight]
  by_cases h : ∀ k, w.2 k ≠ j
  · rw [ite_eq_left (hAvoid.mpr h), ite_eq_left h]
    have hEq := markovSuffixPMF_real_eq_pathProduct M i (Fin.snoc w.2 j)
    rw [List.ofFn_succ'] at hEq
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append] at hEq
    rw [← hEq, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  · rw [ite_eq_right (h ∘ hAvoid.mp), ite_eq_right h]

/-- Complete interior words of a positive hit have total probability one. -/
theorem positiveHitInteriorWeight_total {s : ℕ} (M : PosMarkov s) (i j : Fin s) :
    (∑' w : ReturnInterior j, ENNReal.ofReal (transitionPathProduct M i (w.val ++ [j]))) = 1 := by
  have hSup : (hitInteriorWeight M i j).support ⊆ {w | j ∉ w} := by
    intro w hw
    by_contra h
    exact hw (if_neg h)
  calc
    _ = ∑' w : ReturnInterior j, hitInteriorWeight M i j w.val := by
      exact tsum_congr fun w => (if_pos w.property).symm
    _ = ∑' w : List (Fin s), hitInteriorWeight M i j w := tsum_subtype_eq_of_support_subset hSup
    _ = ∑' w : PositiveHitWord s, positiveHitWordWeight M i j w := by
      rw [← Equiv.tsum_eq (List.equivSigmaTuple (α := Fin s)).symm (hitInteriorWeight M i j)]
      exact tsum_congr (hitInteriorWeight_ofFn M i j)
    _ = 1 := positiveHitWordWeight_total M i j

/-- The first-hit law expressed on the allowed interior words. -/
def positiveHitInteriorPMF {s : ℕ} (M : PosMarkov s) (i j : Fin s) : PMF (ReturnInterior j) :=
  ⟨fun w => ENNReal.ofReal (transitionPathProduct M i (w.val ++ [j])), by
    simpa only [positiveHitInteriorWeight_total] using
      (CompleteLattice.summable : Summable (fun w : ReturnInterior j =>
        ENNReal.ofReal (transitionPathProduct M i (w.val ++ [j])))).hasSum⟩

/-- The weights on interior words are precisely the Markov transition products. -/
theorem positiveHitInteriorPMF_apply_real {s : ℕ} (M : PosMarkov s) (i j : Fin s)
    (w : ReturnInterior j) :
    (positiveHitInteriorPMF M i j w).toReal = transitionPathProduct M i (w.val ++ [j]) :=
  ENNReal.toReal_ofReal (markovHitPathProduct_nonneg M i _)

/-- The first-return scalar increment is the cost of a return interior
under this normalized path law. -/
theorem positiveHitInteriorPMF_return_cost_map {s : ℕ} (M : PosMarkov s) (j : Fin s) :
    (positiveHitInteriorPMF M j j).map (fun w => markovWalkCost M j (w.val ++ [j])) = firstReturnCostPMF M j := by
  classical
  ext x
  rw [firstReturnCostPMF, PMF.map_apply, PMF.map_apply]
  let f (w : List (Fin s)) := if x = markovWalkCost M j (w ++ [j]) then hitInteriorWeight M j j w else 0
  have hSup : f.support ⊆ {w | j ∉ w} := by
    intro w hw
    by_contra h
    change ¬ (j ∉ w) at h
    apply hw
    simp [f, hitInteriorWeight, not_not.mp h]
  calc
    _ = ∑' w : ReturnInterior j, f w.val := by
      refine tsum_congr fun w => ?_
      change (if x = markovWalkCost M j (w.val ++ [j]) then
        ENNReal.ofReal (transitionPathProduct M j (w.val ++ [j])) else 0) = f w.val
      simp only [f, hitInteriorWeight, ite_eq_left w.property]
    _ = ∑' w : List (Fin s), f w := tsum_subtype_eq_of_support_subset hSup
    _ = _ := by
      rw [← Equiv.tsum_eq (List.equivSigmaTuple (α := Fin s)).symm f]
      exact tsum_congr fun w => by
        change (if x = markovWalkCost M j (List.ofFn w.2 ++ [j]) then
          hitInteriorWeight M j j (List.ofFn w.2) else 0) = _
        rw [hitInteriorWeight_ofFn]
        rfl

end InfoTheory.PaperProofs.MarkovLz78Oscillations
