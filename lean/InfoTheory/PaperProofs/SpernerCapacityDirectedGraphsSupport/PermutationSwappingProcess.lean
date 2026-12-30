import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.CitedInputs
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! The permutation swapping process from Harris–Srinivasan, Section 2. -/

noncomputable section

open Filter
open scoped BigOperators Classical ENNReal Topology

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Uniformly sample one label from a nonempty finite set. -/
def uniformFiniteSample {V : Type*} (S : Finset V) (hS : S.Nonempty) : PMF V :=
  PMF.ofFinset (fun v => if v ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) S (by
    have h0 : (S.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hS.card_ne_zero
    calc
      _ = ∑ _v ∈ S, (S.card : ℝ≥0∞)⁻¹ := by
        exact Finset.sum_congr rfl fun v hv => ite_eq_left hv
      _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel h0 (by simp)]) (by
    intro v hv
    exact ite_eq_right hv)

/-- Resample the named domains of a single permutation. Earlier named
domains are excluded from later random swap choices. -/
def swapPermutationDomains {n : ℕ} (π : Equiv.Perm (Fin n)) (used : Finset (Fin n)) :
    List (Fin n) → PMF (Equiv.Perm (Fin n))
  | [] => PMF.pure π
  | x :: xs =>
    let available := Finset.univ \ used
    if h : available.Nonempty then
      (uniformFiniteSample available h).bind fun y =>
        swapPermutationDomains ((Equiv.swap x y).trans π) (insert x used) xs
    else PMF.pure π

/-- The domains prescribed by a canonical atom, in increasing order in each
permutation. -/
def swapAtomDomains {n k : ℕ} (A : Finset (Fin k × Fin n × Fin n)) (i : Fin k) :
    List (Fin n) :=
  (List.finRange n).filter fun x =>
    (List.finRange n).any fun y => decide ((i, x, y) ∈ A)

theorem mem_swapAtomDomains {n k : ℕ} (A : Finset (Fin k × Fin n × Fin n))
    (i : Fin k) (x : Fin n) :
    x ∈ swapAtomDomains A i ↔ ∃ y : Fin n, (i, x, y) ∈ A := by
  simp [swapAtomDomains, List.any_eq_true, List.mem_finRange]

theorem swapAtomDomains_length_le {n k : ℕ} (A : Finset (Fin k × Fin n × Fin n))
    (i : Fin k) : (swapAtomDomains A i).length ≤ n := by
  unfold swapAtomDomains
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

/-- Make the random swaps separately in each coordinate of a bad atom. -/
def resamplePermutationAtom {n k : ℕ} (A : Finset (Fin k × Fin n × Fin n))
    (π : Fin k → Equiv.Perm (Fin n)) : PMF (Fin k → Equiv.Perm (Fin n)) :=
  (List.finRange k).foldl (fun law i =>
    law.bind fun σ => (swapPermutationDomains (σ i) ∅ (swapAtomDomains A i)).map
      (fun τ => Function.update σ i τ)) (PMF.pure π)


/-- The distribution at time zero is uniform on tuples. The process is
absorbing when the selector returns no bad atom. -/
def permutationSwapLaw {n k : ℕ} {ι : Type*} (P : ι → Finset (Fin k × Fin n × Fin n))
    (select : (Fin k → Equiv.Perm (Fin n)) → Option ι) :
    ℕ → PMF (Fin k → Equiv.Perm (Fin n))
  | 0 => uniformFiniteSample Finset.univ (Finset.univ_nonempty (α := Fin k → Equiv.Perm (Fin n)))
  | t + 1 => (permutationSwapLaw P select t).bind fun π =>
    match select π with
    | none => PMF.pure π
    | some a => resamplePermutationAtom (P a) π

/-- The initial tuple law gives exactly the normalized finite probability
used in the manuscript's local-lemma estimates. -/
theorem permutationSwapLaw_zero_event {n k : ℕ} {ι : Type*}
    (P : ι → Finset (Fin k × Fin n × Fin n))
    (select : (Fin k → Equiv.Perm (Fin n)) → Option ι)
    (E : (Fin k → Equiv.Perm (Fin n)) → Prop) :
    ((permutationSwapLaw P select 0).toOuterMeasure {π | E π}).toReal = permProb n k E := by
  unfold permProb
  let Ω := Fin k → Equiv.Perm (Fin n)
  let U : Finset Ω := Finset.univ
  let S (decide : DecidablePred E) := @Finset.filter Ω E decide U
  have hMeasure (decide : DecidablePred E) :
      ((permutationSwapLaw P select 0).toOuterMeasure {π | E π}).toReal =
        ((S decide).card : ℝ) / (Fintype.card Ω : ℝ) := by
    have hSet : ((S decide : Finset Ω) : Set Ω) = {π | E π} := by
      ext π
      change π ∈ S decide ↔ E π
      exact (@Finset.mem_filter Ω E decide U π).trans (by simp [U])
    rw [← hSet, PMF.toOuterMeasure_apply_finset]
    have hTerm (π : Ω) :
        permutationSwapLaw P select 0 π = (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
      simp [permutationSwapLaw, uniformFiniteSample, Ω]
    simp only [hTerm, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, div_eq_mul_inv]
  exact hMeasure _

/-- The sum of continuation probabilities is the expected iteration count
of the absorbing swapping process. -/
def permutationSwapExpectedIterations {n k : ℕ} {ι : Type*}
    (P : ι → Finset (Fin k × Fin n × Fin n))
    (select : (Fin k → Equiv.Perm (Fin n)) → Option ι) : ℝ≥0∞ :=
  ∑' t : ℕ, (permutationSwapLaw P select t).toOuterMeasure {π | (select π).isSome = true}

/-- Finite expected iterations imply that the probability of still having
a bad event tends to zero. -/
theorem permutationSwapLaw_continuation_tendsto_zero {n k : ℕ} {ι : Type*}
    (P : ι → Finset (Fin k × Fin n × Fin n))
    (select : (Fin k → Equiv.Perm (Fin n)) → Option ι)
    (h : permutationSwapExpectedIterations P select < ∞) :
    Tendsto (fun t : ℕ => (permutationSwapLaw P select t).toOuterMeasure
      {π | (select π).isSome = true}) atTop (𝓝 0) :=
  ENNReal.tendsto_atTop_zero_of_tsum_ne_top h.ne

/-- The published Theorem 6.1 applied to an arbitrary selection oracle for
currently true canonical events. Summing per-event expected counts gives
the bound on total expected iterations. -/
structure HarrisSrinivasanSwapInput where
  expectedIterations_le :
    ∀ {n k : ℕ} {ι : Type*} [Fintype ι] (P : ι → Finset (Fin k × Fin n × Fin n))
      (select : (Fin k → Equiv.Perm (Fin n)) → Option ι) (x : ι → ℝ),
      (∀ a, ∃ π, permCanonicalEvent (P a) π) →
      (∀ π a, select π = some a → permCanonicalEvent (P a) π) →
      (∀ π, select π = none → ∀ a, ¬ permCanonicalEvent (P a) π) →
      (∀ a, 0 < x a ∧ x a < 1) →
      (∀ a, permProb n k (permCanonicalEvent (P a)) ≤
        x a * ∏ b ∈ (permClosedNhd P a).erase a, (1 - x b)) →
      permutationSwapExpectedIterations P select ≤ ENNReal.ofReal (∑ a, x a / (1 - x a))

/-- Without bad events there are no resampling iterations. -/
theorem permutationSwapExpectedIterations_empty (n k : ℕ)
    (P : Empty → Finset (Fin k × Fin n × Fin n)) :
    permutationSwapExpectedIterations P (fun _ => none) = 0 := by
  simp [permutationSwapExpectedIterations]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
