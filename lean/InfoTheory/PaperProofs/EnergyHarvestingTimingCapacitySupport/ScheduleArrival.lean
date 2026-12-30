import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleLawFlow

/-! A fixed infinite schedule sends at its first attempt at or after the
geometric availability time. Its output law is the conditional law used
in the schedule-to-flow calculation. -/

noncomputable section

open scoped BigOperators
open Classical

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace Continuation

private lemma exists_attempt_ge (C : Continuation 0) (g : ℕ) : ∃ k, g ≤ C.s k := by
  have hn (k : ℕ) : k ≤ C.s k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
        have h : C.s k < C.s (k + 1) := C.strictMono (Nat.lt_succ_self k)
        omega
  exact ⟨g, hn g⟩

/-- First scheduled send time at or after availability `g`. -/
def firstAttempt (C : Continuation 0) (g : ℕ) : ℕ :=
  C.s (Nat.find (C.exists_attempt_ge g))

lemma firstAttempt_ge (C : Continuation 0) (g : ℕ) : g ≤ C.firstAttempt g :=
  Nat.find_spec (C.exists_attempt_ge g)

lemma firstAttempt_eq_edge (C : Continuation 0) {g : ℕ} (k : ℕ)
    (hlo : C.s k < g) (hhi : g ≤ C.s (k + 1)) :
    C.firstAttempt g = C.s (k + 1) := by
  have hle := Nat.find_min' (C.exists_attempt_ge g) hhi
  have hgt : k < Nat.find (C.exists_attempt_ge g) := by
    by_contra! h
    have hx := C.strictMono.monotone h
    exact (not_le_of_gt hlo) ((Nat.find_spec (C.exists_attempt_ge g)).trans hx)
  have heq : Nat.find (C.exists_attempt_ge g) = k + 1 := by omega
  unfold firstAttempt
  rw [heq]

lemma exists_edge_firstAttempt (C : Continuation 0) {g : ℕ} (hg : 1 ≤ g) :
    ∃ k, C.s k < g ∧ g ≤ C.s (k + 1) ∧ C.firstAttempt g = C.s (k + 1) := by
  let n := Nat.find (C.exists_attempt_ge g)
  have hn : g ≤ C.s n := Nat.find_spec (C.exists_attempt_ge g)
  have hnpos : 0 < n := by
    by_contra! h
    have hz : n = 0 := by omega
    rw [hz, C.start_eq] at hn
    omega
  refine ⟨n - 1, ?_, ?_, ?_⟩
  · have hm : n - 1 < Nat.find (C.exists_attempt_ge g) := by
      change n - 1 < n
      omega
    exact lt_of_not_ge (Nat.find_min (C.exists_attempt_ge g) hm)
  · simpa only [show n - 1 + 1 = n by omega] using hn
  · unfold firstAttempt
    rw [show n - 1 + 1 = n by omega]

private lemma geomPMF_range (q : ℝ) (n : ℕ) :
    (∑ g ∈ Finset.range (n + 1), geomPMF q g) = 1 - xGrid q n := by
  induction n with
  | zero => simp [geomPMF, xGrid]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [geomPMF, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, xGrid, pow_succ]
      ring

private lemma geomPMF_Ioc (q : ℝ) {i j : ℕ} (hij : i ≤ j) :
    (∑ g ∈ Finset.Ioc i j, geomPMF q g) = edgeWeight q i j := by
  have heq : Finset.Ioc i j = Finset.Ico (i + 1) (j + 1) := by
    ext g
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  have hsum := Finset.sum_range_add_sum_Ico (geomPMF q) (Nat.succ_le_succ hij)
  rw [geomPMF_range, geomPMF_range, ← heq] at hsum
  unfold edgeWeight
  linarith

private lemma pathFlow_outP_of_edge (C : Continuation 0) (q : ℝ) (k : ℕ) :
    (C.pathFlow q).outP (C.s (k + 1)) = edgeWeight q (C.s k) (C.s (k + 1)) := by
  unfold DAGFlow.outP
  rw [Finset.sum_eq_single (C.s k)]
  · rw [pathFlow_pi_indicator, Set.indicator_of_mem (show C ∈ traverses (C.s k) (C.s (k + 1))
      from ⟨k, rfl, rfl⟩), one_mul]
  · intro i _ hi
    rw [pathFlow_pi_indicator, Set.indicator_of_notMem, zero_mul]
    rintro ⟨l, hl, he⟩
    have h := C.strictMono.injective he
    have hlk : l = k := by omega
    exact hi (by simpa [hlk] using hl.symm)
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (C.strictMono (Nat.lt_succ_self k))))

/-- The timing law of a deterministic schedule as a sum over the geometric
availability times. The availability mass at zero is zero. -/
theorem pathFlow_outP_eq_firstAttempt (q : ℝ) (C : Continuation 0) (j : ℕ) :
    (C.pathFlow q).outP j =
      ∑' g : ℕ, if C.firstAttempt g = j then geomPMF q g else 0 := by
  by_cases hj : ∃ k : ℕ, C.s (k + 1) = j
  · obtain ⟨k, rfl⟩ := hj
    have hiff (g : ℕ) (hg : 1 ≤ g) :
        C.firstAttempt g = C.s (k + 1) ↔ g ∈ Finset.Ioc (C.s k) (C.s (k + 1)) := by
      rw [Finset.mem_Ioc]
      constructor
      · intro h
        obtain ⟨l, hlo, hhi, he⟩ := C.exists_edge_firstAttempt hg
        have hlk' := C.strictMono.injective (he.symm.trans h)
        have hlk : l = k := by omega
        simpa only [hlk] using And.intro hlo hhi
      · rintro ⟨hlo, hhi⟩
        exact C.firstAttempt_eq_edge k hlo hhi
    have hz (g : ℕ) (hg : g ∉ Finset.Ioc (C.s k) (C.s (k + 1))) :
        (if C.firstAttempt g = C.s (k + 1) then geomPMF q g else 0) = 0 := by
      by_cases hg0 : g = 0
      · simp [hg0, geomPMF]
      · exact ite_eq_right (fun h => hg ((hiff g (by omega)).mp h))
    rw [tsum_eq_sum hz, C.pathFlow_outP_of_edge q k,
      ← geomPMF_Ioc q (C.strictMono.monotone (Nat.le_succ k))]
    apply Finset.sum_congr rfl
    intro g hg
    exact (ite_eq_left ((hiff g (by have := (Finset.mem_Ioc.mp hg).1; omega)).mpr hg)).symm
  · have hp : (C.pathFlow q).outP j = 0 := by
      unfold DAGFlow.outP
      apply Finset.sum_eq_zero
      intro i _
      rw [pathFlow_pi_indicator, Set.indicator_of_notMem, zero_mul]
      exact fun ⟨k, _, hk⟩ => hj ⟨k, hk⟩
    have hz (g : ℕ) : (if C.firstAttempt g = j then geomPMF q g else 0) = 0 := by
      by_cases hg : g = 0
      · simp [hg, geomPMF]
      · apply ite_eq_right
        intro h
        obtain ⟨k, _, _, he⟩ := C.exists_edge_firstAttempt (by omega : 1 ≤ g)
        exact hj ⟨k, he.symm.trans h⟩
    rw [hp]
    simp only [hz, tsum_zero]

end Continuation

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``Continuation.pathFlow_outP_eq_firstAttempt
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "Continuation.pathFlow_outP_eq_firstAttempt depends on disallowed axioms: {extra}"
