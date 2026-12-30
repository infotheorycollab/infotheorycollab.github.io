import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalVertexKernel
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalDynamics
import Lean.Util.CollectAxioms

/-! The reachable zero-rate coordinates of a scaled scheduler vertex. -/

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- A state with zero backlog in every zero-rate coordinate. -/
def mprVertexLive {N : ℕ} (C : MprChannel N) (U : Finset (Fin N)) (Q : Fin N → ℕ) : Prop :=
  ∀ i, C.vertex U i = 0 → Q i = 0

/-- The projection to the coordinates with positive saturated service. -/
def mprVertexClean {N : ℕ} (C : MprChannel N) (U : Finset (Fin N))
    (Q : Fin N → ℕ) (i : Fin N) : ℕ := if C.vertex U i = 0 then 0 else Q i

theorem mprVertexClean_live {N : ℕ} (C : MprChannel N) (U : Finset (Fin N)) (Q : Fin N → ℕ) :
    mprVertexLive C U (mprVertexClean C U Q) := fun i hi => by simp [mprVertexClean, hi]

theorem mprVertexClean_eq {N : ℕ} (C : MprChannel N) (U : Finset (Fin N))
    (Q : Fin N → ℕ) (h : mprVertexLive C U Q) : mprVertexClean C U Q = Q := by
  funext i
  by_cases hi : C.vertex U i = 0 <;> simp [mprVertexClean, hi, h i]

/-- Nonnegative integer arrivals of mean zero vanish on the PMF support. -/
theorem mpr_arrival_support_zero_of_mean_zero {N : ℕ} (A : PMF (Fin N → ℕ))
    (i : Fin N) (hI : Integrable (fun a : Fin N → ℕ => (a i : ℝ)) A.toMeasure)
    (hMean : (∫ a, (a i : ℝ) ∂A.toMeasure) = 0) (a : Fin N → ℕ) (ha : a ∈ A.support) :
    a i = 0 := by
  let f : (Fin N → ℕ) → ℝ := fun b => b i
  have hf : 0 ≤ f := fun b => Nat.cast_nonneg (b i)
  have hzero : f =ᵐ[A.toMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg hf hI).1 hMean
  let bad : Set (Fin N → ℕ) := {b | ¬ f b = 0}
  have hevent : ∀ᵐ b ∂A.toMeasure, f b = 0 := hzero
  have hbad : A.toMeasure bad = 0 := ae_iff.mp hevent
  have hdisj : Disjoint A.support bad :=
    (PMF.toMeasure_apply_eq_zero_iff A MeasurableSet.of_discrete).1 hbad
  have he : f a = 0 := by
    by_contra hn
    exact Set.disjoint_left.mp hdisj ha hn
  change (a i : ℝ) = 0 at he
  exact_mod_cast he

/-- An actual step from a live state preserves every zero-rate coordinate. -/
theorem mpr_vertex_step_live {N : ℕ} (C : MprChannel N)
    (A : PMF (Fin N → ℕ)) (U : Finset (Fin N))
    (hAz : ∀ a ∈ A.support, mprVertexLive C U a)
    (Q : Fin N → ℕ) (hQ : mprVertexLive C U Q) (Q' : Fin N → ℕ)
    (hQ' : Q' ∈ (mprQueueKernel C A (mprVertexAccess U) (mprVertexAccess_valid U) Q).support) :
    mprVertexLive C U Q' := by
  rw [mprQueueKernel, PMF.mem_support_bind_iff] at hQ'
  obtain ⟨B, _, hB⟩ := hQ'
  rw [PMF.mem_support_bind_iff] at hB
  obtain ⟨R, _, hR⟩ := hB
  rw [PMF.mem_support_map_iff] at hR
  obtain ⟨a, ha, rfl⟩ := hR
  intro i hi
  simp [queueStep, hQ i hi, hAz a ha i hi]

/-- Outside the live subspace this kernel discards never-arriving coordinates
before applying the actual step. Inside the live subspace it coincides with it. -/
def mprVertexCleanKernel {N : ℕ} (C : MprChannel N) (A : PMF (Fin N → ℕ))
    (U : Finset (Fin N)) (Q : Fin N → ℕ) : PMF (Fin N → ℕ) :=
  mprQueueKernel C A (mprVertexAccess U) (mprVertexAccess_valid U) (mprVertexClean C U Q)

private theorem mpr_vertex_zero_arrival_step {N : ℕ} (C : MprChannel N)
    (A : PMF (Fin N → ℕ)) (hzero : 0 ∈ A.support) (U : Finset (Fin N)) (Q : Fin N → ℕ)
    (R : Finset (Fin N))
    (hR : R ∈ (mprReceptionPMF C (mprTransmitSet (mprVertexClean C U Q)
      (fun i => decide (i ∈ U)))).support) :
    queueStep (mprVertexClean C U Q) R 0 ∈ (mprVertexCleanKernel C A U Q).support := by
  rw [mprVertexCleanKernel, mprQueueKernel, mpr_vertex_attempts_eq_pure, PMF.pure_bind,
    PMF.mem_support_bind_iff]
  exact ⟨R, hR, (PMF.mem_support_map_iff _ _ _).2 ⟨0, hzero, rfl⟩⟩

/-- A masked vertex step can hold at empty when a slot has no arrivals. -/
theorem mpr_vertex_clean_empty_holding {N : ℕ} (C : MprChannel N)
    (A : PMF (Fin N → ℕ)) (hzero : 0 ∈ A.support) (U : Finset (Fin N)) :
    0 ∈ (mprVertexCleanKernel C A U 0).support := by
  have hS : mprTransmitSet (mprVertexClean C U 0) (fun i => decide (i ∈ U)) = ∅ := by
    ext i
    simp [mprVertexClean]
  have hq : C.q ∅ ∅ = 1 := by simpa using C.sum_one ∅
  have hR : (∅ : Finset (Fin N)) ∈ (mprReceptionPMF C
      (mprTransmitSet (mprVertexClean C U 0) (fun i => decide (i ∈ U)))).support := by
    rw [hS, PMF.mem_support_iff, mprReceptionPMF_apply, hq]
    simp
  have hstep : queueStep (mprVertexClean C U 0) (∅ : Finset (Fin N)) 0 = 0 := by
    funext i
    simp [queueStep, mprVertexClean]
  simpa only [hstep] using mpr_vertex_zero_arrival_step C A hzero U 0 ∅ hR

/-- From any finite state the masked vertex chain can reach empty. -/
theorem mpr_vertex_clean_empty_accessible {N : ℕ} (C : MprChannel N)
    (hmono : C.InterferenceMonotone) (A : PMF (Fin N → ℕ)) (hzero : 0 ∈ A.support)
    (U : Finset (Fin N)) (Q : Fin N → ℕ) :
    Relation.ReflTransGen (fun q q' => q' ∈ (mprVertexCleanKernel C A U q).support) Q 0 := by
  induction Q using (measure (fun q : Fin N → ℕ => ∑ i, q i)).wf.induction with
  | h Q ih =>
    let X := mprVertexClean C U Q
    by_cases hX : X = 0
    · have he : mprVertexCleanKernel C A U Q = mprVertexCleanKernel C A U 0 := by
        have h₀ : mprVertexClean C U 0 = 0 := by funext i; simp [mprVertexClean]
        simp only [mprVertexCleanKernel, h₀]
        rw [show mprVertexClean C U Q = 0 from hX]
      exact Relation.ReflTransGen.single (he.symm ▸ mpr_vertex_clean_empty_holding C A hzero U)
    · obtain ⟨i, hi⟩ : ∃ i, 0 < X i := by
        by_contra! hn
        exact hX (funext fun i => Nat.le_zero.mp (hn i))
      let S := mprTransmitSet X (fun j => decide (j ∈ U))
      have hUi : 0 < C.vertex U i := by
        refine lt_of_le_of_ne (C.vertex_nonneg U i) ?_
        exact fun h => (Nat.ne_of_gt hi) (mprVertexClean_live C U Q i h.symm)
      have hiU : i ∈ U := by
        by_contra hn
        rw [C.vertex_eq_marginal] at hUi
        exact hUi.ne' (C.marginal_eq_zero_of_not_mem hn)
      have hiS : i ∈ S := (mem_mprTransmitSet X _ i).2 ⟨hi, by simp [hiU]⟩
      have hpos : 0 < C.marginal S i := by
        rw [C.vertex_eq_marginal] at hUi
        exact hUi.trans_le (hmono (mpr_vertex_transmit_subset U X) i hiS)
      obtain ⟨R, hR, hq⟩ : ∃ R ∈ S.powerset.filter (fun R => i ∈ R), 0 < C.q S R := by
        by_contra! hn
        exact (not_lt_of_ge (Finset.sum_nonpos fun R hmem => hn R hmem)) hpos
      have hIR : i ∈ R := (Finset.mem_filter.mp hR).2
      let Q' := queueStep X R 0
      have hstep : Q' ∈ (mprVertexCleanKernel C A U Q).support := by
        apply mpr_vertex_zero_arrival_step C A hzero U Q R
        rw [PMF.mem_support_iff, mprReceptionPMF_apply]
        exact (ENNReal.ofReal_pos.mpr hq).ne'
      have hle (k : Fin N) : Q' k ≤ Q k := by
        calc
          Q' k ≤ X k := by simp [Q', queueStep]
          _ ≤ Q k := by dsimp [X, mprVertexClean]; split <;> simp
      have hilt : Q' i < Q i := by
        have he : X i = Q i := by dsimp [X, mprVertexClean]; rw [if_neg hUi.ne']
        have hv : Q' i = X i - 1 := by simp [Q', queueStep, hIR]
        rw [hv, ← he]
        exact Nat.sub_lt hi Nat.one_pos
      have hlt : (∑ k, Q' k) < ∑ k, Q k :=
        Finset.sum_lt_sum (fun k _ => hle k) ⟨i, Finset.mem_univ i, hilt⟩
      exact (Relation.ReflTransGen.single hstep).trans (ih Q' hlt)

/-- The entire actual empty-start process remains in the live subspace. -/
theorem mpr_vertex_iterate_live {N : ℕ} (C : MprChannel N)
    (A : PMF (Fin N → ℕ)) (U : Finset (Fin N))
    (hAz : ∀ a ∈ A.support, mprVertexLive C U a) (n : ℕ) (Q : Fin N → ℕ)
    (hQ : Q ∈ (mprQueueIterate C A (mprVertexAccess U) (mprVertexAccess_valid U) n).support) :
    mprVertexLive C U Q := by
  induction n generalizing Q with
  | zero =>
    rw [mprQueueIterate, PMF.mem_support_pure_iff] at hQ
    subst Q
    exact fun _ _ => rfl
  | succ n ih =>
    rw [mprQueueIterate, PMF.mem_support_bind_iff] at hQ
    obtain ⟨Q₀, h₀, hQ⟩ := hQ
    exact mpr_vertex_step_live C A U hAz Q₀ (ih Q₀ h₀) Q hQ

open Lean Elab Command in
run_cmd do
  for n in #[``mprVertexClean_live, ``mprVertexClean_eq, ``mpr_arrival_support_zero_of_mean_zero,
      ``mpr_vertex_step_live, ``mpr_vertex_clean_empty_holding, ``mpr_vertex_clean_empty_accessible,
      ``mpr_vertex_iterate_live] do
    let extra := (← Lean.collectAxioms n).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
