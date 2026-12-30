import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalKernel
import Lean.Util.CollectAxioms

/-! Reachability of the empty state for persistent multipacket-reception ALOHA. -/

open Finset
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- At persistent access, the attempt vector is deterministically all true. -/
theorem mpr_persistent_attempts_eq_pure {N : ℕ}
    (hp : ∀ _i : Fin N, (1 : ℝ) ∈ Set.Icc 0 1) :
    mprAttemptsPMF (fun _ => 1) hp = PMF.pure (fun _ => true) := by
  classical
  apply PMF.ext
  intro b
  by_cases hb : b = fun _ => true
  · rw [hb]
    simp [mprAttemptWeight]
  · obtain ⟨i, hi⟩ : ∃ i : Fin N, b i = false := by
      by_contra! h
      apply hb
      funext i
      cases hbi : b i <;> simp_all
    have hprod : (∏ j : Fin N, mprAttemptWeight 1 (b j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [mprAttemptWeight, hi])
    simp [PMF.pure_apply, hprod, hb]

private theorem persistent_no_arrival_transition {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (hzero : 0 ∈ arrivals.support)
    (hp : ∀ _i : Fin N, (1 : ℝ) ∈ Set.Icc 0 1) (Q : Fin N → ℕ) (R : Finset (Fin N))
    (hR : 0 < C.q (mprTransmitSet Q (fun _ => true)) R) :
    queueStep Q R 0 ∈ (mprQueueKernel C arrivals (fun _ => 1) hp Q).support := by
  rw [mprQueueKernel, mpr_persistent_attempts_eq_pure hp, PMF.pure_bind, PMF.mem_support_bind_iff]
  refine ⟨R, ?_, (PMF.mem_support_map_iff _ _ _).2 ⟨0, hzero, rfl⟩⟩
  rw [PMF.mem_support_iff, mprReceptionPMF_apply]
  exact ne_of_gt (ENNReal.ofReal_pos.mpr hR)

/-- With no arrivals, a live one-step transition removes work from any nonempty state. -/
theorem persistent_step_decreases_total {N : ℕ} (C : MprChannel N)
    (hpositive : C.StrictlyPositiveMarginals)
    (arrivals : PMF (Fin N → ℕ)) (hzero : 0 ∈ arrivals.support)
    (hp : ∀ _i : Fin N, (1 : ℝ) ∈ Set.Icc 0 1) (Q : Fin N → ℕ) (hQ : Q ≠ 0) :
    ∃ Q' : Fin N → ℕ, Q' ∈ (mprQueueKernel C arrivals (fun _ => 1) hp Q).support ∧
      (∑ i, Q' i) < ∑ i, Q i := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin N, 0 < Q i := by
    by_contra! hnone
    exact hQ (funext fun j => Nat.le_zero.mp (hnone j))
  let S := mprTransmitSet Q (fun _ => true)
  have hiS : i ∈ S := (mem_mprTransmitSet Q (fun _ => true) i).2 ⟨hi, rfl⟩
  have hE : ∃ R ∈ S.powerset.filter (fun R => i ∈ R), 0 < C.q S R := by
    by_contra! hnone
    have h := Finset.sum_nonpos (fun R hR => hnone R hR)
    exact (not_lt_of_ge h) (hpositive S i hiS)
  obtain ⟨R, hR, hq⟩ := hE
  have hiR : i ∈ R := (Finset.mem_filter.mp hR).2
  refine ⟨queueStep Q R 0, persistent_no_arrival_transition C arrivals hzero hp Q R hq, ?_⟩
  have hle (j : Fin N) : queueStep Q R 0 j ≤ Q j := by
    simpa [queueStep] using Nat.sub_le (Q j) (if j ∈ R then 1 else 0)
  have hlt : queueStep Q R 0 i < Q i := by
    simpa [queueStep, hiR] using Nat.sub_lt hi Nat.one_pos
  exact Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩

/-- Every finite queue state has a path of positive-probability transitions to empty. -/
theorem persistent_empty_accessible {N : ℕ} (C : MprChannel N)
    (hpositive : C.StrictlyPositiveMarginals)
    (arrivals : PMF (Fin N → ℕ)) (hzero : 0 ∈ arrivals.support)
    (hp : ∀ _i : Fin N, (1 : ℝ) ∈ Set.Icc 0 1) (Q : Fin N → ℕ) :
    Relation.ReflTransGen (fun q q' => q' ∈ (mprQueueKernel C arrivals (fun _ => 1) hp q).support)
      Q 0 := by
  induction Q using (measure (fun q : Fin N → ℕ => ∑ i, q i)).wf.induction with
  | h Q ih =>
    by_cases hQ : Q = 0
    · subst Q
      exact Relation.ReflTransGen.refl
    · obtain ⟨Q', hstep, hlt⟩ := persistent_step_decreases_total C hpositive arrivals hzero hp Q hQ
      exact (Relation.ReflTransGen.single hstep).trans (ih Q' hlt)

/-- The same no-arrivals event gives the empty state a positive holding probability. -/
theorem persistent_empty_self_loop {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (hzero : 0 ∈ arrivals.support)
    (hp : ∀ _i : Fin N, (1 : ℝ) ∈ Set.Icc 0 1) :
    0 ∈ (mprQueueKernel C arrivals (fun _ => 1) hp 0).support := by
  have hs : mprTransmitSet (0 : Fin N → ℕ) (fun _ => true) = ∅ := by
    ext i
    simp
  have hq : C.q ∅ ∅ = 1 := by simpa using C.sum_one ∅
  have hqpos : 0 < C.q (mprTransmitSet (0 : Fin N → ℕ) (fun _ => true)) ∅ := by
    rw [hs, hq]
    exact zero_lt_one
  have hz : queueStep (0 : Fin N → ℕ) ∅ 0 = 0 := by
    funext i
    simp [queueStep]
  have h := persistent_no_arrival_transition C arrivals hzero hp 0 ∅ hqpos
  rw [hz] at h
  exact h

open Lean Elab Command in
run_cmd do
  for n in [``mpr_persistent_attempts_eq_pure, ``persistent_step_decreases_total, ``persistent_empty_accessible, ``persistent_empty_self_loop] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
