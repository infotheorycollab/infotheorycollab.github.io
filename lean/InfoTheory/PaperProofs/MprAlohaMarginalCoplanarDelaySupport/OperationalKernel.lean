import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.Defs
import Lean.Util.CollectAxioms

/-! The discrete-time multipacket reception kernel, with independent access coins before
reception and end-of-slot arrivals. -/

noncomputable section

open Set Finset
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- Law of the decoded subset, conditional on the transmitting subset. -/
def mprReceptionPMF {N : ℕ} (C : MprChannel N) (S : Finset (Fin N)) :
    PMF (Finset (Fin N)) :=
  PMF.ofFinset (fun R => ENNReal.ofReal (C.q S R)) S.powerset
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun R _ => C.nonneg S R), C.sum_one]
      simp)
    (fun R hR => by simp [C.support S R (fun h => hR (Finset.mem_powerset.mpr h))])

@[simp] theorem mprReceptionPMF_apply {N : ℕ} (C : MprChannel N)
    (S R : Finset (Fin N)) :
    mprReceptionPMF C S R = ENNReal.ofReal (C.q S R) := rfl

theorem mprReceptionPMF_support {N : ℕ} (C : MprChannel N)
    (S R : Finset (Fin N)) (hR : R ∈ (mprReceptionPMF C S).support) : R ⊆ S := by
  by_contra h
  rw [PMF.mem_support_iff] at hR
  exact hR (by simp [C.support S R h])

/-- Mass of one access coin, before checking whether the queue is nonempty. -/
def mprAttemptWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

theorem mprAttemptWeight_nonneg (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    0 ≤ mprAttemptWeight p b := by
  cases b <;> simp [mprAttemptWeight, hp.1, sub_nonneg.mpr hp.2]

theorem mprAttemptWeight_sum (p : ℝ) : ∑ b : Bool, mprAttemptWeight p b = 1 := by
  simp [mprAttemptWeight]

/-- Independent access coins for all users. -/
def mprAttemptsPMF {N : ℕ} (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) : PMF (Fin N → Bool) :=
  PMF.ofFintype
    (fun b => ENNReal.ofReal (∏ i, mprAttemptWeight (p i) (b i)))
    (by
      have hprod (b : Fin N → Bool) :
          0 ≤ ∏ i, mprAttemptWeight (p i) (b i) :=
        Finset.prod_nonneg fun i _ => mprAttemptWeight_nonneg _ (hp i) _
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hprod b)]
      have h := Finset.prod_univ_sum
        (fun _ : Fin N => (Finset.univ : Finset Bool))
        (fun i => mprAttemptWeight (p i))
      simp only [mprAttemptWeight_sum, Finset.prod_const_one, Fintype.piFinset_univ] at h
      rw [← h]
      simp)

@[simp] theorem mprAttemptsPMF_apply {N : ℕ} (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (b : Fin N → Bool) :
    mprAttemptsPMF p hp b = ENNReal.ofReal (∏ i, mprAttemptWeight (p i) (b i)) := rfl

/-- A user transmits exactly when its queue is nonempty and its access coin is true. -/
def mprTransmitSet {N : ℕ} (Q : Fin N → ℕ) (B : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun i => 0 < Q i ∧ B i = true

@[simp] theorem mem_mprTransmitSet {N : ℕ} (Q : Fin N → ℕ) (B : Fin N → Bool)
    (i : Fin N) : i ∈ mprTransmitSet Q B ↔ 0 < Q i ∧ B i = true := by
  simp [mprTransmitSet]

/-- One queue step, sampling attempts, receptions given the transmitting set, and fresh arrivals. -/
def mprQueueKernel {N : ℕ} (C : MprChannel N) (arrivals : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (Q : Fin N → ℕ) : PMF (Fin N → ℕ) :=
  (mprAttemptsPMF p hp).bind fun B =>
    (mprReceptionPMF C (mprTransmitSet Q B)).bind fun R =>
      arrivals.map (queueStep Q R)

open Lean Elab Command in
run_cmd do
  for declaration in #[``mprReceptionPMF_apply, ``mprReceptionPMF_support,
      ``mprAttemptWeight_nonneg, ``mprAttemptWeight_sum, ``mprAttemptsPMF_apply,
      ``mem_mprTransmitSet, ``mprQueueKernel] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
