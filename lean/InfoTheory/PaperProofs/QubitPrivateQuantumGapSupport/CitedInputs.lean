import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.RankTwo

/-! The one published theorem that the proof takes as a hypothesis.

`ChenCriterion` is the sufficiency half of Theorem 1 of Chen, Ji, Kribs, Lutkenhaus and Zeng,
"Symmetric extension of two-qubit states", Phys. Rev. A 90, 032318 (2014), arXiv:1310.3530v2:
a two-qubit state `J` with `tr (J_B ^ 2) >= tr (J ^ 2) - 4 sqrt (det J)` has a positive
operator on `R B B'` with both reduced operators equal to `J`. The source also proves the
converse, which is not used. -/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Matrix InfoTheory.PaperProofs.SuperactivationQubitChannels
open scoped Matrix ComplexOrder

/-- The hypothesis, spelled out on density matrices and an explicit extension. -/
theorem chenCriterion_iff : ChenCriterion ↔ ∀ J : Joint, IsState J →
    ((J * J).trace).re - 4 * Real.sqrt J.det.re ≤ ((trL J * trL J).trace).re →
    ∃ Y : Op ((Qb × Qb) × Qb), Y.PosSemidef ∧ trR Y = J ∧ trR (Filter.exchange Y) = J := by
  unfold ChenCriterion Filter.f
  refine forall_congr' fun J => forall_congr' fun _ => ?_
  rw [Complex.sub_re]
  constructor
  · intro h h1; exact h (by linarith)
  · intro h h1; exact h (by linarith)

/-- An instance: the maximally mixed state satisfies the inequality and has an extension. -/
theorem chenCriterion_instance : IsState Filter.white ∧ 0 ≤ Filter.f Filter.white ∧
    Filter.Ext Filter.white := chen_instance

end InfoTheory.PaperProofs.QubitPrivateQuantumGap
