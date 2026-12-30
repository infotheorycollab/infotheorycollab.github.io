import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InvariantDominanceStability
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeoGeoMarginalLaw
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalIndependentCoins
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.BoundedPmfExpectation
import Lean.Util.CollectAxioms

/-! The cited stationary-ergodic single-server theorem in the departure-first clock. -/

open Set unitInterval

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

/-- The mark emits offered service in the current slot and the next
autonomous state. The fresh arrival is independent of that mark. -/
def mprFeedForwardKernel {X : Type*} (M : X → PMF (Bool × X)) (lam : I)
    (z : ℕ × X) : PMF (ℕ × X) :=
  (M z.2).bind fun b => (mprBernoulli lam).map fun a =>
    (mprGeoGeoUpdate z.1 b.1 a, b.2)

/-- Markov version of the subcritical Loynes theorem (1962, Theorem 3,
DOI 10.1017/S0305004100036781). The environment is stationary on one
communicating class. The queue obeys departure before arrival: if
W_t = (Q_t − S_t)^+, its recursion is
W_(t+1) = (W_t + A_t − S_(t+1))^+.
The conclusion is a proper invariant joint law. -/
def MprLoynesInvariantInput : Prop :=
  ∀ {X : Type} [Countable X] (M : X → PMF (Bool × X)) (lam : I) (π : PMF X),
    let K := fun x => (M x).map Prod.snd
    π.bind K = π →
    (∀ x ∈ π.support, ∀ y ∈ π.support, Relation.ReflTransGen (fun x y => y ∈ (K x).support) x y) →
    (lam : ℝ) < mprExpectation (π.bind M) (fun b => if b.1 then 1 else 0) →
    ∃ ν : PMF (ℕ × X), ν.bind (mprFeedForwardKernel M lam) = ν ∧ ν.map Prod.snd = π

/-- An actual queue kernel conjugate to the feed-forward slot inherits its
proper invariant distribution. -/
theorem mpr_invariant_of_feed_forward {N : ℕ} {X : Type*} (C : MprChannel N)
    (A : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (e : (Fin N → ℕ) ≃ ℕ × X)
    (M : X → PMF (Bool × X)) (lam : I)
    (hK : ∀ Q, (mprQueueKernel C A p hp Q).map e = mprFeedForwardKernel M lam (e Q))
    (ν : PMF (ℕ × X)) (hν : ν.bind (mprFeedForwardKernel M lam) = ν) :
    (ν.map e.symm).bind (mprQueueKernel C A p hp) = ν.map e.symm := by
  have h (z : ℕ × X) : mprQueueKernel C A p hp (e.symm z) =
      (mprFeedForwardKernel M lam z).map e.symm := by
    have hmap := congrArg (fun P : PMF (ℕ × X) => P.map e.symm) (hK (e.symm z))
    rw [PMF.map_comp, e.apply_symm_apply] at hmap
    simp only [show (e.symm : _ → _) ∘ (e : _ → _) = id from
      funext e.symm_apply_apply, PMF.map_id] at hmap
    exact hmap
  calc
    _ = (ν.bind (mprFeedForwardKernel M lam)).map e.symm := by
      rw [PMF.bind_map, PMF.map_bind]
      congr 1
      funext z
      exact h z
    _ = _ := by rw [hν]

/-- Actual empty-start stability follows from the cited stationary
single-server theorem and ordered tightness of the full slot process. -/
theorem mpr_stable_feed_forward {N : ℕ} {X : Type} [Countable X] (C : MprChannel N)
    (A : Fin N → PMF ℕ) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hCoupl : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C C S' S))
    (hLoynes : MprLoynesInvariantInput)
    (e : (Fin N → ℕ) ≃ ℕ × X)
    (M : X → PMF (Bool × X)) (lam : I)
    (hK : ∀ Q, (mprQueueKernel C (mprProductArrivals A) p hp Q).map e =
      mprFeedForwardKernel M lam (e Q))
    (π : PMF X)
    (hInv : π.bind (fun x => (M x).map Prod.snd) = π)
    (hComm : ∀ x ∈ π.support, ∀ y ∈ π.support,
      Relation.ReflTransGen (fun a b => b ∈ ((M a).map Prod.snd).support) x y)
    (hLoad : (lam : ℝ) < mprExpectation (π.bind M) (fun b => if b.1 then 1 else 0)) :
    mprStableAt C (mprProductArrivals A) p hp := by
  obtain ⟨ν, hν, _⟩ := hLoynes M lam π hInv hComm hLoad
  exact mpr_network_stable_of_coupled_invariant C hCoupl (mprProductArrivals A) (ν.map e.symm) p hp
    (mpr_invariant_of_feed_forward C _ p hp e M lam hK ν hν)

open Lean Elab Command in
run_cmd do
  for n in [``mpr_invariant_of_feed_forward, ``mpr_stable_feed_forward] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
