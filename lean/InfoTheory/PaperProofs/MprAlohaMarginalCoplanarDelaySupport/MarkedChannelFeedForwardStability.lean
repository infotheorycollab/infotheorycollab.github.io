import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ActualFeedForwardKernel
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererReachability
import Lean.Util.CollectAxioms

/-! Strict actual stability from the autonomous pair and its offered-service mean. -/

open Set unitInterval

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

/-- An exogenously serviced interferer pair supplies the stationary
environment for the first user's departure-before-arrival queue. -/
theorem mpr_marked_channel_stable_of_strict_offer {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (decode : Ω → Finset (Fin 3) → Finset (Fin 3))
    (hsub : ∀ w S, decode w S ⊆ S) (e₂ e₃ : Ω → Bool)
    (h₂ : ∀ w S, (1 : Fin 3) ∈ decode w S ↔ 1 ∈ S ∧ e₂ w = true)
    (h₃ : ∀ w S, (2 : Fin 3) ∈ decode w S ↔ 2 ∈ S ∧ e₃ w = true)
    (hMono : ∀ w, ∀ ⦃S T : Finset (Fin 3)⦄, S ⊆ T → decode w T ∩ S ⊆ decode w S)
    (hLoynes : MprLoynesInvariantInput) (lam p : Fin 3 → I) (s₂ s₃ : I)
    (hArrival₂pos : 0 < (lam 1 : ℝ)) (hArrival₂lt : (lam 1 : ℝ) < 1)
    (hArrival₃pos : 0 < (lam 2 : ℝ)) (hArrival₃lt : (lam 2 : ℝ) < 1)
    (hs₂ : 0 < (s₂ : ℝ)) (hs₂' : (s₂ : ℝ) < 1)
    (hs₃ : 0 < (s₃ : ℝ)) (hs₃' : (s₃ : ℝ) < 1)
    (π : PMF (ℕ × ℕ)) :
    let D := mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2) P 1 2 e₂ e₃
    D.map Prod.fst = mprBernoulli s₂ → D.map Prod.snd = mprBernoulli s₃ →
    π.bind (mprInterfererKernel (lam 1) (lam 2) D) = π →
    (lam 0 : ℝ) < mprExpectation π (fun q =>
      mprExpectation (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2)) (fun B =>
        (mprChannelOfMarks P decode hsub).marginal
          (mprTransmitSet (![1,q.1,q.2] : Fin 3 → ℕ) B) 0)) →
    mprStableAt (mprChannelOfMarks P decode hsub)
      (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun i => (p i : ℝ)) (fun i => (p i).2) := by
  intro D hD₂ hD₃ hInv hLoad
  let A := fun i => (mprBernoulli (lam i)).map Bool.toNat
  let A₂₃ := (mprIndependentPair (mprBernoulli (lam 1)) (mprBernoulli (lam 2))).map
    (fun b => (b.1.toNat, b.2.toNat))
  let M := mprOfferedEnvironment P decode A₂₃ p
  have hArr : (mprProductArrivals A).map mprQueueSplit =
      mprIndependentPair ((mprBernoulli (lam 0)).map Bool.toNat) A₂₃ := by
    rw [mpr_product_arrivals_split]
    congr 1
    simp only [A, A₂₃, mprIndependentPair, PMF.bind_map, PMF.map_bind, PMF.map_comp]
    rfl
  have hE (q : ℕ × ℕ) : (M q).map Prod.snd = mprInterfererKernel (lam 1) (lam 2) D q :=
    mpr_offered_environment_ordinary_kernel P decode hsub e₂ e₃ h₂ h₃ lam p q
  have hComm (x y : ℕ × ℕ) : Relation.ReflTransGen (fun a b => b ∈ (mprInterfererKernel (lam 1) (lam 2) D a).support) x y :=
    mpr_interferer_reachable_of_interior _ _ _ _ hArrival₂pos hArrival₂lt hArrival₃pos hArrival₃lt hs₂ hs₂' hs₃ hs₃' D hD₂ hD₃ x y
  have hb (b : Bool × (ℕ × ℕ)) : (if b.1 then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
    split <;> norm_num
  have hCoupl (S T : Finset (Fin 3)) (hST : S ⊆ T) :=
    mpr_marked_cross_set_coupling P decode decode hsub hsub S T (fun w => hMono w hST)
  apply mpr_stable_feed_forward (mprChannelOfMarks P decode hsub) A _ _ hCoupl hLoynes
    mprQueueSplit M (lam 0) (mpr_actual_feed_forward_kernel P decode hsub e₂ e₃ h₂ h₃ _ _ _ hArr p) π
  · simpa only [hE] using hInv
  · intro x _ y _
    simpa only [hE] using hComm x y
  · rw [mpr_expectation_bind _ _ _ hb]
    simpa only [M, mpr_offered_environment_service_mean P decode hsub] using hLoad

open Lean Elab Command in
run_cmd do
  let n := ``mpr_marked_channel_stable_of_strict_offer
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
