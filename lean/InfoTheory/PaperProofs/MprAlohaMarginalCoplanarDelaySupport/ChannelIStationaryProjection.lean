import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelAIActualProjection
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalInterfererStationarity
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererIterates
import Lean.Util.CollectAxioms

/-! Boundary-valid independence of the two Channel I interferers. -/

open Filter Set unitInterval
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private theorem mpr_interferer_independent_iterate (lam₂ lam₃ srv₂ srv₃ : I) (n : ℕ) :
    mprInterfererIterate lam₂ lam₃ (mprIndependentPair (mprBernoulli srv₂) (mprBernoulli srv₃)) n =
      mprIndependentPair (mprGeoIterate lam₂ srv₂ n) (mprGeoIterate lam₃ srv₃ n) := by
  induction n with
  | zero => simp [mprInterfererIterate, mprGeoIterate, mprIndependentPair, PMF.pure_map]
  | succ n ih =>
    have hK : mprInterfererKernel lam₂ lam₃
        (mprIndependentPair (mprBernoulli srv₂) (mprBernoulli srv₃)) = fun z =>
          mprIndependentPair (mprGeoGeoKernel lam₂ srv₂ z.1) (mprGeoGeoKernel lam₃ srv₃ z.2) :=
      funext (mpr_interferer_independent_kernel _ _ _ _)
    simp only [mprInterfererIterate, mprGeoIterate, ih, hK, mpr_independent_pair_bind]

/-- The product form of the empty-start pair is retained in its proper limit,
including access and arrival parameters on the boundary. -/
theorem mpr_interferer_independent_limit (lam₂ lam₃ srv₂ srv₃ : I) (π : PMF (ℕ × ℕ))
    (hlim : ∀ z, Tendsto (fun n => (mprInterfererIterate lam₂ lam₃
      (mprIndependentPair (mprBernoulli srv₂) (mprBernoulli srv₃)) n z).toReal)
        atTop (𝓝 (π z).toReal)) :
    π = mprIndependentPair (π.map Prod.fst) (π.map Prod.snd) := by
  ext z
  obtain ⟨x,y⟩ := z
  have hx := mpr_pmf_map_tendsto _ _ hlim Prod.fst x
  have hy := mpr_pmf_map_tendsto _ _ hlim Prod.snd y
  simp_rw [mpr_interferer_independent_iterate, mpr_independent_pair_fst] at hx
  simp_rw [mpr_interferer_independent_iterate, mpr_independent_pair_snd] at hy
  apply (ENNReal.toReal_eq_toReal_iff' (π.apply_ne_top _) (PMF.apply_ne_top _ _)).mp
  rw [mpr_independent_pair_apply, ENNReal.toReal_mul]
  have hz := hlim (x,y)
  simp_rw [mpr_interferer_independent_iterate, mpr_independent_pair_apply, ENNReal.toReal_mul] at hz
  exact tendsto_nhds_unique hz (hx.mul hy)

/-- The actual Channel I stable queue kernel has an autonomous stationary pair
with independent marginals under the published empty-start convention. -/
theorem channelI_actual_stable_pair (q ε : I) (p lam : Fin 3 → I)
    (hstable : mprStableAt (channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2)
      (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun i => (p i : ℝ)) (fun i => (p i).2)) :
    let D := mprIndependentPair (mprBernoulli (mprServiceProbability (p 1) q))
      (mprBernoulli (mprServiceProbability (p 2) q))
    ∃ π : PMF (ℕ × ℕ), π.bind (mprInterfererKernel (lam 1) (lam 2) D) = π ∧
      π = mprIndependentPair (π.map Prod.fst) (π.map Prod.snd) := by
  intro D
  let C := channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2
  let A := mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat)
  let K := mprInterfererKernel (lam 1) (lam 2) D
  let ν := mprInterfererIterate (lam 1) (lam 2) D
  have hk (Q : Fin 3 → ℕ) :
      (mprQueueKernel C A (fun i => (p i : ℝ)) (fun i => (p i).2) Q).map (mprQueuePair 1 2) =
        K (mprQueuePair 1 2 Q) := by
    calc
      _ = mprIndependentPair
          (mprGeoGeoKernel (lam 1) (mprServiceProbability (p 1) q) (Q 1))
          (mprGeoGeoKernel (lam 2) (mprServiceProbability (p 2) q) (Q 2)) :=
        channelI_actual_interferer_kernel q ε p lam Q
      _ = _ := (mpr_interferer_independent_kernel _ _ _ _ (mprQueuePair 1 2 Q)).symm
  obtain ⟨π, hπ, hlim⟩ := mpr_queue_stability_pair C A (fun i => (p i : ℝ)) (fun i => (p i).2)
    1 2 K ν hk rfl (fun _ => rfl) hstable
  exact ⟨π, hπ, mpr_interferer_independent_limit _ _ _ _ π hlim⟩

open Lean Elab Command in
run_cmd do
  for n in [``mpr_interferer_independent_limit, ``channelI_actual_stable_pair] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
