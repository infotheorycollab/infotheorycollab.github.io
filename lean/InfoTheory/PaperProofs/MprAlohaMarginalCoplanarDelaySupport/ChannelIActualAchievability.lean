import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelIActualConverse
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.MarkedChannelFeedForwardStability
import Lean.Util.CollectAxioms

/-! Strict actual Channel I achievability via the cited single-server theorem. -/

open Set unitInterval
open scoped ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

/-- Persistent access stabilizes the exact strict Channel I region with
positive loads on the two ordinary queues. Axis points follow by closure. -/
theorem channelI_actual_persistent_stable (q ε : I) (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1)
    (hLoynes : MprLoynesInvariantInput)
    (lam : Fin 3 → I)
    (h₂₀ : 0 < (lam 1 : ℝ)) (h₂ : (lam 1 : ℝ) < q)
    (h₃₀ : 0 < (lam 2 : ℝ)) (h₃ : (lam 2 : ℝ) < q)
    (h₁ : (lam 0 : ℝ) < (ε : ℝ) + (1 - (ε : ℝ)) * (1 - (lam 1 : ℝ)/q) * (1 - (lam 2 : ℝ)/q)) :
    mprStableAt (channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2)
      (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) := by
  let C := channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2
  let p : Fin 3 → I := fun _ => 1
  let P := mprIndependentPair (mprBernoulli ε) (mprIndependentPair (mprBernoulli q) (mprBernoulli q))
  let hsub : ∀ w S, channelIDecode w S ⊆ S := fun _ _ => Finset.filter_subset _ _
  let π₂ := mprGeoGeoStationary (lam 1) q h₂
  let π₃ := mprGeoGeoStationary (lam 2) q h₃
  let π := mprIndependentPair π₂ π₃
  have hC : C = mprChannelOfMarks P channelIDecode hsub := channelI_marked q ε
  have hsvc : mprServiceProbability (1 : I) q = q := Subtype.ext (one_mul _)
  have hD : mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2) P 1 2
      (fun w => w.2.1) (fun w => w.2.2) = mprIndependentPair (mprBernoulli q) (mprBernoulli q) := by
    change mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2)
      (mprIndependentPair (mprBernoulli ε) (mprIndependentPair (mprBernoulli q) (mprBernoulli q)))
      1 2 (fun w => w.2.1) (fun w => w.2.2) = _
    rw [channelI_service p q ε]
    simp [p, hsvc]
  have hM (S : Finset (Fin 3)) : (mprChannelOfMarks P channelIDecode hsub).marginal S 0 =
      if 0 ∈ S then (if S.card = 1 then 1 else (ε : ℝ)) else 0 := by
    rw [← hC]
    exact channelI_marginal_first q ε S
  have hload : (lam 0 : ℝ) < mprExpectation π (fun z =>
      mprExpectation (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2)) (fun B =>
        (mprChannelOfMarks P channelIDecode hsub).marginal
          (mprTransmitSet (![1,z.1,z.2] : Fin 3 → ℕ) B) 0)) := by
    have he (z : ℕ × ℕ) :
        mprExpectation (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2)) (fun B =>
          (mprChannelOfMarks P channelIDecode hsub).marginal
            (mprTransmitSet (![1,z.1,z.2] : Fin 3 → ℕ) B) 0) =
        (p 0 : ℝ) * ((ε : ℝ) + (1 - (ε : ℝ)) *
          (1 - (p 1 : ℝ) * (if 0 < z.1 then 1 else 0)) *
          (1 - (p 2 : ℝ) * (if 0 < z.2 then 1 else 0))) := by
      have hu : Function.update (![1,z.1,z.2] : Fin 3 → ℕ) 0 1 = ![1,z.1,z.2] := by
        funext i
        fin_cases i <;> simp
      have h := mpr_first_user_potential_service
        (mprChannelOfMarks P channelIDecode hsub) ε hM p (![1,z.1,z.2] : Fin 3 → ℕ)
      rw [hu] at h
      exact h
    change (lam 0 : ℝ) < mprExpectation (mprIndependentPair π₂ π₃) _
    simp_rw [he]
    rw [mpr_first_user_offered_independent ε (p 0) (p 1) (p 2) π₂ π₃,
      show (π₂ 0).toReal = 1 - (lam 1 : ℝ)/q from (mpr_geo_margin_zero_one (lam 1) q h₂).1,
      show (π₃ 0).toReal = 1 - (lam 2 : ℝ)/q from (mpr_geo_margin_zero_one (lam 2) q h₃).1]
    simpa only [p, show ((1 : I) : ℝ) = 1 from rfl, one_mul, sub_sub_cancel] using h₁
  rw [show channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2 = mprChannelOfMarks P channelIDecode hsub from hC]
  apply mpr_marked_channel_stable_of_strict_offer P channelIDecode hsub
    (fun w => w.2.1) (fun w => w.2.2) (fun _ _ => by simp [channelIDecode])
    (fun _ _ => by simp [channelIDecode]) channelI_decode_mono hLoynes lam p q q
    h₂₀ (h₂.trans_le q.2.2) h₃₀ (h₃.trans_le q.2.2) hq₀ hq₁ hq₀ hq₁ π
  · rw [hD, mpr_independent_pair_fst]
  · rw [hD, mpr_independent_pair_snd]
  · rw [hD]
    exact mpr_interferer_independent_invariant (lam 1) (lam 2) q q h₂ h₃
  · exact hload

open Lean Elab Command in
run_cmd do
  let n := ``channelI_actual_persistent_stable
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
