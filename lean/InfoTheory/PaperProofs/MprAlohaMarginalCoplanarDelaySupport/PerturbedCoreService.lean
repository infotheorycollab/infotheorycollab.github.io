import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.MixedThresholdReception
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.PairedServiceParameters
import Lean.Util.CollectAxioms

/-! The finite marked core of the saturated Appendix A comparator. -/

open Set Finset MeasureTheory unitInterval
open scoped ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

def mprScaledCoreThreshold (τ ε q : I) (S : Finset (Fin 3)) (i : Fin 3) : I :=
  if i = 0 then (if S.card = 1 then τ else τ * ε) else q

theorem mpr_scaled_core_threshold_monotone (τ ε q : I) :
    ∀ S T, S ⊆ T → ∀ i ∈ S, mprScaledCoreThreshold τ ε q T i ≤ mprScaledCoreThreshold τ ε q S i := by
  intro S T hST i hi
  by_cases hi₀ : i = 0
  · have hSTcard := Finset.card_le_card hST
    have hSpos := Finset.card_pos.mpr ⟨i, hi⟩
    by_cases hT : T.card = 1
    · have hS : S.card = 1 := by omega
      simp [mprScaledCoreThreshold, hi₀, hT, hS]
    · by_cases hS : S.card = 1
      · simpa [mprScaledCoreThreshold, hi₀, hT, hS] using
          (show τ * ε ≤ τ from unitInterval.mul_le_left)
      · simp [mprScaledCoreThreshold, hi₀, hT, hS]
  · simp [mprScaledCoreThreshold, hi₀]

abbrev MprScaledCoreMark := Bool × Bool × Bool × Bool

def mprScaledCoreObserve (τ ε q : I) (U : Fin 3 → I) : MprScaledCoreMark :=
  (mprThresholdSuccessBit τ (U 0), mprThresholdSuccessBit (τ * ε) (U 0),
    mprThresholdSuccessBit q (U 1), mprThresholdSuccessBit q (U 2))

theorem mpr_scaled_core_observe_measurable (τ ε q : I) : Measurable (mprScaledCoreObserve τ ε q) :=
  ((mpr_threshold_success_bit_measurable τ).comp (measurable_pi_apply 0)).prodMk
    (((mpr_threshold_success_bit_measurable (τ * ε)).comp (measurable_pi_apply 0)).prodMk
      (((mpr_threshold_success_bit_measurable q).comp (measurable_pi_apply 1)).prodMk
        ((mpr_threshold_success_bit_measurable q).comp (measurable_pi_apply 2))))

def mprScaledCoreMarks (γ τ ε q : I) : PMF MprScaledCoreMark :=
  mprMixedThresholdObserve 1 2 γ (mprScaledCoreObserve τ ε q) (mpr_scaled_core_observe_measurable τ ε q)

def mprScaledCoreDecode (w : MprScaledCoreMark) (S : Finset (Fin 3)) : Finset (Fin 3) :=
  S.filter fun i => if i = 0 then
    (if S.card = 1 then w.1 = true else w.1 = true ∧ w.2.1 = true)
    else if i = 1 then w.2.2.1 = true else w.2.2.2 = true

theorem mpr_scaled_core_decode_observe (τ ε q : I) (U : Fin 3 → I) (S : Finset (Fin 3)) :
    S.filter (fun k => U k ≤ mprScaledCoreThreshold τ ε q S k) = mprScaledCoreDecode (mprScaledCoreObserve τ ε q U) S := by
  ext i
  unfold mprScaledCoreDecode
  simp only [Finset.mem_filter]
  have hτε : τ * ε ≤ τ := unitInterval.mul_le_left
  fin_cases i
  · by_cases hS : S.card = 1
    · simp [mprScaledCoreThreshold, mprScaledCoreObserve, mprThresholdSuccessBit, hS]
    · simp only [mprScaledCoreThreshold, mprScaledCoreObserve,
        if_pos rfl, if_neg hS, mprThresholdSuccessBit, decide_eq_true_eq]
      exact and_congr_right fun _ => ⟨fun h => ⟨h.trans hτε, h⟩, And.right⟩
  · simp [mprScaledCoreThreshold, mprScaledCoreObserve, mprThresholdSuccessBit, decide_eq_true_eq]
  · simp [mprScaledCoreThreshold, mprScaledCoreObserve, mprThresholdSuccessBit, decide_eq_true_eq]

theorem mpr_scaled_core_channel_marked (γ τ ε q : I) :
    mprMixedThresholdChannel (mprScaledCoreThreshold τ ε q) (mpr_scaled_core_threshold_monotone τ ε q) 1 2 γ =
      mprChannelOfMarks (mprScaledCoreMarks γ τ ε q) mprScaledCoreDecode (fun _ _ => Finset.filter_subset _ _) := by
  unfold mprScaledCoreMarks
  exact mpr_mixed_threshold_channel_eq_observe _ _ 1 2 γ (mprScaledCoreObserve τ ε q)
    (mpr_scaled_core_observe_measurable τ ε q) mprScaledCoreDecode (fun _ _ => Finset.filter_subset _ _)
    (mpr_scaled_core_decode_observe τ ε q)

/-- Persistent ordinary access in the marked core has the exact mixed
service law used in the covariance bound. -/
theorem mpr_scaled_core_service_marks (γ τ ε q : I) :
    (mprScaledCoreMarks γ τ ε q).map (fun w => (w.2.2.1, w.2.2.2)) = mprMixedServiceMarks γ q := by
  let D := (mprScaledCoreMarks γ τ ε q).map (fun w => (w.2.2.1, w.2.2.2))
  change D = _
  have hD : D = mprMixedThresholdObserve 1 2 γ
      (fun U => (mprThresholdSuccessBit q (U 1), mprThresholdSuccessBit q (U 2)))
      (((mpr_threshold_success_bit_measurable q).comp (measurable_pi_apply 1)).prodMk
        ((mpr_threshold_success_bit_measurable q).comp (measurable_pi_apply 2))) :=
    mpr_mixed_threshold_observe_map 1 2 γ _ _ (mpr_scaled_core_observe_measurable τ ε q) Measurable.of_discrete
  apply mpr_service_pair_ext
  · rw [hD, mpr_mixed_threshold_observe_map _ _ _ _ _ _ measurable_fst, mpr_mixed_service_marks_fst]
    exact mpr_mixed_threshold_observe_bit 1 2 1 γ q
  · rw [hD, mpr_mixed_threshold_observe_map _ _ _ _ _ _ measurable_snd, mpr_mixed_service_marks_snd]
    exact mpr_mixed_threshold_observe_bit 1 2 2 γ q
  · rw [hD, mpr_mixed_service_marks_both]
    exact mpr_mixed_threshold_observe_both 1 2 (by decide) γ q

/-- The unthinned independent comparator is exactly the original Channel I. -/
theorem mpr_unthinned_core_eq_channelI (q ε : I) :
    mprIndependentThresholdChannel (mprScaledCoreThreshold 1 ε q) (mpr_scaled_core_threshold_monotone 1 ε q) =
      channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2 := by
  let a : Fin 3 → I := ![ε,q,q]
  let hSub : ∀ w S, channelIDecode w S ⊆ S := fun _ _ => Finset.filter_subset _ _
  have hd (U : Fin 3 → I) (S : Finset (Fin 3)) :
      S.filter (fun k => U k ≤ mprScaledCoreThreshold 1 ε q S k) = channelIDecode (mprThresholdTriple a U) S := by
    ext k
    unfold channelIDecode
    simp only [Finset.mem_filter]
    fin_cases k
    · by_cases hS : S.card = 1
      · simp [mprScaledCoreThreshold, hS, unitInterval.le_one']
      · simp [mprScaledCoreThreshold, mprThresholdTriple, mprThresholdSuccessBit, a, hS] <;>
          intro _ <;> exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩
    · simp [mprScaledCoreThreshold, mprThresholdTriple, mprThresholdSuccessBit, a] <;>
        intro _ <;> exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩
    · simp [mprScaledCoreThreshold, mprThresholdTriple, mprThresholdSuccessBit, a] <;>
        intro _ <;> exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩
  calc
    _ = mprChannelOfMarks (mprIndependentThresholdObserve (mprThresholdTriple a)
      (mpr_threshold_triple_measurable a)) channelIDecode hSub :=
      mpr_independent_threshold_channel_eq_observe _ _ _ _ _ _ hd
    _ = _ := by rw [mpr_independent_threshold_triple, channelI_marked]; rfl

open Lean Elab Command in
run_cmd do
  for n in [``mpr_scaled_core_threshold_monotone, ``mpr_scaled_core_observe_measurable,
      ``mpr_scaled_core_decode_observe, ``mpr_scaled_core_channel_marked,
      ``mpr_scaled_core_service_marks, ``mpr_unthinned_core_eq_channelI] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
