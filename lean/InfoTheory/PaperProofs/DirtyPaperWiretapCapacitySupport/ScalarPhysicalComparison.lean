import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ScalarPhysical
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ComparisonBinning

/-! Lemma 3 for the independent scalar Gaussian law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter InformationTheory
open InfoTheory.PaperProofs.FadingBcStochasticOrders
open scoped ENNReal ProbabilityTheory Topology
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity.ComparisonLaw

variable {P Q A B v k ℓ : ℝ}

/-- Mutual information in the printed order, state first. -/
def statePairInformation (O : Space → ℝ × ℝ) :=
  klDiv (law.map (fun z => (G z,O z))) ((law.map G).prod (law.map O))

theorem statePairInformation_eq {O : Space → ℝ × ℝ} (hO : Measurable O) :
    statePairInformation O = info O G := by
  have hG : Measurable G := measurable_pi_apply 0
  have h := flash_klDiv_map_equiv (law.map (fun z => (O z,G z)))
    ((law.map O).prod (law.map G)) MeasurableEquiv.prodComm
  change klDiv ((law.map (fun z => (O z,G z))).map Prod.swap)
    (((law.map O).prod (law.map G)).map Prod.swap) = _ at h
  rw [Measure.map_map measurable_swap (hO.prodMk hG), Measure.prod_swap] at h
  exact h

theorem physical_receiver (hA : 0 < A) (hr : 0 < v-k^2) (ℓ : ℝ) :
    (info (U k (v-k^2) ℓ) (W k (v-k^2) (1/A))).toReal =
      comparisonReceiverInfo A v k ℓ := by
  simpa only [comparisonReceiverInfo, gaussianRate, comparisonConditionalVariance,
    comparisonAuxiliaryVariance, sub_add_cancel, one_div, inv_mul_eq_div] using
      (receiver_information hr (show 0 ≤ 1/A by positivity) k ℓ).2

theorem physical_threshold (hB : 0 < B) (hp : (v,k) ∈ feasible P Q)
    (hr : 0 < v-k^2) (hl : ℓ ≤ k) :
    let X := U k (v-k^2) ℓ
    let Y := W k (v-k^2) (1/B)
    ((info X Y).toReal ≤ (info X G).toReal ↔ ℓ ≤ equalityParameter B (v,k)) ∧
    ((info X Y).toReal = (info X G).toReal ↔ ℓ = equalityParameter B (v,k)) := by
  dsimp only
  rw [physical_receiver hB hr, (state_information hr k ℓ).2]
  exact comparison_information_threshold hB hp hr hl

theorem physical_binning (hA : 0 < A) (hAB : A < B) (hp : (v,k) ∈ feasible P Q)
    (hr : 0 < v-k^2) :
    let X := U k (v-k^2) (binningParameter A B (v,k))
    let Y := W k (v-k^2)
    (info X (Y (1/A))).toReal - max (info X G).toReal (info X (Y (1/B))).toReal =
      phi A B (v,k) := by
  dsimp only
  rw [physical_receiver hA hr, physical_receiver (hA.trans hAB) hr, (state_information hr k _).2]
  exact comparison_binning_value hA hAB hp hr

set_option maxHeartbeats 500000 in
theorem physical_interior (hA : 0 < A) (hAB : A < B) (hp : (v,k) ∈ feasible P Q)
    (hr : 0 < v-k^2) (hw : 0 < tradeoff B (v,k)) (hwA : tradeoff B (v,k) < A) :
    let ℓ := binningParameter A B (v,k)
    let r := v-k^2
    let X := U k r ℓ
    let Y := W k r
    let d := penalty B (v,k)
    let g := fun t => (info X (Y t)).toReal - (info X G).toReal
    0 < ℓ ∧ ℓ = equalityParameter B (v,k) ∧ ℓ < costaParameter A (v,k) ∧
    (info X (Y (1/B))).toReal = (info X G).toReal ∧
    (condVar (MeasurableSpace.comap X inferInstance) (T k r) law =ᵐ[law] fun _ => d) ∧
    g (1/B) = 0 ∧ g (1/A) = wiretapRate A B v - wiretapRate A B d ∧
    g (1/A) = phi A B (v,k) ∧
    ∀ t : ℝ, 0 < t →
      let O := fun z => (X z, Y t z)
      let F := MeasurableSpace.comap O inferInstance
      let e := r/(r+(k-ℓ)^2+t*ℓ^2*r)
      g t = interiorComparisonCurve B v k t ∧
      Real.log (1+t*v)/2 - g t = (statePairInformation O).toReal ∧
      (statePairInformation O).toReal = -Real.log e/2 ∧
      (condVar F G law =ᵐ[law] fun _ => e) ∧
      (condVar F (T k r) law =ᵐ[law] fun _ => ℓ^2*e) ∧
      d/(1+t*d) = ℓ^2*e ∧ HasDerivAt g ((v/(1+t*v)-d/(1+t*d))/2) t := by
  intro ℓ r X Y d g
  have hB := hA.trans hAB
  have hv : 0 ≤ v := hp.1
  have hr' : 0 < r := hr
  obtain ⟨hl,hm,hz⟩ := interior_matching hB hp hr hw
  have hlC : equalityParameter B (v,k) < costaParameter A (v,k) :=
    lt_of_not_ge fun h => hwA.not_ge ((comparison_threshold hA hAB hp hr).1.mp h)
  have hl' : ℓ = equalityParameter B (v,k) := by
    unfold ℓ binningParameter
    rw [max_eq_left hl.le, min_eq_right hlC.le]
  let u := r+(k-ℓ)^2
  have hu : 0 < u := by unfold u; positivity
  have hdu : d*u = ℓ^2*r := by unfold u; rw [hl']; exact hm
  have hdz : (1+1/B*v)*r = u+1/B*ℓ^2*r := by unfold u; rw [hl']; exact hz
  have hd : 0 ≤ d := by
    apply nonneg_of_mul_nonneg_left _ hu
    rw [hdu]
    exact mul_nonneg (sq_nonneg ℓ) hr'.le
  have hg (t : ℝ) (ht : 0 < t) : g t = interiorCurve v r u d t := by
    have h : ℓ^2*r/u = d := (div_eq_iff hu.ne').mpr hdu.symm
    unfold g X Y
    rw [(receiver_information hr' ht.le k ℓ).2, (state_information hr' k ℓ).2]
    change Real.log (1+t*(r+k^2))/2 - Real.log (1+t*(ℓ^2*r/u))/2 -
      Real.log (u/r)/2 = _
    rw [show r+k^2 = v by unfold r; ring, h, ← inv_div r u, Real.log_inv]
    unfold interiorCurve
    ring
  have hzero := interiorCurve_zero v r u d ℓ B hv hr' hu hd hB hdu hdz
  have hgb := (hg (1/B) (by positivity)).trans hzero
  have hga := (hg (1/A) (by positivity)).trans (interiorCurve_endpoints v r u d A B hzero)
  refine ⟨hl' ▸ hl, hl', hl'.trans_lt hlC, sub_eq_zero.mp hgb, ?_, hgb, hga, ?_, ?_⟩
  · have h := signal_variance hr' k ℓ
    have hd' : ℓ^2*r/u = d := (div_eq_iff hu.ne').mpr hdu.symm
    exact h.trans (ae_of_all _ fun _ => hd')
  · rw [hga, phi, ite_eq_left hwA.le]
  intro t ht O F e
  dsimp only [F]
  clear F
  have hO : Measurable O := by unfold O X Y U W T G; fun_prop
  rw [statePairInformation_eq hO]
  obtain ⟨he,hm',_,hi⟩ := posterior hr' ht.le k ℓ
  obtain ⟨hpiv,hdiv⟩ := interiorCurve_pivot v r u d ℓ t hr' hu hd ht hdu
  refine ⟨?_, ?_, hi, he, hm', hdiv, ?_⟩
  · rw [hg t ht, interiorComparisonCurve_eq B v k r u hzero]
  · change Real.log (1+t*v)/2 - g t = (info (fun z => (U k r ℓ z, W k r t z)) G).toReal
    rw [hg t ht, hpiv, hi]
    unfold u
    ring
  · apply (interiorCurve_derivative v r u d t hv hd ht).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    exact hg s hs

open Lean in
run_cmd do
  for decl in #[``statePairInformation_eq, ``physical_receiver, ``physical_threshold, ``physical_binning, ``physical_interior] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity.ComparisonLaw
