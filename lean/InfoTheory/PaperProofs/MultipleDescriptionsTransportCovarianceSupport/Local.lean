import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.ZbCurveShape
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GainEndpoint
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.PositiveUniform
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.PositiveUpper

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
open Set Filter Topology Global
open Parametric (threshold endpoint D)

/-- Theorem 3. Both optimal excess-rate functions and the equal-rate,
equal-distortion witnesses at each positive central distortion. -/
theorem local_quadratics {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) :
    Tendsto (fun Δ => sigma false d Δ / Δ^2) (𝓝[>] (0:ℝ)) (𝓝 K) ∧
    Tendsto (fun Δ => sigma true d Δ / Δ^2) (𝓝[>] (0:ℝ)) (𝓝 (2*K)) ∧
    Tendsto (fun Δ => sigma true d Δ / sigma false d Δ) (𝓝[>] (0:ℝ)) (𝓝 2) ∧
    (∀ eg, Upper eg d) := by
  have hu := fun eg => uniform eg hd hd'
  have ha := fun eg => upper eg hd hd'
  exact ⟨by simpa [gamma] using sigma_limit hd hd' (hu false) (ha false),
    by simpa [gamma] using sigma_limit hd hd' (hu true) (ha true),
    sigma_ratio hd hd' hu ha,ha⟩

/-- The gain estimate reduced to the published coding inclusion and
the lossless-central conclusions of Theorem 2. -/
theorem gain_of_global (hcode : ZBCoding)
    (hs : sumRate false threshold = 1)
    (hc : ContinuousOn (sumRate false) (Ioc 0 threshold))
    (hmono : StrictMonoOn D (Ioo 1 endpoint))
    (himage : MapsTo D (Ioo 1 endpoint) (Ioo 0 threshold))
    (honto : SurjOn D (Ioo 1 endpoint) (Ioo 0 threshold))
    (hder : ∀ t ∈ Ioo 1 endpoint, HasDerivAt (sumRate false) (Parametric.slope t) (D t))
    {d ε : ℝ} (hd : 0 ≤ d) (hd' : d < 1/2) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (1-ε)*q*Real.sqrt (Real.log 2*r) ≤ operationalGain d r :=
  all_distortions_gain hcode (lossless_upper hs hc hmono himage honto hder)
    (fun _ => upper false) hd hd' hε hε'

/-- Instantiate the endpoint estimates using the global parametrization. -/
theorem gain_of_curve (hcode : ZBCoding)
    (hS : ∀ x ∈ Icc (0:ℝ) 1, sumRate false x = ZbCurve.curve x)
    {d ε : ℝ} (hd : 0 ≤ d) (hd' : d < 1/2) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (1-ε)*q*Real.sqrt (Real.log 2*r) ≤ operationalGain d r := by
  have ht := ZbCurve.ends.2
  have ht' : threshold < 1 := by linarith [ht.2]
  have hs := (hS threshold ⟨ht.1.le,ht'.le⟩).trans (ZbCurve.curve_high le_rfl)
  have hc : ContinuousOn (sumRate false) (Ioc 0 threshold) := by
    apply (ZbCurve.curve_cont.congr hS).mono
    exact fun _ hx => ⟨hx.1.le,hx.2.trans ht'.le⟩
  refine gain_of_global hcode hs hc ZbCurve.D_strict ZbCurve.D_maps ZbCurve.D_surj
    ?_ hd hd' hε hε'
  intro t h
  have htD := ZbCurve.D_maps h
  refine (ZbCurve.curve_der h).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds htD.1 (htD.2.trans ht')] with x hx
  exact hS x ⟨hx.1.le,hx.2.le⟩

run_cmd do
  for result in [``local_quadratics,``gain_of_global,``gain_of_curve] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
