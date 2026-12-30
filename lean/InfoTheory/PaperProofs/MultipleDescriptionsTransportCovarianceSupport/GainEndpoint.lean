import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.EndpointLimit
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Gain

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
open Set Filter Topology Structure Global
open Parametric (threshold endpoint D)

theorem lossless_upper
    (hs : sumRate false threshold = 1)
    (hc : ContinuousOn (sumRate false) (Ioc 0 threshold))
    (hmono : StrictMonoOn D (Ioo 1 endpoint))
    (himage : MapsTo D (Ioo 1 endpoint) (Ioo 0 threshold))
    (honto : SurjOn D (Ioo 1 endpoint) (Ioo 0 threshold))
    (hder : ∀ t ∈ Ioo 1 endpoint, HasDerivAt (sumRate false) (Parametric.slope t) (D t)) :
    LocalUpper 0 := by
  intro ε hε
  have h := Parametric.lossless_limit _ hs hc hmono himage honto hder
  have ht : 0 < threshold := half_pos s_pos
  have hstar : star 0 = threshold := by simp [star,threshold,s]
  have hh : binaryEntropy 0 = 0 := by simp [binaryEntropy,negPLogP,log2]
  filter_upwards [Ioo_mem_nhdsGT ht, h.eventually (gt_mem_nhds (show K < K+ε by linarith)),
    h.eventually (lt_mem_nhds K_pos)] with Δ hΔ hu hl
  have hp := sq_pos_of_pos hΔ.1
  have hpos : 0 < sumRate false (threshold-Δ) - 1 := by
    simpa using (lt_div_iff₀ hp).mp hl
  have hlt : sumRate false (threshold-Δ) < 1 + (K+ε)*Δ^2 := by
    linarith [(div_lt_iff₀ hp).mp hu]
  let T := {r : ℝ | ∃ u v a b, caps u v 0 a b ∈ raw dHam Global.fair false ∧
    (a+b)/2 ≤ threshold-Δ ∧ r = u+v}
  have hT : T.Nonempty := by
    by_contra h0
    change 0 < sInf T - 1 at hpos
    rw [not_nonempty_iff_eq_empty.mp h0, Real.sInf_empty] at hpos
    linarith
  obtain ⟨r,⟨u,v,a,b,hm,hd,hr⟩,hb⟩ := exists_lt_of_csInf_lt hT hlt
  exact ⟨r-1, ⟨u,v,a,b,hm,by rwa [hstar],by rw [hh,hr,add_zero]⟩, by linarith⟩

/-- Corollary 1. The same asymptotic lower bound holds at zero and at
positive central distortion. The only coding input is the cited inclusion. -/
theorem all_distortions_gain (hc : ZBCoding) (h₀ : LocalUpper 0)
    (hpos : ∀ d : ℝ, 0 < d → d < 1/2 → Upper false d)
    {d ε : ℝ} (hd : 0 ≤ d) (hd' : d < 1/2) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (1-ε)*q*Real.sqrt (Real.log 2*r) ≤ operationalGain d r := by
  have hu : LocalUpper d := by
    rcases hd.eq_or_lt with h | h
    · rwa [← h]
    exact pos_local_upper (hpos d h hd')
  filter_upwards [gain_square_root hc hu hε hε',self_mem_nhdsWithin] with r hr h
  change 0 < r at h
  rwa [gain_constant h.le, ← mul_assoc] at hr

run_cmd do
  for result in [``lossless_upper,``all_distortions_gain] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
