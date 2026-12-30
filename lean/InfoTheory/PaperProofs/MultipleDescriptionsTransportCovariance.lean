import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.OrLaw
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.IndependentBlock
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Operational
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Subadditivity
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructureDecoders
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.RemoteSource
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalInverse
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalMain
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.CodingClosure
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Local
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.EgEndpoint
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.TensorRayleigh

/-!
# Multiple descriptions via binary transport and covariance

The two external premises are displayed in the results that use them.
The finite functional representation lemma enters only the decoder change
in Proposition 1. The strict Zhang–Berger coding theorem enters only the
operational lower bound (Corollary 1). The region calculations are intrinsic.
The finite rational two-letter witness in Theorem 1(b) is separately
certified by the interval computation in the supplement.

* Lemma 1 and Theorem 1(a): `exact_binary_transport`, `single_cov`,
  `equality_iff_or_and`, `block_cov`.
* Theorem 1(b): `phiN_tendsto`, `operational_converse`, `independent_coordinates`.
* Proposition 1: `decoder_equivalence`, `Structure.structural`.
* Theorem 2: `global_curves`, `Global.phi_inverse`, `ZbCurve.unique`,
  `ZbCurve.benchmark`, `EgCurve.psi_strictConvex`, `ZbCurve.strict_curve`.
  `Global.or_zb` and `Global.or_eg` give the exact finite witnesses.
* Proposition 2: `RemoteSource.attained`, `RemoteSource.threshold`.
* Theorem 3 and Corollary 1: `Positive.local_quadratics`, `operational_gain`.
* Lemma 2: `Positive.all_atoms`, `Positive.X_eq`, `Positive.uniform`.
  `Positive.budget` and `Positive.gain_eq` give the slice identities.
* Theorem 4: `Tensor.exact_cost`, `Tensor.expansion`, `Tensor.rayleigh`,
  `Tensor.nontrivial`, `Tensor.singleton_fixed`, `Tensor.strict_local`.
  `Tensor.Slice.gap` and `Tensor.hessian_operator` identify the operator.
* Lemma 3: `Divergence.kl_expansion`, `Divergence.binary_local`,
  `Divergence.central_local`, `Divergence.mi_local`.
-/

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
open Set Filter Topology Bridge Parametric

/-- Theorem 1(b), with the inverse formula of Theorem 2 substituted. -/
theorem independent_coordinates {n : ℕ} (hn : 0 < n) (P : Fin n → ProbDist Triple)
    (hf : ∀ i, (P i).fst.pmf true = 1/2) {r : ℝ} (hr : 0 ≤ r)
    (hi : mutualInfo ((piProdDist P).map
      (fun x => ((fun i => (x i).2.1),(fun i => (x i).2.2)))) ≤ (n:ℝ)*r) :
    Real.sqrt 2 - 1 - Real.sqrt (Real.log 2 / 2*r) ≤ phiOne r ∧
    phiOne r ≤ (∑ i, cost (P i))/n := by
  have hc := phiOne_convex EgCurve.psi EgCurve.psi_strictConvex.convexOn
    EgCurve.psi_strictAnti EgCurve.psi_zero Global.phi_inverse
  exact ⟨phiOne_bound hr,independent_bound hc hn P hf hi⟩

/-- Proposition 1(a), for either region and either kind of decoder. -/
theorem decoder_equivalence {X A B C : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype C]
    (d : Structure.Dist X A B C) (P : ProbDist X)
    (frl : Structure.Representation (X := X) (A := A) (B := B) (C := C)) (eg det : Bool) :
    Structure.expanded d P eg det = Structure.raw d P eg :=
  Structure.unchanged d P eg det frl

/-- Both exact lossless-central region boundaries, including endpoints. -/
theorem global_curves {d : ℝ} (hd : d ∈ Icc 0 1) :
    Global.sumRate true d = EgCurve.curve d ∧ Global.sumRate false d = ZbCurve.curve d ∧
    (d ∈ Ioo 0 threshold → Global.sumRate false d < Global.sumRate true d) :=
  ⟨Global.eg_exact hd, Global.zb_exact hd, fun h => Global.gap h⟩

/-- The scalar hypotheses of the tensor estimates hold at exactly one
point for each distortion in the open range of Theorem 2. -/
theorem unique_slice {d : ℝ} (hd : d ∈ Ioo 0 threshold) : ∃! x, Tensor.Slice d x := by
  obtain ⟨t,ht,rfl⟩ := ZbCurve.D_surj hd
  obtain ⟨hl,hh⟩ := ZbCurve.bounds ht
  refine ⟨p t,⟨hd.1,hl,hh,?_⟩,?_⟩
  · have h := ZbCurve.root ht
    unfold ZbCurve.cubic at h
    linarith
  · intro x hx
    apply ZbCurve.unique ht ⟨hx.lo,hx.hi⟩
    unfold ZbCurve.cubic
    linarith [hx.cubic]

/-- The coefficient pair at zero central distortion is also (K, 2K). -/
theorem lossless_coefficients :
    Tendsto (fun Δ => (Global.sumRate false (threshold-Δ)-1)/Δ^2)
      (𝓝[>] (0:ℝ)) (𝓝 Positive.K) ∧
    Tendsto (fun Δ => (Global.sumRate true (threshold-Δ)-1)/Δ^2)
      (𝓝[>] (0:ℝ)) (𝓝 (2*Positive.K)) := by
  have ht := ZbCurve.ends.2
  have hu : threshold < 1 := by linarith [ht.2]
  have hshift : Tendsto (fun Δ => threshold - Δ) (𝓝[>] (0:ℝ)) (𝓝[<] threshold) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_const_nhds (x := threshold)).sub
        (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_lt_self threshold (show 0 < x from hx)
  constructor
  · have h := lossless_limit ZbCurve.curve (ZbCurve.curve_high le_rfl)
      (ZbCurve.curve_cont.mono (fun _ hx => ⟨hx.1.le,hx.2.trans hu.le⟩))
      ZbCurve.D_strict ZbCurve.D_maps ZbCurve.D_surj (fun _ h => ZbCurve.curve_der h)
    refine h.congr' ?_
    filter_upwards [hshift.eventually (Ioo_mem_nhdsLT ht.1)] with Δ hΔ
    rw [Global.zb_exact (show threshold-Δ ∈ Icc 0 1 from ⟨hΔ.1.le,(hΔ.2.trans hu).le⟩)]
  · refine (EgCurve.psi_coefficient.comp hshift).congr' ?_
    filter_upwards [hshift.eventually (Ioo_mem_nhdsLT ht.1)] with Δ hΔ
    rw [Global.eg_exact (show threshold-Δ ∈ Icc 0 1 from ⟨hΔ.1.le,(hΔ.2.trans hu).le⟩),
      EgCurve.curve,min_eq_left hΔ.2.le]
    simp only [Function.comp_apply]
    ring

/-- Corollary 1 at every central distortion, including zero. -/
theorem operational_gain (coding : Positive.StrictZBCoding)
    {d ε : ℝ} (hd : 0 ≤ d) (hd' : d < 1/2) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (1-ε)*Positive.q*Real.sqrt (Real.log 2*r) ≤ Positive.operationalGain d r :=
  Positive.gain_of_curve (Positive.coding_closure coding)
    (fun _ h => Global.zb_exact h) hd hd' hε hε'

run_cmd do
  for result in [``Global.or_zb,``Global.or_eg,``Positive.budget,``Positive.gain_eq,``Tensor.Slice.gap,``Tensor.hessian_operator,
      ``unique_slice,``lossless_coefficients,``independent_coordinates,``decoder_equivalence,``global_curves,``operational_gain,
      ``exact_binary_transport,``single_cov,``equality_iff_or_and,``block_cov,``phiN_tendsto,
      ``operational_converse,``Structure.structural,``Global.phi_inverse,``ZbCurve.unique,
      ``ZbCurve.benchmark,``EgCurve.psi_strictConvex,``ZbCurve.strict_curve,``RemoteSource.attained,
      ``RemoteSource.threshold,``Positive.local_quadratics,``Positive.all_atoms,``Positive.X_eq,
      ``Positive.uniform,``Tensor.exact_cost,``Tensor.expansion,``Tensor.rayleigh,``Tensor.nontrivial,
      ``Tensor.singleton_fixed,``Tensor.strict_local,``Divergence.kl_expansion,
      ``Divergence.binary_local,``Divergence.central_local,``Divergence.mi_local] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
