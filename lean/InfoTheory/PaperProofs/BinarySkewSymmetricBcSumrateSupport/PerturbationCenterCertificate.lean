import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationContactCover
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationBsscBarrier

/-! # The BSSC center certificate implies tilted dual additivity -/

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Problems.BinarySkewSymmetricBc
open BsscPerturbationParameters

/-- The non-duplicate row and column condition for the reduced encoder chart. -/
def NonduplicateChart {U V X : Type*} (f : U → V → X) : Prop :=
  (∀ u u', (∀ v, f u v = f u' v) → u = u') ∧
  (∀ v v', (∀ u, f u v = f u v') → v = v')

/-- H2 assigns the actual finite-secant certificate to each expanded
non-duplicate chart with an active product base, including the reflected
row case. Any ordering of the old columns into the first two is allowed. -/
structure BsscCenterBarrierCertificates where
  attached (mirror : Bool) (f : Fin 2 → Fin 3 → Bool × Bool)
    (nondup : NonduplicateChart f)
    (touches : Nonempty (BsscProductEncoding (bsscBarrierBaseEncoder mirror f))) :
    BsscAttachedCone mirror f

/-- The local regions mentioned in H3. For an H1 chart it is enough to
include the whole chart here, because H1 already bounds all center laws
and identifies its sole maximizing physical prior. -/
def BsscInCenterRegion (H2 : BsscCenterBarrierCertificates)
    {U V : Type*} [Fintype U] [Fintype V] (f : U → V → Bool × Bool) (p : ChartLaw (U × V)) : Prop :=
  Nonempty (BsscProductEncoding f) ∨
  (∃ (eU : U ≃ Fin 2) (eV : V ≃ Fin 3),
    let g (u : Fin 2) (v : Fin 3) := f (eU.symm u) (eV.symm v)
    let q := chartMap (eU.prodCongr eV) p
    ∃ (nondup : NonduplicateChart g)
      (touches : Nonempty (BsscProductEncoding (bsscBarrierBaseEncoder false g))),
      let cone := (H2.attached false g nondup touches).barrier
      barrierColumnMass q.val ≤ cone.height ∧ normalizedBarrierFace q.val ∈ cone.base) ∨
  (∃ (eU : U ≃ Fin 3) (eV : V ≃ Fin 2),
    let g (v : Fin 2) (u : Fin 3) := f (eU.symm u) (eV.symm v)
    let q := chartMap (fun uv => (eV uv.2, eU uv.1)) p
    ∃ (nondup : NonduplicateChart g)
      (touches : Nonempty (BsscProductEncoding (bsscBarrierBaseEncoder true g))),
      let cone := (H2.attached true g nondup touches).barrier
      barrierColumnMass q.val ≤ cone.height ∧ normalizedBarrierFace q.val ∈ cone.base)

/-- H3 is the strict center gap outside the active regions and certified
cones, on the full canonical encoder family before symmetry reduction. -/
def BsscStrictCenterGap (H2 : BsscCenterBarrierCertificates) : Prop :=
  ∀ (d : CanonicalDetChart (Bool × Bool)) (p : CanonicalChartLaw d),
    ¬ BsscInCenterRegion H2 d.val.2 p →
    deterministicChartValue (channel center) (α center) (tilt center) d.val.2 p < bound center

set_option maxHeartbeats 1200000 in
private theorem eventually_bssc_center_contact_le {U V : Type*} [Fintype U] [Fintype V]
    (f : U → V → Bool × Bool) (p : ChartLaw (U × V))
    (hGJNW : GengJogNairWang13 binarySkewSymmetricBC) (hH1 : BsscActiveCenterCertificate)
    (H2 : BsscCenterBarrierCertificates) (hRegion : BsscInCenterRegion H2 f p)
    (hContact : bound center ≤ deterministicChartValue (channel center) (α center) (tilt center) f p) :
    ∃ W : Set (ChartLaw (U × V)), IsOpen W ∧ p ∈ W ∧
      ∀ᶠ θ in 𝓝 center, ∀ p' ∈ W, deterministicChartValue θ.channel θ.α θ.tilt f p' ≤ θ.bound := by
  rcases hRegion with ⟨⟨role⟩⟩ | ⟨eU, eV, nondup, touches, hm, hn⟩ | ⟨eU, eV, nondup, touches, hm, hn⟩
  · exact eventually_bssc_active_chart_le role hGJNW hH1 p hContact
  · let g (u : Fin 2) (v : Fin 3) := f (eU.symm u) (eV.symm v)
    let F := chartMap (eU.prodCongr eV)
    have hRelabel (θ : BsscPerturbationParameters) (p' : ChartLaw (U × V)) :
        deterministicChartValue (bsscBarrierChannel false θ) (bsscBarrierWeight false θ) θ.tilt g (F p') =
          deterministicChartValue θ.channel θ.α θ.tilt f p' :=
      deterministicChartValue_relabel θ.channel θ.α θ.tilt f eU eV p'
    obtain ⟨W, hW, hpW, hLocal⟩ := eventually_bssc_attached_cone_le false g
      (H2.attached false g nondup touches) hGJNW hH1 (F p) hm hn
      (by rw [hRelabel]; exact hContact)
    refine ⟨F ⁻¹' W, hW.preimage (continuous_chartMap _), hpW, hLocal.mono ?_⟩
    intro θ hθ p' hp'
    rw [← hRelabel θ p']
    exact hθ _ hp'
  · let g (v : Fin 2) (u : Fin 3) := f (eU.symm u) (eV.symm v)
    let F := chartMap (fun uv : U × V => (eV uv.2, eU uv.1))
    have hRelabel (θ : BsscPerturbationParameters) (p' : ChartLaw (U × V)) :
        deterministicChartValue (bsscBarrierChannel true θ) (bsscBarrierWeight true θ) θ.tilt g (F p') =
          deterministicChartValue θ.channel θ.α θ.tilt f p' :=
      deterministicChartValue_relabel_swap θ.channel θ.α θ.tilt f eU eV p'
    obtain ⟨W, hW, hpW, hLocal⟩ := eventually_bssc_attached_cone_le true g
      (H2.attached true g nondup touches) hGJNW hH1 (F p) hm hn
      (by rw [hRelabel]; exact hContact)
    refine ⟨F ⁻¹' W, hW.preimage (continuous_chartMap _), hpW, hLocal.mono ?_⟩
    intro θ hθ p' hp'
    rw [← hRelabel θ p']
    exact hθ _ hp'

/-- H1, H2, and H3 give local additivity of the actual tilted supremum,
simultaneously in the channel rows, interior weight, and both tilts. -/
theorem eventually_bssc_dual_additivity_of_center_certificate
    (hGJNW : GengJogNairWang13 binarySkewSymmetricBC)
    (hAGN : ∀ T : BroadcastChannel Bool Bool Bool, AnantharamGohariNair19Thm3 T)
    (hAGNProduct : ∀ T₁ T₂ : BroadcastChannel Bool Bool Bool, AnantharamGohariNair19Thm3 (bcProd T₁ T₂))
    (hH1 : BsscActiveCenterCertificate) (H2 : BsscCenterBarrierCertificates) (hH3 : BsscStrictCenterGap H2) :
    ∀ᶠ θ in 𝓝 center, dualFuncB θ.channel θ.α θ.tilt = θ.bound := by
  refine eventually_dualFuncB_bcProd_eq_of_center_contacts T₁ T₂ α b₁ b₂ center
    (fun θ => hAGNProduct θ.T₁ θ.T₂) weight_mem continuous_T₁ continuous_T₂ continuous_α
    continuous_b₁ continuous_b₂ (continuous_bound hAGN) ?_
  intro d p hp
  have hRegion : BsscInCenterRegion H2 d.val.2 p := by
    by_contra hNot
    exact (not_lt_of_ge hp) (hH3 d p hNot)
  exact eventually_bssc_center_contact_le d.val.2 p hGJNW hH1 H2 hRegion hp

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  let declaration := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_bssc_dual_additivity_of_center_certificate
  let axioms ← collectAxioms declaration
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"
