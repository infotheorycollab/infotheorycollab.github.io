import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationLocalTilt
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationRate
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationRtd

/-! # Theorem 5(b) from its local tilted-dual hypothesis -/

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Problems.BinarySkewSymmetricBc

/-- The centered admissible weight. -/
noncomputable def martonHalfWeight : MartonWeight := ⟨1 / 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 800000 in
/-- The local rate and common-minimizer formulas in part (b), starting from the
local tilted dual equality of part (a). The weight localization uses the
actual two-point BSSC RTD scheme. -/
theorem bssc_eventually_marton_product_of_local_dual
    {Θ : Type*} [TopologicalSpace Θ] (T₁ T₂ : Θ → BroadcastChannel Bool Bool Bool) (center : Θ)
    (hT₁ : ∀ x y, Continuous (fun t => (T₁ t).trans x y))
    (hT₂ : ∀ x y, Continuous (fun t => (T₂ t).trans x y))
    (hCenter₁ : T₁ center = binarySkewSymmetricBC) (hCenter₂ : T₂ center = binarySkewSymmetricBC)
    (hGJNW : GengJogNairWang13 binarySkewSymmetricBC)
    (hEnv₀ : AGNPriorEnvelope binarySkewSymmetricBC)
    (hEnv₁ : ∀ t, AGNPriorEnvelope (T₁ t)) (hEnv₂ : ∀ t, AGNPriorEnvelope (T₂ t))
    (hAGN₁ : ∀ t, AnantharamGohariNair19Thm3 (T₁ t)) (hAGN₂ : ∀ t, AnantharamGohariNair19Thm3 (T₂ t))
    (hMin₁ : ∀ t, MinimaxIdentity (T₁ t)) (hMin₂ : ∀ t, MinimaxIdentity (T₂ t))
    (hMinP : ∀ t, MinimaxIdentity (bcProd (T₁ t) (T₂ t)))
    {V : Set (Bool → ℝ)} (hV : V ∈ 𝓝 0)
    (hDual : ∀ᶠ z : Θ × MartonWeight in 𝓝 (center, martonHalfWeight), ∀ b₁ ∈ V, ∀ b₂ ∈ V,
      dualFuncB (bcProd (T₁ z.1) (T₂ z.1)) z.2 (fun x => b₁ x.1 + b₂ x.2) =
        dualFuncB (T₁ z.1) z.2 b₁ + dualFuncB (T₂ z.1) z.2 b₂) :
    ∀ᶠ t in 𝓝 center,
      martonSumRate (bcProd (T₁ t) (T₂ t)) =
        sInf ((fun α => martonPhi (T₁ t) α + martonPhi (T₂ t) α) '' Set.Icc (0 : ℝ) 1) ∧
      (martonSumRate (bcProd (T₁ t) (T₂ t)) = martonSumRate (T₁ t) + martonSumRate (T₂ t) ↔
        ∃ α ∈ Set.Icc (0 : ℝ) 1,
          martonPhi (T₁ t) α = martonSumRate (T₁ t) ∧ martonPhi (T₂ t) α = martonSumRate (T₂ t)) := by
  have hPhi := eventually_martonPhi_bcProd_eq_of_local_dual (T₁ ∘ Prod.fst) (T₂ ∘ Prod.fst)
    (fun z : Θ × MartonWeight => z.2.val) (center, martonHalfWeight)
    (fun x y => (hT₁ x y).comp continuous_fst) (fun x y => (hT₂ x y).comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd) (fun z => z.2.property)
    hCenter₁ hCenter₂ rfl hGJNW (fun z => hEnv₁ z.1) (fun z => hEnv₂ z.1)
    (fun z => hAGN₁ z.1) (fun z => hAGN₂ z.1) hV hDual
  have hUnique (α : MartonWeight) (hNe : α ≠ martonHalfWeight) :
      martonPhi (T₁ center) martonHalfWeight + martonPhi (T₂ center) martonHalfWeight <
        martonPhi (T₁ center) α + martonPhi (T₂ center) α := by
    have h := bssc_martonPhi_half_unique_min hEnv₀ hGJNW α.val α.property
      (fun he => hNe (Subtype.ext he))
    rw [hCenter₁, hCenter₂]
    exact add_lt_add h h
  exact eventually_marton_product_rate_of_local_phi_upper T₁ T₂ center martonHalfWeight
    hEnv₁ hEnv₂ hMin₁ hMin₂ hMinP hT₁ hT₂ hUnique (hPhi.mono fun _ h => h.le)

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  let declaration := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_eventually_marton_product_of_local_dual
  let axioms ← collectAxioms declaration
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"
