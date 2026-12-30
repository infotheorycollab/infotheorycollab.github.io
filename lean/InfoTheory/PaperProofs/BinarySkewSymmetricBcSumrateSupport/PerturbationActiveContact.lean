import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationChartMax
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationParameters
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationBsscActive

/-! # The local active-face comparison in the actual encoder chart -/

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Problems.BinarySkewSymmetricBc

namespace BsscPerturbationParameters

theorem continuous_bound (hAGN : ∀ T : BroadcastChannel Bool Bool Bool, AnantharamGohariNair19Thm3 T) :
    Continuous bound := by
  unfold bound
  exact (continuous_dualFuncB_of_agn T₁ α b₁ (fun p => hAGN p.T₁)
    continuous_T₁ continuous_α weight_mem continuous_b₁).add
    (continuous_dualFuncB_of_agn T₂ α b₂ (fun p => hAGN p.T₂)
      continuous_T₂ continuous_α weight_mem continuous_b₂)

@[simp] theorem channel_center : channel center = bcProd binarySkewSymmetricBC binarySkewSymmetricBC := by
  simp [channel]

@[simp] theorem bound_center :
    bound center = dualFuncB binarySkewSymmetricBC (1 / 2) 0 + dualFuncB binarySkewSymmetricBC (1 / 2) 0 := by
  simp [bound]

end BsscPerturbationParameters

open BsscPerturbationParameters

theorem eventually_bssc_active_chart_le {U V : Type*} [Fintype U] [Fintype V]
    {f : U → V → Bool × Bool} (role : BsscProductEncoding f)
    (hGJNW : GengJogNairWang13 binarySkewSymmetricBC) (hH1 : BsscActiveCenterCertificate)
    (p : ChartLaw (U × V))
    (hContact : bound center ≤ deterministicChartValue (channel center) (α center) (tilt center) f p) :
    ∃ W : Set (ChartLaw (U × V)), IsOpen W ∧ p ∈ W ∧
      ∀ᶠ θ in 𝓝 center, ∀ p' ∈ W, deterministicChartValue θ.channel θ.α θ.tilt f p' ≤ θ.bound := by
  have hP := role.center_prior_of_contact hGJNW hH1 p (by simpa only
    [bound_center, channel_center, α_center, tilt_center] using hContact)
  obtain ⟨B, hB, hP₀, hLocal⟩ := eventually_bsscProductBranchValue_le T₁ T₂ α b₁ b₂ center
    continuous_T₁ continuous_T₂ continuous_α weight_mem continuous_b₁ continuous_b₂
    T₁_center T₂_center α_center b₁_center b₂_center hGJNW hH1 role.first role.second
  let F (p' : ChartLaw (U × V)) := ((ChartLaw.toProbDist p').map (fun uv => f uv.1 uv.2)).pmf
  refine ⟨F ⁻¹' B, hB.preimage (continuous_chart_physical_prior f), ?_, ?_⟩
  · change ((ChartLaw.toProbDist p).map (fun uv => f uv.1 uv.2)).pmf ∈ B
    rwa [hP]
  · filter_upwards [hLocal] with θ hθ p' hp'
    have h := role.objective_eq θ.channel θ.α θ.tilt (ChartLaw.toProbDist p')
    change deterministicChartValue θ.channel θ.α θ.tilt f p' =
      bsscProductBranchValue role.first role.second θ.channel θ.α θ.tilt
        ((ChartLaw.toProbDist p').map (fun uv => f uv.1 uv.2)) at h
    rw [h]
    exact hθ _ hp'

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  let declaration := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_bssc_active_chart_le
  let axioms ← collectAxioms declaration
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"
