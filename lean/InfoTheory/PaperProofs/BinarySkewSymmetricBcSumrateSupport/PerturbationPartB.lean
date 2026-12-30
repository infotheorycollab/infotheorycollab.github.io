import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationLocalRate

/-! # The printed open-neighborhood rate conclusions -/

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Problems.BinarySkewSymmetricBc

private theorem continuous_binaryBroadcastRows_trans (x : Bool) (y : Bool × Bool) :
    Continuous (fun R : BinaryBroadcastRows => (BinaryBroadcastRows.toChannel R).trans x y) := by
  exact (continuous_apply y).comp (continuous_subtype_val.comp (continuous_apply x))

set_option maxHeartbeats 800000 in
/-- Part (b) of the perturbation theorem in the space of actual binary
channel rows, assuming the open-neighborhood dual equality from part (a).
The same smaller neighborhood works for both factors and for the self-product. -/
theorem bssc_marton_product_on_smaller_neighborhood
    (hGJNW : GengJogNairWang13 binarySkewSymmetricBC)
    (hEnv : ∀ T : BroadcastChannel Bool Bool Bool, AGNPriorEnvelope T)
    (hAGN : ∀ T : BroadcastChannel Bool Bool Bool, AnantharamGohariNair19Thm3 T)
    (hMin : ∀ T : BroadcastChannel Bool Bool Bool, MinimaxIdentity T)
    (hMinP : ∀ T₁ T₂ : BroadcastChannel Bool Bool Bool, MinimaxIdentity (bcProd T₁ T₂))
    {N : Set BinaryBroadcastRows} (hN : IsOpen N) (hCenter : binaryBroadcastRows binarySkewSymmetricBC ∈ N)
    {W : Set ℝ} (hW : IsOpen W) (hHalf : (1 / 2 : ℝ) ∈ W)
    {V : Set (Bool → ℝ)} (hV : IsOpen V) (hZero : (0 : Bool → ℝ) ∈ V)
    (hDual : ∀ R₁ ∈ N, ∀ R₂ ∈ N, ∀ α ∈ W, ∀ b₁ ∈ V, ∀ b₂ ∈ V,
      dualFuncB (bcProd (BinaryBroadcastRows.toChannel R₁) (BinaryBroadcastRows.toChannel R₂))
        α (fun x => b₁ x.1 + b₂ x.2) =
        dualFuncB (BinaryBroadcastRows.toChannel R₁) α b₁ +
          dualFuncB (BinaryBroadcastRows.toChannel R₂) α b₂) :
    ∃ N' ⊆ N, IsOpen N' ∧ binaryBroadcastRows binarySkewSymmetricBC ∈ N' ∧
      (∀ R₁ ∈ N', ∀ R₂ ∈ N',
        let T₁ := BinaryBroadcastRows.toChannel R₁
        let T₂ := BinaryBroadcastRows.toChannel R₂
        martonSumRate (bcProd T₁ T₂) =
          sInf ((fun α => martonPhi T₁ α + martonPhi T₂ α) '' Set.Icc (0 : ℝ) 1) ∧
        (martonSumRate (bcProd T₁ T₂) = martonSumRate T₁ + martonSumRate T₂ ↔
          ∃ α ∈ Set.Icc (0 : ℝ) 1, martonPhi T₁ α = martonSumRate T₁ ∧ martonPhi T₂ α = martonSumRate T₂)) ∧
      (∀ R ∈ N', let T := BinaryBroadcastRows.toChannel R
        martonSumRate (bcProd T T) = 2 * martonSumRate T) := by
  let r₀ := binaryBroadcastRows binarySkewSymmetricBC
  let T₁ (R : BinaryBroadcastRows × BinaryBroadcastRows) := BinaryBroadcastRows.toChannel R.1
  let T₂ (R : BinaryBroadcastRows × BinaryBroadcastRows) := BinaryBroadcastRows.toChannel R.2
  let center := (r₀, r₀)
  have hC : BinaryBroadcastRows.toChannel r₀ = binarySkewSymmetricBC := binaryBroadcastRows_toChannel _
  have hWnear : {z : MartonWeight | z.val ∈ W} ∈ 𝓝 martonHalfWeight := by
    apply continuous_subtype_val.continuousAt.preimage_mem_nhds
    exact hW.mem_nhds hHalf
  have hNearDual : ∀ᶠ z : (BinaryBroadcastRows × BinaryBroadcastRows) × MartonWeight
      in 𝓝 (center, martonHalfWeight), ∀ b₁ ∈ V, ∀ b₂ ∈ V,
        dualFuncB (bcProd (T₁ z.1) (T₂ z.1)) z.2 (fun x => b₁ x.1 + b₂ x.2) =
          dualFuncB (T₁ z.1) z.2 b₁ + dualFuncB (T₂ z.1) z.2 b₂ := by
    have hNN : N ×ˢ N ∈ 𝓝 center := (hN.prod hN).mem_nhds (Set.mk_mem_prod hCenter hCenter)
    have hBox : (N ×ˢ N) ×ˢ {z : MartonWeight | z.val ∈ W} ∈ 𝓝 (center, martonHalfWeight) :=
      mem_nhds_prod_iff.mpr ⟨_, hNN, _, hWnear, Set.Subset.rfl⟩
    filter_upwards [hBox] with z hz b₁ hb₁ b₂ hb₂
    exact hDual z.1.1 hz.1.1 z.1.2 hz.1.2 z.2.val hz.2 b₁ hb₁ b₂ hb₂
  have hRate := bssc_eventually_marton_product_of_local_dual T₁ T₂ center
    (fun x y => (continuous_binaryBroadcastRows_trans x y).comp continuous_fst)
    (fun x y => (continuous_binaryBroadcastRows_trans x y).comp continuous_snd)
    hC hC hGJNW (hEnv _) (fun R => hEnv (T₁ R)) (fun R => hEnv (T₂ R))
    (fun R => hAGN (T₁ R)) (fun R => hAGN (T₂ R)) (fun R => hMin (T₁ R)) (fun R => hMin (T₂ R))
    (fun R => hMinP (T₁ R) (T₂ R)) (hV.mem_nhds hZero) hNearDual
  obtain ⟨U₁, hU₁, U₂, hU₂, hBox⟩ := mem_nhds_prod_iff.mp hRate
  obtain ⟨V₁, hV₁U, hV₁, hr₁⟩ := mem_nhds_iff.mp hU₁
  obtain ⟨V₂, hV₂U, hV₂, hr₂⟩ := mem_nhds_iff.mp hU₂
  let N' := (V₁ ∩ V₂) ∩ N
  have hFormula (R₁ : BinaryBroadcastRows) (hR₁ : R₁ ∈ N') (R₂ : BinaryBroadcastRows) (hR₂ : R₂ ∈ N') :=
    hBox (Set.mk_mem_prod (hV₁U hR₁.1.1) (hV₂U hR₂.1.2) : (R₁, R₂) ∈ U₁ ×ˢ U₂)
  refine ⟨N', fun _ h => h.2, (hV₁.inter hV₂).inter hN, ⟨⟨hr₁, hr₂⟩, hCenter⟩, hFormula, ?_⟩
  intro R hR
  obtain ⟨a, ha, hOpt⟩ := (hMin (BinaryBroadcastRows.toChannel R)).attained
  have hSelf := (hFormula R hR R hR).2.mpr ⟨a, ha, hOpt, hOpt⟩
  linarith only [hSelf]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  let declaration := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_marton_product_on_smaller_neighborhood
  let axioms ← collectAxioms declaration
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"
