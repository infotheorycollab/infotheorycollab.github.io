import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationMarginals

/-! # Part (b) in the printed marginal-channel topology -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Problems.BinarySkewSymmetricBc

set_option maxHeartbeats 800000 in
/-- The rate conclusions on a smaller open neighborhood of the two
marginal transition tables, with the local equality of part (a) as premise.
Every joint-row realization of a marginal pair is allowed. -/
theorem bssc_marton_product_on_smaller_marginal_neighborhood
    (hGJNW : GengJogNairWang13 binarySkewSymmetricBC)
    (hEnv : ∀ T : BroadcastChannel Bool Bool Bool, AGNPriorEnvelope T)
    (hAGN : ∀ T : BroadcastChannel Bool Bool Bool, AnantharamGohariNair19Thm3 T)
    (hMin : ∀ T : BroadcastChannel Bool Bool Bool, MinimaxIdentity T)
    (hMinP : ∀ T₁ T₂ : BroadcastChannel Bool Bool Bool, MinimaxIdentity (bcProd T₁ T₂))
    {N : Set BinaryBroadcastMarginals} (hN : IsOpen N) (hCenter : binaryBroadcastMarginals binarySkewSymmetricBC ∈ N)
    {W : Set ℝ} (hW : IsOpen W) (hHalf : (1 / 2 : ℝ) ∈ W)
    {V : Set (Bool → ℝ)} (hV : IsOpen V) (hZero : (0 : Bool → ℝ) ∈ V)
    (hDual : ∀ (T₁ : BroadcastChannel Bool Bool Bool), binaryBroadcastMarginals T₁ ∈ N →
      ∀ (T₂ : BroadcastChannel Bool Bool Bool), binaryBroadcastMarginals T₂ ∈ N →
        ∀ α ∈ W, ∀ b₁ ∈ V, ∀ b₂ ∈ V,
          dualFuncB (bcProd T₁ T₂) α (fun x => b₁ x.1 + b₂ x.2) =
            dualFuncB T₁ α b₁ + dualFuncB T₂ α b₂) :
    ∃ N' ⊆ N, IsOpen N' ∧ binaryBroadcastMarginals binarySkewSymmetricBC ∈ N' ∧
      (∀ (T₁ : BroadcastChannel Bool Bool Bool), binaryBroadcastMarginals T₁ ∈ N' →
        ∀ (T₂ : BroadcastChannel Bool Bool Bool), binaryBroadcastMarginals T₂ ∈ N' →
          martonSumRate (bcProd T₁ T₂) =
            sInf ((fun α => martonPhi T₁ α + martonPhi T₂ α) '' Set.Icc (0 : ℝ) 1) ∧
          (martonSumRate (bcProd T₁ T₂) = martonSumRate T₁ + martonSumRate T₂ ↔
            ∃ α ∈ Set.Icc (0 : ℝ) 1, martonPhi T₁ α = martonSumRate T₁ ∧ martonPhi T₂ α = martonSumRate T₂)) ∧
      (∀ (T : BroadcastChannel Bool Bool Bool), binaryBroadcastMarginals T ∈ N' →
        martonSumRate (bcProd T T) = 2 * martonSumRate T) := by
  let U := binaryMarginalProjection ⁻¹' N
  have hU : IsOpen U := hN.preimage continuous_binaryMarginalProjection
  have hU₀ : binaryBroadcastRows binarySkewSymmetricBC ∈ U := by
    change binaryBroadcastMarginals
      (BinaryBroadcastRows.toChannel (binaryBroadcastRows binarySkewSymmetricBC)) ∈ N
    rwa [binaryBroadcastRows_toChannel]
  obtain ⟨U', _, hU', hU₀', hRate, hSelf⟩ :=
    bssc_marton_product_on_smaller_neighborhood hGJNW hEnv hAGN hMin hMinP hU hU₀ hW hHalf hV hZero
      (fun R₁ hR₁ R₂ hR₂ α ha b₁ hb₁ b₂ hb₂ =>
        hDual (BinaryBroadcastRows.toChannel R₁) hR₁
          (BinaryBroadcastRows.toChannel R₂) hR₂ α ha b₁ hb₁ b₂ hb₂)
  obtain ⟨M, hM, hM₀, hLift⟩ := bssc_marginal_neighborhood_inside_rows hU' hU₀'
  have hIn (T : BroadcastChannel Bool Bool Bool) (h : binaryBroadcastMarginals T ∈ M) :
      binaryBroadcastRows T ∈ U' := by
    apply hLift
    change binaryBroadcastMarginals (BinaryBroadcastRows.toChannel (binaryBroadcastRows T)) ∈ M
    simpa only [binaryBroadcastRows_toChannel] using h
  refine ⟨M ∩ N, fun _ h => h.2, hM.inter hN, ⟨hM₀, hCenter⟩, ?_, ?_⟩
  · intro T₁ hT₁ T₂ hT₂
    simpa only [binaryBroadcastRows_toChannel] using
      hRate (binaryBroadcastRows T₁) (hIn T₁ hT₁.1) (binaryBroadcastRows T₂) (hIn T₂ hT₂.1)
  · intro T hT
    simpa only [binaryBroadcastRows_toChannel] using hSelf (binaryBroadcastRows T) (hIn T hT.1)

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  let declaration := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_marton_product_on_smaller_marginal_neighborhood
  let axioms ← collectAxioms declaration
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"
