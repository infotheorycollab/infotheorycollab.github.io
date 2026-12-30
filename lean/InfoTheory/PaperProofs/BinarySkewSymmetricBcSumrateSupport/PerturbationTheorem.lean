import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationCenterCertificate

/-! # Conditional open-neighborhood stability of two-letter Marton tensorization -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Problems.BinarySkewSymmetricBc

set_option maxHeartbeats 900000 in
private theorem bssc_martonPhi_sum_has_least
    (T₁ T₂ : BroadcastChannel Bool Bool Bool) (h₁ : AGNPriorEnvelope T₁) (h₂ : AGNPriorEnvelope T₂) :
    ∃ r : ℝ, IsLeast ((fun α => martonPhi T₁ α + martonPhi T₂ α) '' Set.Icc (0 : ℝ) 1) r := by
  let F (α : MartonWeight) := martonPhi T₁ α + martonPhi T₂ α
  have hc (T : BroadcastChannel Bool Bool Bool) (hT : AGNPriorEnvelope T) :
      Continuous (fun α : MartonWeight => martonPhi T α.val) :=
    continuous_martonPhi_of_agn (fun _ : MartonWeight => T) Subtype.val
      (fun _ => hT) Subtype.property (fun _ _ => continuous_const) continuous_subtype_val
  have hf : Continuous F := (hc T₁ h₁).add (hc T₂ h₂)
  have hCompact : IsCompact (Set.univ : Set MartonWeight) := isCompact_univ
  obtain ⟨a, _, ha⟩ := hCompact.exists_isMinOn
    ⟨martonHalfWeight, Set.mem_univ _⟩ hf.continuousOn
  refine ⟨F a, ⟨a.val, a.property, rfl⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  let w : MartonWeight := ⟨b, hb⟩
  change F a ≤ F w
  exact ha (Set.mem_univ w)

set_option maxHeartbeats 1200000 in
/-- Theorem 5. H1 supplies strict active-face center maxima and curvature,
H2 supplies the uniformly negative secants on attached cones, and H3
supplies the strict center gap outside those regions. Part (a) holds in
the marginal-channel, weight, and tilt neighborhoods. Part (b) holds on
one smaller marginal-channel neighborhood, and the rate minimum is attained. -/
theorem bssc_marton_perturbation_stability
    (hGJNW : GengJogNairWang13 binarySkewSymmetricBC)
    (hEnv : ∀ T : BroadcastChannel Bool Bool Bool, AGNPriorEnvelope T)
    (hAGN : ∀ T : BroadcastChannel Bool Bool Bool, AnantharamGohariNair19Thm3 T)
    (hAGNProduct : ∀ T₁ T₂ : BroadcastChannel Bool Bool Bool, AnantharamGohariNair19Thm3 (bcProd T₁ T₂))
    (hMin : ∀ T : BroadcastChannel Bool Bool Bool, MinimaxIdentity T)
    (hMinProduct : ∀ T₁ T₂ : BroadcastChannel Bool Bool Bool, MinimaxIdentity (bcProd T₁ T₂))
    (hH1 : BsscActiveCenterCertificate) (H2 : BsscCenterBarrierCertificates) (hH3 : BsscStrictCenterGap H2) :
    ∃ (N N' : Set BinaryBroadcastMarginals) (W : Set ℝ) (V : Set (Bool → ℝ)),
      IsOpen N ∧ binaryBroadcastMarginals binarySkewSymmetricBC ∈ N ∧
      IsOpen W ∧ (1 / 2 : ℝ) ∈ W ∧ W ⊆ Set.Ioo 0 1 ∧ IsOpen V ∧ (0 : Bool → ℝ) ∈ V ∧
      (∀ T₁ : BroadcastChannel Bool Bool Bool, binaryBroadcastMarginals T₁ ∈ N →
        ∀ T₂ : BroadcastChannel Bool Bool Bool, binaryBroadcastMarginals T₂ ∈ N →
          ∀ α ∈ W, ∀ b₁ ∈ V, ∀ b₂ ∈ V,
            dualFuncB (bcProd T₁ T₂) α (fun x => b₁ x.1 + b₂ x.2) =
              dualFuncB T₁ α b₁ + dualFuncB T₂ α b₂) ∧
      N' ⊆ N ∧ IsOpen N' ∧ binaryBroadcastMarginals binarySkewSymmetricBC ∈ N' ∧
      (∀ T₁ : BroadcastChannel Bool Bool Bool, binaryBroadcastMarginals T₁ ∈ N' →
        ∀ T₂ : BroadcastChannel Bool Bool Bool, binaryBroadcastMarginals T₂ ∈ N' →
          IsLeast ((fun α => martonPhi T₁ α + martonPhi T₂ α) '' Set.Icc (0 : ℝ) 1)
            (martonSumRate (bcProd T₁ T₂)) ∧
          (martonSumRate (bcProd T₁ T₂) = martonSumRate T₁ + martonSumRate T₂ ↔
            ∃ α ∈ Set.Icc (0 : ℝ) 1,
              martonPhi T₁ α = martonSumRate T₁ ∧ martonPhi T₂ α = martonSumRate T₂)) ∧
      (∀ T : BroadcastChannel Bool Bool Bool, binaryBroadcastMarginals T ∈ N' →
        martonSumRate (bcProd T T) = 2 * martonSumRate T) := by
  obtain ⟨N, W, V, hN, hN₀, hW, hW₀, hI, hV, hV₀, hDual⟩ :=
    bssc_open_marginal_dual_neighborhood
      (eventually_bssc_dual_additivity_of_center_certificate hGJNW hAGN hAGNProduct hH1 H2 hH3)
  obtain ⟨N', hNN', hN', hN'₀, hRate, hSelf⟩ :=
    bssc_marton_product_on_smaller_marginal_neighborhood hGJNW hEnv hAGN hMin hMinProduct
      hN hN₀ hW hW₀ hV hV₀ hDual
  refine ⟨N, N', W, V, hN, hN₀, hW, hW₀, hI, hV, hV₀, hDual, hNN', hN', hN'₀, ?_, hSelf⟩
  intro T₁ hT₁ T₂ hT₂
  obtain ⟨r, hLeast⟩ := bssc_martonPhi_sum_has_least T₁ T₂ (hEnv T₁) (hEnv T₂)
  obtain ⟨hEq, hCommon⟩ := hRate T₁ hT₁ T₂ hT₂
  rw [hLeast.csInf_eq] at hEq
  exact ⟨hEq.symm ▸ hLeast, hCommon⟩

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  let declaration := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_marton_perturbation_stability
  let axioms ← collectAxioms declaration
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"
