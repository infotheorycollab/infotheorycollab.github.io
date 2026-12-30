import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationBinaryChannel
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationChartMax
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationTilt

/-! # Localization of the maximizing prior and the small supporting tilt -/

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.BinarySkewSymmetricBc

/-- The center weighted value is the entropy maximum plus the zero-tilt dual value. -/
theorem bssc_martonPhi_half_eq_output_add_dual
    (hEnv : AGNPriorEnvelope binarySkewSymmetricBC) (hGJNW : GengJogNairWang13 binarySkewSymmetricBC) :
    martonPhi binarySkewSymmetricBC (1 / 2) =
      binaryOutputEntropyValue binarySkewSymmetricBC (1 / 2) (1 / 2) +
        dualFuncB binarySkewSymmetricBC (1 / 2) (fun _ => 0) := by
  have hα : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  apply le_antisymm
  · obtain ⟨p, hp⟩ := (hEnv.prior_maximum hα).1
    have hC := concaveEnv_le_const (dualFuncAtPrior_le_dualFuncB binarySkewSymmetricBC hα.1 hα.2) p
    have hA : binaryOutputEntropyValue binarySkewSymmetricBC (1 / 2) (p.pmf true) ≤
        binaryOutputEntropyValue binarySkewSymmetricBC (1 / 2) (1 / 2) := by
      by_cases h : p.pmf true = 1 / 2
      · rw [h]
      · exact (binaryOutputEntropyValue_bssc_unique ⟨p.nonneg _, pmf_le_one p _⟩ h).le
    change broadcastOutputEntropy binarySkewSymmetricBC (1 / 2) p +
      concaveEnv (dualFuncAtPrior binarySkewSymmetricBC (1 / 2)) p =
        martonPhi binarySkewSymmetricBC (1 / 2) at hp
    rw [← hp, broadcastOutputEntropy_binary_eq]
    exact add_le_add hA hC
  · obtain ⟨_, _, _, h⟩ := bssc_dualFuncB_value_and_unique hGJNW
    have hA : binaryOutputEntropyValue binarySkewSymmetricBC (1 / 2) (1 / 2) = binaryEntropy (1 / 4) := by
      rw [binaryOutputEntropyValue_bssc_center]
      ring_nf
    rw [hA, h]
    exact martonSumRate_le_martonPhi binarySkewSymmetricBC hα.1 hα.2

/-- Each perturbed binary channel and weight sufficiently close to the BSSC
center admits a supporting tilt in any prescribed neighborhood of zero. -/
theorem eventually_binary_supporting_tilt {Θ : Type*} [TopologicalSpace Θ]
    (T : Θ → BroadcastChannel Bool Bool Bool) (α : Θ → ℝ) (center : Θ)
    (hT : ∀ x y, Continuous (fun t => (T t).trans x y)) (hα : Continuous α)
    (hWeight : ∀ t, α t ∈ Set.Icc 0 1)
    (hCenter : T center = binarySkewSymmetricBC) (hHalf : α center = 1 / 2)
    (hGJNW : GengJogNairWang13 binarySkewSymmetricBC)
    (hEnv : ∀ t, AGNPriorEnvelope (T t)) (hAGN : ∀ t, AnantharamGohariNair19Thm3 (T t))
    {V : Set (Bool → ℝ)} (hV : V ∈ 𝓝 0) :
    ∀ᶠ t in 𝓝 center, ∃ b ∈ V, ∀ p : ProbDist Bool,
      broadcastOutputEntropy (T t) (α t) p + dualFuncB (T t) (α t) b ≤
        martonPhi (T t) (α t) + ∑ x, p.pmf x * b x := by
  have hNear := eventually_binaryOutputEntropy_has_small_tilt T α center hT hα hCenter hHalf hV
  obtain ⟨U, hU, W, hW, hBox⟩ := mem_nhds_prod_iff.1 hNear
  obtain ⟨W', hSub, hW', hHalfW'⟩ := mem_nhds_iff.1 hW
  let A (t : Θ) := binaryOutputEntropyValue (T t) (α t)
  let g (t : Θ) := martonPhi (T t) (α t) - dualFuncB (T t) (α t) (fun _ => 0)
  let K := Set.Icc (0 : ℝ) 1 \ W'
  have hA : Continuous (fun z : Θ × ℝ => A z.1 z.2) :=
    continuous_binaryOutputEntropyValue (T ∘ Prod.fst) (α ∘ Prod.fst) Prod.snd
      (fun x y => (hT x y).comp continuous_fst) (hα.comp continuous_fst) continuous_snd
  have hB := continuous_dualFuncB_of_agn T α (fun _ _ => 0) hAGN hT hα hWeight
    (fun _ => continuous_const)
  have hg : Continuous g := (continuous_martonPhi_of_agn T α hEnv hWeight hT hα).sub hB
  have hValue : g center = binaryOutputEntropyValue binarySkewSymmetricBC (1 / 2) (1 / 2) := by
    have h := hEnv center
    rw [hCenter] at h
    unfold g
    rw [hCenter, hHalf, bssc_martonPhi_half_eq_output_add_dual h hGJNW]
    ring
  have hStrict (p : ℝ) (hp : p ∈ K) : A center p < g center := by
    rw [hValue, show A center p = binaryOutputEntropyValue binarySkewSymmetricBC (1 / 2) p by
      simp only [A, hCenter, hHalf]]
    exact binaryOutputEntropyValue_bssc_unique hp.1 (fun h => hp.2 (h.symm ▸ hHalfW'))
  obtain ⟨U', hU', hCenterU', hGap⟩ :=
    compact_strict_gap_persists A g center (isCompact_Icc.diff hW') hA hg hStrict
  filter_upwards [hU, hU'.mem_nhds hCenterU'] with t ht ht'
  obtain ⟨p, hpMax⟩ := (hEnv t).prior_maximum (hWeight t) |>.1
  have hpW' : p.pmf true ∈ W' := by
    by_contra hpOut
    have hp : p.pmf true ∈ K := ⟨⟨p.nonneg _, pmf_le_one p _⟩, hpOut⟩
    have h := hGap t ht' _ hp
    change binaryOutputEntropyValue (T t) (α t) (p.pmf true) < _ at h
    rw [← broadcastOutputEntropy_binary_eq] at h
    have hC := concaveEnv_le_const (dualFuncAtPrior_le_dualFuncB (T t) (hWeight t).1 (hWeight t).2) p
    dsimp only [g] at h
    linarith only [hpMax, h, hC]
  have hNearP := hBox (Set.mk_mem_prod ht (hSub hpW') : (t, p.pmf true) ∈ U ×ˢ W)
  let s := binaryOutputEntropySlope (T t) (α t) (p.pmf true)
  exact ⟨fun x => if x then s else 0, hNearP.2,
    martonPhi_binary_supporting_tilt (T t) (hEnv t) (hWeight t) p (A t)
      (broadcastOutputEntropy_binary_eq (T t) (α t))
      (concaveOn_binaryOutputEntropyValue (T t) (hWeight t)) hNearP.1 hpMax⟩

/-- The actual weighted Marton functionals tensorize locally under the
local tilted-dual equality. Both supporting tilts are chosen within the
neighborhood where that equality holds. -/
theorem eventually_martonPhi_bcProd_eq_of_local_dual {Θ : Type*} [TopologicalSpace Θ]
    (T₁ T₂ : Θ → BroadcastChannel Bool Bool Bool) (α : Θ → ℝ) (center : Θ)
    (hT₁ : ∀ x y, Continuous (fun t => (T₁ t).trans x y))
    (hT₂ : ∀ x y, Continuous (fun t => (T₂ t).trans x y)) (hα : Continuous α)
    (hWeight : ∀ t, α t ∈ Set.Icc 0 1)
    (hCenter₁ : T₁ center = binarySkewSymmetricBC) (hCenter₂ : T₂ center = binarySkewSymmetricBC)
    (hHalf : α center = 1 / 2) (hGJNW : GengJogNairWang13 binarySkewSymmetricBC)
    (hEnv₁ : ∀ t, AGNPriorEnvelope (T₁ t)) (hEnv₂ : ∀ t, AGNPriorEnvelope (T₂ t))
    (hAGN₁ : ∀ t, AnantharamGohariNair19Thm3 (T₁ t)) (hAGN₂ : ∀ t, AnantharamGohariNair19Thm3 (T₂ t))
    {V : Set (Bool → ℝ)} (hV : V ∈ 𝓝 0)
    (hDual : ∀ᶠ t in 𝓝 center, ∀ b₁ ∈ V, ∀ b₂ ∈ V,
      dualFuncB (bcProd (T₁ t) (T₂ t)) (α t) (fun x => b₁ x.1 + b₂ x.2) =
        dualFuncB (T₁ t) (α t) b₁ + dualFuncB (T₂ t) (α t) b₂) :
    ∀ᶠ t in 𝓝 center, martonPhi (bcProd (T₁ t) (T₂ t)) (α t) =
      martonPhi (T₁ t) (α t) + martonPhi (T₂ t) (α t) := by
  have hTilt₁ := eventually_binary_supporting_tilt T₁ α center hT₁ hα hWeight hCenter₁ hHalf
    hGJNW hEnv₁ hAGN₁ hV
  have hTilt₂ := eventually_binary_supporting_tilt T₂ α center hT₂ hα hWeight hCenter₂ hHalf
    hGJNW hEnv₂ hAGN₂ hV
  filter_upwards [hTilt₁, hTilt₂, hDual] with t h₁ h₂ hB
  obtain ⟨b₁, hb₁, h₁⟩ := h₁
  obtain ⟨b₂, hb₂, h₂⟩ := h₂
  apply le_antisymm
  · exact martonPhi_bcProd_le_of_tilts (T₁ t) (T₂ t) (hWeight t).1 (hWeight t).2 b₁ b₂
      (hB b₁ hb₁ b₂ hb₂).le h₁ h₂
  · exact martonPhi_bcProd_superadd (T₁ t) (T₂ t) (hWeight t).1 (hWeight t).2

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_martonPhi_half_eq_output_add_dual,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_binary_supporting_tilt,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_martonPhi_bcProd_eq_of_local_dual] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
