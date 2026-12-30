import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationEnvelope

/-! # Local weighted upper bounds imply the product rate on a common neighborhood -/

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

/-- The compact interval of admissible Marton weights. -/
abbrev MartonWeight := Set.Icc (0 : ℝ) 1

private lemma eventually_exists_minimizer_with_bound
    {Θ A : Type*} [TopologicalSpace Θ] [TopologicalSpace A] [CompactSpace A]
    (f g : Θ → A → ℝ) (center : Θ) (a₀ : A)
    (hf : Continuous (fun z : Θ × A => f z.1 z.2))
    (hUnique : ∀ a ≠ a₀, f center a₀ < f center a)
    (hUpper : {z : Θ × A | g z.1 z.2 ≤ f z.1 z.2} ∈ 𝓝 (center, a₀)) :
    ∀ᶠ t in 𝓝 center, ∃ a, (∀ a', f t a ≤ f t a') ∧ g t a ≤ f t a := by
  obtain ⟨U, hU, V, hV, hBox⟩ := mem_nhds_prod_iff.mp hUpper
  obtain ⟨V', hV'V, hV', haV'⟩ := mem_nhds_iff.mp hV
  have hCompact : IsCompact (Set.univ : Set A) := isCompact_univ
  obtain ⟨U', hU', hCenter, hLocate⟩ :=
    compact_unique_minimizer_localizes f center a₀ hCompact hV' (Set.mem_univ _) haV' hf
      (fun a _ hne => hUnique a hne)
  filter_upwards [hU, hU'.mem_nhds hCenter] with t ht h't
  have hCont : Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨a, haU, hMin⟩ := hCompact.exists_isMinOn ⟨a₀, Set.mem_univ _⟩ hCont.continuousOn
  have haV := hV'V (hLocate t h't a haU (fun a' ha' => hMin ha'))
  exact ⟨a, fun a' => hMin (Set.mem_univ a'),
    hBox (Set.mk_mem_prod ht haV : (t, a) ∈ U ×ˢ V)⟩

set_option maxHeartbeats 800000 in
/-- A local matching upper bound at the center weight is sufficient for the
exact rate formula throughout a channel neighborhood. The actual minimizing
weight is localized using the cited compact weighted auxiliary problem. -/
theorem eventually_marton_product_rate_of_local_phi_upper
    {Θ X Y Z : Type*} [TopologicalSpace Θ] [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    (T₁ T₂ : Θ → BroadcastChannel X Y Z) (center : Θ) (α₀ : MartonWeight)
    (hAGN₁ : ∀ t, AGNPriorEnvelope (T₁ t)) (hAGN₂ : ∀ t, AGNPriorEnvelope (T₂ t))
    (hMin₁ : ∀ t, MinimaxIdentity (T₁ t)) (hMin₂ : ∀ t, MinimaxIdentity (T₂ t))
    (hMinP : ∀ t, MinimaxIdentity (bcProd (T₁ t) (T₂ t)))
    (hT₁ : ∀ x y, Continuous (fun t => (T₁ t).trans x y))
    (hT₂ : ∀ x y, Continuous (fun t => (T₂ t).trans x y))
    (hUnique : ∀ α : MartonWeight, α ≠ α₀ →
      martonPhi (T₁ center) α₀ + martonPhi (T₂ center) α₀ <
        martonPhi (T₁ center) α + martonPhi (T₂ center) α)
    (hUpper : ∀ᶠ z : Θ × MartonWeight in 𝓝 (center, α₀),
      martonPhi (bcProd (T₁ z.1) (T₂ z.1)) z.2 ≤
        martonPhi (T₁ z.1) z.2 + martonPhi (T₂ z.1) z.2) :
    ∀ᶠ t in 𝓝 center,
      martonSumRate (bcProd (T₁ t) (T₂ t)) =
        sInf ((fun α => martonPhi (T₁ t) α + martonPhi (T₂ t) α) '' Set.Icc (0 : ℝ) 1) ∧
      (martonSumRate (bcProd (T₁ t) (T₂ t)) = martonSumRate (T₁ t) + martonSumRate (T₂ t) ↔
        ∃ α ∈ Set.Icc (0 : ℝ) 1,
          martonPhi (T₁ t) α = martonSumRate (T₁ t) ∧ martonPhi (T₂ t) α = martonSumRate (T₂ t)) := by
  let f (t : Θ) (α : MartonWeight) := martonPhi (T₁ t) α + martonPhi (T₂ t) α
  have hf : Continuous (fun z : Θ × MartonWeight => f z.1 z.2) := by
    have h₁ := continuous_martonPhi_of_agn (fun z : Θ × MartonWeight => T₁ z.1) (fun z => z.2.val)
      (fun z => hAGN₁ z.1) (fun z => z.2.property) (fun x y => (hT₁ x y).comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)
    have h₂ := continuous_martonPhi_of_agn (fun z : Θ × MartonWeight => T₂ z.1) (fun z => z.2.val)
      (fun z => hAGN₂ z.1) (fun z => z.2.property) (fun x y => (hT₂ x y).comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)
    exact h₁.add h₂
  let g (t : Θ) (α : MartonWeight) := martonPhi (bcProd (T₁ t) (T₂ t)) α
  have hLocal : {z : Θ × MartonWeight | g z.1 z.2 ≤ f z.1 z.2} ∈ 𝓝 (center, α₀) := hUpper
  have hExists := eventually_exists_minimizer_with_bound f g center α₀ hf hUnique hLocal
  filter_upwards [hExists] with t ht
  obtain ⟨α, hMin, hBound⟩ := ht
  exact marton_prod_of_local_phi_upper (T₁ t) (T₂ t) (hMin₁ t) (hMin₂ t) (hMinP t)
    ⟨α.val, α.property, (fun β hβ => hMin ⟨β, hβ⟩), hBound⟩

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  let declaration := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_marton_product_rate_of_local_phi_upper
  let axioms ← collectAxioms declaration
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"
