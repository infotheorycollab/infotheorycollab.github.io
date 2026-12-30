import Mathlib.Order.Filter.Finite
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationChartCover

/-! # Preserving a compact chart bound from the center contact points -/

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

private lemma eventually_bound_of_local_center_contacts
    {Θ A : Type*} [TopologicalSpace Θ] [TopologicalSpace A]
    (f : Θ → A → ℝ) (g : Θ → ℝ) (center : Θ) {K : Set A} (hK : IsCompact K)
    (hf : Continuous (fun z : Θ × A => f z.1 z.2)) (hg : Continuous g)
    (hContact : ∀ a ∈ K, g center ≤ f center a →
      ∃ W : Set A, IsOpen W ∧ a ∈ W ∧
        ∀ᶠ t in 𝓝 center, ∀ a' ∈ W ∩ K, f t a' ≤ g t) :
    ∀ᶠ t in 𝓝 center, ∀ a ∈ K, f t a ≤ g t := by
  let A' := K
  have hCpt : CompactSpace A' := isCompact_iff_compactSpace.mp hK
  let S : Set (Θ × A') := {z | f z.1 z.2.val ≤ g z.1}
  have hS : ({center} : Set Θ) ×ˢ (Set.univ : Set A') ⊆ interior S := by
    rintro ⟨t, a⟩ ⟨ht, _⟩
    change t = center at ht
    subst t
    by_cases hLt : f center a.val < g center
    · have hLift : Continuous (fun z : Θ × A' => f z.1 z.2.val) :=
        hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      have hOpen : IsOpen {z : Θ × A' | f z.1 z.2.val < g z.1} :=
        isOpen_lt hLift (hg.comp continuous_fst)
      exact mem_interior_iff_mem_nhds.mpr <|
        Filter.mem_of_superset (hOpen.mem_nhds hLt) (fun z h => by
          change f z.1 z.2.val ≤ g z.1
          exact (show f z.1 z.2.val < g z.1 from h).le)
    · obtain ⟨W, hW, haW, hLocal⟩ := hContact a.val a.property (le_of_not_gt hLt)
      let W' : Set A' := (↑) ⁻¹' W
      have hW' : W' ∈ 𝓝 a := (hW.preimage continuous_subtype_val).mem_nhds haW
      have hLocal' : {t | ∀ b ∈ W ∩ K, f t b ≤ g t} ∈ 𝓝 center := hLocal
      refine mem_interior_iff_mem_nhds.mpr (mem_nhds_prod_iff.mpr ⟨_, hLocal', W', hW', ?_⟩)
      rintro ⟨t, b⟩ ⟨ht, hb⟩
      exact ht b.val ⟨hb, b.property⟩
  obtain ⟨U, V, hU, _, hCenter, hUV, hInto⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_univ : IsCompact (Set.univ : Set A'))
      isOpen_interior hS
  filter_upwards [hU.mem_nhds (hCenter (Set.mem_singleton _))] with t ht a ha
  let a' : A' := ⟨a, ha⟩
  exact interior_subset (hInto (Set.mk_mem_prod ht (hUV (Set.mem_univ a')) : (t, a') ∈ U ×ˢ V))

/-- It suffices to bound the dual objective locally at every center contact
point of every reduced deterministic chart. Compactness then supplies one
common neighborhood and comparison with the actual dual suprema. -/
theorem eventually_dualFuncB_bcProd_eq_of_center_contacts
    {Θ X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} [TopologicalSpace Θ]
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    [Nonempty X₁] [Nonempty Y₁] [Nonempty Z₁] [Nonempty X₂] [Nonempty Y₂] [Nonempty Z₂]
    (T₁ : Θ → BroadcastChannel X₁ Y₁ Z₁) (T₂ : Θ → BroadcastChannel X₂ Y₂ Z₂)
    (α : Θ → ℝ) (b₁ : Θ → X₁ → ℝ) (b₂ : Θ → X₂ → ℝ) (center : Θ)
    (hAGN : ∀ t, AnantharamGohariNair19Thm3 (bcProd (T₁ t) (T₂ t)))
    (hWeight : ∀ t, α t ∈ Set.Icc 0 1)
    (hT₁ : ∀ x y, Continuous (fun t => (T₁ t).trans x y))
    (hT₂ : ∀ x y, Continuous (fun t => (T₂ t).trans x y))
    (hα : Continuous α) (hb₁ : ∀ x, Continuous (fun t => b₁ t x))
    (hb₂ : ∀ x, Continuous (fun t => b₂ t x))
    (hB : Continuous (fun t => dualFuncB (T₁ t) (α t) (b₁ t) + dualFuncB (T₂ t) (α t) (b₂ t)))
    (hContact : ∀ (d : CanonicalDetChart (X₁ × X₂)) (p : CanonicalChartLaw d),
      dualFuncB (T₁ center) (α center) (b₁ center) + dualFuncB (T₂ center) (α center) (b₂ center) ≤
        deterministicChartValue (bcProd (T₁ center) (T₂ center)) (α center)
          (fun x => b₁ center x.1 + b₂ center x.2) d.val.2 p →
      ∃ W : Set (CanonicalChartLaw d), IsOpen W ∧ p ∈ W ∧ ∀ᶠ t in 𝓝 center, ∀ p' ∈ W,
        deterministicChartValue (bcProd (T₁ t) (T₂ t)) (α t) (fun x => b₁ t x.1 + b₂ t x.2) d.val.2 p' ≤
        dualFuncB (T₁ t) (α t) (b₁ t) + dualFuncB (T₂ t) (α t) (b₂ t)) :
    ∀ᶠ t in 𝓝 center,
      dualFuncB (bcProd (T₁ t) (T₂ t)) (α t) (fun x => b₁ t x.1 + b₂ t x.2) =
        dualFuncB (T₁ t) (α t) (b₁ t) + dualFuncB (T₂ t) (α t) (b₂ t) := by
  let f (d : CanonicalDetChart (X₁ × X₂)) (t : Θ) (p : CanonicalChartLaw d) :=
    deterministicChartValue (bcProd (T₁ t) (T₂ t)) (α t) (fun x => b₁ t x.1 + b₂ t x.2) d.val.2 p
  let g (t : Θ) := dualFuncB (T₁ t) (α t) (b₁ t) + dualFuncB (T₂ t) (α t) (b₂ t)
  have hChart (d : CanonicalDetChart (X₁ × X₂)) :
      ∀ᶠ t in 𝓝 center, ∀ p, f d t p ≤ g t := by
    have hf : Continuous (fun z : Θ × CanonicalChartLaw d => f d z.1 z.2) :=
      continuous_deterministicChartValue (fun t => bcProd (T₁ t) (T₂ t)) α
        (fun t x => b₁ t x.1 + b₂ t x.2) d.val.2
        (fun x y => (hT₁ x.1 (y.1.1, y.2.1)).mul (hT₂ x.2 (y.1.2, y.2.2)))
        hα (fun x => (hb₁ x.1).add (hb₂ x.2))
    have h := eventually_bound_of_local_center_contacts (f d) g center
      (isCompact_univ : IsCompact (Set.univ : Set (CanonicalChartLaw d))) hf hB (fun p _ hp => by
        obtain ⟨W, hW, hpW, hLocal⟩ := hContact d p hp
        exact ⟨W, hW, hpW, hLocal.mono fun t ht p' hp' => ht p' hp'.1⟩)
    exact h.mono fun t ht p => ht p (Set.mem_univ _)
  filter_upwards [eventually_all.2 hChart] with t ht
  obtain ⟨d, p, hOpt⟩ := dualFuncB_attained_on_canonicalChart (bcProd (T₁ t) (T₂ t)) (hAGN t)
    (hWeight t).1 (hWeight t).2 (fun x => b₁ t x.1 + b₂ t x.2)
  apply le_antisymm
  · rw [hOpt]
    exact ht d p
  · exact dualFuncB_bcProd_superadd (T₁ t) (T₂ t) (hWeight t).1 (hWeight t).2 (b₁ t) (b₂ t)

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  let declaration := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_dualFuncB_bcProd_eq_of_center_contacts
  let axioms ← collectAxioms declaration
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"
