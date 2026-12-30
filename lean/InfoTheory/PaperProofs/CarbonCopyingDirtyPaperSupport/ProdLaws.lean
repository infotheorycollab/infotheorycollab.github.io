import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Laws of coordinates of the latent product space

The genie converses use the latent space
`Ω' = ((M × Θ) × (G × W)) × (E_r × E_0)` with the product law
`P' = ((μ_M ⊗ μ_Θ) ⊗ (μ_G ⊗ μ_W)) ⊗ (μ_r ⊗ μ_0)`. This file computes the laws of the groups of
coordinates used there and the resulting independence statements.
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

section
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem map_fst_prob' (μ : Measure α) (ν : Measure β) [SFinite μ] [IsProbabilityMeasure ν] :
    (μ.prod ν).map Prod.fst = μ := by
  rw [Measure.map_fst_prod]; simp

theorem map_snd_prob' (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SFinite ν] :
    (μ.prod ν).map Prod.snd = ν := by
  rw [Measure.map_snd_prod]; simp
end

/-- Cons of a coordinate and a product law is the product law. -/
theorem cons_law {X : Type*} [MeasurableSpace X] {K' : ℕ} (μ0 : Measure X)
    (μ : Fin K' → Measure X) [IsProbabilityMeasure μ0] [∀ j, IsProbabilityMeasure (μ j)] :
    (μ0.prod (Measure.pi μ)).map (fun p => (Fin.cons p.1 p.2 : Fin (K' + 1) → X)) =
      Measure.pi (Fin.cons μ0 μ : (j : Fin (K' + 1)) → Measure X) := by
  have hm : Measurable (fun p : X × (Fin K' → X) => (Fin.cons p.1 p.2 : Fin (K' + 1) → X)) := by
    refine measurable_pi_iff.mpr (fun j => ?_)
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Fin.cons_zero]; exact measurable_fst
    · simp only [Fin.cons_succ]; exact (measurable_pi_apply j').comp measurable_snd
  have : ∀ j, IsProbabilityMeasure ((Fin.cons μ0 μ : (j : Fin (K' + 1)) → Measure X) j) := by
    intro j; refine Fin.cases ?_ (fun j' => ?_) j
    · simpa using (inferInstance : IsProbabilityMeasure μ0)
    · simpa using (inferInstance : IsProbabilityMeasure (μ j'))
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : X × (Fin K' → X) => (Fin.cons p.1 p.2 : Fin (K' + 1) → X)) ⁻¹'
      Set.univ.pi s = s 0 ×ˢ Set.univ.pi (fun j => s j.succ) := by
    ext p
    simp [Fin.forall_fin_succ]
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_succ]
  simp

variable {Mt Θ G W Er E0 : Type*} [MeasurableSpace Mt] [MeasurableSpace Θ] [MeasurableSpace G]
  [MeasurableSpace W] [MeasurableSpace Er] [MeasurableSpace E0]
  (μM : Measure Mt) (μΘ : Measure Θ) (μG : Measure G) (μW : Measure W) (μEr : Measure Er)
  (μE0 : Measure E0) [IsProbabilityMeasure μM] [IsProbabilityMeasure μΘ] [IsProbabilityMeasure μG]
  [IsProbabilityMeasure μW] [IsProbabilityMeasure μEr] [IsProbabilityMeasure μE0]

/-- The latent law. -/
def latentLaw : Measure (((Mt × Θ) × (G × W)) × (Er × E0)) :=
  ((μM.prod μΘ).prod (μG.prod μW)).prod (μEr.prod μE0)

instance : IsProbabilityMeasure (latentLaw μM μΘ μG μW μEr μE0) := by
  unfold latentLaw; infer_instance

theorem latent_map_blocks {S Z : Type*} [MeasurableSpace S] [MeasurableSpace Z]
    {f : G × W → S} {g : Er × E0 → Z} (hf : Measurable f) (hg : Measurable g) :
    (latentLaw μM μΘ μG μW μEr μE0).map (fun ω => ((ω.1.1, f ω.1.2), g ω.2)) =
      ((μM.prod μΘ).prod ((μG.prod μW).map f)).prod ((μEr.prod μE0).map g) := by
  have : (fun ω : ((Mt × Θ) × (G × W)) × (Er × E0) => ((ω.1.1, f ω.1.2), g ω.2)) =
      Prod.map (Prod.map id f) g := rfl
  rw [latentLaw, this, ← Measure.map_prod_map _ _ (measurable_id.prodMap hf) hg,
    ← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]

theorem latent_map_input {S : Type*} [MeasurableSpace S] {f : G × W → S} (hf : Measurable f) :
    (latentLaw μM μΘ μG μW μEr μE0).map (fun ω => (ω.1.1, f ω.1.2)) =
      (μM.prod μΘ).prod ((μG.prod μW).map f) := by
  have : (fun ω : ((Mt × Θ) × (G × W)) × (Er × E0) => (ω.1.1, f ω.1.2)) =
      Prod.map id f ∘ Prod.fst := rfl
  rw [latentLaw, this, ← Measure.map_map (measurable_id.prodMap hf) measurable_fst,
    map_fst_prob', ← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]

theorem latent_map_mG :
    (latentLaw μM μΘ μG μW μEr μE0).map (fun ω => (ω.1.1.1, ω.1.2.1)) = μM.prod μG := by
  have : (fun ω : ((Mt × Θ) × (G × W)) × (Er × E0) => (ω.1.1.1, ω.1.2.1)) =
      Prod.map Prod.fst Prod.fst ∘ Prod.fst := rfl
  rw [latentLaw, this, ← Measure.map_map (measurable_fst.prodMap measurable_fst) measurable_fst,
    map_fst_prob', ← Measure.map_prod_map _ _ measurable_fst measurable_fst, map_fst_prob',
    map_fst_prob']

theorem latent_map_m :
    (latentLaw μM μΘ μG μW μEr μE0).map (fun ω => ω.1.1.1) = μM := by
  have : (fun ω : ((Mt × Θ) × (G × W)) × (Er × E0) => ω.1.1.1) =
      Prod.fst ∘ (fun ω => (ω.1.1.1, ω.1.2.1)) := rfl
  rw [this, ← Measure.map_map measurable_fst (by fun_prop), latent_map_mG, map_fst_prob']

theorem latent_map_G :
    (latentLaw μM μΘ μG μW μEr μE0).map (fun ω => ω.1.2.1) = μG := by
  have : (fun ω : ((Mt × Θ) × (G × W)) × (Er × E0) => ω.1.2.1) =
      Prod.snd ∘ (fun ω => (ω.1.1.1, ω.1.2.1)) := rfl
  rw [this, ← Measure.map_map measurable_snd (by fun_prop), latent_map_mG, map_snd_prob']

theorem latent_indep_mG :
    IndepFun (fun ω : ((Mt × Θ) × (G × W)) × (Er × E0) => ω.1.1.1) (fun ω => ω.1.2.1)
      (latentLaw μM μΘ μG μW μEr μE0) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), latent_map_mG,
    latent_map_m, latent_map_G]

theorem latent_map_wer :
    (latentLaw μM μΘ μG μW μEr μE0).map (fun ω => (ω.1.2.2, ω.2.1)) = μW.prod μEr := by
  have : (fun ω : ((Mt × Θ) × (G × W)) × (Er × E0) => (ω.1.2.2, ω.2.1)) =
      Prod.map (Prod.snd ∘ Prod.snd) Prod.fst := rfl
  rw [latentLaw, this, ← Measure.map_prod_map _ _ (measurable_snd.comp measurable_snd)
    measurable_fst, ← Measure.map_map measurable_snd measurable_snd, map_snd_prob',
    map_snd_prob', map_fst_prob']

theorem latent_map_UE :
    (latentLaw μM μΘ μG μW μEr μE0).map (fun ω => ((ω.1, ω.2.1), ω.2.2)) =
      ((((μM.prod μΘ).prod (μG.prod μW))).prod μEr).prod μE0 := by
  have h := Measure.prodAssoc_prod (μ := (μM.prod μΘ).prod (μG.prod μW)) (ν := μEr) (τ := μE0)
  rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq] at h
  rw [latentLaw, h]
  rfl

theorem latent_map_U :
    (latentLaw μM μΘ μG μW μEr μE0).map (fun ω => (ω.1, ω.2.1)) =
      ((μM.prod μΘ).prod (μG.prod μW)).prod μEr := by
  have : (fun ω : ((Mt × Θ) × (G × W)) × (Er × E0) => (ω.1, ω.2.1)) =
      Prod.map id Prod.fst := rfl
  rw [latentLaw, this, ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
    map_fst_prob']

theorem latent_map_E :
    (latentLaw μM μΘ μG μW μEr μE0).map (fun ω => ω.2.2) = μE0 := by
  have : (fun ω : ((Mt × Θ) × (G × W)) × (Er × E0) => ω.2.2) = Prod.snd ∘ Prod.snd := rfl
  rw [latentLaw, this, ← Measure.map_map measurable_snd measurable_snd, map_snd_prob',
    map_snd_prob']

theorem latent_indep_UE :
    IndepFun (fun ω : ((Mt × Θ) × (G × W)) × (Er × E0) => (ω.1, ω.2.1)) (fun ω => ω.2.2)
      (latentLaw μM μΘ μG μW μEr μE0) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), latent_map_UE,
    latent_map_U, latent_map_E]

/-- The pair `((m, g), w ⊕ e_r)` for any measurable combination of `w` and `e_r`. -/
theorem latent_indep_xb {B : Type*} [MeasurableSpace B] {h : W × Er → B} (hh : Measurable h) :
    IndepFun (fun ω : ((Mt × Θ) × (G × W)) × (Er × E0) => (ω.1.1.1, ω.1.2.1))
      (fun ω => h (ω.1.2.2, ω.2.1)) (latentLaw μM μΘ μG μW μEr μE0) := by
  have hx : Measurable (fun ω : ((Mt × Θ) × (G × W)) × (Er × E0) => (ω.1.1.1, ω.1.2.1)) := by
    fun_prop
  have hw : Measurable (fun ω : ((Mt × Θ) × (G × W)) × (Er × E0) => (ω.1.2.2, ω.2.1)) := by
    fun_prop
  -- The two coordinates are functions of independent blocks.
  have hind : IndepFun (fun ω : ((Mt × Θ) × (G × W)) × (Er × E0) => (ω.1.1.1, ω.1.2.1))
      (fun ω => (ω.1.2.2, ω.2.1)) (latentLaw μM μΘ μG μW μEr μE0) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hw.aemeasurable, latent_map_mG,
      latent_map_wer]
    -- `((m, g), (w, e_r))` is the image of `(((m, θ), (g, w)), e_r)`
    have hfun : (fun ω : ((Mt × Θ) × (G × W)) × (Er × E0) =>
        ((ω.1.1.1, ω.1.2.1), (ω.1.2.2, ω.2.1))) =
        (fun z : ((Mt × G) × W) × Er => (z.1.1, (z.1.2, z.2))) ∘
          (Prod.map (fun a : (Mt × Θ) × (G × W) => ((a.1.1, a.2.1), a.2.2)) Prod.fst) := rfl
    have h1 : ((μM.prod μΘ).prod (μG.prod μW)).map
        (fun a : (Mt × Θ) × (G × W) => ((a.1.1, a.2.1), a.2.2)) = (μM.prod μG).prod μW := by
      have hf : (fun a : (Mt × Θ) × (G × W) => ((a.1.1, a.2.1), a.2.2)) =
          MeasurableEquiv.prodAssoc.symm ∘ Prod.map Prod.fst id := rfl
      have h := Measure.prodAssoc_prod (μ := μM) (ν := μG) (τ := μW)
      rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq] at h
      rw [hf, ← Measure.map_map (MeasurableEquiv.measurable _) (measurable_fst.prodMap
        measurable_id), ← Measure.map_prod_map _ _ measurable_fst measurable_id, map_fst_prob',
        Measure.map_id, ← h]
    rw [latentLaw, hfun, ← Measure.map_map (by fun_prop) ((by fun_prop :
        Measurable (fun a : (Mt × Θ) × (G × W) => ((a.1.1, a.2.1), a.2.2))).prodMap measurable_fst),
      ← Measure.map_prod_map _ _ (by fun_prop) measurable_fst, h1, map_fst_prob']
    exact Measure.prodAssoc_prod
  exact hind.comp measurable_id hh

open Lean in
run_cmd do
  for decl in #[``cons_law, ``latent_map_blocks, ``latent_map_input, ``latent_indep_mG,
      ``latent_map_wer, ``latent_indep_UE, ``latent_indep_xb] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
