import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Lists

/-! Concatenating the outputs of two blocks. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Real ProbabilityTheory
open scoped ENNReal
namespace InfoTheory.PaperProofs.QaryDeletion

variable {Ω₁ Ω₂ X₁ X₂ α : Type*} [MeasurableSpace Ω₁] [Countable Ω₁] [DiscreteMeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] [Countable Ω₂] [DiscreteMeasurableSpace Ω₂]
  [MeasurableSpace X₁] [Countable X₁] [DiscreteMeasurableSpace X₁] [Finite X₁]
  [MeasurableSpace X₂] [Countable X₂] [DiscreteMeasurableSpace X₂] [Finite X₂] [Countable α]
  {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
  {P₁ : Measure X₁} [IsProbabilityMeasure P₁] {P₂ : Measure X₂} [IsProbabilityMeasure P₂]

theorem concat_upper {f : X₁ → Ω₁ → List α} {g : X₁ → Ω₂ → List α}
    (hf : ∀ x, FinEnt μ₁ (f x)) (hg : ∀ x, FinEnt μ₂ (g x)) :
    info P₁ (μ₁.prod μ₂) (fun x z => f x z.1 ++ g x z.2) ≤ info P₁ μ₁ f + info P₁ μ₂ g := by
  have h3 : ∀ x, FinEnt (μ₁.prod μ₂) (fun z => (f x z.1, g x z.2)) :=
    fun x => finEnt_prodMk (hf x) (hg x)
  have h4 := (finEnt_mix (P := P₁) h3).2
  have h5 := info_comp_le (P := P₁) (μ := μ₁.prod μ₂) (f := fun x z => (f x z.1, g x z.2)) h4
    (fun t => t.1 ++ t.2)
  exact h5.trans (info_pair_le hf hg)

theorem concat_lower {f : X₁ → Ω₁ → List α} {g : X₂ → Ω₂ → List α} {K : Ω₁ → ℕ}
    (hf : ∀ x, FinEnt μ₁ (f x)) (hg : ∀ x, FinEnt μ₂ (g x)) (hK : FinEnt μ₁ K)
    (hl : ∀ x ω, (f x ω).length = K ω) :
    info P₁ μ₁ f + info P₂ μ₂ g ≤
      info (P₁.prod P₂) (μ₁.prod μ₂) (fun x z => f x.1 z.1 ++ g x.2 z.2) + ent μ₁ K := by
  have h3 : ∀ x : X₁ × X₂, FinEnt (μ₁.prod μ₂) (fun z => (f x.1 z.1, g x.2 z.2)) :=
    fun x => finEnt_prodMk (hf x.1) (hg x.2)
  have h4 := (finEnt_mix (P := P₁.prod P₂) h3).2
  have h5 : FinEnt ((P₁.prod P₂).prod (μ₁.prod μ₂)) (fun z => f z.1.1 z.2.1 ++ g z.1.2 z.2.2) :=
    finEnt_comp _ h4 (fun t => t.1 ++ t.2)
  have e : ∀ k, pr ((P₁.prod P₂).prod (μ₁.prod μ₂)) (fun z => K z.2.1) k = pr μ₁ K k := fun k =>
    (pr_snd (κ := P₁.prod P₂) (μ := μ₁.prod μ₂) (fun t => K t.1) k).trans (pr_fst K k)
  have h6 : FinEnt ((P₁.prod P₂).prod (μ₁.prod μ₂)) (fun z => K z.2.1) := (finEnt_congr e).mpr hK
  obtain ⟨g1, g2⟩ := ent_pair_le h5 h6
  have h7 := ent_comp_le _ g1 (fun t => (t.1.take t.2, t.1.drop t.2))
  have h8 : ∀ z : (X₁ × X₂) × (Ω₁ × Ω₂), ((f z.1.1 z.2.1 ++ g z.1.2 z.2.2).take (K z.2.1),
      (f z.1.1 z.2.1 ++ g z.1.2 z.2.2).drop (K z.2.1)) = (f z.1.1 z.2.1, g z.1.2 z.2.2) := by
    intro z
    rw [← hl z.1.1 z.2.1]
    simp
  simp only [h8] at h7
  rw [ent_congr e] at g2
  have hr := info_refine (P := P₁.prod P₂) (μ := μ₁.prod μ₂)
    (f := fun x z => f x.1 z.1 ++ g x.2 z.2)
    (h := fun x z => (f x.1 z.1, g x.2 z.2)) h3 (fun t => t.1 ++ t.2) (fun _ _ => rfl)
    (h7.trans g2)
  rw [info_prod hf hg] at hr
  exact hr

end InfoTheory.PaperProofs.QaryDeletion
end
