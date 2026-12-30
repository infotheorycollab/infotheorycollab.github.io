import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.CloudDraw

/-! A complete one-use superposition book and the laws of the candidates. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Cloud index first, satellite index second. -/
abbrev FadingBook (U : Type) (C S : ℕ) := Fin C → U × (Fin S → ℂ)

variable {U : Type} [MeasurableSpace U] [Fintype U] [StandardBorelSpace U]
    {C S : ℕ} (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (ρ : Measure U) [IsProbabilityMeasure ρ] (P : Kernel U ℂ) [IsMarkovKernel P]

noncomputable def fadingBookLaw (C S : ℕ) : Measure (FadingBook U C S) :=
  Measure.pi fun _ => ρ ⊗ₘ fadingSatellites S P

instance (C S : ℕ) : IsProbabilityMeasure (fadingBookLaw ρ P C S) := by
  unfold fadingBookLaw
  infer_instance

local notation "Book" => FadingBook U C S
local notation "Cloud" => U × (Fin S → ℂ)
local notation "Seed" => ℂ × ℂ

theorem fadingBook_cloud (c : Fin C) :
    MeasurePreserving (fun b : Book => b c) (fadingBookLaw ρ P C S)
      (ρ ⊗ₘ fadingSatellites S P) :=
  measurePreserving_eval (fun _ : Fin C => ρ ⊗ₘ fadingSatellites S P) c

theorem fadingBook_input (c : Fin C) (s : Fin S) :
    MeasurePreserving (fun b : Book => (b c).2 s) (fadingBookLaw ρ P C S) (P ∘ₘ ρ) :=
  (fadingCloud_input ρ P s).comp (fadingBook_cloud ρ P c)

theorem fadingBook_weak (c : Fin C) (s : Fin S) :
    MeasurePreserving (fun z : Book × Seed =>
      ((z.1 c).1, fadingSample ((z.1 c).2 s) z.2))
      ((fadingBookLaw ρ P C S).prod (μ.prod circularNoise))
      (ρ ⊗ₘ (fadingReceiverKernel μ ∘ₖ P)) :=
  (fadingCloud_weak μ ρ P s).comp
    ((fadingBook_cloud ρ P c).prod (MeasurePreserving.id (μ.prod circularNoise)))

theorem fadingBook_satellite (c : Fin C) (s : Fin S) :
    MeasurePreserving (fun z : Book × Seed =>
      ((z.1 c).1, (z.1 c).2 s, fadingSample ((z.1 c).2 s) z.2))
      ((fadingBookLaw ρ P C S).prod (μ.prod circularNoise))
      (ρ ⊗ₘ (P ⊗ₖ Kernel.prodMkLeft U (fadingReceiverKernel μ))) :=
  (fadingCloud_intended μ ρ P s).comp
    ((fadingBook_cloud ρ P c).prod (MeasurePreserving.id (μ.prod circularNoise)))

theorem fadingBook_wrongSatellite (c : Fin C) {s t : Fin S} (ht : t ≠ s) :
    MeasurePreserving (fun z : Book × Seed =>
      ((z.1 c).1, (z.1 c).2 t, fadingSample ((z.1 c).2 s) z.2))
      ((fadingBookLaw ρ P C S).prod (μ.prod circularNoise))
      (ρ ⊗ₘ (P ×ₖ (fadingReceiverKernel μ ∘ₖ P))) :=
  (fadingCloud_rival μ ρ P ht).comp
    ((fadingBook_cloud ρ P c).prod (MeasurePreserving.id (μ.prod circularNoise)))

theorem fadingBook_total (c : Fin C) (s : Fin S) :
    MeasurePreserving (fun z : Book × Seed =>
      ((z.1 c).2 s, fadingSample ((z.1 c).2 s) z.2))
      ((fadingBookLaw ρ P C S).prod (μ.prod circularNoise))
      ((P ∘ₘ ρ) ⊗ₘ fadingReceiverKernel μ) :=
  (fadingSample_joint μ (P ∘ₘ ρ)).comp
    ((fadingBook_input ρ P c s).prod (MeasurePreserving.id (μ.prod circularNoise)))

private theorem fresh_cloud {c d : Fin C} (hd : d ≠ c) (s : Fin S) :
    MeasurePreserving (fun z : Book × Seed =>
      (z.1 d, fadingSample ((z.1 c).2 s) z.2))
      ((fadingBookLaw ρ P C S).prod (μ.prod circularNoise))
      ((ρ ⊗ₘ fadingSatellites S P).prod (fadingReceiverKernel μ ∘ₘ (P ∘ₘ ρ))) := by
  let L := ρ ⊗ₘ fadingSatellites S P
  let Z := μ.prod circularNoise
  have h := (measurePreserving_prodAssoc L L Z).comp
    ((fadingDraw_pair L hd).prod (MeasurePreserving.id Z))
  have ho := (fadingSample_output μ (P ∘ₘ ρ)).comp
    ((fadingCloud_input ρ P s).prod (MeasurePreserving.id Z))
  exact ((MeasurePreserving.id L).prod ho).comp h

theorem fadingBook_wrongWeak {c d : Fin C} (hd : d ≠ c) (s : Fin S) :
    MeasurePreserving (fun z : Book × Seed =>
      ((z.1 d).1, fadingSample ((z.1 c).2 s) z.2))
      ((fadingBookLaw ρ P C S).prod (μ.prod circularNoise))
      (ρ.prod ((fadingReceiverKernel μ ∘ₖ P) ∘ₘ ρ)) := by
  have hu : MeasurePreserving Prod.fst (ρ ⊗ₘ fadingSatellites S P) ρ :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  rw [← Measure.comp_assoc]
  exact (hu.prod (MeasurePreserving.id _)).comp (fresh_cloud μ ρ P hd s)

theorem fadingBook_wrongTotal {c d : Fin C} (hd : d ≠ c) (s t : Fin S) :
    MeasurePreserving (fun z : Book × Seed =>
      ((z.1 d).2 t, fadingSample ((z.1 c).2 s) z.2))
      ((fadingBookLaw ρ P C S).prod (μ.prod circularNoise))
      ((P ∘ₘ ρ).prod (fadingReceiverKernel μ ∘ₘ (P ∘ₘ ρ))) :=
  ((fadingCloud_input ρ P t).prod (MeasurePreserving.id _)).comp (fresh_cloud μ ρ P hd s)

open Lean in
run_cmd do
  for result in #[``FadingBook, ``fadingBookLaw, ``fadingBook_cloud,
      ``fadingBook_input, ``fadingBook_weak, ``fadingBook_satellite,
      ``fadingBook_wrongSatellite, ``fadingBook_total, ``fadingBook_wrongWeak,
      ``fadingBook_wrongTotal] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
