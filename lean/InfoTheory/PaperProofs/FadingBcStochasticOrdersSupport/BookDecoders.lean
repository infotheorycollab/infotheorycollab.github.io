import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.BookDraw
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.DualDecoder

/-! The true and competing block laws give uniform per-label error bounds
under the distribution of the book, before replacing expensive words. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

open InfoTheory.PaperProofs.MimoIcConstantDof

variable {U : Type} [MeasurableSpace U] [Fintype U] [StandardBorelSpace U]
    {C S n : ℕ} (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (ρ : Measure U) [IsProbabilityMeasure ρ] (P : Kernel U ℂ) [IsMarkovKernel P]

local notation "Book" => FadingBook U C S
local notation "Seed" => ℂ × ℂ
local notation "Books" => Fin n → Book
local notation "Seeds" => Fin n → Seed
local notation "Obs" => Fin n → CoherentOutput

/-- The sampled output given the selected cloud and satellite. -/
noncomputable def fadingBookObservation (c : Fin C) (s : Fin S) (z : Books × Seeds) : Obs :=
  fun i => fadingSample ((z.1 i c).2 s) (z.2 i)

theorem fadingBookObservation_measurable (c : Fin C) (s : Fin S) :
    Measurable (fadingBookObservation (U := U) (n := n) c s) := by
  unfold fadingBookObservation fadingSample
  fun_prop

/-- Receiver two selects the cloud. -/
theorem fadingBook_weakDecoder [NeZero C] {ε : ℝ}
    (hw : let V := fadingReceiverKernel μ ∘ₖ P
          fadingAccepts (ρ ⊗ₘ V) (ρ.prod (V ∘ₘ ρ)) n (C-1) ε) :
    ∃ d : Books × Obs → Fin C, Measurable d ∧ ∀ (c : Fin C) (s : Fin S),
      ((Measure.pi fun _ : Fin n => fadingBookLaw ρ P C S).prod
        (Measure.pi fun _ : Fin n => μ.prod circularNoise)).real
          {z | d (z.1, fadingBookObservation c s z) ≠ c} < ε := by
  obtain ⟨W,hW,he⟩ := hw
  obtain ⟨d,hd,hd'⟩ := exists_test_decoder W hW C (Nat.pos_of_neZero C)
  let v := fun y : Books × Obs => fun e : Fin C => fun i : Fin n => ((y.1 i e).1, y.2 i)
  have hv : Measurable v := by unfold v; fun_prop
  refine ⟨d ∘ v, hd.comp hv, fun c s => ?_⟩
  let t := fun z : Books × Seeds => v (z.1, fadingBookObservation c s z)
  refine lt_of_le_of_lt (test_decoder_error _ _ _ W hW d hd' t c ?_ ?_) he
  · exact iid_pair_map _ _ _ _ (fadingBook_weak μ ρ P c s)
  · intro e hec
    exact iid_pair_map _ _ _ _ (fadingBook_wrongWeak μ ρ P hec s)

/-- Receiver one selects both labels by applying the two tests to the
same output and the unmodified codebook. -/
theorem fadingBook_strongDecoder [NeZero C] [NeZero S] {ε : ℝ}
    (hs : let W := fadingReceiverKernel μ
          fadingAccepts (ρ ⊗ₘ (P ⊗ₖ Kernel.prodMkLeft U W))
            (ρ ⊗ₘ (P ×ₖ (W ∘ₖ P))) n (S-1) ε)
    (ha : let W := fadingReceiverKernel μ
          let ν := P ∘ₘ ρ
          fadingAccepts (ν ⊗ₘ W) (ν.prod (W ∘ₘ ν)) n ((C-1)*S) ε) :
    ∃ d : Books × Obs → Fin C × Fin S, Measurable d ∧ ∀ (c : Fin C) (s : Fin S),
      ((Measure.pi fun _ : Fin n => fadingBookLaw ρ P C S).prod
        (Measure.pi fun _ : Fin n => μ.prod circularNoise)).real
          {z | d (z.1, fadingBookObservation c s z) ≠ (c,s)} < ε + ε := by
  obtain ⟨F,hF,hf⟩ := hs
  obtain ⟨G,hG,hg⟩ := ha
  obtain ⟨d,hd,hd'⟩ := fadingDualDecoder (C := C) (S := S) hF hG
  let v := fun y : Books × Obs => fun j : Fin C × Fin S =>
    ((fun i : Fin n => ((y.1 i j.1).1, (y.1 i j.1).2 j.2, y.2 i)),
      fun i : Fin n => ((y.1 i j.1).2 j.2, y.2 i))
  have hv : Measurable v := by unfold v; fun_prop
  refine ⟨d ∘ v, hd.comp hv, fun c s => ?_⟩
  let t := fun z : Books × Seeds => v (z.1, fadingBookObservation c s z)
  refine lt_of_le_of_lt (fadingDualDecoder_error _ _ _ _ _ hF hG d hd' t c s ?_ ?_ ?_ ?_)
    (add_lt_add hf hg)
  · exact iid_pair_map _ _ _ _ (fadingBook_satellite μ ρ P c s)
  · intro u hu
    exact iid_pair_map _ _ _ _ (fadingBook_wrongSatellite μ ρ P c hu)
  · exact iid_pair_map _ _ _ _ (fadingBook_total μ ρ P c s)
  · intro e hec u
    exact iid_pair_map _ _ _ _ (fadingBook_wrongTotal μ ρ P hec s u)

open Lean in
run_cmd do
  for result in #[``fadingBookObservation, ``fadingBookObservation_measurable,
      ``fadingBook_weakDecoder, ``fadingBook_strongDecoder] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
