import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.BookFailure
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TinSelection

/-! Selection under the uniform original message law, without averaging
over any padding labels introduced by rate splitting. -/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {U : Type} [MeasurableSpace U] [Fintype U] [StandardBorelSpace U]
    {C S n A B : ℕ}

local notation "Books" => Fin n → FadingBook U C S
local notation "Seeds" => Fin n → ℂ × ℂ
local notation "Obs" => Fin n → CoherentOutput
local notation "Label" => Fin C × Fin S
local notation "Msg" => Fin A × Fin B

/-- Label failure also includes replacement of the transmitted word. -/
def fadingBookFailure (p : ℝ) (d : Books × Obs → Label) (e : Books × Obs → Fin C)
    (l : Label) : Set (Books × Seeds × Seeds) :=
  fadingJointFailure {b | (n : ℝ)*p < fadingWordEnergy (fadingBookWord l.1 l.2 b)}
    {z | d (z.1, fadingBookObservation l.1 l.2 z) ≠ l}
    {z | e (z.1, fadingBookObservation l.1 l.2 z) ≠ l.1}

private theorem failure_parts (p : ℝ) {d : Books × Obs → Label} {e : Books × Obs → Fin C}
    (hd : Measurable d) (he : Measurable e) (l : Label) :
    MeasurableSet {b : Books | (n : ℝ)*p < fadingWordEnergy (fadingBookWord l.1 l.2 b)} ∧
    MeasurableSet {z : Books × Seeds | d (z.1, fadingBookObservation l.1 l.2 z) ≠ l} ∧
    MeasurableSet {z : Books × Seeds | e (z.1, fadingBookObservation l.1 l.2 z) ≠ l.1} := by
  have hf := measurable_fst.prodMk
    (fadingBookObservation_measurable (U := U) (n := n) l.1 l.2)
  exact ⟨measurableSet_lt measurable_const
    ((fadingWordEnergy_measurable n).comp (fadingBookWord_measurable _ _)),
    (measurableSet_eq_fun (hd.comp hf) measurable_const).compl,
    (measurableSet_eq_fun (he.comp hf) measurable_const).compl⟩

/-- All original message pairs use the same chosen book. Only the image
of the original messages is charged when averaging the failure bound. -/
theorem fadingBook_select [NeZero C] [NeZero S] [NeZero A] [NeZero B]
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (ρ : Measure U) [IsProbabilityMeasure ρ] (P : Kernel U ℂ) [IsMarkovKernel P]
    (f : Msg → Label) {p ε : ℝ}
    (hp : (Measure.pi fun _ : Fin n => P ∘ₘ ρ).real
      {x | (n : ℝ)*p < fadingWordEnergy x} < ε)
    (hw : let V := fadingReceiverKernel μ₂ ∘ₖ P
          fadingAccepts (ρ ⊗ₘ V) (ρ.prod (V ∘ₘ ρ)) n (C-1) ε)
    (hs : let W := fadingReceiverKernel μ₁
          fadingAccepts (ρ ⊗ₘ (P ⊗ₖ Kernel.prodMkLeft U W))
            (ρ ⊗ₘ (P ×ₖ (W ∘ₖ P))) n (S-1) ε)
    (ha : let W := fadingReceiverKernel μ₁
          let ν := P ∘ₘ ρ
          fadingAccepts (ν ⊗ₘ W) (ν.prod (W ∘ₘ ν)) n ((C-1)*S) ε) :
    let Z := fun μ : Measure ℂ => Measure.pi fun _ : Fin n => μ.prod circularNoise
    ∃ (b : Books) (d : Books × Obs → Label) (e : Books × Obs → Fin C),
      Measurable d ∧ Measurable e ∧
      (∑ m : Msg, ((Z μ₁).prod (Z μ₂)).real
        (Prod.mk b ⁻¹' fadingBookFailure p d e (f m))) / ((A * B : ℕ) : ℝ) < 4*ε := by
  intro Z
  obtain ⟨d,hd,h₁⟩ := fadingBook_strongDecoder μ₁ ρ P hs ha
  obtain ⟨e,he,h₂⟩ := fadingBook_weakDecoder (S := S) μ₂ ρ P hw
  let β := Measure.pi fun _ : Fin n => fadingBookLaw ρ P C S
  let E := fun m : Msg => fadingBookFailure p d e (f m)
  have hm (m : Msg) : MeasurableSet (E m) := by
    obtain ⟨hA,hF,hG⟩ := failure_parts p hd he (f m)
    exact fadingJointFailure_measurable hA hF hG
  have hb (m : Msg) : (β.prod ((Z μ₁).prod (Z μ₂))).real (E m) < 4*ε := by
    obtain ⟨hA,hF,hG⟩ := failure_parts p hd he (f m)
    refine (fadingJointFailure_le β (Z μ₁) (Z μ₂) hA hF hG).trans_lt ?_
    rw [show 4*ε = ε + ((ε+ε)+ε) by ring]
    refine add_lt_add ?_ (add_lt_add (h₁ _ _) (h₂ _ _))
    unfold β
    rw [fadingBookWord_outage]
    exact hp
  obtain ⟨b,_,h⟩ := MimoIcConstantDof.exists_good_book β ((Z μ₁).prod (Z μ₂))
    (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial) E hm _ hb
  exact ⟨b,d,e,hd,he,by simpa only [Fintype.card_prod,Fintype.card_fin] using h⟩

open Lean in
run_cmd do
  for result in #[``fadingBookFailure, ``fadingBook_select] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
