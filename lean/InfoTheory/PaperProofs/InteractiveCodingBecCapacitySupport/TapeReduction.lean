import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.PrivateCapacity
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

noncomputable instance localStrategyFintype (X : Type*) [Fintype X] (T N : ℕ) :
    Fintype (LocalStrategy X T N) := by
  classical
  exact Fintype.ofEquiv
      (((t : Fin N) → X → (Fin t.val → Option Bool) → Bool) ×
        (X → (Fin N → Option Bool) → (Fin T → Bool)))
      { toFun := fun ud => ⟨ud.1, ud.2⟩
        invFun := fun s => (s.encode, s.decode)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

noncomputable def tapeCode {A X : Type*} [Fintype X] {T N : ℕ} (f : A → LocalStrategy X T N) :
    A → Fin (Fintype.card (LocalStrategy X T N)) :=
  Fintype.equivFin _ ∘ f

private noncomputable def finiteLaw {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) [IsProbabilityMeasure μ] : ProbDist A where
  pmf a := μ.real {a}
  nonneg _ := ENNReal.toReal_nonneg
  sum_one := by simp

private def tapeStrategy {X Y : Type*} {T N : ℕ} (s : Fin N → Bool)
    (a : LocalStrategy X T N) (b : LocalStrategy Y T N) : OrderedStrategy X Y T N :=
  ⟨s, a.encode, b.encode, a.decode, b.decode⟩

private theorem finite_integral_product {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {na nb : ℕ} (a : A → Fin na) (b : B → Fin nb) (ha : Measurable a) (hb : Measurable b)
    (f : Fin na × Fin nb → ℝ) :
    (∫ z : A × B, f (a z.1, b z.2) ∂(μ.prod ν)) =
      ∑ w : Fin na × Fin nb, (μ.map a).real {w.1} * (ν.map b).real {w.2} * f w := by
  have hm : Measurable (Prod.map a b) := ha.prodMap hb
  have hf : Measurable f := measurable_of_countable _
  change (∫ z, f (Prod.map a b z) ∂(μ.prod ν)) = _
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, ← Measure.map_prod_map μ ν ha hb]
  rw [integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro z _
  rw [show ({z} : Set (Fin na × Fin nb)) = {z.1} ×ˢ {z.2} by simp, measureReal_prod_prod,
    smul_eq_mul]

/-- On finite input sets, independent measurable private tapes can be
replaced by finite tapes encoding the induced local reaction tables. -/
theorem finite_tape_reduction {A B X Y : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Fintype X] [Fintype Y] {T N : ℕ} (s : Fin N → Bool)
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : A → LocalStrategy X T N) (b : B → LocalStrategy Y T N)
    (ha : Measurable (tapeCode a)) (hb : Measurable (tapeCode b))
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (p : AlternatingProtocol X Y T) :
    ∃ sim : PrivateSimulation X Y T N, sim.schedule = s ∧ ∀ x y,
      sim.error ε hε hε' p x y =
        ∫ z : A × B, maskExpect ε hε hε'
          (fun e => if (tapeStrategy s (a z.1) (b z.2)).outputs x y e =
            (p.transcript x y, p.transcript x y) then 0 else 1) ∂(μ.prod ν) := by
  classical
  let ea := Fintype.equivFin (LocalStrategy X T N)
  let eb := Fintype.equivFin (LocalStrategy Y T N)
  let sim : PrivateSimulation X Y T N :=
    ⟨s, Fintype.card (LocalStrategy X T N), Fintype.card (LocalStrategy Y T N),
      finiteLaw (μ.map (tapeCode a)), finiteLaw (ν.map (tapeCode b)), ea.symm, eb.symm⟩
  refine ⟨sim, rfl, fun x y => ?_⟩
  let f (z : Fin sim.aliceTapes × Fin sim.bobTapes) := maskExpect ε hε hε'
    (fun e => if (tapeStrategy s (ea.symm z.1) (eb.symm z.2)).outputs x y e =
      (p.transcript x y, p.transcript x y) then 0 else 1)
  have h := finite_integral_product μ ν (tapeCode a) (tapeCode b) ha hb f
  simp only [f, ea, eb, tapeCode, Function.comp_apply, Equiv.symm_apply_apply] at h
  rw [h, Fintype.sum_prod_type]
  rfl

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
