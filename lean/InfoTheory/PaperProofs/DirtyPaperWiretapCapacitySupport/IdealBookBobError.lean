import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BookTransferBounds
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.AverageIdealBookObservation
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianPackingAverage
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.UnitReceiverLaw

/-! The ideal Gaussian book's actual threshold error and its expected bound. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ

/-- The actual fixed-book error before clipping is integrable, and its
mean satisfies the manuscript's true-row and false-alarm bound. -/
theorem idealBook_bob_error {r A τ : ℝ} (hr : 0 < r) (hA : 0 < A) (k ℓ B : ℝ)
    (hτ : τ < log (1+A⁻¹*(r+k^2))/2 -
      log (1+A⁻¹*(ℓ^2*r/(r+(k-ℓ)^2)))/2) :
    ∃ γ > 0, ∀ (n m l : ℕ) (U : Measure (Fin m)) [IsProbabilityMeasure U]
      (ν : Measure (Fin (l+1))) [IsProbabilityMeasure ν],
      let u := r+(k-ℓ)^2
      let d := (sqrt A)⁻¹*(1+ℓ*(k-ℓ)/u)
      let v := 1+A⁻¹*(ℓ^2*r/u)
      let b := sqrt (1+A⁻¹*(r+k^2))
      let a := sqrt u
      let ρ := d*a/b
      let c := sqrt v/b
      let f := blockLog (n := n) (gaussianIota a b ρ c)
      let W := Measure.pi (fun _ : Fin m × Fin (l+1) => books (normalSD a) n)
      let Err := fun w : Fin m × Fin (l+1) → V n =>
        ((idealBookPrimitives U ν ((k-ℓ)/u) (r/u).toNNReal w).map (idealBookObservations ℓ A B w)).real
          {p | packingDecoder f (n*τ) (p.2.1,w) ≠ some p.1}
      Integrable Err W ∧ (∫ w, Err w ∂W) ≤ exp (-(n:ℝ)*γ) + (m:ℝ)*(l+1)*exp (-(n*τ)) := by
  obtain ⟨hu,hv,hw,he⟩ := unitBookReceiver_variance hr hA k ℓ
  obtain ⟨γ,hγ,hPack⟩ := gaussianPacking_average hu hw hv he hτ
  refine ⟨γ,hγ,?_⟩
  intro n m l U _ ν _ u d v b a ρ c f W Err
  let I := Fin m × Fin (l+1)
  let C := I → V n
  let G := books (normalSD 1) n
  let σ := G.prod G
  let g := fun p : (V n × V n) × (V n × V n) => unitBookObservation ℓ A (p.1,p.2.1)
  have hg : Measurable g := (unitBookObservation_measurable ℓ A).comp (by fun_prop)
  let S : Set ((I × C) × V n) :=
    {p | packingDecoder f (n*τ) (p.2,p.1.2) ≠ some (show Fin m × Fin (l+1) from p.1.1).1}
  letI : MeasurableSpace (Option (Fin m)) := ⊤
  letI : MeasurableSingletonClass (Option (Fin m)) := ⟨fun _ => trivial⟩
  have hf : Measurable f := by unfold f blockLog gaussianIota; fun_prop
  have hD := packingDecoder_measurable (M := Fin m) (J := Fin (l+1)) hf (n*τ)
  have hS : MeasurableSet S := (measurableSet_eq_fun (hD.comp (by fun_prop))
    ((measurable_of_countable (some : Fin m → Option (Fin m))).comp (by fun_prop))).compl
  have hK : conditionalNoiseKernel (gaussianAffineRows (n := n) ((k-ℓ)/u) (r/u).toNNReal)
      σ g = gaussianAffineRows d v.toNNReal := by
    unfold g
    rw [conditionalNoiseKernel_map_noise _ σ measurable_fst (unitBookObservation_measurable ℓ A)]
    have hs : σ.map Prod.fst = G := by simp [σ]
    rw [hs]
    exact unitBookReceiver_kernel hr hA k ℓ
  obtain ⟨hI,hE⟩ := idealBookObservation_average U ν ((k-ℓ)/u) (r/u).toNNReal W σ hg hS
  rw [hK] at hE
  have hErr (w : C) :
      let P₀ := (U ⊗ₘ idealBookStateKernel ν ((k-ℓ)/u) (r/u).toNNReal w).map
        MeasurableEquiv.prodAssoc.symm
      let obs := fun p : (((Fin m × V n) × Fin (l+1)) × (V n × V n)) =>
        ((p.1.1.1,p.1.2),g ((w (p.1.1.1,p.1.2),p.1.1.2),p.2))
      ((P₀.prod σ).map obs).real {p | ((p.1,w),p.2) ∈ S} = Err w := by
    intro P₀ obs
    have hObs : Measurable obs := by
      unfold obs
      refine (show Measurable (fun p : (((Fin m × V n) × Fin (l+1)) × (V n × V n)) =>
        (p.1.1.1,p.1.2)) by fun_prop).prodMk (hg.comp ?_)
      exact ((((measurable_of_countable w).comp (by fun_prop)).prodMk (by fun_prop)).prodMk
        (by fun_prop))
    let view := fun p : I × V n => ((p.1,w),p.2)
    have hs' := hS.preimage (show Measurable view by unfold view; fun_prop)
    let T : Set (Fin m × V n × V n) := {p | packingDecoder f (n*τ) (p.2.1,w) ≠ some p.1}
    have hT : MeasurableSet T := (measurableSet_eq_fun (hD.comp (by fun_prop))
      ((measurable_of_countable (some : Fin m → Option (Fin m))).comp measurable_fst)).compl
    change ((P₀.prod σ).map obs).real (view ⁻¹' S) =
      ((P₀.prod σ).map (idealBookObservations ℓ A B w)).real T
    rw [measureReal_def, measureReal_def, Measure.map_apply hObs hs',
      Measure.map_apply (idealBookObservations_measurable ℓ A B w) hT]
    rfl
  have hFun := funext hErr
  dsimp only at hI hE hFun
  rw [hFun] at hI hE
  refine ⟨hI,?_⟩
  rw [hE]
  simpa only [Nat.cast_add,Nat.cast_one] using hPack n m (l+1) (U.prod ν)

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``idealBook_bob_error
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "idealBook_bob_error depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
