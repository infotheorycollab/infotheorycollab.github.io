import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BookTransferBounds
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.IdealBookReorder
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BookEventAverage
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.IdealGaussianInput

/-! The actual Gaussian codebook-averaged ideal peak-power outage. -/

open MeasureTheory ProbabilityTheory Real Set
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ

/-- The fixed ideal books' peak power outage is integrable and has exactly
the Gaussian reference outage as its book expectation. -/
theorem idealBook_outage {P Q : ℝ} {p : ℝ × ℝ} (hQ : 0 ≤ Q)
    (hp : p ∈ feasible P Q) (hr : 0 < residual p) (ℓ : ℝ) (n m l : ℕ)
    (U : Measure (Fin m)) [IsProbabilityMeasure U]
    (ν : Measure (Fin (l+1))) [IsProbabilityMeasure ν] :
    let u := residual p+(p.2-ℓ)^2
    let W := Measure.pi (fun _ : Fin m × Fin (l+1) => books (normalSD (sqrt u)) n)
    let Out := fun w : Fin m × Fin (l+1) → V n =>
      (idealBookPrimitives U ν ((p.2-ℓ)/u) (residual p/u).toNNReal w).real
        {z | (n:ℝ)*P < blockPower (rawBookInput Q ℓ w z)}
    Integrable Out W ∧
      (∫ w, Out w ∂W) =
        (heatNoise n (p.1+Q-2*p.2*sqrt Q)).real {x | (n:ℝ)*P < blockPower x} := by
  intro u W Out
  let I := Fin m × Fin (l+1)
  let C := I → V n
  let μ := books (normalSD (sqrt u)) n
  let d := (p.2-ℓ)/u
  let v := (residual p/u).toNNReal
  let K := (gaussianAffineRows (n := n) d v).comap _ (measurable_selectedWord (J := I) (U := V n))
  let X := fun z : (I × C) × V n => z.1.2 z.1.1 + (ℓ-sqrt Q) • z.2
  let E := {x : V n | (n:ℝ)*P < blockPower x}
  have hPow : Measurable (blockPower (n := n)) := by unfold blockPower; fun_prop
  have hE : MeasurableSet E := measurableSet_lt measurable_const hPow
  have hX : Measurable X := (measurable_selectedWord.comp measurable_fst).add
    (measurable_snd.const_smul (ℓ-sqrt Q))
  let S := X ⁻¹' E
  have hS : MeasurableSet S := hX hE
  obtain ⟨hI,hA⟩ := bookEvent_average (U.prod ν) W K hS
  have hFun (w : C) : ((U.prod ν) ⊗ₘ K.comap (fun i => (i,w)) measurable_prodMk_right).real
      {x | ((x.1,w),x.2) ∈ S} = Out w := by
    let R := (gaussianAffineRows d v).comap w (measurable_of_countable w)
    have hR : K.comap (fun i => (i,w)) measurable_prodMk_right = R := by
      ext1 i
      simp [K,R,Kernel.comap_apply]
    let e : ((Fin m × V n) × Fin (l+1)) ≃ᵐ (I × V n) := bookStateIndexEquiv
    let A₀ := (U ⊗ₘ idealBookStateKernel ν d v w).map MeasurableEquiv.prodAssoc.symm
    let G := books (normalSD 1) n
    let s := {x : I × V n | ((x.1,w),x.2) ∈ S}
    have hs : MeasurableSet s := hS.preimage (by fun_prop)
    have he : A₀.map e = (U.prod ν) ⊗ₘ R := idealBookState_reorder U ν d v w
    change (((U.prod ν) ⊗ₘ K.comap _ measurable_prodMk_right).real s) =
      (A₀.prod (G.prod G)).real (Prod.fst ⁻¹' (e ⁻¹' s))
    rw [hR, ← he, measureReal_def, measureReal_def, Measure.map_apply e.measurable hs,
      ← Measure.map_apply measurable_fst (e.measurable hs), Measure.map_fst_prod]
    simp
  have hFn := funext hFun
  dsimp only at hFn hI hA
  rw [hFn] at hI hA
  refine ⟨hI,?_⟩
  rw [hA]
  have hmap : (((U.prod ν).prod W) ⊗ₘ K).map X = heatNoise n (p.1+Q-2*p.2*sqrt Q) := by
    have hu : 0 < u := by unfold u; positivity
    have hμ : μ = Measure.pi (fun _ : Fin n => gaussianReal 0 u.toNNReal) := by
      simp [μ,books,normalSD,sq_sqrt hu.le]
    have hW : W = Measure.pi (fun _ : I => μ) := rfl
    rw [hW,hμ]
    exact ComparisonLaw.ideal_gaussian_input (U.prod ν) n hQ hp hr ℓ
  rw [← hmap, measureReal_def, measureReal_def, Measure.map_apply hX hE]

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``idealBook_outage
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "idealBook_outage depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
