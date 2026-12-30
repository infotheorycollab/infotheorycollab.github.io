import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BookTransferBounds
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.IdealMessageObservation
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.UnitReceiverLaw

/-! Ideal Eve total variation is the average of the Gaussian covered-bin discrepancies. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ

/-- The actual ideal Eve view of a fixed book is at precisely the
message-averaged half-TV distance of its bin laws from the Gaussian reference. -/
theorem idealBook_eve_distance {r B : ℝ} (hr : 0 < r) (hB : 0 < B)
    (k ℓ A : ℝ) {n m l : ℕ} (U : Measure (Fin m)) [IsProbabilityMeasure U]
    (ν : Measure (Fin (l+1))) [IsProbabilityMeasure ν]
    (hν : ∀ j, ν {j} = ((l+1 : ℕ) : ℝ≥0∞)⁻¹)
    (w : Fin m × Fin (l+1) → V n) :
    let u := r+(k-ℓ)^2
    let d := (sqrt B)⁻¹*(1+ℓ*(k-ℓ)/u)
    let v := 1+B⁻¹*(ℓ^2*r/u)
    let b := sqrt (1+B⁻¹*(r+k^2))
    let a := sqrt u
    let ρ := d*a/b
    let c := sqrt v/b
    let N₀ := books (normalSD b) n
    let L := fun p : V n × V n => exp (blockLog (gaussianIota a b ρ c) p)
    let Ideal := idealBookPrimitives U ν ((k-ℓ)/u) (r/u).toNNReal w
    let Eve := (Ideal.map (idealBookObservations ℓ A B w)).map (fun p => (p.1,p.2.2))
    tvDist Eve (U.prod N₀)/2 = ∑ j, (U {j}).toReal *
      (tvDist (coveredOutput N₀ L (fun i => w (j,i))) N₀/2) := by
  intro u d v b a ρ c N₀ L Ideal Eve
  let G := books (normalSD 1) n
  let σ := G.prod G
  let g := fun p : (V n × V n) × (V n × V n) => unitBookObservation ℓ B (p.1,p.2.2)
  have hg : Measurable g := (unitBookObservation_measurable ℓ B).comp (by fun_prop)
  have hK : conditionalNoiseKernel (gaussianAffineRows (n := n) ((k-ℓ)/u) (r/u).toNNReal)
      σ g = gaussianAffineRows d v.toNNReal := by
    unfold g
    rw [conditionalNoiseKernel_map_noise _ σ measurable_snd (unitBookObservation_measurable ℓ B)]
    have hs : σ.map Prod.snd = G := by simp [σ]
    rw [hs]
    exact unitBookReceiver_kernel hr hB k ℓ
  obtain ⟨hu,hv,hw,_⟩ := unitBookReceiver_variance hr hB k ℓ
  have hL : Measurable L := by unfold L blockLog gaussianIota; fun_prop
  have hRow (x : V n) : conditionalNoiseKernel (gaussianAffineRows ((k-ℓ)/u) (r/u).toNNReal)
      σ g x = N₀.withDensity (fun y => ENNReal.ofReal (L (y,x))) := by
    rw [hK]
    exact (gaussianAffineRows_likelihood (d := d) hu hw hv x).symm
  obtain ⟨K,hMarkov,hMap,hBins⟩ := idealMessageObservation_covered (Nat.succ_pos l)
    U ν hν ((k-ℓ)/u) (r/u).toNNReal σ hg N₀ L hL (fun _ _ => (exp_pos _).le) hRow w
  have hEv : Eve = U ⊗ₘ K := by
    unfold Eve
    rw [Measure.map_map (by fun_prop) (idealBookObservations_measurable ℓ A B w)]
    exact hMap
  rw [hEv, ← Measure.compProd_const, tvDist_same_message]
  simp only [Kernel.const_apply, hBins, Finset.sum_div, mul_div_assoc]

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``idealBook_eve_distance
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "idealBook_eve_distance depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
