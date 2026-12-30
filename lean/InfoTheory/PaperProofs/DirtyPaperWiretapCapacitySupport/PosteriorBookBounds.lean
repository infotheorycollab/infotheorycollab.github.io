import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.IdealBookEveDistance
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.PosteriorBookError

/-! The physical posterior code's error and secrecy budgets. -/

open MeasureTheory ProbabilityTheory Real InfoTheory InfoTheory.Bridge Function unitInterval
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw
open InfoTheory.PaperProofs.FadingBcStochasticOrders
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ

/-- The actual measurable code pays the ideal error or Eve covering cost,
plus the Gaussian energy outage and twice the state half-TV discrepancy. -/
theorem posteriorBookCode_bounds {n m l : ℕ} {P Q A B r : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hA : 0 < A) (hB : 0 < B) (hr : 0 < r)
    (k ℓ t : ℝ) (w : Fin (m+1) × Fin (l+1) → V n)
    (ν : Measure (Fin (l+1))) [IsProbabilityMeasure ν]
    (hν : ∀ j, ν {j} = ((l+1 : ℕ) : ℝ≥0∞)⁻¹)
    (draw : BookState (Fin (m+1)) (Fin (l+1)) n → I → Fin (l+1))
    (hd : Measurable (uncurry draw)) :
    let u := r+(k-ℓ)^2
    let a := sqrt u
    let s := (k-ℓ)/u
    let p := (r/u).toNNReal
    let b (X : ℝ) := sqrt (1+X⁻¹*(r+k^2))
    let c (X : ℝ) := sqrt (1+X⁻¹*(ℓ^2*r/u))/b X
    let ρ (X : ℝ) := (sqrt X)⁻¹*(1+ℓ*(k-ℓ)/u)*a/b X
    let cS := sqrt (r/u)
    let ρS := (k-ℓ)/a
    (∀ z, volume.map (draw z) = bookPosteriorKernel ν a 1 ρS cS z) →
    let code := posteriorBookCode (Q := Q) (A := A) (B := B) hP ℓ a (b A) (ρ A) (c A) t w draw hd
    let Ideal := idealBookPrimitives (toMeasure ProbDist.uniform) ν s p w
    let U := toMeasure (ProbDist.uniform (α := Fin (m+1)))
    let G := books (normalSD 1) n
    let H := books (normalSD (b B)) n
    let loss := fun b ρ c N =>
      ∑ j, (U {j}).toReal * (tvDist (coveredOutput N
        (fun y => exp (blockLog (gaussianIota a b ρ c) y)) (fun i => w (j,i))) N / 2)
    let Out := Ideal.real {x | (n:ℝ)*P < blockPower (rawBookInput Q ℓ w x)}
    let Err := (Ideal.map (idealBookObservations ℓ A B w)).real
      {p | packingDecoder (blockLog (gaussianIota a (b A) (ρ A) (c A))) t (p.2.1,w) ≠ some p.1}
    let Eve := (normalizedObservationLaw code).map (fun p => (p.1,p.2.2))
    (normalizedObservationLaw code).real
      {p | packingDecoder (blockLog (gaussianIota a (b A) (ρ A) (c A))) t (p.2.1,w) ≠ some p.1} ≤
        Err + Out + 2*loss 1 ρS cS G ∧
      tvDist Eve (U.prod H)/2 ≤ loss (b B) (ρ B) (c B) H + Out + 2*loss 1 ρS cS G := by
  intro u a s p b c ρ cS ρS hdraw code Ideal U G H loss Out Err Eve
  let f := blockLog (n := n) (gaussianIota a (b A) (ρ A) (c A))
  have hf : Measurable f := by unfold f blockLog gaussianIota; fun_prop
  have hν' (j : Fin (l+1)) : ν {j} = (Fintype.card (Fin (l+1)) : ℝ≥0∞)⁻¹ := by simpa using hν j
  have h := clippedBook_bounds U ν hν' hr P Q k ℓ A B w f hf t H
  have hEve := idealBook_eve_distance hr hB k ℓ A U ν hν w
  let K := (bookPosteriorKernel (M := Fin (m+1)) (n := n) ν a 1 ρS cS).comap
    (fun p : Fin (m+1) × V n => (w,p)) (by fun_prop)
  let mid := ((U.prod G) ⊗ₘ K).prod (G.prod G)
  let clip := clippedBookObservations P Q ℓ A B w
  let obs := idealBookObservations ℓ A B w
  let E := {p : Fin (m+1) × V n × V n | packingDecoder f t (p.2.1,w) ≠ some p.1}
  let view := fun p : Fin (m+1) × V n × V n => (p.1,p.2.2)
  have hN : heatNoise n 1 = G := by simp [G,heatNoise,books,normalSD]
  have hLaw : normalizedObservationLaw code = mid.map clip := by
    unfold normalizedObservationLaw
    have h' := posteriorBookCode_observations hP hQ hA hB ν hν
      ℓ a 1 ρS cS (b A) (ρ A) (c A) t w draw hd hdraw
    simpa only [hN] using h'
  have hCover j : bookStateCoverKernel ν a 1 ρS cS w j = coveredOutput G
      (fun y => exp (blockLog (gaussianIota a 1 ρS cS) y)) (fun i => w (j,i)) :=
    bookStateCover_eq_coveredOutput (Nat.succ_pos l) ν hν a 1 ρS cS w j
  have hS : ∑ j, (U {j}).toReal * tvDist (bookStateCoverKernel ν a 1 ρS cS w j) G =
      2*loss 1 ρS cS G := by
    unfold loss
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hCover]
    ring
  change (mid.map clip).real E ≤ Err + (Out +
    ∑ j, (U {j}).toReal * tvDist (bookStateCoverKernel ν a 1 ρS cS w j) G) ∧
    tvDist ((mid.map clip).map view) (U.prod H)/2 ≤ tvDist ((Ideal.map obs).map view) (U.prod H)/2 +
      (Out + ∑ j, (U {j}).toReal * tvDist (bookStateCoverKernel ν a 1 ρS cS w j) G) at h
  rw [hS, show tvDist ((Ideal.map obs).map view) (U.prod H)/2 = loss (b B) (ρ B) (c B) H from hEve] at h
  refine ⟨?_,?_⟩
  · rw [hLaw]
    exact h.1.trans_eq (by ring)
  · change tvDist ((normalizedObservationLaw code).map view) (U.prod H)/2 ≤ _
    rw [hLaw]
    exact h.2.trans_eq (by ring)

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``posteriorBookCode_bounds
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "posteriorBookCode_bounds depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
