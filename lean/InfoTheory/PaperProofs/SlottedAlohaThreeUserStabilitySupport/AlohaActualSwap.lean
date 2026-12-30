import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryQuadrantBridge

/-! Relabeling the two ordinary queues transports the actual slot law,
its invariant distributions, and their stationary quadrants. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open MeasureTheory Set

private def exchangeDeparture (d : Fin 3) : Fin 3 :=
  if d = 1 then 2 else if d = 2 then 1 else 0

private theorem exchange_departure_law (P : Params3) (q : ℕ × ℕ) :
    (alohaDepartureLaw P q).map exchangeDeparture = alohaDepartureLaw P.swap23 q.swap := by
  classical
  have h2 : alohaDepartureProb2 P q = alohaDepartureProb3 P.swap23 q.swap := by
    simp [alohaDepartureProb2, alohaDepartureProb3, Params3.r2, Params3.r3,
      Params3.s2, Params3.s3, Params3.q1, Params3.swap23]
  have h3 : alohaDepartureProb3 P q = alohaDepartureProb2 P.swap23 q.swap := by
    simp [alohaDepartureProb2, alohaDepartureProb3, Params3.r2, Params3.r3,
      Params3.s2, Params3.s3, Params3.q1, Params3.swap23]
  have h0w : alohaDepartureLaw P q 0 = alohaDepartureLaw P.swap23 q.swap 0 := by
    change ENNReal.ofReal (1-(alohaDepartureProb2 P q + alohaDepartureProb3 P q)) =
      ENNReal.ofReal (1-(alohaDepartureProb2 P.swap23 q.swap + alohaDepartureProb3 P.swap23 q.swap))
    rw [h2, h3, add_comm]
  have h1w : alohaDepartureLaw P q 1 = alohaDepartureLaw P.swap23 q.swap 2 := by
    change ENNReal.ofReal (alohaDepartureProb2 P q) = ENNReal.ofReal (alohaDepartureProb3 P.swap23 q.swap)
    rw [h2]
  have h2w : alohaDepartureLaw P q 2 = alohaDepartureLaw P.swap23 q.swap 1 := by
    change ENNReal.ofReal (alohaDepartureProb3 P q) = ENNReal.ofReal (alohaDepartureProb2 P.swap23 q.swap)
    rw [h3]
  ext d
  rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
  fin_cases d <;> simp [exchangeDeparture, h0w, h1w, h2w]

theorem aloha_actual_slot_exchange (P : Params3) (A2 A3 : PMF ℕ) (q : ℕ × ℕ) :
    (alohaAccessBitSlotLaw P A2 A3 q).map Prod.swap =
      alohaAccessBitSlotLaw P.swap23 A3 A2 q.swap := by
  rw [aloha_access_bit_slot_eq, aloha_access_bit_slot_eq]
  unfold alohaSlotLaw
  rw [PMF.map_bind, ← exchange_departure_law P q, PMF.bind_map]
  congr 1
  funext d
  simp only [Function.comp_apply, PMF.map_bind, PMF.pure_map]
  rw [PMF.bind_comm A2 A3]
  congr 1
  funext b
  congr 1
  funext a
  fin_cases d <;> rfl

theorem aloha_actual_invariant_exchange (P : Params3) (A2 A3 : PMF ℕ) (π : PMF (ℕ × ℕ))
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π) :
    (π.map Prod.swap).bind (alohaAccessBitSlotLaw P.swap23 A3 A2) = π.map Prod.swap := by
  calc
    _ = π.bind (fun q => alohaAccessBitSlotLaw P.swap23 A3 A2 q.swap) := by rw [PMF.bind_map]; rfl
    _ = (π.bind (alohaAccessBitSlotLaw P A2 A3)).map Prod.swap := by
      rw [PMF.map_bind]
      congr 1
      funext q
      exact (aloha_actual_slot_exchange P A2 A3 q).symm
    _ = _ := by rw [hinv]

theorem aloha_actual_quadrants_exchange (P : Params3) (A2 A3 : PMF ℕ) (π : PMF (ℕ × ℕ))
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hm2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hm3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3)
    (hB : P.Branch2) :
    alohaStationaryQuadrantsOfInvariant P.swap23 (π.map Prod.swap) A3 A2
      (aloha_actual_invariant_exchange P A2 A3 π hinv) h3 h2 hm3 hm2
      (Or.inl (P.branch1_swap23.mpr hB)) =
    (alohaStationaryQuadrantsOfInvariant P π A2 A3 hinv h2 h3 hm2 hm3 (Or.inr hB)).swap23 := by
  have hmap (T : Set (ℕ × ℕ)) :
      (π.map Prod.swap).toMeasure.real T = π.toMeasure.real (Prod.swap ⁻¹' T) := by
    simp only [measureReal_def]
    rw [PMF.toMeasure_map_apply _ _ _ measurable_swap (Set.to_countable T).measurableSet]
  have h00 : Prod.swap ⁻¹' ({(0, 0)} : Set (ℕ × ℕ)) = {(0, 0)} := by
    ext ⟨i, j⟩
    simp [and_comm]
  have h10 : Prod.swap ⁻¹' alohaQuadrant10 = alohaQuadrant01 := by
    ext ⟨i, j⟩
    simp [alohaQuadrant10, alohaQuadrant01, and_comm]
  have h01 : Prod.swap ⁻¹' alohaQuadrant01 = alohaQuadrant10 := by
    ext ⟨i, j⟩
    simp [alohaQuadrant10, alohaQuadrant01, and_comm]
  have h11 : Prod.swap ⁻¹' alohaQuadrant11 = alohaQuadrant11 := by
    ext ⟨i, j⟩
    simp [alohaQuadrant11, and_comm]
  let S := alohaStationaryQuadrantsOfInvariant P.swap23 (π.map Prod.swap) A3 A2
    (aloha_actual_invariant_exchange P A2 A3 π hinv) h3 h2 hm3 hm2
    (Or.inl (P.branch1_swap23.mpr hB))
  let T := (alohaStationaryQuadrantsOfInvariant P π A2 A3 hinv h2 h3 hm2 hm3 (Or.inr hB)).swap23
  have e00 : S.pi00 = T.pi00 := (hmap _).trans (congrArg π.toMeasure.real h00)
  have e10 : S.pi10 = T.pi10 := (hmap _).trans (congrArg π.toMeasure.real h10)
  have e01 : S.pi01 = T.pi01 := (hmap _).trans (congrArg π.toMeasure.real h01)
  have e11 : S.pi11 = T.pi11 := (hmap _).trans (congrArg π.toMeasure.real h11)
  have ext' (U V : StationaryQuadrants P.swap23)
      (h00 : U.pi00 = V.pi00) (h10 : U.pi10 = V.pi10)
      (h01 : U.pi01 = V.pi01) (h11 : U.pi11 = V.pi11) : U = V := by
    cases U
    cases V
    congr
  exact ext' S T e00 e10 e01 e11

open Lean Elab Command in
run_cmd do
  for n in [``aloha_actual_slot_exchange, ``aloha_actual_invariant_exchange,
      ``aloha_actual_quadrants_exchange] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
