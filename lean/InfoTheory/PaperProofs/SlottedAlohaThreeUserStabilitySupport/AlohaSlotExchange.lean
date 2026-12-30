import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BernoulliDepartures
import Lean.Util.CollectAxioms

/-! Exchanging the queue labels and their parameters preserves the
full two-queue slot law. -/

open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

private def exchangeDeparture (d : Fin 3) : Fin 3 :=
  if d = 1 then 2 else if d = 2 then 1 else 0

private theorem exchange_departure_law (P : Params3) (q : ℕ × ℕ) :
    (alohaDepartureLaw P q).map exchangeDeparture = alohaDepartureLaw P.swap23 q.swap := by
  classical
  have h2 : alohaDepartureProb2 P q = alohaDepartureProb3 P.swap23 q.swap := by rfl
  have h3 : alohaDepartureProb3 P q = alohaDepartureProb2 P.swap23 q.swap := by rfl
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

/-- The independent arrival laws, access parameters, and queue labels
can be exchanged together in the actual access-bit slot law. -/
theorem aloha_access_bit_slot_exchange (P : Params3) (A2 A3 : PMF ℕ) (q : ℕ × ℕ) :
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
  funext a
  congr 1
  funext b
  fin_cases d <;> rfl

/-- Exchanging the queue labels pushes forward an invariant law to the
invariant law of the exchanged parameters and arrivals. -/
theorem aloha_invariant_exchange (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (h : π.bind (alohaAccessBitSlotLaw P A2 A3) = π) :
    (π.map Prod.swap).bind (alohaAccessBitSlotLaw P.swap23 A3 A2) = π.map Prod.swap := by
  calc
    _ = (π.bind (alohaAccessBitSlotLaw P A2 A3)).map Prod.swap := by
      rw [PMF.map_bind, PMF.bind_map]
      congr 1
      funext q
      exact (aloha_access_bit_slot_exchange P A2 A3 q).symm
    _ = _ := by rw [h]

open Lean Elab Command in
run_cmd do
  for n in [``aloha_access_bit_slot_exchange, ``aloha_invariant_exchange] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
