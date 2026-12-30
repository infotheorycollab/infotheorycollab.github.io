import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BernoulliDepartures
import Lean.Util.CollectAxioms

/-! Equal attempts and identical arrival laws preserve exchange symmetry. -/

open Filter
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

private def swapDeparture (d : Fin 3) : Fin 3 :=
  if d = 1 then 2 else if d = 2 then 1 else 0

private theorem departure_swap (P : Params3) (hp : P.p3 = P.p2) (q : ℕ × ℕ) :
    (alohaDepartureLaw P q).map swapDeparture = alohaDepartureLaw P q.swap := by
  classical
  have h2 (z : ℕ × ℕ) : alohaDepartureProb2 P z = alohaDepartureProb3 P z.swap := by
    simp [alohaDepartureProb2, alohaDepartureProb3, Params3.r2, Params3.r3, Params3.s2, Params3.s3, hp]
  have h3 : alohaDepartureProb3 P q = alohaDepartureProb2 P q.swap := by simpa using (h2 q.swap).symm
  have h0w : alohaDepartureLaw P q 0 = alohaDepartureLaw P q.swap 0 := by
    change ENNReal.ofReal (1-(alohaDepartureProb2 P q + alohaDepartureProb3 P q)) =
      ENNReal.ofReal (1-(alohaDepartureProb2 P q.swap + alohaDepartureProb3 P q.swap))
    rw [h2 q, h3, add_comm]
  have h1w : alohaDepartureLaw P q 1 = alohaDepartureLaw P q.swap 2 := by
    change ENNReal.ofReal (alohaDepartureProb2 P q) = ENNReal.ofReal (alohaDepartureProb3 P q.swap)
    rw [h2 q]
  have h2w : alohaDepartureLaw P q 2 = alohaDepartureLaw P q.swap 1 := by
    change ENNReal.ofReal (alohaDepartureProb3 P q) = ENNReal.ofReal (alohaDepartureProb2 P q.swap)
    rw [h3]
  ext d
  rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
  fin_cases d <;> simp [swapDeparture, h0w, h1w, h2w]

/-- For identical attempt and arrival laws in the two ordinary queues, the
next-state law commutes with exchanging those queues. -/
theorem aloha_slot_law_swap (P : Params3) (hp : P.p3 = P.p2) (A : PMF ℕ) (q : ℕ × ℕ) :
    (alohaSlotLaw P A A q).map Prod.swap = alohaSlotLaw P A A q.swap := by
  unfold alohaSlotLaw
  rw [PMF.map_bind, ← departure_swap P hp q, PMF.bind_map]
  congr 1
  funext d
  simp only [Function.comp_apply, PMF.map_bind, PMF.pure_map]
  rw [PMF.bind_comm A A]
  congr 1
  funext a
  congr 1
  funext b
  fin_cases d <;> rfl

/-- Law after a given number of equal-parameter ALOHA slots from empty queues. -/
noncomputable def symmetricAlohaLaw (P : Params3) (A : PMF ℕ) : ℕ → PMF (ℕ × ℕ)
  | 0 => PMF.pure (0,0)
  | n+1 => (symmetricAlohaLaw P A n).bind (alohaSlotLaw P A A)

/-- Exchange symmetry holds at every finite time from the empty state. -/
theorem symmetric_aloha_law_swap (P : Params3) (hp : P.p3 = P.p2) (A : PMF ℕ) (n : ℕ) :
    (symmetricAlohaLaw P A n).map Prod.swap = symmetricAlohaLaw P A n := by
  induction n with
  | zero => simp [symmetricAlohaLaw, PMF.pure_map]
  | succ n ih =>
    rw [symmetricAlohaLaw, PMF.map_bind]
    simp_rw [aloha_slot_law_swap P hp A]
    rw [show (fun q => alohaSlotLaw P A A q.swap) = alohaSlotLaw P A A ∘ Prod.swap from rfl,
      ← PMF.bind_map, ih]

/-- On a countable discrete state space, the limiting masses of the
empty-start laws inherit exchange symmetry. -/
theorem symmetric_aloha_limit_swap (P : Params3) (hp : P.p3 = P.p2) (A : PMF ℕ)
    (π : PMF (ℕ × ℕ)) (hlim : ∀ q, Tendsto (fun n => symmetricAlohaLaw P A n q) atTop (𝓝 (π q))) :
    π.map Prod.swap = π := by
  classical
  have hmass (p : PMF (ℕ × ℕ)) (q : ℕ × ℕ) : p.map Prod.swap q = p q.swap := by
    rw [PMF.map_apply, tsum_eq_single q.swap]
    · simp
    · intro a ha
      have hne : q ≠ a.swap := fun h => ha (by simpa using congrArg Prod.swap h.symm)
      simp [hne]
  ext q
  rw [hmass]
  have h (n : ℕ) : symmetricAlohaLaw P A n q.swap = symmetricAlohaLaw P A n q :=
    (hmass _ _).symm.trans (congrFun (congrArg DFunLike.coe (symmetric_aloha_law_swap P hp A n)) q)
  exact tendsto_nhds_unique (hlim q.swap) ((hlim q).congr fun n => (h n).symm)

open Lean Elab Command in
run_cmd do
  for n in [``aloha_slot_law_swap, ``symmetric_aloha_law_swap, ``symmetric_aloha_limit_swap] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
