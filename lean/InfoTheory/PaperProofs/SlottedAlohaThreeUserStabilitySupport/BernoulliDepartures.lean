import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryPgfBalance
import Lean.Util.CollectAxioms

/-! The departure law as the pushforward of the three independent access bits. -/

open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private def attemptBitWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private def attemptTripleWeight (P : Params3) (b : Bool × Bool × Bool) : ℝ :=
  attemptBitWeight P.p1 b.1 * attemptBitWeight P.p2 b.2.1 * attemptBitWeight P.p3 b.2.2

private theorem attemptBitWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ attemptBitWeight p b := by
  cases b
  · exact sub_nonneg.mpr hp1
  · exact hp0

private theorem attemptTripleWeight_nonneg (P : Params3) (b : Bool × Bool × Bool) :
    0 ≤ attemptTripleWeight P b :=
  mul_nonneg
    (mul_nonneg (attemptBitWeight_nonneg P.hp1_nonneg P.hp1_lt.le b.1)
      (attemptBitWeight_nonneg P.hp2_pos.le P.hp2_lt.le b.2.1))
    (attemptBitWeight_nonneg P.hp3_pos.le P.hp3_lt.le b.2.2)

/-- Joint PMF of three independent access bits with success probabilities
`p₁`, `p₂`, and `p₃`, given by the product of their Bernoulli masses. -/
def alohaAccessBitsLaw (P : Params3) : PMF (Bool × Bool × Bool) :=
  PMF.ofFintype (fun b => ENNReal.ofReal (attemptTripleWeight P b)) (by
    have hsum : ∑ b : Bool × Bool × Bool, attemptTripleWeight P b = 1 := by
      simp [Fintype.sum_prod_type, Fintype.sum_bool, attemptTripleWeight, attemptBitWeight] <;> ring
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => attemptTripleWeight_nonneg P b), hsum, ENNReal.ofReal_one])

/-- The dominant user's access bit is active in every slot. The other users
can transmit only while their own queues are occupied. A departure requires
that exactly one active transmitter is one of those two users. -/
def alohaDepartureFromBits (q : ℕ × ℕ) (b : Bool × Bool × Bool) : Fin 3 :=
  if b.1 then 0
  else if b.2.1 = true ∧ q.1 ≠ 0 then
    if b.2.2 = true ∧ q.2 ≠ 0 then 0 else 1
  else if b.2.2 = true ∧ q.2 ≠ 0 then 2 else 0

/-- The three independent Bernoulli access bits induce the exact three-outcome
departure law in every occupancy state. -/
theorem aloha_access_bits_departure_map (P : Params3) (q : ℕ × ℕ) :
    (alohaAccessBitsLaw P).map (alohaDepartureFromBits q) = alohaDepartureLaw P q := by
  classical
  apply PMF.ext
  intro d
  let w := fun b : Bool × Bool × Bool => if d = alohaDepartureFromBits q b then attemptTripleWeight P b else 0
  have hw (b : Bool × Bool × Bool) : 0 ≤ w b := by
    dsimp only [w]
    split_ifs
    · exact attemptTripleWeight_nonneg P b
    · exact le_rfl
  have hsum : (∑ b : Bool × Bool × Bool,
      if d = alohaDepartureFromBits q b then alohaAccessBitsLaw P b else 0) = ENNReal.ofReal (∑ b, w b) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => hw b)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    dsimp only [w]
    split_ifs <;> simp [alohaAccessBitsLaw, PMF.ofFintype_apply]
  have hmap : ((alohaAccessBitsLaw P).map (alohaDepartureFromBits q)) d =
      ∑ b : Bool × Bool × Bool,
        if d = alohaDepartureFromBits q b then alohaAccessBitsLaw P b else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hb : d = alohaDepartureFromBits q b <;> simp [hb]
  rw [hmap, hsum]
  change ENNReal.ofReal (∑ b, w b) = ENNReal.ofReal
    (if d = 0 then 1 - (alohaDepartureProb2 P q + alohaDepartureProb3 P q)
      else if d = 1 then alohaDepartureProb2 P q else alohaDepartureProb3 P q)
  congr 1
  dsimp only [w]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  fin_cases d <;> by_cases h2 : q.1 = 0 <;> by_cases h3 : q.2 = 0 <;>
    norm_num [alohaDepartureFromBits, attemptTripleWeight, attemptBitWeight, alohaDepartureProb2,
      alohaDepartureProb3, h2, h3, Params3.r2, Params3.r3, Params3.s2, Params3.s3, Params3.q1] <;> ring

/-- One slot sampled from the actual access bits, followed by the two independent
arrival draws. -/
def alohaAccessBitSlotLaw (P : Params3) (A2 A3 : PMF ℕ) (q : ℕ × ℕ) : PMF (ℕ × ℕ) :=
  (alohaAccessBitsLaw P).bind fun b =>
    let d := alohaDepartureFromBits q b
    A2.bind fun a2 => A3.bind fun a3 => PMF.pure
      (q.1 - (if d = 1 then 1 else 0) + a2, q.2 - (if d = 2 then 1 else 0) + a3)

/-- Sampling the access bits gives precisely the departure-first slot law. -/
theorem aloha_access_bit_slot_eq (P : Params3) (A2 A3 : PMF ℕ) (q : ℕ × ℕ) :
    alohaAccessBitSlotLaw P A2 A3 q = alohaSlotLaw P A2 A3 q := by
  unfold alohaAccessBitSlotLaw alohaSlotLaw
  rw [← aloha_access_bits_departure_map P q, PMF.bind_map] <;> rfl

/-- An invariant queue law under the access-bit construction satisfies the
stationary PGF equation with the actual arrival PMFs. -/
theorem stationary_pgf_balance_from_access_bits (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π) {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    stationaryQueuePGFEquation P π A2 A3 x y := by
  have hslot : alohaAccessBitSlotLaw P A2 A3 = alohaSlotLaw P A2 A3 :=
    funext (aloha_access_bit_slot_eq P A2 A3)
  rw [hslot] at hinv
  exact stationary_pgf_balance P π A2 A3 hinv hx0 hx1 hy0 hy1

open Lean Elab Command in
run_cmd do
  for n in [``aloha_access_bits_departure_map, ``aloha_access_bit_slot_eq,
      ``stationary_pgf_balance_from_access_bits] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
