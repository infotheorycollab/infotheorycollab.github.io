import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.Stability
import Mathlib.Data.Finset.CastCard
import Lean.Util.CollectAxioms

/-! Packet accounting for the random-access stability step. Arrival and
delivery times are continuous. A packet that is never delivered has infinite
delivery time and contributes infinite delay once it has arrived. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

/-- The finite arrival and delivery records up to each slot horizon. Delivery
times refer to the first successful delivery, and both records use a strict
time cutoff. -/
structure PacketHistory (κ : Type*) where
  arrivalTime : κ → ℝ≥0
  deliveryTime : κ → ℝ≥0∞
  arrivals : ℕ → Finset κ
  deliveries : ℕ → Finset κ
  mem_arrivals {t p} : p ∈ arrivals t ↔ (arrivalTime p : ℝ≥0∞) < t
  mem_deliveries {t p} : p ∈ deliveries t ↔ deliveryTime p < t
  arrival_le_delivery (p : κ) : (arrivalTime p : ℝ≥0∞) ≤ deliveryTime p

namespace PacketHistory

variable {κ : Type*} (H : PacketHistory κ)

noncomputable def totalDelay (t : ℕ) : ℝ≥0∞ :=
  ∑ p ∈ H.arrivals t, (H.deliveryTime p - (H.arrivalTime p : ℝ≥0∞))

theorem arrivals_mono : Monotone H.arrivals := by
  intro s t hst p hp
  exact H.mem_arrivals.mpr ((H.mem_arrivals.mp hp).trans_le (Nat.cast_le.mpr hst))

theorem deliveries_subset_arrivals (t : ℕ) : H.deliveries t ⊆ H.arrivals t := by
  intro p hp
  exact H.mem_arrivals.mpr ((H.arrival_le_delivery p).trans_lt (H.mem_deliveries.mp hp))

theorem totalDelay_mono : Monotone H.totalDelay := by
  intro s t hst
  exact Finset.sum_le_sum_of_subset (f := fun p => H.deliveryTime p - (H.arrivalTime p : ℝ≥0∞))
    (H.arrivals_mono hst)

variable [DecidableEq κ]

def backlog (t : ℕ) : Finset κ := H.arrivals t \ H.deliveries t

theorem backlog_card (t : ℕ) :
    ((H.backlog t).card : ℝ) = ((H.arrivals t).card : ℝ) - (H.deliveries t).card :=
  Finset.cast_card_sdiff (H.deliveries_subset_arrivals t)

private theorem old_packets_age (t M : ℕ) :
    (M : ℝ≥0∞) * ((H.arrivals t \ H.deliveries (t+M)).card : ℝ≥0∞) ≤ H.totalDelay (t+M) := by
  calc
    _ = ∑ _p ∈ H.arrivals t \ H.deliveries (t+M), (M : ℝ≥0∞) := by
      simp [nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ H.arrivals t \ H.deliveries (t+M),
        (H.deliveryTime p - (H.arrivalTime p : ℝ≥0∞)) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨ha, hd⟩ := Finset.mem_sdiff.mp hp
      have htime : ((t + M : ℕ) : ℝ≥0∞) ≤ H.deliveryTime p :=
        le_of_not_gt fun h => hd (H.mem_deliveries.mpr h)
      have ha' := (H.mem_arrivals.mp ha).le
      apply (ENNReal.cancel_of_ne ENNReal.coe_ne_top).le_tsub_of_add_le_left
      calc
        (H.arrivalTime p : ℝ≥0∞) + (M : ℝ≥0∞) ≤ (t : ℝ≥0∞) + (M : ℝ≥0∞) :=
          add_le_add ha' le_rfl
        _ ≤ H.deliveryTime p := by simpa only [Nat.cast_add] using htime
    _ ≤ H.totalDelay (t+M) := by
      apply Finset.sum_le_sum_of_subset
      exact fun p hp => H.arrivals_mono (Nat.le_add_right t M) (Finset.mem_sdiff.mp hp).1

private theorem old_packets_card (t M : ℕ) :
    ((H.arrivals t).card : ℝ) - (H.deliveries (t+M)).card ≤
      ((H.arrivals t \ H.deliveries (t+M)).card : ℝ) := by
  have h₁ := Finset.le_card_sdiff (H.deliveries (t+M)) (H.arrivals t)
  have h₂ : (H.arrivals t).card ≤
      (H.arrivals t \ H.deliveries (t+M)).card + (H.deliveries (t+M)).card := by omega
  have h₃ : ((H.arrivals t).card : ℝ) ≤
      ((H.arrivals t \ H.deliveries (t+M)).card : ℝ) + (H.deliveries (t+M)).card := by
    exact_mod_cast h₂
  linarith

/-- The old arrivals still outstanding at the later horizon have all waited
at least the horizon difference. The count of all deliveries only decreases
the lower bound on the number of those packets. -/
theorem age_le_totalDelay (t M : ℕ) (hfin : H.totalDelay (t+M) ≠ ∞) :
    (M : ℝ) * (((H.arrivals t).card : ℝ) - (H.deliveries (t+M)).card) ≤
      (H.totalDelay (t+M)).toReal := by
  have hage := ENNReal.toReal_mono hfin (H.old_packets_age t M)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hage
  exact (mul_le_mul_of_nonneg_left (H.old_packets_card t M) (Nat.cast_nonneg M)).trans hage

/-- Backlog consists of old packets still outstanding and at most all
packets arriving during the most recent M slots. -/
theorem backlog_le_delay_add_recent (t : ℕ) {M : ℕ} (hM : 0 < M)
    (hfin : H.totalDelay (t+M) ≠ ∞) :
    ((H.backlog (t+M)).card : ℝ) ≤ (H.totalDelay (t+M)).toReal / M +
      ((H.arrivals (t+M)).card : ℝ) - (H.arrivals t).card := by
  have hp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h := H.age_le_totalDelay t M hfin
  rw [mul_comm] at h
  have h' := (le_div_iff₀ hp).mpr h
  rw [H.backlog_card]
  linarith

end PacketHistory

variable {κ Ω : Type*} [DecidableEq κ] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- A Poisson packet history whose per-slot backlog vanishes in probability
cannot have arrival rate above its expected throughput cap. -/
theorem packet_stable_rate_le (H : Ω → PacketHistory κ) {r : ℝ≥0} {c : ℝ}
    (hN : ∀ t, HasLaw (fun ω => ((H ω).arrivals t).card) (poissonMeasure (r * t)) P)
    (hJ : ∀ t, Integrable (fun ω => (((H ω).deliveries t).card : ℝ)) P)
    (hc : ∀ t : ℕ, 0 < t → (∫ ω, (((H ω).deliveries t).card : ℝ) ∂P) ≤ c*t)
    (hs : TendstoInMeasure P (fun t ω => (((H ω).backlog t).card : ℝ) / t) atTop
      (fun _ => (0 : ℝ))) :
    (r : ℝ) ≤ c := by
  refine stable_rate_le hN hJ (fun _ => Eventually.of_forall (fun _ => Nat.cast_nonneg _)) hc ?_
  simpa only [PacketHistory.backlog_card] using hs

/-- An eventual linear bound on expected aggregate delay suffices for the
same rate inequality. The extended integral counts never-delivered packets
as having infinite delay. -/
theorem packet_delay_rate_le (H : Ω → PacketHistory κ) {r : ℝ≥0} {c L : ℝ}
    (hN : ∀ t, HasLaw (fun ω => ((H ω).arrivals t).card) (poissonMeasure (r * t)) P)
    (hJ : ∀ t, Integrable (fun ω => (((H ω).deliveries t).card : ℝ)) P)
    (hc : ∀ t : ℕ, 0 < t → (∫ ω, (((H ω).deliveries t).card : ℝ) ∂P) ≤ c*t)
    (hD : ∀ t, AEMeasurable (fun ω => (H ω).totalDelay t) P)
    (hL : 0 ≤ L)
    (hd : ∀ᶠ t : ℕ in atTop,
      (∫⁻ ω, (H ω).totalDelay t ∂P) ≤ ENNReal.ofReal (L*t)) :
    (r : ℝ) ≤ c := by
  have hfin (t : ℕ) : ∀ᵐ ω ∂P, (H ω).totalDelay t < ∞ := by
    obtain ⟨b, hb⟩ := eventually_atTop.1 hd
    have hbound := hb (max t b) (le_max_right t b)
    have hfinite := (hbound.trans_lt ENNReal.ofReal_lt_top).ne
    filter_upwards [ae_lt_top' (hD (max t b)) hfinite] with ω hω
    exact ((H ω).totalDelay_mono (le_max_left t b)).trans_lt hω
  refine delay_rate_le (L := L) (D := fun t ω => ((H ω).totalDelay t).toReal) hN hJ hc ?_ ?_
  · intro t M
    filter_upwards [hfin (t+M)] with ω hω
    exact (H ω).age_le_totalDelay t M hω.ne
  · filter_upwards [hd] with t ht
    have hfinite := (ht.trans_lt ENNReal.ofReal_lt_top).ne
    refine ⟨integrable_toReal_of_lintegral_ne_top (hD t) hfinite, ?_⟩
    rw [integral_toReal (hD t) (hfin t)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hL (Nat.cast_nonneg t)))

open Lean Elab Command in
run_cmd do
  for n in [``PacketHistory.backlog_card, ``PacketHistory.age_le_totalDelay,
      ``PacketHistory.backlog_le_delay_add_recent, ``packet_stable_rate_le,
      ``packet_delay_rate_le] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
