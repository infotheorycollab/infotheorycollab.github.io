import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopGeometry
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.CompassRouteCost
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.PathFlowDuality
import Mathlib.Analysis.Convex.Hull

/-! Analytical consequences of the serialized two-hop C₈ local charge checks. -/

open scoped BigOperators
open InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity
  (DirectedQuasimetric MultiCommodityFlow quasimetric_necessity)

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

abbrev TwoHopSite (m : ℕ) := ZMod m × ZMod m

abbrev TwoHopSlot (m : ℕ) := CompassSlot (TwoHopSite m) (Fin 12)

variable {m : ℕ} [NeZero m]

/-- Transmitting sites of a slot. -/
def twoHopSenders (A : TwoHopSlot m) : Finset (TwoHopSite m) :=
  Finset.univ.filter fun u => (A u).isSome

/-- Sites sending over distance two. -/
def twoHopLongSenders (A : TwoHopSlot m) : Finset (TwoHopSite m) :=
  Finset.univ.filter fun u => ∃ d : Fin 12, A u = some d ∧ 4 ≤ d.val

/-- Sites targeted by at least one transmitter. -/
noncomputable def twoHopReceivers (A : TwoHopSlot m) : Finset (TwoHopSite m) := by
  classical
  exact Finset.univ.filter fun v => ∃ u d, A u = some d ∧ v = u + twoHopStep m d

/-- Sites that send no packet and receive none. -/
noncomputable def twoHopIdle (A : TwoHopSlot m) : Finset (TwoHopSite m) :=
  Finset.univ \ (twoHopSenders A ∪ twoHopReceivers A)

private theorem twoHopLongSenders_subset (A : TwoHopSlot m) :
    twoHopLongSenders A ⊆ twoHopSenders A := by
  intro u hu
  obtain ⟨d, hd, _⟩ := (Finset.mem_filter.mp hu).2
  simp [twoHopSenders, hd]

private theorem twoHop_slot_partition (A : TwoHopSlot m)
    (hA : ActiveCollisionSlot (twoHopStep m) 8 A) :
    (twoHopSenders A).card + (twoHopReceivers A).card + (twoHopIdle A).card = m ^ 2 := by
  have hdisj : Disjoint (twoHopSenders A) (twoHopReceivers A) := by
    refine Finset.disjoint_left.mpr fun v hv hr => ?_
    have hv' := (Finset.mem_filter.mp hv).2
    obtain ⟨u, d, hd, rfl⟩ := (Finset.mem_filter.mp hr).2
    rw [(hA u d hd).1] at hv'
    simp at hv'
  have hcard := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (twoHopSenders A ∪ twoHopReceivers A))
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  simpa [twoHopIdle, Fintype.card_prod, ZMod.card, pow_two, add_comm, add_left_comm,
    add_assoc] using hcard

/-- An active receiver's local mask has at least four non-transmitters. -/
theorem twoHopReceiver_four_silent (hm : 5 ≤ m) (A : TwoHopSlot m)
    (hA : ActiveCollisionSlot (twoHopStep m) 8 A) {v : TwoHopSite m} (hv : v ∈ twoHopReceivers A) :
    4 ≤ ((twoHopNeighbors v) \ twoHopSenders A).card := by
  have heq : heardTransmitters (twoHopStep m) A v = twoHopNeighbors v ∩ twoHopSenders A := by
    classical
    ext u
    simp only [heardTransmitters, twoHopNeighbors, twoHopSenders, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨ha, d, hd⟩
      exact ⟨⟨d, sub_eq_iff_eq_add.mpr (by simpa [add_comm] using hd)⟩, ha⟩
    · rintro ⟨⟨d, hd⟩, ha⟩
      exact ⟨ha, d, by simpa [add_comm] using sub_eq_iff_eq_add.mp hd⟩
  have hc : (heardTransmitters (twoHopStep m) A v).card ≤ 8 := by
    obtain ⟨u, d, hd, rfl⟩ := (Finset.mem_filter.mp hv).2
    exact (hA u d hd).2
  have hsum := Finset.card_sdiff_add_card_inter (twoHopNeighbors v) (twoHopSenders A)
  rw [← heq, twoHopNeighbors_card hm] at hsum
  omega

/-- Charge numerator for a distance-two pair, with axial weight five and diagonal weight one. -/
noncomputable def twoHopChargeWeight (m : ℕ) (u v : TwoHopSite m) : ℝ :=
  ∑ d : Fin 12, if 4 ≤ d.val ∧ v = u + twoHopStep m d then
    if 8 ≤ d.val then 1 else 5 else 0

private theorem twoHopChargeWeight_nonneg (u v : TwoHopSite m) : 0 ≤ twoHopChargeWeight m u v := by
  exact Finset.sum_nonneg fun d _ => by split_ifs <;> norm_num

/-- Sum of axial and diagonal weights from one transmitter to actual receivers. -/
noncomputable def twoHopFullDenominator (A : TwoHopSlot m) (u : TwoHopSite m) : ℝ :=
  ∑ v ∈ twoHopReceivers A, twoHopChargeWeight m u v

/-- Discarding terms outside the local receiver set can only decrease the denominator. -/
theorem twoHopLocalDenominator_comparison (A : TwoHopSlot m) (u : TwoHopSite m)
    {v : TwoHopSite m} {S : Finset (TwoHopSite m)} (hS : S ⊆ twoHopReceivers A)
    (hv : v ∈ S) (hweight : 0 < twoHopChargeWeight m u v) :
    (0 < ∑ w ∈ S, twoHopChargeWeight m u w) ∧
      (∑ w ∈ S, twoHopChargeWeight m u w) ≤ twoHopFullDenominator A u :=
  ⟨hweight.trans_le (Finset.single_le_sum (fun w _ => twoHopChargeWeight_nonneg u w) hv),
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun w _ _ => twoHopChargeWeight_nonneg u w)⟩

/-- Demand charge computed using the restricted local denominator of the mask check. -/
noncomputable def twoHopLocalDemand (A : TwoHopSlot m)
    (localDenominator : TwoHopSite m → TwoHopSite m → ℝ) (v : TwoHopSite m) : ℝ :=
  ∑ u ∈ twoHopSenders A, twoHopChargeWeight m u v / localDenominator u v

/-- Inputs supplied by the local mask check and the embedding of its restricted denominator.
Transfers are indexed by the actual two terminal sites so their cancellation is exact. -/
structure TwoHopLocalChargeCertificate (A : TwoHopSlot m) (α : ℝ) where
  localDenominator : TwoHopSite m → TwoHopSite m → ℝ
  denominator_comparison : ∀ u ∈ twoHopSenders A, ∀ v ∈ twoHopReceivers A,
    0 < twoHopChargeWeight m u v →
      0 < localDenominator u v ∧ localDenominator u v ≤ twoHopFullDenominator A u
  receiverTransfer : TwoHopSite m → TwoHopSite m → ℝ
  receiver_antisymm : ∀ u ∈ twoHopReceivers A, ∀ v ∈ twoHopReceivers A,
    receiverTransfer u v = -receiverTransfer v u
  idleTransfer : TwoHopSite m → TwoHopSite m → ℝ
  receiver_bound : ∀ v ∈ twoHopReceivers A,
    twoHopLocalDemand A localDenominator v - (∑ u ∈ twoHopIdle A, idleTransfer u v) -
      (∑ u ∈ twoHopReceivers A, receiverTransfer u v) ≤ α
  idle_bound : ∀ u ∈ twoHopIdle A, (∑ v ∈ twoHopReceivers A, idleTransfer u v) ≤ α

private theorem twoHopFullDenominator_pos (A : TwoHopSlot m) {u : TwoHopSite m}
    (hu : u ∈ twoHopLongSenders A) : 0 < twoHopFullDenominator A u := by
  obtain ⟨d, hd, hl⟩ := (Finset.mem_filter.mp hu).2
  let v := u + twoHopStep m d
  have hv : v ∈ twoHopReceivers A := by
    classical
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, d, hd, rfl⟩
  have hweight : 0 < twoHopChargeWeight m u v := by
    unfold twoHopChargeWeight
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun i : Fin 12 =>
      if 4 ≤ i.val ∧ v = u + twoHopStep m i then if 8 ≤ i.val then (1 : ℝ) else 5 else 0)
      (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ d))
    simp [hl, v] <;> split_ifs <;> norm_num
  exact hweight.trans_le (Finset.single_le_sum
    (fun v _ => twoHopChargeWeight_nonneg u v) hv)

private theorem twoHopLocalDemand_sum_ge (A : TwoHopSlot m) (α : ℝ)
    (C : TwoHopLocalChargeCertificate A α) :
    ((twoHopLongSenders A).card : ℝ) ≤
      ∑ v ∈ twoHopReceivers A, twoHopLocalDemand A C.localDenominator v := by
  have hsum (u : TwoHopSite m) (hu : u ∈ twoHopLongSenders A) :
      ∑ v ∈ twoHopReceivers A, twoHopChargeWeight m u v / twoHopFullDenominator A u = 1 := by
    rw [← Finset.sum_div]
    exact div_self (twoHopFullDenominator_pos A hu).ne'
  calc
    ((twoHopLongSenders A).card : ℝ) =
        ∑ u ∈ twoHopLongSenders A, ∑ v ∈ twoHopReceivers A,
          twoHopChargeWeight m u v / twoHopFullDenominator A u := by
      calc
        _ = ∑ _ ∈ twoHopLongSenders A, (1 : ℝ) := by simp
        _ = _ := Finset.sum_congr rfl fun u hu => (hsum u hu).symm
    _ = ∑ v ∈ twoHopReceivers A, ∑ u ∈ twoHopLongSenders A,
        twoHopChargeWeight m u v / twoHopFullDenominator A u := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v hv
      calc
        _ ≤ ∑ u ∈ twoHopLongSenders A, twoHopChargeWeight m u v / C.localDenominator u v := by
          apply Finset.sum_le_sum
          intro u hu
          have hn := twoHopChargeWeight_nonneg u v
          rcases hn.eq_or_lt with hz | hp
          · simp [← hz]
          · obtain ⟨hd, hle⟩ := C.denominator_comparison u (twoHopLongSenders_subset A hu) v hv hp
            exact div_le_div_of_nonneg_left hn hd hle
        _ ≤ twoHopLocalDemand A C.localDenominator v := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (twoHopLongSenders_subset A)
          intro u hu _
          have hn := twoHopChargeWeight_nonneg u v
          rcases hn.eq_or_lt with hz | hp
          · simp [← hz]
          · exact div_nonneg hn (C.denominator_comparison u hu v hv hp).1.le

/-- Exact cancellation of signed receiver and idle transfers yields the long-transmitter bound. -/
theorem twoHopLongSender_bound (A : TwoHopSlot m) (α : ℝ)
    (C : TwoHopLocalChargeCertificate A α) :
    ((twoHopLongSenders A).card : ℝ) ≤ α * ((twoHopReceivers A).card + (twoHopIdle A).card) := by
  have hreceiver : (∑ v ∈ twoHopReceivers A, ∑ u ∈ twoHopReceivers A, C.receiverTransfer u v) = 0 := by
    have hs : (∑ v ∈ twoHopReceivers A, ∑ u ∈ twoHopReceivers A, C.receiverTransfer u v) =
        -(∑ v ∈ twoHopReceivers A, ∑ u ∈ twoHopReceivers A, C.receiverTransfer u v) := by
      simp only [← Finset.sum_neg_distrib]
      calc
        _ = ∑ v ∈ twoHopReceivers A, ∑ u ∈ twoHopReceivers A, -C.receiverTransfer v u :=
          Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun u hu => C.receiver_antisymm u hu v hv
        _ = _ := Finset.sum_comm
    linarith
  have ha := Finset.sum_le_sum (fun v hv => C.receiver_bound v hv)
  simp only [Finset.sum_sub_distrib, hreceiver, sub_zero, Finset.sum_const, nsmul_eq_mul] at ha
  have hi := Finset.sum_le_sum (fun u hu => C.idle_bound u hu)
  simp only [Finset.sum_const, nsmul_eq_mul] at hi
  rw [Finset.sum_comm (s := twoHopIdle A) (t := twoHopReceivers A)] at hi
  have hL := twoHopLocalDemand_sum_ge A α C
  rw [mul_add]
  linarith

/-- Intended transport in an active slot, counting two units for each long transmission. -/
noncomputable def twoHopSlotTransport (A : TwoHopSlot m) : ℝ :=
  (twoHopSenders A).card + (twoHopLongSenders A).card

theorem twoHopTransport_density_of_charges (A : TwoHopSlot m)
    (hA : ActiveCollisionSlot (twoHopStep m) 8 A) {α : ℝ} (hα : 1 ≤ α)
    (C : TwoHopLocalChargeCertificate A α) :
    twoHopSlotTransport A / (m : ℝ) ^ 2 ≤ 2 * α / (α + 1) := by
  have hcard : ((twoHopSenders A).card : ℝ) + (twoHopReceivers A).card +
      (twoHopIdle A).card = (m : ℝ) ^ 2 := by exact_mod_cast twoHop_slot_partition A hA
  have hlong := twoHopLongSender_bound A α C
  have hsub : ((twoHopLongSenders A).card : ℝ) ≤ (twoHopSenders A).card := by
    exact_mod_cast Finset.card_le_card (twoHopLongSenders_subset A)
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hdenom : 0 < α + 1 := by linarith
  apply (div_le_iff₀ (sq_pos_of_pos hm)).2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hdenom).2
  unfold twoHopSlotTransport
  rw [← hcard]
  nlinarith [mul_nonneg (sub_nonneg.mpr hα) (sub_nonneg.mpr hsub)]

/-- The comparisons for the two exact serialized coefficient tables. -/
theorem twoHopCertified_constants :
    (2 : ℝ) * (161591 / 40040) / (161591 / 40040 + 1) = 323182 / 201631 ∧
    (2 : ℝ) * (424 / 105) / (424 / 105 + 1) = 848 / 529 ∧
    (323182 : ℝ) / 201631 < 1602839 / 1000000 ∧
    (1602839 : ℝ) / 1000000 < 848 / 529 ∧
    (848 : ℝ) / 529 < 1603025 / 1000000 := by norm_num

/-- Certified active schedules satisfy the printed sharp rational density bound. -/
theorem twoHopCertified_slot_density (A : TwoHopSlot m)
    (hA : ActiveCollisionSlot (twoHopStep m) 8 A)
    (C : TwoHopLocalChargeCertificate A ((161591 : ℝ) / 40040)) :
    twoHopSlotTransport A / (m : ℝ) ^ 2 ≤ 323182 / 201631 := by
  rw [← twoHopCertified_constants.1]
  exact twoHopTransport_density_of_charges A hA (by norm_num) C

/-- The wrapped Manhattan distance used to price both traffic and link service. -/
noncomputable def twoHopTransportMetric (m : ℕ) [NeZero m] : DirectedQuasimetric (TwoHopSite m) :=
  manhattanCompassQuasimetric m (fun _ => 1) (by intro d; norm_num)

theorem twoHopTransportMetric_dist (s t : TwoHopSite m) :
    (twoHopTransportMetric m).dist s t =
      (min (t.1 - s.1).val (m - (t.1 - s.1).val) +
        min (t.2 - s.2).val (m - (t.2 - s.2).val) : ℕ) := by
  simp [twoHopTransportMetric, manhattanCompassQuasimetric, compassWrapCost, compassAxisCost, Nat.cast_min]

private theorem axisUnitCost_small (hm : 5 ≤ m) (k : ℕ) (hk : k ≤ 2) :
    compassAxisCost 1 1 (k : ZMod m) = k ∧ compassAxisCost 1 1 (-(k : ZMod m)) = k := by
  have hval : (k : ZMod m).val = k := ZMod.val_natCast_of_lt (by omega)
  have hk' : k ≤ m - k := by omega
  have hle : (k : ℝ) ≤ ((m - k : ℕ) : ℝ) := by exact_mod_cast hk'
  constructor
  · simpa [compassAxisCost, hval] using min_eq_left hle
  · by_cases h : k = 0
    · subst k
      simp only [Nat.cast_zero, neg_zero, compassAxisCost, ZMod.val_zero, mul_zero, Nat.sub_zero,
        one_mul]
      exact min_eq_left (Nat.cast_nonneg _)
    · have hne : (k : ZMod m) ≠ 0 := by
        intro hz
        rw [hz, ZMod.val_zero] at hval
        exact h hval.symm
      letI : NeZero (k : ZMod m) := ⟨hne⟩
      have hneg := ZMod.val_neg_of_ne_zero (k : ZMod m)
      rw [hval] at hneg
      have hs : m - (m - k) = k := by omega
      simpa [compassAxisCost, hneg, hs] using min_eq_right hle

private theorem axisUnitCost_int (hm : 5 ≤ m) (i : ℤ) (hi : -2 ≤ i ∧ i ≤ 2) :
    compassAxisCost 1 1 (i : ZMod m) = i.natAbs := by
  obtain ⟨hl, hh⟩ := hi
  have h0 := (axisUnitCost_small hm 0 (by omega)).1
  have h1 := axisUnitCost_small hm 1 (by omega)
  have h2 := axisUnitCost_small hm 2 (by omega)
  interval_cases i <;> norm_num at h0 h1 h2 ⊢ <;> first | exact h0 | exact h1.1 | exact h1.2 | exact h2.1 | exact h2.2

theorem twoHopTransportMetric_step (hm : 5 ≤ m) (u : TwoHopSite m) (d : Fin 12) :
    (twoHopTransportMetric m).dist u (u + twoHopStep m d) = if d.val < 4 then 1 else 2 := by
  have hsmall (d : Fin 12) :
      (-2 ≤ (twoHopOffset d).1 ∧ (twoHopOffset d).1 ≤ 2) ∧
        (-2 ≤ (twoHopOffset d).2 ∧ (twoHopOffset d).2 ≤ 2) := by fin_cases d <;> decide
  change compassWrapCost m (fun _ => 1) u (u + twoHopStep m d) = _
  simp only [compassWrapCost, Prod.fst_add, Prod.snd_add, add_sub_cancel_left, twoHopStep,
    axisUnitCost_int hm _ (hsmall d).1, axisUnitCost_int hm _ (hsmall d).2]
  have h := twoHopOffset_length d
  split_ifs at h ⊢ <;> exact_mod_cast h

private theorem twoHopService_active_at_direction (hm : 5 ≤ m) (A : TwoHopSlot m)
    (hA : ActiveCollisionSlot (twoHopStep m) 8 A) (u : TwoHopSite m) (d : Fin 12) :
    collisionLinkService (twoHopStep m) 8 A (u, u + twoHopStep m d) =
      if A u = some d then 1 else 0 := by
  classical
  have h : collisionLinkSucceeds (twoHopStep m) 8 A (u, u + twoHopStep m d) ↔ A u = some d := by
    constructor
    · rintro ⟨⟨e, he, he'⟩, _, _⟩
      have hde : d = e := twoHopStep_injective m hm (add_left_cancel he')
      rwa [hde]
    · intro hd
      exact ⟨⟨d, hd, rfl⟩, hA u d hd⟩
  simp only [collisionLinkService, h]

private theorem twoHopDirectionLinks_sum (hm : 5 ≤ m) (f : TwoHopSite m × TwoHopSite m → ℝ) :
    (∑ l ∈ directionLinks (twoHopStep m), f l) = ∑ u : TwoHopSite m, ∑ d : Fin 12,
      f (u, u + twoHopStep m d) := by
  let g : TwoHopSite m × Fin 12 → TwoHopSite m × TwoHopSite m :=
    fun p => (p.1, p.1 + twoHopStep m p.2)
  have hi : Function.Injective g := by
    rintro ⟨u, d⟩ ⟨v, e⟩ h
    have huv : u = v := congrArg Prod.fst h
    subst v
    exact Prod.ext rfl (twoHopStep_injective m hm (add_left_cancel (congrArg Prod.snd h)))
  have hlinks : directionLinks (twoHopStep m) = Finset.univ.image g := by
    ext l
    rw [mem_directionLinks, Finset.mem_image]
    constructor
    · rintro ⟨d, hd⟩
      exact ⟨(l.1, d), Finset.mem_univ _, Prod.ext rfl hd.symm⟩
    · rintro ⟨⟨u, d⟩, _, rfl⟩
      exact ⟨d, rfl⟩
  rw [hlinks, Finset.sum_image (fun a _ b _ h => hi h)]
  exact Fintype.sum_prod_type' (fun u d => f (u, u + twoHopStep m d))

/-- Active slot transport is exactly the support objective with wrapped Manhattan distances. -/
theorem twoHopSlotTransport_eq_service (hm : 5 ≤ m) (A : TwoHopSlot m)
    (hA : ActiveCollisionSlot (twoHopStep m) 8 A) :
    quasimetricService (directionLinks (twoHopStep m)) (twoHopTransportMetric m)
        (collisionLinkService (twoHopStep m) 8 A) = twoHopSlotTransport A := by
  unfold quasimetricService
  rw [twoHopDirectionLinks_sum hm]
  simp_rw [twoHopTransportMetric_step hm, twoHopService_active_at_direction hm A hA]
  have hcard (S : Finset (TwoHopSite m)) : (S.card : ℝ) = ∑ _ ∈ S, (1 : ℝ) := by simp
  rw [twoHopSlotTransport, hcard, hcard, twoHopSenders, twoHopLongSenders, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  cases ha : A u with
  | none => simp [ha]
  | some a =>
    by_cases hs : a.val < 4
    · have hn : ¬ 4 ≤ a.val := by omega
      simp [ha, eq_comm, hs, hn]
    · have hn : 4 ≤ a.val := by omega
      norm_num [ha, eq_comm, hs, hn]

/-- Mean wrapped Manhattan distance to a uniformly selected distinct destination. -/
noncomputable def twoHopMeanDistance (m : ℕ) [NeZero m] : ℝ :=
  (∑ t : TwoHopSite m, (twoHopTransportMetric m).dist 0 t) / ((m : ℝ) ^ 2 - 1)

/-- Uniform off-diagonal demands with the given total injection per source. -/
noncomputable def twoHopUniformDemand (m : ℕ) [NeZero m] (rate : ℝ) (s t : TwoHopSite m) : ℝ :=
  if s = t then 0 else rate / ((m : ℝ) ^ 2 - 1)

theorem twoHopMeanDistance_pos (hm : 5 ≤ m) : 0 < twoHopMeanDistance m := by
  have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : 0 < (m : ℝ) ^ 2 - 1 := by nlinarith
  apply div_pos _ hden
  let d := twoHopTransportMetric m
  have hp : d.dist 0 (twoHopStep m 0) = 1 := by
    simpa [d] using twoHopTransportMetric_step hm (0 : TwoHopSite m) (0 : Fin 12)
  have h := Finset.single_le_sum (f := fun t => d.dist 0 t) (fun t _ => d.dist_nonneg 0 t)
    (Finset.mem_univ (twoHopStep m 0))
  exact (by norm_num [hp] : 0 < d.dist 0 (twoHopStep m 0)).trans_le h

private theorem twoHopUniformWork (rate : ℝ) :
    quasimetricWork (twoHopUniformDemand m rate) (twoHopTransportMetric m) =
      (m : ℝ) ^ 2 * (rate * twoHopMeanDistance m) := by
  let d := twoHopTransportMetric m
  have hs (s : TwoHopSite m) :
      ∑ t : TwoHopSite m, twoHopUniformDemand m rate s t * d.dist s t =
        rate * twoHopMeanDistance m := by
    have hzero (t : TwoHopSite m) : twoHopUniformDemand m rate s t * d.dist s t =
        (rate / ((m : ℝ) ^ 2 - 1)) * d.dist s t := by
      by_cases h : s = t
      · subst t
        simp [d.dist_self, twoHopUniformDemand]
      · simp [twoHopUniformDemand, h]
    simp_rw [hzero]
    rw [← Finset.mul_sum]
    have ht : (∑ t : TwoHopSite m, d.dist s t) = ∑ t : TwoHopSite m, d.dist 0 t := by
      symm
      refine Fintype.sum_equiv (Equiv.addLeft s) _ _ (fun t => ?_)
      simp [d, twoHopTransportMetric_dist, Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
    rw [ht]
    unfold twoHopMeanDistance
    change _ = rate * ((∑ t : TwoHopSite m, d.dist 0 t) / _)
    ring
  change (∑ s : TwoHopSite m, ∑ t : TwoHopSite m,
    twoHopUniformDemand m rate s t * d.dist s t) = _
  simp_rw [hs]
  simp [Fintype.card_prod, ZMod.card, pow_two]

/-- Uniform rate feasibility on the true two-hop C₈ service hull. -/
def TwoHopUniformFeasible (m : ℕ) [NeZero m] (rate : ℝ) : Prop :=
  ∃ c ∈ convexHull ℝ (collisionScheduleServices (twoHopStep m) 8),
    Nonempty (MultiCommodityFlow (directionLinks (twoHopStep m)) c (twoHopUniformDemand m rate))

private theorem twoHopStep_oneHop (m : ℕ) (d : Fin 4) :
    twoHopStep m (Fin.castLE (by omega : 4 ≤ 12) d) = manhattanStep m d := by
  fin_cases d <;> norm_num [twoHopStep, twoHopOffset, manhattanStep]

private theorem oneHopRoute_in_twoHop (s : TwoHopSite m) (steps : List (Fin 4)) :
    Nonempty (DirectedRoute (directionLinks (twoHopStep m)) s (compassRouteEnd m s steps)) := by
  induction steps generalizing s with
  | nil =>
    simpa [compassRouteEnd, compassRouteDisplacement] using
      (show Nonempty (DirectedRoute (directionLinks (twoHopStep m)) s s) from ⟨.nil s⟩)
  | cons d steps ih =>
    rw [show compassRouteEnd m s (d :: steps) = compassRouteEnd m (s + manhattanStep m d) steps by
      simp [compassRouteEnd, compassRouteDisplacement, add_assoc]]
    obtain ⟨p⟩ := ih (s + manhattanStep m d)
    have hl : (s, s + manhattanStep m d) ∈ directionLinks (twoHopStep m) :=
      (mem_directionLinks _ _).2 ⟨Fin.castLE (by omega) d, by rw [twoHopStep_oneHop]⟩
    exact ⟨.cons s (s + manhattanStep m d) hl p⟩

/-- Every directed pair in the two-hop network is connected by one-hop steps. -/
theorem twoHopLinks_connected (s t : TwoHopSite m) :
    Nonempty (DirectedRoute (directionLinks (twoHopStep m)) s t) := by
  let w : Fin 4 → ℝ := fun _ => 1
  have h := oneHopRoute_in_twoHop s (shortestCompassRoute m w s t)
  rwa [(shortestCompassRoute_attains m w s t).1] at h

/-- The feasible injection rates in the paper's simple-path model match those used in the converse. -/
theorem twoHopSimplePathFeasible_iff {rate : ℝ} (hrate : 0 ≤ rate) :
    SimplePathFeasible (directionLinks (twoHopStep m))
      (convexHull ℝ (collisionScheduleServices (twoHopStep m) 8))
      (twoHopUniformDemand m rate) ↔ TwoHopUniformFeasible m rate := by
  let R := convexHull ℝ (collisionScheduleServices (twoHopStep m) 8)
  have hfinite : (collisionScheduleServices (twoHopStep m) 8).Finite := Set.finite_range _
  have hne : R.Nonempty :=
    ⟨_, subset_convexHull ℝ _ ⟨(fun _ : TwoHopSite m => none), rfl⟩⟩
  have hnonneg : ∀ c ∈ R, ∀ l ∈ directionLinks (twoHopStep m), 0 ≤ c l := by
    intro c hc l _
    have hs : collisionScheduleServices (twoHopStep m) 8 ⊆ {x | 0 ≤ x l} := by
      rintro _ ⟨A, rfl⟩
      change 0 ≤ collisionLinkService (twoHopStep m) 8 A l
      unfold collisionLinkService
      split_ifs <;> norm_num
    exact convexHull_min hs (convex_halfSpace_ge (LinearMap.proj (R := ℝ) l).isLinear 0) hc
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hd (s t : TwoHopSite m) : 0 ≤ twoHopUniformDemand m rate s t := by
    unfold twoHopUniformDemand
    split_ifs
    · exact le_rfl
    · exact div_nonneg hrate (by nlinarith)
  exact simplePathFeasible_iff_multicommodityFlow _ R _ hd twoHopLinks_connected
    (convex_convexHull ℝ _) (hfinite.isCompact_convexHull ℝ) hne hnonneg

/-- Opposite direction in `Fin 12`, satisfying `twoHopOffset (twoHopOpp d) = -twoHopOffset d`. -/
def twoHopOpp : Fin 12 → Fin 12 :=
  ![1, 0, 3, 2, 5, 4, 7, 6, 11, 10, 9, 8]

private theorem twoHopOpp_involutive (d : Fin 12) : twoHopOpp (twoHopOpp d) = d := by
  fin_cases d <;> rfl

private theorem twoHopOffset_opp (d : Fin 12) :
    twoHopOffset (twoHopOpp d) = (-(twoHopOffset d).1, -(twoHopOffset d).2) := by
  fin_cases d <;> decide

private theorem twoHopStep_opp (m : ℕ) (d : Fin 12) :
    twoHopStep m (twoHopOpp d) = -twoHopStep m d := by
  have h := twoHopOffset_opp d
  apply Prod.ext
  · change ((twoHopOffset (twoHopOpp d)).1 : ZMod m) = -((twoHopOffset d).1 : ZMod m)
    rw [congrArg Prod.fst h]; simp
  · change ((twoHopOffset (twoHopOpp d)).2 : ZMod m) = -((twoHopOffset d).2 : ZMod m)
    rw [congrArg Prod.snd h]; simp

/-- Axial weight 5 and diagonal weight 1 for distance-two offsets, 0 for distance-one offsets. -/
def twoHopOffsetWeightNat (d : Fin 12) : ℕ :=
  if d.val < 4 then 0 else if d.val < 8 then 5 else 1

/-- Weight of the distance-two offset `twoHopOffset e - twoHopOffset d` in `ℤ²`
(0 if not at `ℓ₁`-distance 2). -/
def twoHopPairWeightNat (d e : Fin 12) : ℕ :=
  let dx := (twoHopOffset e).1 - (twoHopOffset d).1
  let dy := (twoHopOffset e).2 - (twoHopOffset d).2
  if dx.natAbs + dy.natAbs = 2 then
    if dx.natAbs = 1 then 1 else 5
  else 0

private theorem twoHopOffsetWeightNat_opp (d : Fin 12) :
    twoHopOffsetWeightNat (twoHopOpp d) = twoHopOffsetWeightNat d := by
  fin_cases d <;> decide

private theorem twoHopPairWeightNat_spec (d e : Fin 12) (h : twoHopPairWeightNat d e ≠ 0) :
    ∃ k : Fin 12, 4 ≤ k.val ∧
      (twoHopOffset e).1 - (twoHopOffset d).1 = (twoHopOffset k).1 ∧
      (twoHopOffset e).2 - (twoHopOffset d).2 = (twoHopOffset k).2 ∧
      twoHopPairWeightNat d e = twoHopOffsetWeightNat k := by
  revert h
  fin_cases d <;> fin_cases e <;> decide

/-- Local mask on the 12 radius-two neighbors: `0 = T` (sender), `1 = R` (receiver), `2 = I` (idle). -/
abbrev TwoHopMask := Fin 12 → Fin 3

/-- Restricted local denominator `D̃_u(v)` computed solely from the local mask of `v`
for a distance-two neighbor at offset `d`. -/
noncomputable def twoHopMaskDenom (mask : TwoHopMask) (d : Fin 12) : ℝ :=
  (twoHopOffsetWeightNat d : ℝ) +
    ∑ e : Fin 12, if mask e = 1 then (twoHopPairWeightNat d e : ℝ) else 0

/-- Local demand charge `W_dem(v)` computed solely from the local mask of `v`. -/
noncomputable def twoHopMaskDemand (mask : TwoHopMask) : ℝ :=
  ∑ d : Fin 12, if 4 ≤ d.val ∧ mask d = 0 then
    (twoHopOffsetWeightNat d : ℝ) / twoHopMaskDenom mask d else 0

/-- The 316 rational discharging parameters:
153 adjacent receiver-receiver (`wRR`), 100 distance-1 idle-receiver (`wIR1`),
45 distance-2 diagonal idle-receiver (`wIR2d`), and 18 distance-2 axial idle-receiver (`wIR2a`). -/
structure TwoHopDischargingParams where
  wRR : Fin 153 → ℚ
  wIR1 : Fin 100 → ℚ
  wIR2d : Fin 45 → ℚ
  wIR2a : Fin 18 → ℚ

private def countState (s : Fin 3) (xs : List (Fin 3)) : ℕ :=
  xs.countP (· == s)

private def trIdx (n t r : ℕ) : ℕ :=
  t * (2 * n + 3 - t) / 2 + r

private theorem trIdx_lt_2 {t r : ℕ} (h : t + r ≤ 2) : trIdx 2 t r < 6 := by
  have ht : t ≤ 2 := by omega
  unfold trIdx; interval_cases t <;> omega

private theorem trIdx_lt_3 {t r : ℕ} (h : t + r ≤ 3) : trIdx 3 t r < 10 := by
  have ht : t ≤ 3 := by omega
  unfold trIdx; interval_cases t <;> omega

private theorem trIdx_lt_4 {t r : ℕ} (h : t + r ≤ 4) : trIdx 4 t r < 15 := by
  have ht : t ≤ 4 := by omega
  unfold trIdx; interval_cases t <;> omega

private theorem countState_zero_add_one_le (xs : List (Fin 3)) :
    countState 0 xs + countState 1 xs ≤ xs.length := by
  induction xs with
  | nil => simp [countState]
  | cons x xs ih =>
    fin_cases x <;> simp [countState] at ih ⊢ <;> omega

private theorem countState_one_add_two_le (xs : List (Fin 3)) :
    countState 1 xs + countState 2 xs ≤ xs.length := by
  induction xs with
  | nil => simp [countState]
  | cons x xs ih =>
    fin_cases x <;> simp [countState] at ih ⊢ <;> omega

/-- 18-state local encoding of a 3-node side triple `(ax, s1, s2)` for `R → R` transfers. -/
def rrLocalState (ax s1 s2 : Fin 3) : Fin 18 :=
  ⟨ax.val * 6 + trIdx 2 (countState 1 [s1, s2]) (countState 2 [s1, s2]), by
    have h1 := ax.isLt
    have h2 : trIdx 2 (countState 1 [s1, s2]) (countState 2 [s1, s2]) < 6 :=
      trIdx_lt_2 (countState_one_add_two_le [s1, s2])
    omega⟩

private theorem rrLocalState_swap (ax s1 s2 : Fin 3) :
    rrLocalState ax s1 s2 = rrLocalState ax s2 s1 := by
  fin_cases ax <;> fin_cases s1 <;> fin_cases s2 <;> decide

/-- Lexicographic pair index for `0 ≤ a < b < 18` into `Fin 153`. -/
def rrPairIdx (a b : Fin 18) (hab : a.val < b.val) : Fin 153 :=
  ⟨a.val * (35 - a.val) / 2 + (b.val - a.val - 1), by
    have ha := a.isLt
    have hb := b.isLt
    interval_cases a.val <;> omega⟩

/-- Antisymmetric `R → R` transfer lookup from the 153-parameter table `wRR`. -/
def rrTransfer (wRR : Fin 153 → ℚ) (a b : Fin 18) : ℚ :=
  if h₁ : a.val < b.val then wRR (rrPairIdx a b h₁)
  else if h₂ : b.val < a.val then -wRR (rrPairIdx b a h₂)
  else 0

private theorem rrTransfer_antisymm (wRR : Fin 153 → ℚ) (a b : Fin 18) :
    rrTransfer wRR a b = -rrTransfer wRR b a := by
  unfold rrTransfer
  split_ifs with h₁ h₂ h₃ <;> first | omega | ring

private def d1Opp : Fin 4 → Fin 4 := ![1, 0, 3, 2]
private def d1MyAx : Fin 4 → Fin 12 := ![1, 0, 3, 2]
private def d1HisAx : Fin 4 → Fin 12 := ![4, 5, 6, 7]
private def d1MySide1 : Fin 4 → Fin 12 := ![2, 3, 1, 0]
private def d1MySide2 : Fin 4 → Fin 12 := ![3, 2, 0, 1]
private def d1HisSide1 : Fin 4 → Fin 12 := ![8, 11, 10, 9]
private def d1HisSide2 : Fin 4 → Fin 12 := ![9, 10, 8, 11]

private def d2AxOpp : Fin 4 → Fin 4 := ![1, 0, 3, 2]
private def d2AxMid : Fin 4 → Fin 12 := ![0, 1, 2, 3]
private def d2AxFlank1 : Fin 4 → Fin 12 := ![8, 11, 10, 9]
private def d2AxFlank2 : Fin 4 → Fin 12 := ![9, 10, 8, 11]

private def d2DgOpp : Fin 4 → Fin 4 := ![3, 2, 1, 0]
private def d2DgIn1 : Fin 4 → Fin 12 := ![0, 0, 1, 1]
private def d2DgIn2 : Fin 4 → Fin 12 := ![2, 3, 2, 3]
private def d2DgOut1 : Fin 4 → Fin 12 := ![4, 4, 5, 5]
private def d2DgOut2 : Fin 4 → Fin 12 := ![6, 7, 6, 7]
private def d2DgOut3 : Fin 4 → Fin 12 := ![10, 11, 8, 9]
private def d2DgOut4 : Fin 4 → Fin 12 := ![9, 8, 11, 10]

/-- Local 3-node state on `v`'s own triple for adjacent offset `j : Fin 4`. -/
def rrMyState (mask : TwoHopMask) (j : Fin 4) : Fin 18 :=
  rrLocalState (mask (d1MyAx j)) (mask (d1MySide1 j)) (mask (d1MySide2 j))

/-- Local 3-node state on the neighbor's triple for adjacent offset `j : Fin 4`. -/
def rrHisState (mask : TwoHopMask) (j : Fin 4) : Fin 18 :=
  rrLocalState (mask (d1HisAx j)) (mask (d1HisSide1 j)) (mask (d1HisSide2 j))

private def tr3Fin (a b c : Fin 3) : Fin 10 :=
  ⟨trIdx 3 (countState 0 [a, b, c]) (countState 1 [a, b, c]),
    trIdx_lt_3 (countState_zero_add_one_le [a, b, c])⟩

private def tr4Fin (a b c d : Fin 3) : Fin 15 :=
  ⟨trIdx 4 (countState 0 [a, b, c, d]) (countState 1 [a, b, c, d]),
    trIdx_lt_4 (countState_zero_add_one_le [a, b, c, d])⟩

private def tr2Fin (a b : Fin 3) : Fin 6 :=
  ⟨trIdx 2 (countState 0 [a, b]) (countState 1 [a, b]),
    trIdx_lt_2 (countState_zero_add_one_le [a, b])⟩

/-- Distance-1 `I → R` feature index (receiver view). -/
def ir1RxIdx (mask : TwoHopMask) (j : Fin 4) : Fin 100 :=
  let my3 := tr3Fin (mask (d1MyAx j)) (mask (d1MySide1 j)) (mask (d1MySide2 j))
  let his3 := tr3Fin (mask (d1HisAx j)) (mask (d1HisSide1 j)) (mask (d1HisSide2 j))
  ⟨my3.val * 10 + his3.val, by omega⟩

/-- Distance-1 `I → R` feature index (idle view). -/
def ir1IdIdx (mask : TwoHopMask) (j : Fin 4) : Fin 100 :=
  let my3 := tr3Fin (mask (d1MyAx j)) (mask (d1MySide1 j)) (mask (d1MySide2 j))
  let his3 := tr3Fin (mask (d1HisAx j)) (mask (d1HisSide1 j)) (mask (d1HisSide2 j))
  ⟨his3.val * 10 + my3.val, by omega⟩

/-- Distance-2 diagonal `I → R` feature index (symmetric between receiver and idle views). -/
def ir2dIdx (mask : TwoHopMask) (j : Fin 4) : Fin 45 :=
  let rIn := countState 1 [mask (d2DgIn1 j), mask (d2DgIn2 j)]
  let out4 := tr4Fin (mask (d2DgOut1 j)) (mask (d2DgOut2 j)) (mask (d2DgOut3 j)) (mask (d2DgOut4 j))
  ⟨rIn * 15 + out4.val, by
    have hr : rIn ≤ 2 := by
      have := countState_one_add_two_le [mask (d2DgIn1 j), mask (d2DgIn2 j)]
      simp at this; omega
    omega⟩

/-- Distance-2 axial `I → R` feature index (symmetric between receiver and idle views). -/
def ir2aIdx (mask : TwoHopMask) (j : Fin 4) : Fin 18 :=
  let mid := mask (d2AxMid j)
  let fl := tr2Fin (mask (d2AxFlank1 j)) (mask (d2AxFlank2 j))
  ⟨mid.val * 6 + fl.val, by omega⟩

/-- Receiver-view `I → R` transfer weight from idle neighbor at offset `j : Fin 12`. -/
def twoHopMaskIRRxAt (p : TwoHopDischargingParams) (mask : TwoHopMask) (j : Fin 12) : ℚ :=
  if h₁ : j.val < 4 then p.wIR1 (ir1RxIdx mask ⟨j.val, h₁⟩)
  else if h₂ : j.val < 8 then p.wIR2a (ir2aIdx mask ⟨j.val - 4, by omega⟩)
  else p.wIR2d (ir2dIdx mask ⟨j.val - 8, by omega⟩)

/-- Idle-view `I → R` transfer weight to receiver neighbor at offset `j : Fin 12`. -/
def twoHopMaskIRIdAt (p : TwoHopDischargingParams) (mask : TwoHopMask) (j : Fin 12) : ℚ :=
  if h₁ : j.val < 4 then p.wIR1 (ir1IdIdx mask ⟨j.val, h₁⟩)
  else if h₂ : j.val < 8 then p.wIR2a (ir2aIdx mask ⟨j.val - 4, by omega⟩)
  else p.wIR2d (ir2dIdx mask ⟨j.val - 8, by omega⟩)

/-- Total receiver-view net `R → R` transfer for a local mask. -/
noncomputable def twoHopMaskRR (p : TwoHopDischargingParams) (mask : TwoHopMask) : ℝ :=
  ∑ j : Fin 4, if mask (Fin.castLE (by omega) j) = 1 then
    (rrTransfer p.wRR (rrMyState mask j) (rrHisState mask j) : ℝ) else 0

/-- Total receiver-view `I → R` inflow for a local mask. -/
noncomputable def twoHopMaskIRRx (p : TwoHopDischargingParams) (mask : TwoHopMask) : ℝ :=
  ∑ j : Fin 12, if mask j = 2 then (twoHopMaskIRRxAt p mask j : ℝ) else 0

/-- Total idle-view `I → R` outflow for a local mask. -/
noncomputable def twoHopMaskIRId (p : TwoHopDischargingParams) (mask : TwoHopMask) : ℝ :=
  ∑ j : Fin 12, if mask j = 1 then (twoHopMaskIRIdAt p mask j : ℝ) else 0

/-- Finite mask-level discharging certificate for two-hop `C₈`:
every receiver mask with at least 4 non-transmitters (529,392 masks) and every
idle mask with at least 1 receiver neighbor (527,345 masks) satisfies the
local charge bound `α`. -/
structure TwoHopMaskCertificate (p : TwoHopDischargingParams) (α : ℝ) : Prop where
  receiver_mask_bound : ∀ mask : TwoHopMask,
    4 ≤ (Finset.univ.filter fun d : Fin 12 => mask d ≠ 0).card →
    twoHopMaskDemand mask - twoHopMaskIRRx p mask - twoHopMaskRR p mask ≤ α
  idle_mask_bound : ∀ mask : TwoHopMask,
    (∃ d : Fin 12, mask d = 1) →
    twoHopMaskIRId p mask ≤ α

private noncomputable def twoHopSiteState (A : TwoHopSlot m) (u : TwoHopSite m) : Fin 3 := by
  classical
  exact if u ∈ twoHopSenders A then 0 else if u ∈ twoHopReceivers A then 1 else 2

private noncomputable def twoHopLocalMask (A : TwoHopSlot m) (v : TwoHopSite m) : TwoHopMask :=
  fun d => twoHopSiteState A (v + twoHopStep m d)

private theorem twoHopSiteState_eq_zero (A : TwoHopSlot m) (u : TwoHopSite m) :
    twoHopSiteState A u = 0 ↔ u ∈ twoHopSenders A := by
  classical
  unfold twoHopSiteState
  split_ifs with h₁ h₂ <;> simp [h₁]

private theorem twoHopSiteState_eq_one (A : TwoHopSlot m)
    (hA : ActiveCollisionSlot (twoHopStep m) 8 A) (u : TwoHopSite m) :
    twoHopSiteState A u = 1 ↔ u ∈ twoHopReceivers A := by
  classical
  have hdisj : ¬(u ∈ twoHopSenders A ∧ u ∈ twoHopReceivers A) := by
    rintro ⟨hs, hr⟩
    have hv' := (Finset.mem_filter.mp hs).2
    obtain ⟨w, d, hd, rfl⟩ := (Finset.mem_filter.mp hr).2
    rw [(hA w d hd).1] at hv'
    simp at hv'
  unfold twoHopSiteState
  split_ifs with h₁ h₂
  · exact ⟨fun h => (by cases h), fun hr => False.elim (hdisj ⟨h₁, hr⟩)⟩
  · exact ⟨fun _ => h₂, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun hr => False.elim (h₂ hr)⟩

private theorem twoHopSiteState_eq_two (A : TwoHopSlot m) (u : TwoHopSite m) :
    twoHopSiteState A u = 2 ↔ u ∈ twoHopIdle A := by
  classical
  unfold twoHopSiteState twoHopIdle
  split_ifs with h₁ h₂
  · simp [h₁]
  · simp [h₁, h₂]
  · simp [h₁, h₂]

private theorem twoHopStep_shift (m : ℕ) (v : TwoHopSite m) (j k k' : Fin 12)
    (h : (twoHopOffset k).1 - (twoHopOffset j).1 = (twoHopOffset k').1 ∧
         (twoHopOffset k).2 - (twoHopOffset j).2 = (twoHopOffset k').2) :
    v + twoHopStep m k = (v + twoHopStep m j) + twoHopStep m k' := by
  apply Prod.ext
  · have h1 := congrArg (fun z : ℤ => (z : ZMod m)) h.1
    simp only [Int.cast_sub] at h1
    change v.1 + ((twoHopOffset k).1 : ZMod m) =
      (v.1 + ((twoHopOffset j).1 : ZMod m)) + ((twoHopOffset k').1 : ZMod m)
    rw [← h1]; ring
  · have h2 := congrArg (fun z : ℤ => (z : ZMod m)) h.2
    simp only [Int.cast_sub] at h2
    change v.2 + ((twoHopOffset k).2 : ZMod m) =
      (v.2 + ((twoHopOffset j).2 : ZMod m)) + ((twoHopOffset k').2 : ZMod m)
    rw [← h2]; ring

private theorem twoHopLocalMask_shift (A : TwoHopSlot m) (v : TwoHopSite m) (j k k' : Fin 12)
    (h : (twoHopOffset k).1 - (twoHopOffset j).1 = (twoHopOffset k').1 ∧
         (twoHopOffset k).2 - (twoHopOffset j).2 = (twoHopOffset k').2) :
    twoHopLocalMask A v k = twoHopLocalMask A (v + twoHopStep m j) k' := by
  unfold twoHopLocalMask
  rw [twoHopStep_shift m v j k k' h]

private theorem d1_shift_identities (j : Fin 4) :
    let jc : Fin 12 := Fin.castLE (by omega) j
    let jo := d1Opp j
    ((twoHopOffset (d1MyAx j)).1 - (twoHopOffset jc).1 = (twoHopOffset (d1HisAx jo)).1 ∧
     (twoHopOffset (d1MyAx j)).2 - (twoHopOffset jc).2 = (twoHopOffset (d1HisAx jo)).2) ∧
    ((twoHopOffset (d1HisAx j)).1 - (twoHopOffset jc).1 = (twoHopOffset (d1MyAx jo)).1 ∧
     (twoHopOffset (d1HisAx j)).2 - (twoHopOffset jc).2 = (twoHopOffset (d1MyAx jo)).2) ∧
    ((twoHopOffset (d1MySide1 j)).1 - (twoHopOffset jc).1 = (twoHopOffset (d1HisSide2 jo)).1 ∧
     (twoHopOffset (d1MySide1 j)).2 - (twoHopOffset jc).2 = (twoHopOffset (d1HisSide2 jo)).2) ∧
    ((twoHopOffset (d1MySide2 j)).1 - (twoHopOffset jc).1 = (twoHopOffset (d1HisSide1 jo)).1 ∧
     (twoHopOffset (d1MySide2 j)).2 - (twoHopOffset jc).2 = (twoHopOffset (d1HisSide1 jo)).2) ∧
    ((twoHopOffset (d1HisSide1 j)).1 - (twoHopOffset jc).1 = (twoHopOffset (d1MySide2 jo)).1 ∧
     (twoHopOffset (d1HisSide1 j)).2 - (twoHopOffset jc).2 = (twoHopOffset (d1MySide2 jo)).2) ∧
    ((twoHopOffset (d1HisSide2 j)).1 - (twoHopOffset jc).1 = (twoHopOffset (d1MySide1 jo)).1 ∧
     (twoHopOffset (d1HisSide2 j)).2 - (twoHopOffset jc).2 = (twoHopOffset (d1MySide1 jo)).2) := by
  fin_cases j <;> decide

private theorem d2Ax_shift_identities (j : Fin 4) :
    let jc : Fin 12 := ⟨j.val + 4, by omega⟩
    let jo := d2AxOpp j
    ((twoHopOffset (d2AxMid j)).1 - (twoHopOffset jc).1 = (twoHopOffset (d2AxMid jo)).1 ∧
     (twoHopOffset (d2AxMid j)).2 - (twoHopOffset jc).2 = (twoHopOffset (d2AxMid jo)).2) ∧
    ((twoHopOffset (d2AxFlank1 j)).1 - (twoHopOffset jc).1 = (twoHopOffset (d2AxFlank2 jo)).1 ∧
     (twoHopOffset (d2AxFlank1 j)).2 - (twoHopOffset jc).2 = (twoHopOffset (d2AxFlank2 jo)).2) ∧
    ((twoHopOffset (d2AxFlank2 j)).1 - (twoHopOffset jc).1 = (twoHopOffset (d2AxFlank1 jo)).1 ∧
     (twoHopOffset (d2AxFlank2 j)).2 - (twoHopOffset jc).2 = (twoHopOffset (d2AxFlank1 jo)).2) := by
  fin_cases j <;> decide

private theorem d1Opp_castLE (j : Fin 4) :
    (Fin.castLE (by omega) (d1Opp j) : Fin 12) = twoHopOpp (Fin.castLE (by omega) j) := by
  fin_cases j <;> decide

private theorem d2Dg_shift_identities (j : Fin 4) :
    let jc : Fin 12 := ⟨j.val + 8, by omega⟩
    let jo := d2DgOpp j
    ((twoHopOffset (d2DgIn1 j)).1 - (twoHopOffset jc).1 = (twoHopOffset (d2DgIn2 jo)).1 ∧
     (twoHopOffset (d2DgIn1 j)).2 - (twoHopOffset jc).2 = (twoHopOffset (d2DgIn2 jo)).2) ∧
    ((twoHopOffset (d2DgIn2 j)).1 - (twoHopOffset jc).1 = (twoHopOffset (d2DgIn1 jo)).1 ∧
     (twoHopOffset (d2DgIn2 j)).2 - (twoHopOffset jc).2 = (twoHopOffset (d2DgIn1 jo)).2) ∧
    ((twoHopOffset (d2DgOut1 j)).1 - (twoHopOffset jc).1 = (twoHopOffset (d2DgOut3 jo)).1 ∧
     (twoHopOffset (d2DgOut1 j)).2 - (twoHopOffset jc).2 = (twoHopOffset (d2DgOut3 jo)).2) ∧
    ((twoHopOffset (d2DgOut2 j)).1 - (twoHopOffset jc).1 = (twoHopOffset (d2DgOut4 jo)).1 ∧
     (twoHopOffset (d2DgOut2 j)).2 - (twoHopOffset jc).2 = (twoHopOffset (d2DgOut4 jo)).2) ∧
    ((twoHopOffset (d2DgOut3 j)).1 - (twoHopOffset jc).1 = (twoHopOffset (d2DgOut1 jo)).1 ∧
     (twoHopOffset (d2DgOut3 j)).2 - (twoHopOffset jc).2 = (twoHopOffset (d2DgOut1 jo)).2) ∧
    ((twoHopOffset (d2DgOut4 j)).1 - (twoHopOffset jc).1 = (twoHopOffset (d2DgOut2 jo)).1 ∧
     (twoHopOffset (d2DgOut4 j)).2 - (twoHopOffset jc).2 = (twoHopOffset (d2DgOut2 jo)).2) := by
  fin_cases j <;> decide

private theorem tr3Fin_swap (a b c : Fin 3) : tr3Fin a b c = tr3Fin a c b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem tr2Fin_swap (a b : Fin 3) : tr2Fin a b = tr2Fin b a := by
  fin_cases a <;> fin_cases b <;> decide

private theorem countState_pair_swap (a b : Fin 3) :
    countState 1 [a, b] = countState 1 [b, a] := by
  fin_cases a <;> fin_cases b <;> decide

private theorem tr4Fin_perm (a b c d : Fin 3) : tr4Fin a b c d = tr4Fin c d a b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private theorem twoHopOpp_lt4 (j : Fin 12) : (twoHopOpp j).val < 4 ↔ j.val < 4 := by
  fin_cases j <;> decide

private theorem twoHopOpp_lt8 (j : Fin 12) : (twoHopOpp j).val < 8 ↔ j.val < 8 := by
  fin_cases j <;> decide

private theorem twoHopOpp_d1_eq (j : Fin 12) (h : j.val < 4) :
    (⟨(twoHopOpp j).val, (twoHopOpp_lt4 j).mpr h⟩ : Fin 4) = d1Opp ⟨j.val, h⟩ := by
  revert h; fin_cases j <;> decide

private theorem twoHopOpp_d2Ax_eq (j : Fin 12) (h₁ : ¬j.val < 4) (h₂ : j.val < 8) :
    (⟨(twoHopOpp j).val - 4, by have := (twoHopOpp_lt8 j).mpr h₂; omega⟩ : Fin 4) =
      d2AxOpp ⟨j.val - 4, by omega⟩ := by
  revert h₁ h₂; fin_cases j <;> decide

private theorem twoHopOpp_d2Dg_eq (j : Fin 12) (h₂ : ¬j.val < 8) :
    (⟨(twoHopOpp j).val - 8, by omega⟩ : Fin 4) = d2DgOpp ⟨j.val - 8, by omega⟩ := by
  revert h₂; fin_cases j <;> decide

private theorem rrStates_shift (A : TwoHopSlot m) (v : TwoHopSite m) (j : Fin 4) :
    let w := v + twoHopStep m (Fin.castLE (by omega) j)
    rrMyState (twoHopLocalMask A v) j = rrHisState (twoHopLocalMask A w) (d1Opp j) ∧
    rrHisState (twoHopLocalMask A v) j = rrMyState (twoHopLocalMask A w) (d1Opp j) := by
  have hs := d1_shift_identities j
  constructor
  · unfold rrMyState rrHisState
    rw [twoHopLocalMask_shift A v _ _ _ hs.1,
        twoHopLocalMask_shift A v _ _ _ hs.2.2.1,
        twoHopLocalMask_shift A v _ _ _ hs.2.2.2.1,
        rrLocalState_swap]
  · unfold rrMyState rrHisState
    rw [twoHopLocalMask_shift A v _ _ _ hs.2.1,
        twoHopLocalMask_shift A v _ _ _ hs.2.2.2.2.1,
        twoHopLocalMask_shift A v _ _ _ hs.2.2.2.2.2,
        rrLocalState_swap]

set_option maxHeartbeats 800000 in
private theorem twoHopMaskIR_shift (p : TwoHopDischargingParams) (A : TwoHopSlot m)
    (v : TwoHopSite m) (j : Fin 12) :
    twoHopMaskIRRxAt p (twoHopLocalMask A v) j =
      twoHopMaskIRIdAt p (twoHopLocalMask A (v + twoHopStep m j)) (twoHopOpp j) := by
  unfold twoHopMaskIRRxAt twoHopMaskIRIdAt
  by_cases h₁ : j.val < 4
  · have h₁' : (twoHopOpp j).val < 4 := (twoHopOpp_lt4 j).mpr h₁
    simp only [h₁, h₁', dite_true, twoHopOpp_d1_eq j h₁]
    apply congrArg p.wIR1
    have hs := d1_shift_identities ⟨j.val, h₁⟩
    have hjc : (Fin.castLE (by omega) ⟨j.val, h₁⟩ : Fin 12) = j := Fin.ext rfl
    dsimp only at hs
    rw [hjc] at hs
    apply Fin.ext
    unfold ir1RxIdx ir1IdIdx
    dsimp only
    rw [twoHopLocalMask_shift A v j _ _ hs.1,
      twoHopLocalMask_shift A v j _ _ hs.2.1,
      twoHopLocalMask_shift A v j _ _ hs.2.2.1,
      twoHopLocalMask_shift A v j _ _ hs.2.2.2.1,
      twoHopLocalMask_shift A v j _ _ hs.2.2.2.2.1,
      twoHopLocalMask_shift A v j _ _ hs.2.2.2.2.2,
      tr3Fin_swap _ _ _, tr3Fin_swap (twoHopLocalMask A _ (d1MyAx _))]
  · by_cases h₂ : j.val < 8
    · have h₁' : ¬(twoHopOpp j).val < 4 := mt (twoHopOpp_lt4 j).mp h₁
      have h₂' : (twoHopOpp j).val < 8 := (twoHopOpp_lt8 j).mpr h₂
      simp only [h₁, h₂, h₁', h₂', dite_false, dite_true, twoHopOpp_d2Ax_eq j h₁ h₂]
      apply congrArg p.wIR2a
      have hs := d2Ax_shift_identities ⟨j.val - 4, by omega⟩
      have hjc : (⟨(⟨j.val - 4, by omega⟩ : Fin 4).val + 4, by omega⟩ : Fin 12) = j := by
        apply Fin.ext; simp; omega
      dsimp only at hs
      rw [hjc] at hs
      apply Fin.ext
      unfold ir2aIdx
      dsimp only
      rw [twoHopLocalMask_shift A v j _ _ hs.1,
        twoHopLocalMask_shift A v j _ _ hs.2.1,
        twoHopLocalMask_shift A v j _ _ hs.2.2,
        tr2Fin_swap]
    · have h₁' : ¬(twoHopOpp j).val < 4 := mt (twoHopOpp_lt4 j).mp h₁
      have h₂' : ¬(twoHopOpp j).val < 8 := mt (twoHopOpp_lt8 j).mp h₂
      simp only [h₁, h₂, h₁', h₂', dite_false, twoHopOpp_d2Dg_eq j h₂]
      apply congrArg p.wIR2d
      have hs := d2Dg_shift_identities ⟨j.val - 8, by omega⟩
      have hjc : (⟨(⟨j.val - 8, by omega⟩ : Fin 4).val + 8, by omega⟩ : Fin 12) = j := by
        apply Fin.ext; simp; omega
      dsimp only at hs
      rw [hjc] at hs
      apply Fin.ext
      unfold ir2dIdx
      dsimp only
      rw [twoHopLocalMask_shift A v j _ _ hs.1,
        twoHopLocalMask_shift A v j _ _ hs.2.1,
        twoHopLocalMask_shift A v j _ _ hs.2.2.1,
        twoHopLocalMask_shift A v j _ _ hs.2.2.2.1,
        twoHopLocalMask_shift A v j _ _ hs.2.2.2.2.1,
        twoHopLocalMask_shift A v j _ _ hs.2.2.2.2.2,
        countState_pair_swap, tr4Fin_perm]

omit [NeZero m] in
private theorem twoHopChargeWeight_step (hm : 5 ≤ m) (u : TwoHopSite m) (d : Fin 12) :
    twoHopChargeWeight m u (u + twoHopStep m d) = (twoHopOffsetWeightNat d : ℝ) := by
  unfold twoHopChargeWeight
  rw [Finset.sum_eq_single d]
  · simp only [twoHopOffsetWeightNat]
    by_cases h4 : d.val < 4
    · have h4' : ¬4 ≤ d.val := by omega
      simp [h4, h4']
    · have h4' : 4 ≤ d.val := by omega
      by_cases h8 : d.val < 8
      · have h8' : ¬8 ≤ d.val := by omega
        simp [h4, h4', h8, h8']
      · have h8' : 8 ≤ d.val := by omega
        simp [h4, h4', h8, h8']
  · intro i _ hid
    have hne : u + twoHopStep m d ≠ u + twoHopStep m i := fun heq =>
      hid (twoHopStep_injective m hm (add_left_cancel heq)).symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ d) h

private theorem twoHopChargeWeight_eq_zero_of_not_step {u v : TwoHopSite m}
    (h : ¬∃ d : Fin 12, 4 ≤ d.val ∧ u = v + twoHopStep m d) :
    twoHopChargeWeight m u v = 0 := by
  unfold twoHopChargeWeight
  apply Finset.sum_eq_zero
  intro d _
  by_cases hd : 4 ≤ d.val ∧ v = u + twoHopStep m d
  · exfalso
    apply h
    refine ⟨twoHopOpp d, ?_, ?_⟩
    · have := mt (twoHopOpp_lt4 d).mp (show ¬d.val < 4 by omega); omega
    · rw [twoHopStep_opp, hd.2]; abel
  · simp [hd]

/-- Restrict a charge supported on a translated neighborhood to its directions. -/
private theorem sum_local {ι : Type} [Fintype ι] (g : ι → TwoHopSite m)
    (hg : Function.Injective g) (S : Finset (TwoHopSite m)) (f : TwoHopSite m → ℝ)
    (hzero : ∀ u, (¬ ∃ j, u = g j) → f u = 0) :
    ∑ u ∈ S, f u = ∑ j, if g j ∈ S then f (g j) else 0 := by
  rw [← Finset.sum_ite_mem_eq S f]
  calc
    _ = ∑ u ∈ Finset.univ.image g, if u ∈ S then f u else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro u _ hu
      have hn : ¬∃ j, u = g j := by
        rintro ⟨j, rfl⟩
        exact hu (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      simp [hzero u hn]
    _ = _ := Finset.sum_image hg.injOn

private theorem step_inj (hm : 5 ≤ m) (v : TwoHopSite m) :
    Function.Injective (fun d => v + twoHopStep m d) :=
  fun _ _ h => twoHopStep_injective m hm (add_left_cancel h)

private theorem weight_reverse (hm : 5 ≤ m) (v : TwoHopSite m) (d : Fin 12) :
    twoHopChargeWeight m (v + twoHopStep m d) v = (twoHopOffsetWeightNat d : ℝ) := by
  have h := twoHopChargeWeight_step hm (v + twoHopStep m d) (twoHopOpp d)
  rw [twoHopStep_opp, add_neg_cancel_right, twoHopOffsetWeightNat_opp] at h
  exact h

set_option maxHeartbeats 1200000 in
/-- Deterministic integer-offset lift: any finite mask-level certificate yields a
`TwoHopLocalChargeCertificate A α` for every active two-hop `C₈` slot `A` on every
torus `ℤ_m²` with `m ≥ 5`. -/
theorem twoHopLocalChargeCertificate_of_maskCheck (hm : 5 ≤ m)
    {p : TwoHopDischargingParams} {α : ℝ} (hα : 0 ≤ α)
    (hcert : TwoHopMaskCertificate p α)
    (A : TwoHopSlot m) (hA : ActiveCollisionSlot (twoHopStep m) 8 A) :
    Nonempty (TwoHopLocalChargeCertificate A α) := by
  classical
  let localDenom : TwoHopSite m → TwoHopSite m → ℝ := fun u v =>
    if h : ∃ d : Fin 12, u = v + twoHopStep m d then
      twoHopMaskDenom (twoHopLocalMask A v) h.choose
    else 1
  let rxTransfer : TwoHopSite m → TwoHopSite m → ℝ := fun u v =>
    if h : ∃ j : Fin 4, u = v + twoHopStep m (Fin.castLE (by omega) j) then
      (rrTransfer p.wRR (rrMyState (twoHopLocalMask A v) h.choose)
        (rrHisState (twoHopLocalMask A v) h.choose) : ℝ)
    else 0
  let idTransfer : TwoHopSite m → TwoHopSite m → ℝ := fun w v =>
    if h : ∃ j : Fin 12, w = v + twoHopStep m j then
      (twoHopMaskIRRxAt p (twoHopLocalMask A v) h.choose : ℝ)
    else 0
  have hlocalDenom_at (v : TwoHopSite m) (d : Fin 12) :
      localDenom (v + twoHopStep m d) v = twoHopMaskDenom (twoHopLocalMask A v) d := by
    have hex : ∃ e : Fin 12, v + twoHopStep m d = v + twoHopStep m e := ⟨d, rfl⟩
    simp only [localDenom, hex, dite_true]
    have hch : hex.choose = d := (twoHopStep_injective m hm (add_left_cancel hex.choose_spec)).symm
    rw [hch]
  have hrxTransfer_at (v : TwoHopSite m) (j : Fin 4) :
      rxTransfer (v + twoHopStep m (Fin.castLE (by omega) j)) v =
        (rrTransfer p.wRR (rrMyState (twoHopLocalMask A v) j)
          (rrHisState (twoHopLocalMask A v) j) : ℝ) := by
    have hex : ∃ i : Fin 4,
        v + twoHopStep m (Fin.castLE (by omega) j) = v + twoHopStep m (Fin.castLE (by omega) i) :=
      ⟨j, rfl⟩
    simp only [rxTransfer, hex, dite_true]
    have hch : hex.choose = j := by
      have h1 := twoHopStep_injective m hm (add_left_cancel hex.choose_spec)
      exact Fin.ext (congrArg Fin.val h1).symm
    rw [hch]
  have hidTransfer_at (v : TwoHopSite m) (j : Fin 12) :
      idTransfer (v + twoHopStep m j) v = (twoHopMaskIRRxAt p (twoHopLocalMask A v) j : ℝ) := by
    have hex : ∃ i : Fin 12, v + twoHopStep m j = v + twoHopStep m i := ⟨j, rfl⟩
    simp only [idTransfer, hex, dite_true]
    have hch : hex.choose = j := (twoHopStep_injective m hm (add_left_cancel hex.choose_spec)).symm
    rw [hch]
  refine ⟨⟨localDenom, ?_, rxTransfer, ?_, idTransfer, ?_, ?_⟩⟩
  · -- denominator_comparison
    intro u _ v hv hweight
    have hex : ∃ d : Fin 12, 4 ≤ d.val ∧ u = v + twoHopStep m d := by
      by_contra hno
      linarith [twoHopChargeWeight_eq_zero_of_not_step hno]
    obtain ⟨d, hd4, rfl⟩ := hex
    rw [hlocalDenom_at]
    let E := Finset.univ.filter fun e : Fin 12 =>
      twoHopLocalMask A v e = 1 ∧ twoHopPairWeightNat d e ≠ 0
    let S := insert v (E.image fun e => v + twoHopStep m e)
    have hS : S ⊆ twoHopReceivers A := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hv
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw'
        exact (twoHopSiteState_eq_one A hA _).mp (Finset.mem_filter.mp he).2.1
    have hv_not_mem : v ∉ E.image (fun e => v + twoHopStep m e) := by
      intro hmem
      obtain ⟨e, _, heq⟩ := Finset.mem_image.mp hmem
      exact twoHopStep_ne_zero m hm e (add_left_cancel (heq.trans (add_zero v).symm))
    have hsum_eq : (∑ w ∈ S, twoHopChargeWeight m (v + twoHopStep m d) w) =
        twoHopMaskDenom (twoHopLocalMask A v) d := by
      rw [Finset.sum_insert hv_not_mem, Finset.sum_image (fun a _ b _ h =>
        twoHopStep_injective m hm (add_left_cancel h))]
      rw [weight_reverse hm]
      unfold twoHopMaskDenom
      congr 1
      have hterm (e : Fin 12) (he : e ∈ E) :
          twoHopChargeWeight m (v + twoHopStep m d) (v + twoHopStep m e) =
            (twoHopPairWeightNat d e : ℝ) := by
        obtain ⟨k, _, hk1, hk2, hwk⟩ := twoHopPairWeightNat_spec d e (Finset.mem_filter.mp he).2.2
        rw [twoHopStep_shift m v d e k ⟨hk1, hk2⟩, twoHopChargeWeight_step hm, ← hwk]
      rw [Finset.sum_congr rfl hterm]
      calc
        ∑ e ∈ E, (twoHopPairWeightNat d e : ℝ)
            = ∑ e : Fin 12, if twoHopLocalMask A v e = 1 ∧ twoHopPairWeightNat d e ≠ 0 then
                (twoHopPairWeightNat d e : ℝ) else 0 := by
          simp [E, Finset.sum_filter]
        _ = ∑ e : Fin 12, if twoHopLocalMask A v e = 1 then
              (twoHopPairWeightNat d e : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases h1 : twoHopLocalMask A v e = 1 <;> by_cases h2 : twoHopPairWeightNat d e = 0 <;>
            simp [h1, h2]
    rw [← hsum_eq]
    exact twoHopLocalDenominator_comparison A (v + twoHopStep m d) hS (Finset.mem_insert_self _ _) hweight
  · -- receiver_antisymm
    intro u _ v _
    by_cases h : ∃ j : Fin 4, u = v + twoHopStep m (Fin.castLE (by omega) j)
    · obtain ⟨j, rfl⟩ := h
      have hstep_opp : twoHopStep m (Fin.castLE (by omega) (d1Opp j)) =
          -twoHopStep m (Fin.castLE (by omega) j) := by
        rw [d1Opp_castLE j, twoHopStep_opp]
      have hv_eq : v = (v + twoHopStep m (Fin.castLE (by omega) j)) +
          twoHopStep m (Fin.castLE (by omega) (d1Opp j)) := by
        rw [hstep_opp]; abel
      have h1 := hrxTransfer_at (v + twoHopStep m (Fin.castLE (by omega) j)) (d1Opp j)
      rw [← hv_eq] at h1
      rw [hrxTransfer_at v j, h1]
      have hsh := rrStates_shift A v j
      rw [← hsh.1, ← hsh.2, ← Rat.cast_neg, ← rrTransfer_antisymm]
    · have h' : ¬∃ j : Fin 4, v = u + twoHopStep m (Fin.castLE (by omega) j) := by
        rintro ⟨j, rfl⟩
        apply h
        refine ⟨d1Opp j, ?_⟩
        rw [d1Opp_castLE j, twoHopStep_opp]; abel
      simp [rxTransfer, h, h']
  · -- receiver_bound
    intro v hv
    have hdem : twoHopLocalDemand A localDenom v = twoHopMaskDemand (twoHopLocalMask A v) := by
      unfold twoHopLocalDemand twoHopMaskDemand
      rw [sum_local _ (step_inj hm v) (twoHopSenders A) (fun u => twoHopChargeWeight m u v / localDenom u v) (by
        intro u hu
        have hn : ¬∃ d : Fin 12, 4 ≤ d.val ∧ u = v + twoHopStep m d :=
          fun ⟨d, _, hd⟩ => hu ⟨d, hd⟩
        simp only [twoHopChargeWeight_eq_zero_of_not_step hn, zero_div])]
      apply Finset.sum_congr rfl
      intro d _
      simp only [weight_reverse hm, hlocalDenom_at, ← twoHopSiteState_eq_zero]
      by_cases h4 : 4 ≤ d.val
      · simp [twoHopLocalMask, h4]
      · have hlt : d.val < 4 := by omega
        simp [h4, twoHopOffsetWeightNat, hlt]
    have hid : (∑ w ∈ twoHopIdle A, idTransfer w v) =
        twoHopMaskIRRx p (twoHopLocalMask A v) := by
      rw [sum_local _ (step_inj hm v) (twoHopIdle A) (fun w => idTransfer w v) (by
        intro w hw
        simp [idTransfer, hw])]
      unfold twoHopMaskIRRx
      simp only [← twoHopSiteState_eq_two, hidTransfer_at, twoHopLocalMask]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hstate : twoHopSiteState A (v + twoHopStep m j) = 2 <;>
        simp only [hstate, if_true, if_false]
    have hrx : (∑ u ∈ twoHopReceivers A, rxTransfer u v) =
        twoHopMaskRR p (twoHopLocalMask A v) := by
      have hinj : Function.Injective (fun j : Fin 4 =>
          v + twoHopStep m (Fin.castLE (by omega) j)) :=
        fun _ _ h => Fin.ext (congrArg (@Fin.val 12) (step_inj hm v h))
      rw [sum_local _ hinj (twoHopReceivers A) (fun u => rxTransfer u v) (by
        intro u hu
        simp [rxTransfer, hu])]
      unfold twoHopMaskRR
      simp only [← twoHopSiteState_eq_one A hA, hrxTransfer_at, twoHopLocalMask]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hstate : twoHopSiteState A (v + twoHopStep m (Fin.castLE (by omega) j)) = 1 <;>
        simp only [hstate, if_true, if_false]
    have hsilent : 4 ≤ (Finset.univ.filter fun d : Fin 12 => twoHopLocalMask A v d ≠ 0).card := by
      have himg : (Finset.univ.filter fun d : Fin 12 => twoHopLocalMask A v d ≠ 0).image
          (fun d => v + twoHopStep m d) = twoHopNeighbors v \ twoHopSenders A := by
        ext u
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, twoHopNeighbors]
        constructor
        · rintro ⟨d, hd, rfl⟩
          refine ⟨⟨twoHopOpp d, ?_⟩, fun hs => hd ((twoHopSiteState_eq_zero A _).mpr hs)⟩
          rw [twoHopStep_opp]; abel
        · rintro ⟨⟨d, rfl⟩, hu⟩
          refine ⟨twoHopOpp d, ?_, ?_⟩
          · intro h0
            apply hu
            have h1 := (twoHopSiteState_eq_zero A _).mp h0
            rw [twoHopStep_opp] at h1
            simpa [sub_eq_add_neg] using h1
          · rw [twoHopStep_opp]; abel
      have hcard := Finset.card_image_of_injective
        (Finset.univ.filter fun d : Fin 12 => twoHopLocalMask A v d ≠ 0)
        (step_inj hm v)
      rw [himg] at hcard
      rw [← hcard]
      exact twoHopReceiver_four_silent hm A hA hv
    rw [hdem, hid, hrx]
    exact hcert.receiver_mask_bound (twoHopLocalMask A v) hsilent
  · -- idle_bound
    intro w _
    have hid_sum : (∑ v ∈ twoHopReceivers A, idTransfer w v) =
        twoHopMaskIRId p (twoHopLocalMask A w) := by
      unfold twoHopMaskIRId
      rw [sum_local _ (step_inj hm w) (twoHopReceivers A) (idTransfer w) (by
        intro v hv
        have hn : ¬∃ j : Fin 12, w = v + twoHopStep m j := by
          rintro ⟨j, rfl⟩
          apply hv
          refine ⟨twoHopOpp j, ?_⟩
          rw [twoHopStep_opp]; abel
        simp [idTransfer, hn])]
      apply Finset.sum_congr rfl
      intro j _
      have hw_eq : w = (w + twoHopStep m j) + twoHopStep m (twoHopOpp j) := by
        rw [twoHopStep_opp]; abel
      have h2 := hidTransfer_at (w + twoHopStep m j) (twoHopOpp j)
      rw [← hw_eq, twoHopMaskIR_shift p A (w + twoHopStep m j) (twoHopOpp j),
        ← hw_eq, twoHopOpp_involutive] at h2
      simp only [h2, ← twoHopSiteState_eq_one A hA, twoHopLocalMask]
      by_cases hstate : twoHopSiteState A (w + twoHopStep m j) = 1 <;>
        simp only [hstate, if_true, if_false]
    rw [hid_sum]
    by_cases hne : ∃ d : Fin 12, twoHopLocalMask A w d = 1
    · exact hcert.idle_mask_bound (twoHopLocalMask A w) hne
    · push Not at hne
      have hzero : twoHopMaskIRId p (twoHopLocalMask A w) = 0 := by
        unfold twoHopMaskIRId
        exact Finset.sum_eq_zero fun j _ => by simp [hne j]
      rw [hzero]
      exact hα

/-- The complete schedule inequality of Theorem 6, including the strict
decimal comparisons. Only the finite rational mask check remains external. -/
theorem twoHopSchedule_bound (hm : 5 ≤ m)
    (hcert : ∃ p : TwoHopDischargingParams, TwoHopMaskCertificate p ((161591 : ℝ) / 40040))
    (A : TwoHopSlot m) :
    quasimetricService (directionLinks (twoHopStep m)) (twoHopTransportMetric m)
        (collisionLinkService (twoHopStep m) 8 A) / (m : ℝ) ^ 2 ≤ 323182 / 201631 ∧
    (323182 : ℝ) / 201631 < 1602839 / 1000000 ∧
    (1602839 : ℝ) / 1000000 < 848 / 529 ∧
    (848 : ℝ) / 529 < 1603025 / 1000000 := by
  obtain ⟨p, hp⟩ := hcert
  have hA := pruneCollisionSlot_active (twoHopStep m) 8 A
  obtain ⟨C⟩ := twoHopLocalChargeCertificate_of_maskCheck hm (by norm_num) hp _ hA
  rw [← pruneCollisionSlot_service (twoHopStep m) 8 A, twoHopSlotTransport_eq_service hm _ hA]
  exact ⟨twoHopCertified_slot_density _ hA C, twoHopCertified_constants.2.2⟩

/-- General converse: any uniform per-slot transport density bound `B` limits every feasible rate. -/
theorem twoHopUniform_rate_le_of_slot_bound (hm : 5 ≤ m) {B : ℝ}
    (hslot : ∀ A : TwoHopSlot m, ActiveCollisionSlot (twoHopStep m) 8 A →
      twoHopSlotTransport A / (m : ℝ) ^ 2 ≤ B)
    {rate : ℝ} (hF : TwoHopUniformFeasible m rate) :
    rate ≤ B / twoHopMeanDistance m := by
  let d := twoHopTransportMetric m
  let L := directionLinks (twoHopStep m)
  let B' := (m : ℝ) ^ 2 * B
  have hm0 : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hB : collisionScheduleServices (twoHopStep m) 8 ⊆ {c | quasimetricService L d c ≤ B'} := by
    rintro _ ⟨A, rfl⟩
    let A' := pruneCollisionSlot (twoHopStep m) 8 A
    have hA' : ActiveCollisionSlot (twoHopStep m) 8 A' := pruneCollisionSlot_active _ _ _
    change quasimetricService L d (collisionLinkService (twoHopStep m) 8 A) ≤ B'
    rw [← pruneCollisionSlot_service (twoHopStep m) 8 A, twoHopSlotTransport_eq_service hm A' hA']
    simpa [B', mul_comm] using (div_le_iff₀ (sq_pos_of_pos hm0)).1 (hslot A' hA')
  let D : (TwoHopSite m × TwoHopSite m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := quasimetricService L d
      map_add' := fun _ _ => by simp [quasimetricService, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [quasimetricService, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  obtain ⟨c, hc, ⟨F⟩⟩ := hF
  have hcap := convexHull_min hB (convex_halfSpace_le D.isLinear B') hc
  have hwork := (quasimetric_necessity F d).trans hcap
  change quasimetricWork (twoHopUniformDemand m rate) (twoHopTransportMetric m) ≤ B' at hwork
  rw [twoHopUniformWork] at hwork
  have hh : rate * twoHopMeanDistance m ≤ B :=
    le_of_mul_le_mul_left hwork (sq_pos_of_pos hm0)
  exact (le_div_iff₀ (twoHopMeanDistance_pos hm)).2 hh

/-- Unconditional trivial per-slot transport bound `W / N ≤ 2`. -/
theorem twoHopSlotTransport_le_two (A : TwoHopSlot m) :
    twoHopSlotTransport A / (m : ℝ) ^ 2 ≤ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  apply (div_le_iff₀ (sq_pos_of_pos hm0)).2
  have h1 : ((twoHopSenders A).card : ℝ) ≤ (m : ℝ) ^ 2 := by
    have h := Finset.card_le_univ (twoHopSenders A)
    simpa [Fintype.card_prod, ZMod.card, pow_two] using (Nat.cast_le (α := ℝ)).mpr h
  have h2 : ((twoHopLongSenders A).card : ℝ) ≤ (m : ℝ) ^ 2 := by
    have h := Finset.card_le_univ (twoHopLongSenders A)
    simpa [Fintype.card_prod, ZMod.card, pow_two] using (Nat.cast_le (α := ℝ)).mpr h
  unfold twoHopSlotTransport
  linarith

/-- Unconditional upper bound on every feasible uniform rate (`rate ≤ 2 / L̄`). -/
theorem twoHopUniform_rate_le_trivial (hm : 5 ≤ m) {rate : ℝ}
    (hF : TwoHopUniformFeasible m rate) :
    rate ≤ 2 / twoHopMeanDistance m :=
  twoHopUniform_rate_le_of_slot_bound hm (fun A _ => twoHopSlotTransport_le_two A) hF

/-- Unconditional boundedness of the set of feasible nonnegative uniform rates. -/
theorem twoHopUniform_bddAbove (hm : 5 ≤ m) :
    BddAbove {r : ℝ | 0 ≤ r ∧ TwoHopUniformFeasible m r} :=
  ⟨2 / twoHopMeanDistance m, fun _ hr => twoHopUniform_rate_le_trivial hm hr.2⟩

/-- Any finite mask-level discharging certificate with `α ≥ 1` limits every feasible uniform rate. -/
theorem twoHopUniform_rate_le_of_maskCheck (hm : 5 ≤ m)
    {p : TwoHopDischargingParams} {α : ℝ} (hα : 1 ≤ α)
    (hcert : TwoHopMaskCertificate p α)
    {rate : ℝ} (hF : TwoHopUniformFeasible m rate) :
    rate ≤ (2 * α / (α + 1)) / twoHopMeanDistance m := by
  refine twoHopUniform_rate_le_of_slot_bound hm (fun A hA => ?_) hF
  obtain ⟨C⟩ := twoHopLocalChargeCertificate_of_maskCheck hm (by linarith) hcert A hA
  exact twoHopTransport_density_of_charges A hA hα C

/-- The analytical bound on every feasible uniform injection rate from the `D = 120120` mask check. -/
theorem twoHopUniform_rate_le (hm : 5 ≤ m)
    (hcert : ∃ p : TwoHopDischargingParams, TwoHopMaskCertificate p ((161591 : ℝ) / 40040))
    {rate : ℝ} (hF : TwoHopUniformFeasible m rate) :
    rate ≤ (323182 : ℝ) / (201631 * twoHopMeanDistance m) := by
  obtain ⟨p, hp⟩ := hcert
  have h := twoHopUniform_rate_le_of_maskCheck hm (by norm_num) hp hF
  rw [twoHopCertified_constants.1, div_div] at h
  exact h

/-- Capacity is the supremum of feasible nonnegative uniform injection rates. -/
noncomputable def twoHopUniformCapacity (m : ℕ) [NeZero m] : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ TwoHopUniformFeasible m r}

private theorem twoHopUniform_zero_feasible : TwoHopUniformFeasible m 0 := by
  let R := convexHull ℝ (collisionScheduleServices (twoHopStep m) 8)
  have hzero : (0 : TwoHopSite m × TwoHopSite m → ℝ) ∈ R := by
    apply subset_convexHull ℝ _
    refine ⟨fun _ => none, ?_⟩
    funext l
    simp [collisionLinkService, collisionLinkSucceeds]
  refine ⟨0, hzero, ⟨⟨fun _ _ _ => 0, by simp, by simp, ?_, by simp⟩⟩⟩
  intro s t v
  simp [twoHopUniformDemand]

/-- Sharp `D = 120120` capacity converse (`323182 / (201631 * L̄) < 1.602839 / L̄`) from the finite mask check. -/
theorem twoHopUniform_capacity_le (hm : 5 ≤ m)
    (hcert : ∃ p : TwoHopDischargingParams, TwoHopMaskCertificate p ((161591 : ℝ) / 40040)) :
    twoHopUniformCapacity m ≤ (323182 : ℝ) / (201631 * twoHopMeanDistance m) ∧
    (323182 : ℝ) / (201631 * twoHopMeanDistance m) <
      (1602839 : ℝ) / 1000000 / twoHopMeanDistance m := by
  constructor
  · exact csSup_le ⟨0, le_rfl, twoHopUniform_zero_feasible⟩
      (fun _ h => twoHopUniform_rate_le hm hcert h.2)
  · rw [← div_div]
    exact div_lt_div_of_pos_right twoHopCertified_constants.2.2.1 (twoHopMeanDistance_pos hm)

/-- Coarse `D = 840` capacity converse (`848 / (529 * L̄) < 1.603025 / L̄`) from the finite mask check. -/
theorem twoHopUniform_capacity_le_D840 (hm : 5 ≤ m)
    (hcert : ∃ p : TwoHopDischargingParams, TwoHopMaskCertificate p ((424 : ℝ) / 105)) :
    twoHopUniformCapacity m ≤ (848 : ℝ) / (529 * twoHopMeanDistance m) ∧
    (848 : ℝ) / (529 * twoHopMeanDistance m) <
      (1603025 : ℝ) / 1000000 / twoHopMeanDistance m := by
  obtain ⟨p, hp⟩ := hcert
  constructor
  · refine csSup_le ⟨0, le_rfl, twoHopUniform_zero_feasible⟩ (fun _ h => ?_)
    have hb := twoHopUniform_rate_le_of_maskCheck hm (by norm_num) hp h.2
    rw [twoHopCertified_constants.2.1, div_div] at hb
    exact hb
  · rw [← div_div]
    exact div_lt_div_of_pos_right twoHopCertified_constants.2.2.2.2 (twoHopMeanDistance_pos hm)

open Lean Elab Command in
run_cmd do
  for n in [``twoHopReceiver_four_silent, ``twoHopLocalDenominator_comparison, ``twoHopLongSender_bound,
      ``twoHopTransport_density_of_charges, ``twoHopCertified_constants, ``twoHopCertified_slot_density,
      ``twoHopTransportMetric_dist, ``twoHopTransportMetric_step, ``twoHopSlotTransport_eq_service,
      ``twoHopMeanDistance_pos, ``twoHopLinks_connected, ``twoHopSimplePathFeasible_iff,
      ``twoHopLocalChargeCertificate_of_maskCheck, ``twoHopSchedule_bound,
      ``twoHopUniform_rate_le_of_slot_bound,
      ``twoHopSlotTransport_le_two, ``twoHopUniform_rate_le_trivial, ``twoHopUniform_bddAbove,
      ``twoHopUniform_rate_le_of_maskCheck, ``twoHopUniform_rate_le, ``twoHopUniform_capacity_le,
      ``twoHopUniform_capacity_le_D840] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
