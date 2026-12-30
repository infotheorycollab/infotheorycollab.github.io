import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TranslationSchedules
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingAsymptotics

/-! Static one-hop scheduling under the effective no-LSI MPR law of
Mergen–Tong (2005), Theorem 4 and Section V. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable {m : ℕ} [NeZero m]

/-- The intended destination of a transmitter in the fixed schedule. -/
def noLsiDestination (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (u : ZMod m × ZMod m) :
    Option (ZMod m × ZMod m) :=
  (A u).map fun d => u + manhattanStep m d

/-- Marginal success probability among k transmitting neighbors, for one
intended link into a listening recipient. The link must be ON and the
other k-1 independent bonds must be OFF. -/
def noLsiNeighborSuccess (p : ℝ) (k : ℕ) : ℝ :=
  p * (1 - p) ^ (k - 1)

/-- The effective static service vector of a schedule chosen before the
bond states are observed. -/
def noLsiLinkService (p : ℝ) (A : CompassSlot (ZMod m × ZMod m) (Fin 4))
    (l : (ZMod m × ZMod m) × (ZMod m × ZMod m)) : ℝ :=
  if noLsiDestination A l.1 = some l.2 ∧ A l.2 = none then
    noLsiNeighborSuccess p (heardTransmitters (manhattanStep m) A l.2).card
  else 0

/-- Time sharing of schedules independent of the current bond states. -/
def noLsiServiceRegion (m : ℕ) [NeZero m] (p : ℝ) :
    Set (((ZMod m × ZMod m) × (ZMod m × ZMod m)) → ℝ) :=
  convexHull ℝ (Set.range (noLsiLinkService p))

omit [NeZero m] in
private theorem noLsiDestination_eq_some
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (u v : ZMod m × ZMod m) :
    noLsiDestination A u = some v ↔ ∃ d, A u = some d ∧ v = u + manhattanStep m d := by
  cases h : A u with
  | none => simp [noLsiDestination, h]
  | some d => simp [noLsiDestination, h, eq_comm]

private theorem heardTransmitters_card_le_four
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (v : ZMod m × ZMod m) :
    (heardTransmitters (manhattanStep m) A v).card ≤ 4 := by
  classical
  have hsub : heardTransmitters (manhattanStep m) A v ⊆
      Finset.univ.image (fun d : Fin 4 => v - manhattanStep m d) := by
    intro u hu
    simp only [heardTransmitters, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨_, d, hd⟩ := hu
    exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, (eq_sub_of_add_eq hd.symm).symm⟩
  exact (Finset.card_mono hsub).trans (Finset.card_image_le.trans (by simp))

private def intendedSenders (A : CompassSlot (ZMod m × ZMod m) (Fin 4))
    (v : ZMod m × ZMod m) : Finset (ZMod m × ZMod m) :=
  Finset.univ.filter fun u => noLsiDestination A u = some v

private theorem intendedSenders_card_le_heard
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (v : ZMod m × ZMod m) :
    (intendedSenders A v).card ≤ (heardTransmitters (manhattanStep m) A v).card := by
  apply Finset.card_mono
  intro u hu
  simp only [intendedSenders, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  obtain ⟨d, hd, he⟩ := (noLsiDestination_eq_some A u v).mp hu
  simp only [heardTransmitters, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨by simp [hd], d, he⟩

private theorem noLsiEnvelope_nonneg (p : ℝ) (hp : 0 ≤ p) : 0 ≤ fadingNoLsiEnvelope p := by
  have h : (1 / 2 : ℝ) * p ≤ fadingNoLsiEnvelope p :=
    (le_max_left _ _).trans (le_max_left _ _)
  exact (mul_nonneg (by norm_num) hp).trans h

private theorem intendedOrder_bound {p : ℝ} (hp : 0 ≤ p) (k : ℕ) (hk : k ≤ 4) :
    (k : ℝ) * noLsiNeighborSuccess p k ≤ fadingNoLsiEnvelope p * ((k : ℝ) + 1) := by
  have h₁ : (1 / 2 : ℝ) * p ≤ fadingNoLsiEnvelope p :=
    (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : (2 / 3 : ℝ) * p * (1-p) ≤ fadingNoLsiEnvelope p :=
    (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : (3 / 4 : ℝ) * p * (1-p)^2 ≤ fadingNoLsiEnvelope p :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : (4 / 5 : ℝ) * p * (1-p)^3 ≤ fadingNoLsiEnvelope p :=
    (le_max_right _ _).trans (le_max_right _ _)
  interval_cases k <;> norm_num [noLsiNeighborSuccess]
  · exact noLsiEnvelope_nonneg p hp
  · linarith only [h₁]
  · linarith only [h₂]
  · linarith only [h₃]
  · linarith only [h₄]

private theorem noLsiReceiver_sum (p : ℝ)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (v : ZMod m × ZMod m) :
    (∑ u, noLsiLinkService p A (u, v)) =
      if A v = none then (intendedSenders A v).card * noLsiNeighborSuccess p
        (heardTransmitters (manhattanStep m) A v).card else 0 := by
  classical
  by_cases h : A v = none
  · rw [ite_eq_left h]
    simp only [noLsiLinkService, h, and_true, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, intendedSenders]
  · simp [noLsiLinkService, h]

private theorem intendedSenders_total
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) :
    (∑ v, ((intendedSenders A v).card : ℝ)) = ∑ u, if (A u).isSome then 1 else 0 := by
  classical
  have hcount (v : ZMod m × ZMod m) :
      ((intendedSenders A v).card : ℝ) =
        ∑ u, if noLsiDestination A u = some v then 1 else 0 := by
    rw [intendedSenders, Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one, Finset.sum_filter]
  simp_rw [hcount]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  cases h : A u <;> simp [noLsiDestination, h, Finset.sum_ite_eq]

/-- Aggregate expected transport is the sum of one-hop delivered packets
over all ordered links. Off-link services are zero for every schedule. -/
def noLsiAggregate (m : ℕ) [NeZero m] :
    (((ZMod m × ZMod m) × (ZMod m × ZMod m)) → ℝ) →ₗ[ℝ] ℝ where
  toFun c := ∑ v, ∑ u, c (u,v)
  map_add' c d := by simp [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' a c := by simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Mergen–Tong's per-slot upper bound for state-independent scheduling:
charge each listener and its distinct intended transmitters once. -/
theorem noLsi_aggregate_le_envelope (m : ℕ) [NeZero m] {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {c : ((ZMod m × ZMod m) × (ZMod m × ZMod m)) → ℝ} (hc : c ∈ noLsiServiceRegion m p) :
    noLsiAggregate m c ≤ (Fintype.card (ZMod m × ZMod m) : ℝ) * fadingNoLsiEnvelope p := by
  classical
  let V := ZMod m × ZMod m
  let B := fadingNoLsiEnvelope p
  have hQ : Convex ℝ {x | noLsiAggregate m x ≤ (Fintype.card V : ℝ) * B} :=
    convex_halfSpace_le (noLsiAggregate m).isLinear _
  apply convexHull_min _ hQ hc
  rintro _ ⟨A, rfl⟩
  let S := (Finset.univ : Finset V).filter (fun v => A v = none)
  change (∑ v : V, ∑ u : V, noLsiLinkService p A (u, v)) ≤ (Fintype.card V : ℝ) * B
  have hsum : (∑ v : V, ∑ u : V, noLsiLinkService p A (u, v)) =
      ∑ v ∈ S, (intendedSenders A v).card * noLsiNeighborSuccess p
        (heardTransmitters (manhattanStep m) A v).card := by
    rw [show S = Finset.univ.filter (fun v => A v = none) from rfl, Finset.sum_filter]
    exact Finset.sum_congr rfl (fun v _ => noLsiReceiver_sum p A v)
  rw [hsum]
  have hreceiver (v : V) :
      (intendedSenders A v).card * noLsiNeighborSuccess p (heardTransmitters (manhattanStep m) A v).card
        ≤ B * (((intendedSenders A v).card : ℝ) + 1) := by
    have hn := intendedSenders_card_le_heard A v
    refine le_trans ?_ (intendedOrder_bound hp₀ _ (hn.trans (heardTransmitters_card_le_four A v)))
    unfold noLsiNeighborSuccess
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le_sub_right hn 1)) hp₀)
      (Nat.cast_nonneg _)
  have hcount : (∑ v ∈ S, ((intendedSenders A v).card : ℝ)) + S.card ≤ Fintype.card V := by
    have hsub :
        (∑ v ∈ S, ((intendedSenders A v).card : ℝ)) ≤ ∑ v : V, ((intendedSenders A v).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
    have hS : (S.card : ℝ) = ∑ v : V, if A v = none then 1 else 0 := by
      rw [show S = Finset.univ.filter (fun v => A v = none) from rfl,
        Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> rfl
    have htot : (∑ u : V, if (A u).isSome then (1 : ℝ) else 0) +
        (∑ v : V, if A v = none then (1 : ℝ) else 0) = (Fintype.card V : ℝ) := by
      rw [← Finset.sum_add_distrib]
      trans ∑ _ : V, (1 : ℝ)
      · apply Finset.sum_congr rfl
        intro v _
        cases A v <;> norm_num
      · simp
    calc
      _ ≤ (∑ v : V, ((intendedSenders A v).card : ℝ)) + S.card := add_le_add hsub le_rfl
      _ = _ := by rw [intendedSenders_total, hS, htot]
  calc
    _ ≤ ∑ v ∈ S, B * (((intendedSenders A v).card : ℝ) + 1) :=
      Finset.sum_le_sum (fun v _ => hreceiver v)
    _ = B * ((∑ v ∈ S, ((intendedSenders A v).card : ℝ)) + S.card) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_right hcount (noLsiEnvelope_nonneg p hp₀)

private theorem noLsiLinkService_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (l : (ZMod m × ZMod m) × (ZMod m × ZMod m)) :
    0 ≤ noLsiLinkService p A l := by
  unfold noLsiLinkService noLsiNeighborSuccess
  split
  · positivity
  · exact le_rfl

theorem noLsiServiceRegion_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {c : ((ZMod m × ZMod m) × (ZMod m × ZMod m)) → ℝ} (hc : c ∈ noLsiServiceRegion m p)
    (l : (ZMod m × ZMod m) × (ZMod m × ZMod m)) : 0 ≤ c l := by
  apply convexHull_min _ (convex_halfSpace_ge (LinearMap.proj (R := ℝ) l).isLinear 0) hc
  rintro _ ⟨A, rfl⟩
  exact noLsiLinkService_nonneg hp₀ hp₁ A l

/-- Every collision slot's no-LSI service dominates its binary service
scaled by the marginal success probability at the receiver's hearing bound. -/
theorem noLsi_slot_dominates_collision (k : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (l : (ZMod m × ZMod m) × (ZMod m × ZMod m)) :
    noLsiNeighborSuccess p k * collisionLinkService (manhattanStep m) k A l ≤
      noLsiLinkService p A l := by
  classical
  by_cases h : collisionLinkSucceeds (manhattanStep m) k A l
  · have h' := h
    obtain ⟨hint, hlisten, hcap⟩ := h'
    have he := (noLsiDestination_eq_some A l.1 l.2).mpr hint
    simp only [collisionLinkService, h, ite_true, mul_one, noLsiLinkService, he, hlisten,
      true_and, noLsiNeighborSuccess]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by linarith) (by linarith)
      (Nat.sub_le_sub_right hcap 1)) hp₀
  · simpa only [collisionLinkService, h, ite_false, mul_zero] using noLsiLinkService_nonneg hp₀ hp₁ A l

/-- The scaled collision service lower bound survives time sharing. -/
theorem noLsiServiceRegion_dominates_collision (k : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {c : ((ZMod m × ZMod m) × (ZMod m × ZMod m)) → ℝ}
    (hc : c ∈ convexHull ℝ (collisionScheduleServices (manhattanStep m) k)) :
    ∃ z ∈ noLsiServiceRegion m p, ∀ l, noLsiNeighborSuccess p k * c l ≤ z l := by
  let T := noLsiServiceRegion m p
  let q := noLsiNeighborSuccess p k
  let H := {c : ((ZMod m × ZMod m) × (ZMod m × ZMod m)) → ℝ |
    ∃ z ∈ T, ∀ l, q * c l ≤ z l}
  have hH : Convex ℝ H := by
    rintro x ⟨f, hf, hxf⟩ y ⟨g, hg, hyg⟩ a b ha hb hab
    refine ⟨a • f + b • g, (convex_convexHull ℝ _) hf hg ha hb hab, fun l => ?_⟩
    change q * (a * x l + b * y l) ≤ a * f l + b * g l
    rw [mul_add, mul_left_comm q a, mul_left_comm q b]
    exact add_le_add (mul_le_mul_of_nonneg_left (hxf l) ha) (mul_le_mul_of_nonneg_left (hyg l) hb)
  apply convexHull_min _ hH hc
  rintro _ ⟨A, rfl⟩
  exact ⟨noLsiLinkService p A, subset_convexHull ℝ _ ⟨A, rfl⟩, noLsi_slot_dominates_collision k hp₀ hp₁ A⟩

/-- The four-neighbor specialization of the static collision service bound. -/
theorem noLsi_slot_dominates_C4 {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 4)) (l : (ZMod m × ZMod m) × (ZMod m × ZMod m)) :
    noLsiNeighborSuccess p 4 * collisionLinkService (manhattanStep m) 4 A l ≤
      noLsiLinkService p A l :=
  noLsi_slot_dominates_collision 4 hp₀ hp₁ A l

/-- The four-neighbor specialization after taking the schedule hull. -/
theorem noLsiServiceRegion_dominates_C4 {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {c : ((ZMod m × ZMod m) × (ZMod m × ZMod m)) → ℝ}
    (hc : c ∈ convexHull ℝ (collisionScheduleServices (manhattanStep m) 4)) :
    ∃ z ∈ noLsiServiceRegion m p, ∀ l, noLsiNeighborSuccess p 4 * c l ≤ z l :=
  noLsiServiceRegion_dominates_collision 4 hp₀ hp₁ hc

open Lean Elab Command in
run_cmd do
  for n in [``noLsi_aggregate_le_envelope, ``noLsiServiceRegion_nonneg,
      ``noLsi_slot_dominates_collision, ``noLsiServiceRegion_dominates_collision,
      ``noLsi_slot_dominates_C4, ``noLsiServiceRegion_dominates_C4] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
