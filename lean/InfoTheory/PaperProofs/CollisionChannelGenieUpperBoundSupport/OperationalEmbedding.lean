import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.TranscriptCountScan
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.WinnerSlots
import Lean.Util.CollectAxioms

/-! Pathwise embedding of feedback-only random access in the count-genie policy class. -/

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {κ ι : Type*} [DecidableEq κ]

/-- The unique packet in a finite set, if there is one. -/
def collisionPacketWinner (sent : Finset κ) : Option κ := by
  classical
  exact if h : ∃ p, sent = {p} then some (Classical.choose h) else none

omit [DecidableEq κ] in
theorem collisionPacketWinner_eq_some (sent : Finset κ) (p : κ) :
    collisionPacketWinner sent = some p ↔ sent = {p} := by
  unfold collisionPacketWinner
  split
  · next h =>
    have hc := Classical.choose_spec h
    constructor
    · intro he
      rw [Option.some.inj he] at hc
      exact hc
    · intro he
      exact congrArg some (Finset.singleton_inj.mp (hc.symm.trans he))
  · next h => simp [show sent ≠ {p} from fun he => h ⟨p, he⟩]

omit [DecidableEq κ] in
private theorem collisionPacketWinner_eq_none (sent : Finset κ) (hcard : sent.card ≠ 1) :
    collisionPacketWinner sent = none := by
  unfold collisionPacketWinner
  split
  · next h =>
    exact (hcard (by rw [Classical.choose_spec h, Finset.card_singleton])).elim
  · rfl

/-- The scan order, known from the slot plan, and the values revealed by the genie. -/
structure PacketScanReport (ι : Type*) where
  order : List ι
  reveals : List GenieReveal

def PacketScanReport.decode (r : PacketScanReport ι) : GenieScanOutcome ι :=
  genieDecode ⟨0, none⟩ r.order r.reveals

def PacketScanReport.feedback (r : PacketScanReport ι) : ℕ :=
  r.decode.counter

/-- A scan realization for a finite set of transmitted packets. Its pieces
account for the entire transmission and its singleton labels resolve to the
corresponding packets in that set. -/
structure PacketCountScan (ι : Type*) (sent : Finset κ) where
  pieces : List (GenieCountPiece Unit ι)
  count_sum : (pieces.map (fun p => p.count ())).sum = sent.card
  singletonPacket : ι → Option κ
  singleton_mem : ∀ p ∈ pieces, p.count () = 1 →
    ∃ u ∈ sent, singletonPacket p.label = some u

variable {sent : Finset κ}

def PacketCountScan.report (scan : PacketCountScan ι sent) : PacketScanReport ι :=
  ⟨scan.pieces.map GenieCountPiece.label, genieCountTrace () ⟨0, none⟩ scan.pieces⟩

/-- A successful report delivers the packet found in the winning piece. -/
def PacketCountScan.winner (scan : PacketCountScan ι sent) : Option κ :=
  if scan.report.feedback = 1 then scan.report.decode.winner.bind scan.singletonPacket else none

/-- The report determines the same capped count and winning packet as direct
inspection of the transmitted set. -/
theorem PacketCountScan.feedback_winner_eq (scan : PacketCountScan ι sent) :
    scan.report.feedback = min sent.card 2 ∧ scan.winner = collisionPacketWinner sent := by
  let init : GenieScanOutcome ι := ⟨0, none⟩
  have hdecode : scan.report.decode = genieCountOutcome () init scan.pieces :=
    genieDecode_eq_countOutcome () init scan.pieces
  have hf : scan.report.feedback = min sent.card 2 := by
    change scan.report.decode.counter = min sent.card 2
    rw [hdecode]
    simpa only [init, Nat.zero_add, scan.count_sum] using
      (genieCountOutcome_counter () init scan.pieces (Nat.zero_le 2))
  refine ⟨hf, ?_⟩
  by_cases hs : sent.card = 1
  · have hsuccess : scan.report.feedback = 1 := by norm_num [hf, hs]
    have hcounter : (genieCountOutcome () init scan.pieces).counter = 1 := by
      rw [← hdecode]
      exact hsuccess
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hs
    rcases genieCountOutcome_winner () init scan.pieces hcounter with hinit | ⟨piece, hm, hcount, hw⟩
    · have hbad : (0 : ℕ) = 1 := hinit.1
      omega
    · obtain ⟨u, hu, hlookup⟩ := scan.singleton_mem piece hm hcount
      have he : u = p := by simpa [hp] using hu
      unfold PacketCountScan.winner
      rw [ite_eq_left hsuccess, hdecode, hw]
      change scan.singletonPacket piece.label = collisionPacketWinner sent
      rw [hlookup, he, (collisionPacketWinner_eq_some sent p).mpr hp]
  · have hn : scan.report.feedback ≠ 1 := by rw [hf]; omega
    rw [PacketCountScan.winner, ite_eq_right hn, collisionPacketWinner_eq_none sent hs]

/-- Both channel realizations keep a reverse list of reports and the same set
of delivered packets. -/
structure CollisionPolicyState (κ Γ : Type*) where
  reports : List Γ
  delivered : Finset κ

variable {Γ Δ : Type*}

def CollisionPolicyState.advance (s : CollisionPolicyState κ Γ) (result : Γ × Option κ) :
    CollisionPolicyState κ Γ :=
  ⟨result.1 :: s.reports, result.2.elim s.delivered (fun p => insert p s.delivered)⟩

def CollisionPolicyState.mapReports (f : Γ → Δ) (s : CollisionPolicyState κ Γ) :
    CollisionPolicyState κ Δ :=
  ⟨s.reports.map f, s.delivered⟩

def collisionPolicyRun (step : ℕ → CollisionPolicyState κ Γ → Γ × Option κ) :
    ℕ → CollisionPolicyState κ Γ
  | 0 => ⟨[], ∅⟩
  | t + 1 => let s := collisionPolicyRun step t; s.advance (step t s)

private theorem collisionPolicyRun_mapReports
    (f : Γ → Δ) (step : ℕ → CollisionPolicyState κ Γ → Γ × Option κ)
    (projectedStep : ℕ → CollisionPolicyState κ Δ → Δ × Option κ)
    (hstep : ∀ t s, Prod.map f id (step t s) = projectedStep t (s.mapReports f)) (t : ℕ) :
    (collisionPolicyRun step t).mapReports f = collisionPolicyRun projectedStep t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [collisionPolicyRun]
    rw [← ih, ← hstep]
    rfl

/-- Fixing the common randomness and packet realization leaves a policy that
selects a finite set of potential transmitters from the ternary history. -/
def feedbackPolicySlot (policy : ℕ → List ℕ → Finset κ) (t : ℕ)
    (s : CollisionPolicyState κ ℕ) : ℕ × Option κ :=
  let sent := policy t s.reports \ s.delivered
  (min sent.card 2, collisionPacketWinner sent)

/-- The genie policy first decodes all previous ternary feedback and then
applies the original policy. The scan receives exactly the undelivered
packets selected by this policy. -/
def embeddedGeniePolicySlot (policy : ℕ → List ℕ → Finset κ)
    (plan : ∀ (_ : ℕ) (_ : List (PacketScanReport ι)) (sent : Finset κ), PacketCountScan ι sent)
    (t : ℕ) (s : CollisionPolicyState κ (PacketScanReport ι)) :
    PacketScanReport ι × Option κ :=
  let sent := policy t (s.reports.map PacketScanReport.feedback) \ s.delivered
  let scan := plan t s.reports sent
  (scan.report, scan.winner)

theorem embeddedGeniePolicySlot_eq (policy : ℕ → List ℕ → Finset κ)
    (plan : ∀ (_ : ℕ) (_ : List (PacketScanReport ι)) (sent : Finset κ), PacketCountScan ι sent)
    (t : ℕ) (s : CollisionPolicyState κ (PacketScanReport ι)) :
    Prod.map PacketScanReport.feedback id (embeddedGeniePolicySlot policy plan t s) =
      feedbackPolicySlot policy t (s.mapReports PacketScanReport.feedback) := by
  let scan := plan t s.reports (policy t (s.reports.map PacketScanReport.feedback) \ s.delivered)
  exact Prod.ext scan.feedback_winner_eq.1 scan.feedback_winner_eq.2

/-- The full decoded feedback prefix and delivered-packet set agree at
every horizon, including under adaptive choices. -/
theorem embeddedGeniePolicyRun_eq (policy : ℕ → List ℕ → Finset κ)
    (plan : ∀ (_ : ℕ) (_ : List (PacketScanReport ι)) (sent : Finset κ), PacketCountScan ι sent)
    (t : ℕ) :
    (collisionPolicyRun (embeddedGeniePolicySlot policy plan) t).mapReports PacketScanReport.feedback =
      collisionPolicyRun (feedbackPolicySlot policy) t :=
  collisionPolicyRun_mapReports PacketScanReport.feedback _ _ (embeddedGeniePolicySlot_eq policy plan) t

/-- Each embedded slot has the exact original capped feedback and winner. -/
theorem embeddedGeniePolicyRun_slot_eq (policy : ℕ → List ℕ → Finset κ)
    (plan : ∀ (_ : ℕ) (_ : List (PacketScanReport ι)) (sent : Finset κ), PacketCountScan ι sent)
    (t : ℕ) :
    Prod.map PacketScanReport.feedback id (embeddedGeniePolicySlot policy plan t
      (collisionPolicyRun (embeddedGeniePolicySlot policy plan) t)) =
        feedbackPolicySlot policy t (collisionPolicyRun (feedbackPolicySlot policy) t) := by
  rw [embeddedGeniePolicySlot_eq, embeddedGeniePolicyRun_eq]

private theorem collisionPolicyRun_mem_delivered
    (step : ℕ → CollisionPolicyState κ Γ → Γ × Option κ) (t : ℕ) (p : κ) :
    p ∈ (collisionPolicyRun step t).delivered ↔
      ∃ s < t, (step s (collisionPolicyRun step s)).2 = some p := by
  induction t with
  | zero => simp [collisionPolicyRun]
  | succ t ih =>
    change p ∈ ((step t (collisionPolicyRun step t)).2.elim
        (collisionPolicyRun step t).delivered
        (fun u => insert u (collisionPolicyRun step t).delivered)) ↔ _
    constructor
    · intro hp
      cases ht : (step t (collisionPolicyRun step t)).2 with
      | none => exact Exists.imp (fun s ⟨h, he⟩ => ⟨Nat.lt_succ_of_lt h, he⟩) (ih.mp (by simpa [ht] using hp))
      | some u =>
        have hmem : p = u ∨ p ∈ (collisionPolicyRun step t).delivered := by simpa [ht] using hp
        rcases hmem with hpu | hold
        · exact ⟨t, Nat.lt_succ_self t, by simpa [hpu] using ht⟩
        · exact Exists.imp (fun s ⟨h, he⟩ => ⟨Nat.lt_succ_of_lt h, he⟩) (ih.mp hold)
    · rintro ⟨s, hs, hw⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hold | rfl
      · have hp := ih.mpr ⟨s, hold, hw⟩
        cases (step t (collisionPolicyRun step t)).2 <;> simp [hp]
      · simp [hw]

private theorem feedbackPolicyRun_no_repeat (policy : ℕ → List ℕ → Finset κ) {s t : ℕ} {p : κ}
    (hs : (feedbackPolicySlot policy s (collisionPolicyRun (feedbackPolicySlot policy) s)).2 = some p)
    (ht : (feedbackPolicySlot policy t (collisionPolicyRun (feedbackPolicySlot policy) t)).2 = some p) :
    s = t := by
  have hfresh (u : ℕ)
      (h : (feedbackPolicySlot policy u (collisionPolicyRun (feedbackPolicySlot policy) u)).2 = some p) :
      p ∉ (collisionPolicyRun (feedbackPolicySlot policy) u).delivered := by
    let S := policy u (collisionPolicyRun (feedbackPolicySlot policy) u).reports \
      (collisionPolicyRun (feedbackPolicySlot policy) u).delivered
    have he : S = {p} := (collisionPacketWinner_eq_some S p).mp h
    have hp : p ∈ S := by simp [he]
    exact (Finset.mem_sdiff.mp hp).2
  rcases lt_trichotomy s t with hlt | he | hgt
  · exact (hfresh t ht ((collisionPolicyRun_mem_delivered _ t p).mpr ⟨s, hlt, hs⟩)).elim
  · exact he
  · exact (hfresh s hs ((collisionPolicyRun_mem_delivered _ s p).mpr ⟨t, hgt, ht⟩)).elim

/-- For a packet history recording the feedback policy's deliveries, its
delivered-packet count is the success count of the embedded genie policy. -/
theorem embeddedGeniePolicy_success_count (H : PacketHistory κ) (policy : ℕ → List ℕ → Finset κ)
    (plan : ∀ (_ : ℕ) (_ : List (PacketScanReport ι)) (sent : Finset κ), PacketCountScan ι sent)
    (hrecord : ∀ t, H.deliveries t = (collisionPolicyRun (feedbackPolicySlot policy) t).delivered)
    (T : ℕ) :
    (H.deliveries T).card = ((Finset.range T).filter fun t =>
      ((embeddedGeniePolicySlot policy plan t (collisionPolicyRun (embeddedGeniePolicySlot policy plan) t)).2).isSome).card := by
  let winner := fun t => (feedbackPolicySlot policy t (collisionPolicyRun (feedbackPolicySlot policy) t)).2
  have hw (t : ℕ) :
      (embeddedGeniePolicySlot policy plan t (collisionPolicyRun (embeddedGeniePolicySlot policy plan) t)).2 =
        winner t :=
    congrArg Prod.snd (embeddedGeniePolicyRun_slot_eq policy plan t)
  simp_rw [hw]
  refine H.deliveries_card_eq_success_slots winner (fun hs ht => feedbackPolicyRun_no_repeat policy hs ht) ?_ T
  intro t p
  rw [hrecord]
  exact collisionPolicyRun_mem_delivered _ t p

open Lean Elab Command in
run_cmd do
  for n in [``collisionPacketWinner_eq_some, ``PacketCountScan.feedback_winner_eq,
      ``embeddedGeniePolicySlot_eq, ``embeddedGeniePolicyRun_eq,
      ``embeddedGeniePolicyRun_slot_eq, ``embeddedGeniePolicy_success_count] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
