import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.TranscriptCountScan
import Lean.Util.CollectAxioms

/-! Adaptive replay and conditioning for the concrete count-two scan. -/

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

variable {Ω ι : Type*}

/-- The count-bearing pieces of a slot and the event for all cells outside
the scan plan, such as delivered cells or cells disjoint from the transmission. -/
structure CountScanPlan (Ω ι : Type*) where
  pieces : List (GenieCountPiece Ω ι)
  untouched : Set Ω

/-- The slot scan starts with no packets observed. -/
def CountScanPlan.report (p : CountScanPlan Ω ι) (ω : Ω) : List GenieReveal :=
  genieCountTrace ω ⟨0, none⟩ p.pieces

def CountScanPlan.before (p : CountScanPlan Ω ι) : Set Ω :=
  p.untouched ∩ {ω | genieScanStateBefore ω p.pieces}

def CountScanPlan.after (p : CountScanPlan Ω ι) (r : List GenieReveal) : Set Ω :=
  p.untouched ∩ {ω | genieScanStateAfter ω ⟨0, none⟩ p.pieces r}

/-- The concrete post-scan state event is exactly the intersection of the
prior state event with the reported count list. Untouched cells retain their
constraints. -/
theorem CountScanPlan.before_inter_report (p : CountScanPlan Ω ι) (r : List GenieReveal) :
    p.before ∩ (p.report ⁻¹' {r}) = p.after r := by
  ext ω
  change ((ω ∈ p.untouched ∧ genieScanStateBefore ω p.pieces) ∧
      genieCountTrace ω ⟨0, none⟩ p.pieces = r) ↔
    (ω ∈ p.untouched ∧ genieScanStateAfter ω ⟨0, none⟩ p.pieces r)
  rw [and_assoc, genieCountTrace_state_update]

private theorem genieScanStateBefore_measurable [MeasurableSpace Ω] (ps : List (GenieCountPiece Ω ι))
    (hp : ∀ p ∈ ps, Measurable p.count ∧ Measurable p.restCount) :
    MeasurableSet {ω | genieScanStateBefore ω ps} := by
  induction ps with
  | nil => simp [genieScanStateBefore]
  | cons p ps ih =>
    have hmeas := hp p List.mem_cons_self
    have hcell : MeasurableSet {ω | p.kind.totalAllowed (p.count ω + p.restCount ω)} :=
      (hmeas.1.add hmeas.2) (show MeasurableSet {n : ℕ | p.kind.totalAllowed n} from .of_discrete)
    exact hcell.inter (ih fun q hq => hp q (List.mem_cons_of_mem _ hq))

/-- The state events are measurable whenever the count maps and untouched
state event are measurable. -/
theorem CountScanPlan.measurable_events [MeasurableSpace Ω] (p : CountScanPlan Ω ι)
    (hu : MeasurableSet p.untouched)
    (hp : ∀ q ∈ p.pieces, Measurable q.count ∧ Measurable q.restCount) :
    MeasurableSet p.before ∧ ∀ r, MeasurableSet (p.after r) := by
  have hbefore : MeasurableSet p.before :=
    hu.inter (genieScanStateBefore_measurable p.pieces hp)
  refine ⟨hbefore, fun r => ?_⟩
  rw [← p.before_inter_report]
  exact hbefore.inter (genieCountTrace_measurable_fiber _ p.pieces (fun q hq => (hp q hq).1) r)

variable (plan : ℕ → List (List GenieReveal) → CountScanPlan Ω ι)

/-- Each plan is chosen from the previous count reports, newest first. -/
def adaptiveCountScanHistory : ℕ → Ω → List (List GenieReveal) :=
  adaptiveHistory (fun t h => (plan t h).report)

private theorem adaptiveCountScan_report_finite (t : ℕ) (h : List (List GenieReveal)) :
    (range (plan t h).report).Finite :=
  genieCountTrace_finite_range ⟨0, none⟩ (plan t h).pieces

private theorem adaptiveCountScan_report_measurable [MeasurableSpace Ω]
    (hp : ∀ t h q, q ∈ (plan t h).pieces → Measurable q.count)
    (t : ℕ) (h : List (List GenieReveal)) (r : List GenieReveal) :
    MeasurableSet ((plan t h).report ⁻¹' {r}) :=
  genieCountTrace_measurable_fiber ⟨0, none⟩ (plan t h).pieces (hp t h) r

/-- Each adaptive prefix has a finite partition into reachable transcript
fibers, and this partition generates its sigma algebra. -/
theorem adaptiveCountScan_sigma_finite (t : ℕ) :
    let f := adaptiveCountScanHistory plan t
    let atoms := (fun h => f ⁻¹' {h}) '' range f
    atoms.Finite ∧ MeasurableSpace.comap f ⊤ = MeasurableSpace.generateFrom atoms := by
  exact ⟨(adaptiveHistory_finite_range _ (adaptiveCountScan_report_finite plan) t).image _,
    adaptiveHistory_sigma_eq _ (adaptiveCountScan_report_finite plan) t⟩

/-- Measurable count maps make the adaptive transcript measurable. -/
theorem adaptiveCountScanHistory_measurable [MeasurableSpace Ω]
    (hp : ∀ t h q, q ∈ (plan t h).pieces → Measurable q.count) (t : ℕ) :
    @Measurable Ω (List (List GenieReveal)) _ ⊤ (adaptiveCountScanHistory plan t) :=
  adaptiveHistory_measurable _ (adaptiveCountScan_report_finite plan)
    (adaptiveCountScan_report_measurable plan hp) t

/-- The slot report selected by the adaptive prefix decodes to the actual
transmitted count, capped at two, for the chosen piece list. -/
theorem adaptiveCountScan_feedback (t : ℕ) (ω : Ω) :
    let p := plan t (adaptiveCountScanHistory plan t ω)
    (genieDecode ⟨0, none⟩ (p.pieces.map GenieCountPiece.label) (p.report ω)).counter =
      min (p.pieces.map (fun q => q.count ω)).sum 2 := by
  dsimp only
  let p := plan t (adaptiveCountScanHistory plan t ω)
  change (genieDecode ⟨0, none⟩ (p.pieces.map GenieCountPiece.label)
    (genieCountTrace ω ⟨0, none⟩ p.pieces)).counter = _
  rw [genieDecode_eq_countOutcome]
  simpa only [Nat.zero_add] using
    (genieCountOutcome_counter ω (⟨0, none⟩ : GenieScanOutcome ι) p.pieces (Nat.zero_le 2))

variable [MeasurableSpace Ω] (μ : Measure Ω)

private theorem adaptiveCountScan_update
    (hcoherent : ∀ t h r, μ ((plan t h).after r) ≠ 0 →
      (plan t h).after r =ᵐ[μ] (plan (t + 1) (r :: h)).before)
    (t : ℕ) (h : List (List GenieReveal)) (r : List GenieReveal)
    (hpos : μ ((plan t h).before ∩ ((plan t h).report ⁻¹' {r})) ≠ 0) :
    ((plan t h).before ∩ ((plan t h).report ⁻¹' {r})) =ᵐ[μ] (plan (t + 1) (r :: h)).before := by
  rw [CountScanPlan.before_inter_report] at hpos ⊢
  exact hcoherent t h r hpos

/-- If the next slot plan represents the state just produced by the current
scan, every positive transcript atom agrees with its current state event.
The coherence condition allows deletion of null cells by a.e. equality. -/
theorem adaptiveCountScan_state_ae
    (hinit : (univ : Set Ω) =ᵐ[μ] (plan 0 []).before)
    (hcoherent : ∀ t h r, μ ((plan t h).after r) ≠ 0 →
      (plan t h).after r =ᵐ[μ] (plan (t + 1) (r :: h)).before)
    (t : ℕ) (h : List (List GenieReveal)) (hpos : μ (adaptiveCountScanHistory plan t ⁻¹' {h}) ≠ 0) :
    (adaptiveCountScanHistory plan t ⁻¹' {h}) =ᵐ[μ] (plan t h).before :=
  adaptiveHistory_state_ae μ (fun t h => (plan t h).report) (fun t h => (plan t h).before)
    hinit (adaptiveCountScan_update plan μ hcoherent) t h hpos

/-- The atom at the end of a positive-probability slot agrees with the state
produced by that slot's concrete split rules. -/
theorem adaptiveCountScan_after_ae
    (hinit : (univ : Set Ω) =ᵐ[μ] (plan 0 []).before)
    (hcoherent : ∀ t h r, μ ((plan t h).after r) ≠ 0 →
      (plan t h).after r =ᵐ[μ] (plan (t + 1) (r :: h)).before)
    (t : ℕ) (h : List (List GenieReveal)) (r : List GenieReveal)
    (hpos : μ (adaptiveCountScanHistory plan (t + 1) ⁻¹' {r :: h}) ≠ 0) :
    (adaptiveCountScanHistory plan (t + 1) ⁻¹' {r :: h}) =ᵐ[μ] (plan t h).after r := by
  have hfiber : (adaptiveCountScanHistory plan (t + 1) ⁻¹' {r :: h}) =
      (adaptiveCountScanHistory plan t ⁻¹' {h}) ∩ ((plan t h).report ⁻¹' {r}) :=
    adaptiveHistory_fiber_succ (fun t h => (plan t h).report) t h r
  rw [hfiber] at hpos ⊢
  have hparent : μ (adaptiveCountScanHistory plan t ⁻¹' {h}) ≠ 0 :=
    fun hz => hpos (measure_mono_null inter_subset_left hz)
  rw [← (plan t h).before_inter_report r]
  exact ae_eq_set_inter (adaptiveCountScan_state_ae plan μ hinit hcoherent t h hparent) .rfl

/-- Conditioning on a positive adaptive transcript is conditioning on the
count-state event given by the concrete scan. -/
theorem adaptiveCountScan_cond_after
    (hinit : (univ : Set Ω) =ᵐ[μ] (plan 0 []).before)
    (hcoherent : ∀ t h r, μ ((plan t h).after r) ≠ 0 →
      (plan t h).after r =ᵐ[μ] (plan (t + 1) (r :: h)).before)
    (t : ℕ) (h : List (List GenieReveal)) (r : List GenieReveal)
    (hpos : μ (adaptiveCountScanHistory plan (t + 1) ⁻¹' {r :: h}) ≠ 0) :
    ProbabilityTheory.cond μ (adaptiveCountScanHistory plan (t + 1) ⁻¹' {r :: h}) =
      ProbabilityTheory.cond μ ((plan t h).after r) := by
  have he := adaptiveCountScan_after_ae plan μ hinit hcoherent t h r hpos
  unfold ProbabilityTheory.cond
  rw [measure_congr he, Measure.restrict_congr_set he]

/-- On a positive child branch, conditioning the prior transcript law by
the new report gives the concrete post-scan state law. -/
theorem adaptiveCountScan_cond_update [IsFiniteMeasure μ]
    (hp : ∀ t h q, q ∈ (plan t h).pieces → Measurable q.count)
    (hinit : (univ : Set Ω) =ᵐ[μ] (plan 0 []).before)
    (hcoherent : ∀ t h r, μ ((plan t h).after r) ≠ 0 →
      (plan t h).after r =ᵐ[μ] (plan (t + 1) (r :: h)).before)
    (t : ℕ) (h : List (List GenieReveal)) (r : List GenieReveal)
    (hpos : μ (adaptiveCountScanHistory plan (t + 1) ⁻¹' {r :: h}) ≠ 0) :
    ProbabilityTheory.cond (ProbabilityTheory.cond μ (adaptiveCountScanHistory plan t ⁻¹' {h}))
        ((plan t h).report ⁻¹' {r}) = ProbabilityTheory.cond μ ((plan t h).after r) :=
  (adaptiveHistory_cond_succ μ (fun t h => (plan t h).report)
    (adaptiveCountScan_report_measurable plan hp) t h r).trans
      (adaptiveCountScan_cond_after plan μ hinit hcoherent t h r hpos)

open Lean Elab Command in
run_cmd do
  for n in [``CountScanPlan.before_inter_report, ``CountScanPlan.measurable_events,
      ``adaptiveCountScan_sigma_finite, ``adaptiveCountScanHistory_measurable,
      ``adaptiveCountScan_feedback, ``adaptiveCountScan_state_ae, ``adaptiveCountScan_after_ae,
      ``adaptiveCountScan_cond_after, ``adaptiveCountScan_cond_update] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
