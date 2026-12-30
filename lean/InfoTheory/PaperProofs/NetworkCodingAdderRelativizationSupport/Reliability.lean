import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Ceiling
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Decay
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Flip
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Real
variable {t : ℕ} {α β : Type} {u v : ℝ}
open Filter
open scoped Topology
variable {P Q : ℕ → ℕ} {R T E : ℝ}

variable {D : ℕ → ℕ}

theorem ceiling_one (external : AKKN) (h : ∀ᶠ t : ℕ in atTop, Reliable t (P t) (Q t) (D t))
    (hp : LowerRate P R) (hq : LowerRate Q T) (he : Decay D P Q E) (hr : R ≤ 1) :
    min T E ≤ 0.4228 + √(1-R) := by
  have hf : Tendsto (fun x : ℝ => 0.4228 + √(1-x)) (𝓝[<] R) (𝓝 (0.4228 + √(1-R))) :=
    (continuousAt_const.add (continuousAt_const.sub continuousAt_id).sqrt).continuousWithinAt
  apply ge_of_tendsto hf
  filter_upwards [self_mem_nhdsWithin] with u hu
  change u < R at hu
  by_contra! ha
  obtain ⟨v,hv,hv'⟩ := exists_between ha
  obtain ⟨ht,hE⟩ := lt_min_iff.mp hv'
  obtain ⟨t,⟨p,q,f,g,S,hs,hd⟩,hn,h₁,h₂,h₃⟩ :=
    (h.and ((eventually_gt_atTop 0).and ((hp u hu).and ((hq v ht).and (he v hE))))).exists
  letI : NeZero (Q t) := ⟨q.ne'⟩
  apply hv.not_ge
  refine finite_ceiling external hn hs (hu.le.trans hr) (by
    exact (show 0 ≤ 0.4228 + √(1-u) by positivity).trans hv.le) h₁ ?_ ?_
  · linarith only [h₂,show 0 < (2:ℝ)^(v*t) by positivity]
  apply le_trans _ h₃
  gcongr

theorem reliability (external : AKKN) (h : ∀ᶠ t : ℕ in atTop, Reliable t (P t) (Q t) (D t))
    (hp : LowerRate P R) (hq : LowerRate Q T) (he : Decay D P Q E) (hr : R ≤ 1) (ht : T ≤ 1) :
    min T E ≤ 0.4228 + √(1-R) ∧ min R E ≤ 0.4228 + √(1-T) := by
  refine ⟨ceiling_one external h hp hq he hr,
    ceiling_one external (h.mono fun _ k => k.flip) hq hp ?_ ht⟩
  intro v hv
  filter_upwards [he v hv] with t h
  rwa [mul_comm (P t:ℝ)]

open Lean in
run_cmd do
  for n in #[``ceiling_one, ``reliability] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
