import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.LiftLimit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Lift
open Matrix Real Set Filter Measured
open scoped Classical Matrix MatrixOrder ComplexOrder Topology ComplexConjugate
variable {U D G : Type} [Fintype U] [Fintype D] [DecidableEq U] [DecidableEq D]

def transform (a x : ℝ) := log x / (a-1) / log 2

lemma transform_lt {a x y : ℝ} (ha : 1 < a) (hx : 0 < x) (h : x < y) :
    transform a x < transform a y :=
  div_lt_div_of_pos_right (div_lt_div_of_pos_right (Real.log_lt_log hx h) (sub_pos.mpr ha))
    (Real.log_pos one_lt_two)

def traces (V : G → Matrix D U ℂ) (a : ℝ) :=
  {x | ∃ g r, r ∈ Renyi.unit a ∧ trPower a (weighted (V g) r) = x}

lemma traceScore (V : G → Matrix D U ℂ) {a : ℝ} (ha : 1 < a) :
    range (val V a) = transform a '' traces V a := by
  rw [range_val]
  ext x
  constructor
  · rintro ⟨g,p,hp,rfl⟩
    exact ⟨_,⟨g,_,root_in ha hp,rfl⟩,(score_eq _ ha hp).symm⟩
  rintro ⟨_,⟨g,r,hr,rfl⟩,rfl⟩
  rw [← Renyi.lift ha] at hr
  obtain ⟨p,hp,rfl⟩ := hr
  exact ⟨g,p,hp,score_eq _ ha hp⟩

lemma positive {V : G → Matrix D U ℂ} (h : ∀ g, UnitColumns (V g)) {a x : ℝ}
    (ha : 1 < a) (hx : x ∈ traces V a) : 0 < x := by
  obtain ⟨g,r,hr,rfl⟩ := hx
  exact one_pos.trans_le (lower (h g) ha hr)

variable [Nonempty U] [Nonempty G] [Fintype G]

theorem trace_max (V : G → Matrix D U ℂ) (h : ∀ g, UnitColumns (V g)) {a : ℝ}
    (ha : 1 < a) :
    IsGreatest (traces V a) (sSup (traces V a)) ∧
    gamma V a = transform a (sSup (traces V a)) := by
  have hm := maximum V h a ha.le
  rw [traceScore V ha] at hm
  obtain ⟨x,hx,he⟩ := hm.1
  have hs : IsGreatest (traces V a) x := by
    refine ⟨hx,?_⟩
    intro y hy
    by_contra! hxy
    exact (transform_lt ha (positive h ha hx) hxy).not_ge
      ((hm.2 (mem_image_of_mem _ hy)).trans_eq he.symm)
  rw [hs.csSup_eq]
  exact ⟨hs,he.symm⟩

lemma gamma_eq {V : G → Matrix D U ℂ} (h : ∀ g, UnitColumns (V g))
    {a x : ℝ} (ha : 1 < a) (hx : IsGreatest (traces V a) x) :
    gamma V a = transform a x := by
  rw [(trace_max V h ha).2,hx.csSup_eq]

open Lean in
run_cmd do
  for n in #[``transform, ``transform_lt, ``traces, ``traceScore, ``positive, ``trace_max, ``gamma_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Lift
end
