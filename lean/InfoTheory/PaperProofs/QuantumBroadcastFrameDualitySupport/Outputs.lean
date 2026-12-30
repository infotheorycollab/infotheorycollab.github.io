import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Fiber
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Conclusions

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
open Set Spectral Measured
open scoped Classical
variable {L X Y : Type} {d : ℕ} [Fintype L] [Fintype X] [Nonempty X] [Fintype Y]
variable (N : Channel X Y d)

def out : Ensemble X (Fin d) :=
  ⟨fun x => (N.state x).mat,fun x => (N.state x).posSemidef,fun x => (N.state x).trace_one⟩

def level (p : X → ℝ) := -((out N).objective p + energy p) / Real.log 2

lemma level_wire (p : ProbDist X) : level N p.pmf = S p (second N id) := by
  rw [entropy_wire,level,Ensemble.objective,sub_add_cancel]
  rfl

theorem output_max : IsGreatest (outputs N) (sSup (outputs N)) := by
  have he : outputs N = (level N) '' stdSimplex ℝ X := by
    ext t
    constructor
    · rintro ⟨A,inst,p,x,rfl⟩
      let q := ProbDist.map x p
      refine ⟨q.pmf,⟨q.nonneg,q.sum_one⟩,?_⟩
      rw [level_wire,show second N x = (second N id).pull x from rfl,entropy_push]
    rintro ⟨p,hp,rfl⟩
    let q : ProbDist X := ⟨p,hp.1,hp.2⟩
    exact ⟨X,_,q,id,(level_wire N q).symm⟩
  have hn : (outputs N).Nonempty := ⟨_,X,_,ProbDist.uniform,id,rfl⟩
  have hc : IsCompact (outputs N) := by
    rw [he]
    have hh : Continuous (energy (I:=X)) := by
      apply continuous_finsetSum
      intro i _
      exact Real.continuous_mul_log.comp (continuous_apply i)
    exact (isCompact_stdSimplex ℝ X).image_of_continuousOn
      (((out N).cont.add hh.continuousOn).neg.div_const _)
  exact ⟨hc.sSup_mem hn,fun _ ht => le_csSup hc.bddAbove ht⟩

theorem sum_chain (c : CodingLaws N) (b : Bounds) (hp : productLaw (X:=X))
    (ht : tagLaw (X:=X)) (hr : ∀ (A : Type) [Fintype A] (p : ProbDist A), RegisterLaws p) :
    Γ N 1 ≤ regularized N ∧ regularized N ≤ sSup (gaps N) ∧
    (∀ r ∈ marton N, r.1+r.2 ≤ sSup (outputs N) + Γ N 1) ∧
    (∀ r ∈ capacity N, r.1+r.2 ≤ sSup (outputs N) + regularized N) := by
  let h : RegularInputs N := ⟨c.entropy,hp,bounded_gaps c b⟩
  have hx := limit_chain N h
  refine ⟨hx.1,hx.2.1,fun r hmem => ?_,fun r hmem => ?_⟩
  · exact marton_upper N h hr (output_max N).2 hmem
  exact sum_capacity N c h ht (output_max N).2 hmem

theorem local_additivity (p : ProbDist L) (c : CodingLaws N) (b : Bounds)
    (hp : productLaw (X:=X)) (h : preparation N p)
    (xs : List (Input L X)) (hx : ∀ x ∈ xs, localInput N x) :
    score N p xs ≤ (xs.map (sourceGap N p)).sum ∧
      (xs.map (sourceGap N p)).sum ≤ xs.length * Γ N 1 := by
  have he := c.entropy _ p
  refine local_bound N p h he xs hx _ fun x =>
    le_csSup (bounded N ⟨c.entropy,hp,bounded_gaps c b⟩ 1) ⟨L,_,p,[x],rfl,?_⟩
  simp [score,sourceGap,block,he.right]

open Lean in
run_cmd do
  for n in #[``output_max,``sum_chain,``local_additivity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
end
