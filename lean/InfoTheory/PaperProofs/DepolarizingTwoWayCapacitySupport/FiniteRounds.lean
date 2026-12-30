import Mathlib.Topology.Order.Lattice
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Tracking
import Mathlib.Topology.Semicontinuity.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Bell
open Filter Set
open scoped Topology

abbrev Box := ℝ × ℝ × ℝ × ℝ

def unpack (v : Box) : Bell := ⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩
def pack (x : Bell) : Box := (x.a,x.b,x.c,x.d)

def exitSet := {v : Box | (unpack v).simplex ∧ δ ≤ (unpack v).U}

theorem compact_exit : IsCompact exitSet := by
  have hc : IsClosed exitSet := by
    unfold exitSet simplex U unpack
    simp only [setOf_and]
    repeat' first | apply IsClosed.inter | apply isClosed_le <;> fun_prop | apply isClosed_eq <;> fun_prop
  apply (isCompact_Icc (a := ((0,0,0,0):Box)) (b := ((1,1,1,1):Box))).of_isClosed_subset hc
  rintro ⟨a,b,c,d⟩ ⟨⟨ha,hb,hc',hd,hs⟩,_⟩
  simp only [unpack] at ha hb hc' hd hs
  exact ⟨⟨ha,hb,hc',hd⟩,⟨by dsimp; linarith,by dsimp; linarith,
    by dsimp; linarith,by dsimp; linarith⟩⟩

theorem mem_exit : ((1,0,0,0):Box) ∈ exitSet := by
  norm_num [exitSet,unpack,simplex,U,δ]

structure Family (f : Box → Bell) : Prop where
  a : ContinuousOn (fun x => (f x).a) exitSet
  b : ContinuousOn (fun x => (f x).b) exitSet
  c : ContinuousOn (fun x => (f x).c) exitSet
  d : ContinuousOn (fun x => (f x).d) exitSet
  s : ∀ x ∈ exitSet, (f x).simplex

variable {f : Box → Bell}

theorem Family.prob (h : Family f) : ContinuousOn (fun x => (f x).success) exitSet :=
  ((h.a.add h.b).pow 2).add ((h.c.add h.d).pow 2)

theorem Family.step (h : Family f) : Family (fun x => (f x).step) := by
  have hn : ∀ x ∈ exitSet, (f x).success ≠ 0 := by
    intro x hx
    linarith [lower (h.s x hx)]
  exact ⟨((h.a.pow 2).add (h.b.pow 2)).div h.prob hn,
    ((continuousOn_const.mul h.c).mul h.d).div h.prob hn,
    ((h.c.pow 2).add (h.d.pow 2)).div h.prob hn,
    ((continuousOn_const.mul h.a).mul h.b).div h.prob hn,
    fun x hx => step_simplex (h.s x hx)⟩

theorem Family.entropy (h : Family f) : ContinuousOn (fun x => (f x).H) exitSet := by
  have a := Real.continuous_mul_log.comp_continuousOn h.a
  have b := Real.continuous_mul_log.comp_continuousOn h.b
  have c := Real.continuous_mul_log.comp_continuousOn h.c
  have d := Real.continuous_mul_log.comp_continuousOn h.d
  exact (((a.add b).add c).add d).neg.div_const _

theorem Family.round (h : Family f) (n : ℕ) : ContinuousOn (fun x => (f x).payoff n) exitSet := by
  induction n generalizing f with
  | zero =>
    simp only [payoff_zero,reward]
    exact continuousOn_const.sup (continuousOn_const.sub h.entropy)
  | succ n ih =>
    simp only [payoff_succ]
    exact (h.prob.div_const _).mul (ih h.step)

theorem family_unpack : Family unpack := by
  exact ⟨continuous_fst.continuousOn,(continuous_fst.comp continuous_snd).continuousOn,
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn,
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousOn,fun _ hv => hv.1⟩

theorem lower_semicontinuous : LowerSemicontinuousOn (fun x => (unpack x).yieldRate) exitSet := by
  apply lowerSemicontinuousOn_ciSup (f := fun n x => (unpack x).payoff n)
  · intro x hx
    exact ⟨1,by rintro _ ⟨i,rfl⟩; exact (payoff_bounds hx.1 i).2⟩
  exact fun n => (family_unpack.round n).lowerSemicontinuousOn

end Bell

open Lean in
run_cmd do
  for n in #[``Bell.compact_exit, ``Bell.mem_exit, ``Bell.Family.prob, ``Bell.Family.step, ``Bell.Family.entropy, ``Bell.Family.round, ``Bell.family_unpack, ``Bell.lower_semicontinuous] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
