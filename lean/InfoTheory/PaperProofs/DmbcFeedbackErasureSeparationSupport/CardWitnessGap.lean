import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardWitnessDet

/-! The second separation witness: deterministic versus stochastic descriptions. -/
namespace InfoTheory.PaperProofs.Dmbc.Witness
noncomputable section
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical
variable {Z U : Type} [Fintype Z] [Fintype U] (p : ProbDist Z)

theorem stat_one (i : Bool) :
    Pair.t (Y := fun _ => Bool) (p.prod D38) proj i = 1 := by
  let P := p.prod D38
  let x := fun w : Z × BB => proj i w.2
  let y := fun w : Z × BB => proj (!i) w.2
  let u := Pair.stat P Prod.fst x y
  let z := fun w : Z × BB => (u w,w.1)
  have he := dsbs_base p
  rw [Pair.base_pair] at he
  have hx : Hc P x Prod.fst = 1 := congrFun (congrArg Prod.snd he) i
  refine le_antisymm ((Pair.statistic_bound P Prod.fst x y).trans_eq hx) ?_
  apply deterministic p u
  have hd : Hc P Prod.snd Prod.fst - Hc P Prod.snd z = Hc P u Prod.fst :=
    Pair.hc_function P Prod.snd Prod.fst u (fun b a =>
      Pair.posterior (Pair.joint P Prod.fst x y) (proj i b,a)) (fun _ _ => rfl)
  have hd' : Hc P x Prod.fst - Hc P x z = Hc P u Prod.fst :=
    Pair.hc_function P x Prod.fst u (fun b a =>
      Pair.posterior (Pair.joint P Prod.fst x y) (b,a)) (fun _ _ => rfl)
  have hh : Hc P Prod.snd Prod.fst = Hc P y z + Hc P x Prod.fst := by
    rw [Pair.pair_hc proj recover P Prod.snd Prod.fst i,Hc_chain]
    exact congrArg (fun r => r + Hc P x Prod.fst) (Pair.statistic_sufficient P Prod.fst x y).symm
  have hr : Hc P x z + Hc P y z - Hc P Prod.snd z = 0 := by linarith
  change residualMI P Prod.snd z = 0
  unfold residualMI
  unfold x y at hr
  cases i
  · exact hr
  · rw [add_comm] at hr
    exact hr

def pipe := 1 - binaryEntropy (1/8)

theorem cost_lt_pipe : cost < pipe := by
  have h := Real.strictConcave_binEntropy.2
    (show (1:ℝ)/8 ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
    (show (3:ℝ)/8 ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num) (by norm_num)
    (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1:ℝ)/2 * (1/8) + 1/2 * (3/8) = 1/4 by norm_num] at h
  unfold cost pipe
  rw [Known.binaryEntropy_eq_binEntropy (by norm_num) (by norm_num),
    Known.binaryEntropy_eq_binEntropy (by norm_num) (by norm_num),
    Known.binaryEntropy_eq_binEntropy (by norm_num) (by norm_num)]
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  field_simp
  linarith

theorem pipe_lt_one : pipe < 1 := by
  apply sub_lt_self
  rw [Known.binaryEntropy_eq_binEntropy (by norm_num) (by norm_num)]
  exact div_pos (Real.binEntropy_pos (by norm_num) (by norm_num)) (Real.log_pos (by norm_num))

theorem no_deterministic (K : Z × BB → U)
    (h : condMutualInfo ((p.prod D38).map fun w => (w.2.1,w.2.2,K w,w.1)) = 0) :
    pipe < Hc (p.prod D38) Prod.snd Prod.fst -
      Hc (p.prod D38) Prod.snd (fun w => (K w,w.1)) :=
  pipe_lt_one.trans_le (deterministic_price p K h)

theorem sum_capacity :
    sumCap (region 0 pipe (tuples (Y := fun _ => Bool) (p.prod D38) proj)) =
      2 - binaryEntropy (1/8) - binaryEntropy (3/8) := by
  have hc : 0 ≤ pipe := sub_nonneg.mpr (Known.binaryEntropy_le_one (by norm_num) (by norm_num))
  have he := Pair.gain_opt (p.prod D38) proj 0 pipe recover (fun _ => le_rfl) hc
  obtain ⟨a,ha,ht,he'⟩ := price_attained p
  have hl := he.2 ⟨a,⟨ha,he'.trans_le cost_lt_pipe.le⟩,ht⟩
  have hu := (Pair.gain_upper (p.prod D38) proj 0 pipe recover (fun _ => le_rfl) hc).trans
    (min_le_right _ _)
  have e := le_antisymm hu hl
  rw [Pair.gain,dsbs_J] at e
  simp only [Pi.zero_apply,pipe] at e ⊢
  linarith

open Lean in
run_cmd do
  for decl in [``stat_one, ``cost_lt_pipe, ``no_deterministic, ``sum_capacity] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.Dmbc.Witness
