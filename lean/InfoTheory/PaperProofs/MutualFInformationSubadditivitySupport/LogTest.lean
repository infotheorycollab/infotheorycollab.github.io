import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Logs

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


theorem logs_R (k l : ℝ) (ha : Column p A) (hb : Column p B) :
    R (logs k l) p A B ↔
      (l-k)*(cross p A B*log (cross p A B)-cross p A B+1) ≤ 0 := by
  rw [R_cost]
  simp_rw [fun i => logs_cost k l (ha.1 i) (hb.1 i) (cross_pos ha hb)]
  simp only [fun i => show -(A i*B i)*(log (cross p A B)+2) = (-(log (cross p A B)+2))*(A i*B i) by ring,p.add,p.sub,p.const,p.mul,p.mul',ha.2,hb.2]
  unfold cross
  constructor <;> intro h <;> linarith only [h]

theorem log_slack {c : ℝ} (hc : 0 < c) (he : c ≠ 1) : 0 < c*log c-c+1 := by
  have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr hc) (by simpa using he)
  rw [Real.log_inv] at h
  have g := mul_lt_mul_of_pos_left h hc
  rw [mul_sub,mul_inv_cancel₀ hc.ne'] at g
  linarith

theorem logs_subadd {k l : ℝ} (h : l ≤ k) : Subadd (logs k l) := by
  refine Four.subadd ?_ (fun _ hx => (logs_deriv k l hx).differentiableAt)
  intro X _ hx p A B ha hb
  rw [logs_R k l ha hb]
  apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
  rcases eq_or_ne (cross p A B) 1 with e|e
  · simp [e]
  exact (log_slack (cross_pos ha hb) e).le

theorem logs_required {k l : ℝ} (h : Subadd (logs k l)) : l ≤ k := by
  let A : Bool → ℝ := pair (1/2) (3/2)
  have ha : Column fair A := by
    constructor
    · intro i; cases i <;> norm_num [A,pair]
    · rw [fair_E];norm_num [A,pair]
  have he : cross fair A A ≠ 1 := by
    rw [cross,fair_E]
    norm_num [A,pair]
  have hf : Four (logs k l) := Binary.four_smooth (Subadd.binary h)
    (fun _ hx => (logs_deriv k l hx).differentiableAt) (logs_one k l) (logs_second k l).differentiableAt
  have g := (logs_R k l ha ha).mp (hf (by norm_num) fair A A ha ha)
  by_contra! h'
  exact g.not_gt (mul_pos (sub_pos.mpr h') (log_slack (cross_pos ha ha) he))

theorem jeffreys_subadd : Subadd (fun x => (x-1)*log x) := by
  rw [show (fun x : ℝ => (x-1)*log x) = logs 1 1 by ext; simp [logs]]
  exact logs_subadd le_rfl

open Lean in
run_cmd do
  for n in #[``logs_R, ``log_slack, ``logs_subadd, ``logs_required, ``jeffreys_subadd] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
