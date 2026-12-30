import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Operational
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Filter
namespace Operational
variable {X Z T Y U : Type} [Fintype X] [Fintype Z] [Fintype T]
    (p : ProbDist X) (W : X → ProbDist Z) (V : X → ProbDist T)
    (d : X → Y → ℝ) (e : X → U → ℝ)

def one (D : ℝ) := {R : ℝ | 0 ≤ R ∧ ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop,
  ∃ m ≤ cap n (R+a), ∃ (f : Word X n → Fin m) (u : Fin m → Word Z n → Word Y n),
    loss p W d n (fun x => u (f x)) ≤ n*(D+a)}

theorem reduce {R D F : ℝ} (h : R ∈ rates p W V d e D F) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, ∃ m ≤ cap n (R+a), 0 < m ∧ common p W V d e n m (D+a) (F+a) := by
  filter_upwards [h.2 (a/3) (by positivity)] with n hn
  obtain ⟨f,u,v,hu,hv⟩ := combine p W V d e hn
  have ht := triple n h.1 (show 0 ≤ a/3 by positivity)
  rw [show R+3*(a/3)=R+a by ring] at ht
  refine ⟨_,ht,mul_pos (mul_pos (cap_pos _ _) (cap_pos _ _)) (cap_pos _ _),f,u,v,?_,?_⟩
  · exact hu.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  · exact hv.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

theorem project {R D F : ℝ} (h : R ∈ rates p W V d e D F) :
    R ∈ one p W d D ∧ R ∈ one p V e F := by
  constructor
  · refine ⟨h.1,fun a ha => ?_⟩
    filter_upwards [reduce p W V d e h ha] with n hn
    obtain ⟨m,hm,_,f,u,v,hu,hv⟩ := hn
    exact ⟨m,hm,f,u,hu⟩
  · refine ⟨h.1,fun a ha => ?_⟩
    filter_upwards [reduce p W V d e h ha] with n hn
    obtain ⟨m,hm,_,f,u,v,hu,hv⟩ := hn
    exact ⟨m,hm,f,v,hv⟩

theorem converse {D F : ℝ} (h : (rates p W V d e D F).Nonempty) :
    max (sInf (one p W d D)) (sInf (one p V e F)) ≤ sInf (rates p W V d e D F) := by
  apply le_csInf h
  intro R hr
  obtain ⟨ha,hb⟩ := project p W V d e hr
  exact max_le (csInf_le ⟨0,fun _ hy => hy.1⟩ ha) (csInf_le ⟨0,fun _ hy => hy.1⟩ hb)

end Operational

open Lean in
run_cmd do
  for n in #[``Operational.reduce, ``Operational.project, ``Operational.converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
