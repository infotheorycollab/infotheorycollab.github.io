import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Information

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer

variable {Ω X Z B U V D : Type} [Fintype Ω] [Fintype X] [Fintype Z] [Fintype B]
  [Fintype U] [Fintype V] [Fintype D]

/-- The sufficient finite-block identities. D denotes the pair (T,B).
The equality for D follows by independence of T. -/
structure State (P : ProbDist Ω) (x : Ω → X) (z : Ω → Z) (b : Ω → B)
    (u : Ω → U) (v : Ω → V) (d : Ω → D) : Prop where
  hidden : info P u (pair x z) = 0
  additive : info P x b = H P b - H P z
  independent : info P x d = info P x b
  broadcast : Det b d
  compress : Det v d
  noise : Det z (pair b x)
  output : Det b (pair z x)

variable {P : ProbDist Ω} {x : Ω → X} {z : Ω → Z} {b : Ω → B}
    {u : Ω → U} {v : Ω → V} {d : Ω → D} (h : State P x z b u v d)

include h

theorem cuts :
    info P x (pair u v) ≤ H P v ∧
    info P x (pair u v) ≤ info P x b + given P u d ∧
    info P x (pair u v) ≤ info P x v + given P u v := by
  refine ⟨by linarith [single_shot P x u z v h.hidden, cinfo_nonnegative P z v x,
    info_nonnegative P u v], ?_, ?_⟩
  · have e : info P x (pair u v) ≤ info P x (pair u d) :=
      info_le P _ _ _ fun i j hij =>
        Prod.ext (congrArg (@Prod.fst U D) hij) (h.compress i j (congrArg Prod.snd hij))
    rw [info_chain P x u d, h.independent, cinfo_flip] at e
    exact e.trans (add_le_add le_rfl (cinfo_bound _ _ _ _))
  · rw [info_chain P x u v, cinfo_flip]
    exact add_le_add le_rfl (cinfo_bound _ _ _ _)

theorem output_identity :
    info P v b = info P x v + cinfo P z v x := by
  have h0 : cinfo P x d b = 0 := by
    rw [cinfo_det P x d b h.broadcast, h.independent, sub_self]
  have hm : cinfo P x v b = 0 :=
    le_antisymm ((cinfo_le P x v b d h.compress).trans_eq h0) (cinfo_nonnegative _ _ _ _)
  have he : given P v (pair z x) = given P v (pair b x) :=
    le_antisymm
      (given_le P v fun i j e => Prod.ext (h.output i j e) (congrArg (@Prod.snd Z X) e))
      (given_le P v fun i j e => Prod.ext (h.noise i j e) (congrArg (@Prod.snd B X) e))
  have hf : given P v (pair x b) = given P v (pair b x) := by
    unfold given
    rw [H_flip P x b]
    congr 1
    apply H_eq
    simp [pair, and_comm]
  rw [cinfo_flip] at hm
  rw [cinfo_flip, info_flip P x v, info_eq P v x, info_eq P v b]
  unfold cinfo at *
  linarith

/-- Quantitative face rigidity. All quantities are block totals. A common
slack controls every loss, so the argument applies unchanged to sequences. -/
theorem finite_rigidity {L R e : ℝ}
    (hb : H P b ≤ L) (hu : H P u ≤ R + e)
    (hx : H P x ≤ L - H P z + R + e)
    (hr : L - H P z + R - e ≤ info P x (pair u v)) :
    L - 2*e ≤ H P b ∧
    R - e ≤ H P u ∧ info P u d ≤ 2*e ∧
    L - H P z - 2*e ≤ info P x v ∧ info P x v ≤ L - H P z ∧
    cinfo P x d v ≤ 2*e ∧
    R - e ≤ given P x v ∧ given P x v ≤ R + 3*e ∧
    info P u v ≤ 2*e ∧ given P u (pair x v) ≤ 2*e ∧
    R - e ≤ given P v b ∧
    L - H P z + R - e + cinfo P z v x ≤ H P v := by
  obtain ⟨_, h₁, h₂⟩ := cuts h
  have hd := given_le_H P u d
  have hv := given_le_H P u v
  have h₃ := info_le P x v d h.compress
  have h₄ := h.independent
  have h₅ := h.additive
  have h₆ := cinfo_det P x d v h.compress
  have h₇ := info_chain P x u v
  rw [cinfo_flip, cinfo] at h₇
  have h₈ := info_eq P u d
  have h₉ := info_eq P u v
  have ha := info_eq P x v
  have hc := info_eq P x (pair u v)
  have he := given_nonneg P x (pair u v)
  have hf := single_shot P x u z v h.hidden
  have hg := info_nonnegative P u v
  have hi := output_identity h
  have hj := info_eq P v b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith


open Lean in
run_cmd do
  for n in #[``cuts, ``output_identity, ``finite_rigidity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
