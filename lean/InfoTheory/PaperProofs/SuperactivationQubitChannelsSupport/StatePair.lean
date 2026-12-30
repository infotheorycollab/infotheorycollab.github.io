import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.ChannelLift
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Partner
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {A B C D X Y E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq X] [DecidableEq Y] [DecidableEq E] [DecidableEq F]

/-- Positivity criterion used by the state-channel translation. -/
def QubitCriterion : Prop :=
  ∀ {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z] (N : Chan Bit Bit Z),
    0 < (N.tensor damping).Q ↔ ¬ N.AD

lemma choi_post (N : Chan Bit Bit E) : Postselect N.choi ↔ 0 < N.Q := by
  rw [← distills_iff N.choi_state,distills_choi]

lemma unit_helper (K : Op Bit) (hu : IsUnit K) : IsUnit (K ⊗ₖ (1 : Op Bit)) := by
  rw [isUnit_iff_isUnit_det,det_kronecker,det_one,one_pow,mul_one]
  exact ((isUnit_iff_isUnit_det K).mp hu).pow _

lemma state_link (crit : QubitCriterion) (d : Filter.ChoiAD)
    {ρ : Op (Bit × Bit)} (h : IsState ρ) :
    ∃ N : Chan Bit Bit (Bit × Bit), (Filter.K ρ ↔ N.AD) ∧ (OneWay ρ ↔ 0 < N.Q) ∧
      (OneWay (shared ρ damping.choi) ↔ 0 < (N.tensor damping).Q) := by
  obtain ⟨K,N,hk,he⟩ := local_channel h d
  refine ⟨N,?_,?_,?_⟩
  · constructor
    · intro hρ
      rcases hk with hu|hn
      · apply (d N).mpr
        refine ⟨N.choi_state,?_⟩
        have hx : Filter.Ext (alice K⁻¹ ρ) := hρ.2.localize K⁻¹ (V:=1) (by simp)
        rw [he,alice_mul,Matrix.nonsing_inv_mul K ((isUnit_iff_isUnit_det K).mp hu)] at hx
        simpa [alice] using hx
      exact hn
    intro hn
    refine ⟨h,?_⟩
    rw [he]
    exact ((d N).mp hn).2.localize K (V:=1) (by simp)
  · rw [distills_iff h,he,← choi_post]
    refine ⟨post_mono _,?_⟩
    intro hp
    rcases hk with hu|hn
    · exact (post_equiv _ hu _).mpr hp
    exact False.elim ((crit N).mp (((choi_post N).mp hp).trans_le
      (Dom.capacity (N:=N) (L:=N.tensor damping) (N.append_dom damping))) hn)
  rw [distills_iff (shared_state h damping.choi_state),he,shared_alice,shared_choi]
  have hd : Postselect (N.tensor damping).choi ↔ 0 < (N.tensor damping).Q := by
    rw [← distills_iff (N.tensor damping).choi_state,distills_choi]
  refine ⟨fun h' => hd.mp (post_mono _ h'),fun hp => ?_⟩
  have hu := hk.resolve_right ((crit N).mp hp)
  exact (post_equiv _ (unit_helper K hu) _).mpr (hd.mpr hp)

theorem fixed_pair (crit : QubitCriterion) (d : Filter.ChoiAD)
    {ρ : Op (Bit × Bit)} (h : IsState ρ) :
    OneWay (shared ρ damping.choi) ↔ ¬ Filter.K ρ := by
  obtain ⟨N,hk,_,hp⟩ := state_link crit d h
  rw [hp,crit,hk]


open Lean in
run_cmd do
  for n in #[``QubitCriterion, ``choi_post, ``unit_helper, ``state_link, ``fixed_pair] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
