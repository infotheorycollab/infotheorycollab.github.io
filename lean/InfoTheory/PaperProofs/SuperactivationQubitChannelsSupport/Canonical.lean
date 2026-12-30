import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.StatePair
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.RationalPauli
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

def PairExists : Prop :=
  ∃ (E F : Type) (_ : Fintype E) (_ : Fintype F) (_ : DecidableEq E) (_ : DecidableEq F)
    (_ : Nonempty E) (_ : Nonempty F) (N : Chan Bit Bit E) (L : Chan Bit Bit F),
    N.Q = 0 ∧ L.Q = 0 ∧ 0 < (N.tensor L).Q

def FixedExists : Prop :=
  ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Nonempty E)
    (N : Chan Bit Bit E), N.Q = 0 ∧ 0 < (N.tensor damping).Q

def RationalExists : Prop :=
  ∃ p : Fin 4 → ℚ, (∀ i, 0 < p i) ∧ ∃ hp : Weights (fun i => (p i : ℝ)),
    ¬ (Pauli _ hp).AD ∧ (Pauli _ hp).Q = 0

def StateExists : Prop :=
  ∃ ρ : Op (Bit × Bit), IsState ρ ∧ ¬ Filter.K ρ ∧ ¬ OneWay ρ

lemma fixed_pair_iff (h : SSW) : PairExists ↔ FixedExists := by
  constructor
  · rintro ⟨E,F,e,f,d,c,u,v,N,L,hn,hl,hp⟩
    rcases universal_pair h N L hn hl hp with hi|hi
    · exact ⟨E,e,d,u,N,hi⟩
    exact ⟨F,f,c,v,L,hi⟩
  rintro ⟨E,e,d,u,N,hn,hp⟩
  exact ⟨E,Bit,e,inferInstance,d,inferInstance,u,inferInstance,N,damping,hn,damping_zero,hp⟩

lemma fixed_rational_iff (crit : QubitCriterion)
    (c : Filter.Chen) (a : Filter.Axes) (d : Filter.ChoiAD) :
    FixedExists ↔ RationalExists := by
  constructor
  · rintro ⟨E,e,g,u,N,hn,hp⟩
    obtain ⟨p,hp',hna,_,_,_,hle⟩ := filter_replacement c a d N ((crit N).mp hp)
    obtain ⟨q,hq,hq',hqa,hqle⟩ := rational_pauli c d p hp' hna
    exact ⟨q,hq,hq',hqa,le_antisymm ((hqle.trans hle).trans_eq hn) (Pauli _ hq').Q_nonneg⟩
  rintro ⟨p,_,hp,he,hz⟩
  exact ⟨Fin 4,inferInstance,inferInstance,inferInstance,Pauli _ hp,hz,(crit _).mpr he⟩

lemma fixed_state_iff (crit : QubitCriterion) (d : Filter.ChoiAD) :
    FixedExists ↔ StateExists := by
  constructor
  · rintro ⟨E,e,g,u,N,hn,hp⟩
    exact ⟨N.choi,N.choi_state,Filter.not_K d ((crit _).mp hp),
      fun h => ((distills_choi N).mp h).ne' hn⟩
  rintro ⟨ρ,hρ,hk,h⟩
  obtain ⟨N,ha,hb,_⟩ := state_link crit d hρ
  exact ⟨Bit × Bit,inferInstance,inferInstance,inferInstance,N,
    le_antisymm (not_lt.mp (mt hb.mpr h)) N.Q_nonneg,(crit N).mpr (mt ha.mpr hk)⟩

theorem canonical (h : SSW) (crit : QubitCriterion)
    (c : Filter.Chen) (a : Filter.Axes) (d : Filter.ChoiAD) :
    (PairExists ↔ FixedExists) ∧ (FixedExists ↔ RationalExists) ∧
      (FixedExists ↔ StateExists) ∧ ∀ ρ : Op (Bit × Bit), IsState ρ →
      (OneWay (shared ρ damping.choi) ↔ ¬ Filter.K ρ) :=
  ⟨fixed_pair_iff h,fixed_rational_iff crit c a d,fixed_state_iff crit d,
   fun _ hρ => fixed_pair crit d hρ⟩


open Lean in
run_cmd do
  for n in #[``PairExists, ``FixedExists, ``RationalExists, ``StateExists, ``fixed_pair_iff, ``fixed_rational_iff, ``fixed_state_iff, ``canonical] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
