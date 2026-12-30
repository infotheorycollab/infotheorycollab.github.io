import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockStrict
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockHelper
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Collapse
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Matrix Set
open scoped Matrix Kronecker ComplexOrder ComplexConjugate
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
namespace Block
variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : ℕ}
variable {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
variable {R X B E : Type} [Fintype R] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq R] [DecidableEq X] [DecidableEq B] [DecidableEq E]

def Rooted (p : Fin 4 → ℝ) :=
  Real.sqrt (p 0) = Real.sqrt (p 1) + Real.sqrt (p 2) + Real.sqrt (p 3)

def Witness (N : Chan Bit Bit (Fin 4)) (m : ℕ) (A D : Op (R × Bit)) :=
  IsState A ∧ A.PosDef ∧ D.IsHermitian ∧ envF N A D < recF N A D ∧
    (4*m+1:ℝ)*envF N A D < 4*m*recF N A D

set_option maxHeartbeats 400000 in
theorem qubit_gain [Nonempty R] {p : Fin 4 → ℝ} (hp : Weights p) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    {A D : Op (R × Bit)} (hs : IsState A) (ha : A.PosDef) (hd : D.IsHermitian)
    (hz : trR D = 0)
    (hf : let N := Pauli _ (mix_weights hp (Ioo_subset_Icc_self ht))
          0 < recF N A D ∧ recF N A D = envF N A D) :
    let m := ⌈1/(4*t)⌉₊
    0 < m ∧ ∃ (δ : ℝ) (hδ : δ ∈ Ioc (0:ℝ) 1),
      Witness (Pauli _ (mix_weights hp ⟨hδ.1.le,hδ.2⟩)) m A D := by
  obtain ⟨hm,δ,s,hδ,hst,he,hk⟩ := split_fraction ht
  exact ⟨hm,δ,hδ,hs,ha,hd,strict_gap (mix_weights hp ⟨hδ.1.le,hδ.2⟩)
    (mix_weights hp (Ioo_subset_Icc_self ht)) (positive_mix hp hδ) hst
    (mix_twice he p) hs ha hd hz hf.1 hf.2 hk⟩

def PositiveTwo (N : Chan Bit Bit E) (n : ℕ) :=
  ∃ τ : Op (Bit × Word n), IsState τ ∧ τ.rank = 2 ∧ 0 < (N.tensor (damping.power n)).ic τ

theorem transfer {P : Chan Bit Bit L} {N : Chan Bit Bit E} (h : CompleteExact P N)
    {n : ℕ} (hp : PositiveTwo P n) : PositiveTwo N n := by
  obtain ⟨τ,hs,hr,hg⟩ := hp
  obtain ⟨ρ,hρ,he,hc⟩ := h (damping.power n) τ hs
  exact ⟨ρ,hρ,he.trans hr,hg.trans_le hc⟩
end Block
open Lean in
run_cmd do
  for n in #[``Block.Rooted, ``Block.Witness, ``Block.qubit_gain, ``Block.PositiveTwo, ``Block.transfer] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
