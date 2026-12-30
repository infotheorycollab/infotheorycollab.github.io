import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.ADCapacity
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockComplete
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockShadow
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterReduction
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Padding
import Mathlib.Data.Nat.Log
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (N : Chan Bit Bit E)

def copyCount (m : ℕ) := 64 * Nat.clog 2 (16*(m+1))

def blockSize := copyCount ⌈1 / (4 * Filter.margin N.choi)⌉₊

def ActivatesOnTwo := ∃ τ : Op (Bit × Word (blockSize N)), IsState τ ∧ τ.rank = 2 ∧
    0 < (N.tensor (damping.power (blockSize N))).ic τ

lemma blockSize_pos : 0 < blockSize N := by
  unfold blockSize copyCount
  exact Nat.mul_pos (by decide) (Nat.clog_pos (by decide) (by omega))

lemma activates_regular (h : ActivatesOnTwo N) :
    0 < (N.tensor (damping.power (blockSize N))).Q1 ∧ 0 < (N.tensor damping).Q := by
  obtain ⟨τ,hτ,_,hp⟩ := h
  have ht := blockSize_pos N
  exact ⟨hp.trans_le (Chan.ic_le_Q1 _ hτ),
    (div_pos hp (by exact_mod_cast ht : 0 < (blockSize N:ℝ))).trans_le
      (N.padded_ic damping ht hτ)⟩

lemma activation_criterion (s : SSW) (h : ¬ N.AD → ActivatesOnTwo N) :
    0 < (N.tensor damping).Q ↔ ¬ N.AD := by
  exact ⟨fun hp ha => hp.ne' (ad_zero N s ha).2.1,
    fun hn => (activates_regular N (h hn)).2⟩

def Collapsed :=
    (N.AD ↔ Block.Shadow N) ∧
    (N.AD ↔ Block.PearsonComplete N) ∧
    (N.AD ↔ Block.CLN N) ∧
    (N.AD ↔ N.Qss = 0) ∧
    (N.AD ↔ (N.tensor damping).Q = 0) ∧
    (N.AD ↔ Block.SeparatelyMeasured N)

theorem collapse (s : SSW) (h : ¬ N.AD → ActivatesOnTwo N)
    (hm : ¬ N.AD → ¬ Block.SeparatelyMeasured N) : Collapsed N := by
  have hs : Block.SeparatelyMeasured N → N.AD := fun hρ => Classical.byContradiction fun hn => hm hn hρ
  have hp : Block.PearsonComplete N → N.AD := fun hc => hs (Block.restricted N hc)
  have ha : N.AD → Block.PearsonComplete N := fun h₀ => Block.shadow_pearson N (ad_shadow N h₀)
  refine ⟨⟨ad_shadow N,fun h₀ => hp (Block.shadow_pearson N h₀)⟩,⟨ha,hp⟩,
    ⟨ad_cln N,fun h₀ => hp (Block.cln_pearson N h₀)⟩,
    ⟨fun hn => (ad_zero N s hn).1,?_⟩,⟨fun hn => (ad_zero N s hn).2.1,?_⟩,
    ⟨fun hn => Block.restricted N (ha hn),hs⟩⟩
  · intro he
    by_contra hn
    exact ((activation_criterion N s h).mpr hn).not_ge ((upper s N).trans_eq he)
  intro he
  by_contra hn
  exact ((activation_criterion N s h).mpr hn).ne' he


open Lean in
run_cmd do
  for n in #[``copyCount, ``blockSize, ``ActivatesOnTwo, ``blockSize_pos, ``activates_regular, ``activation_criterion, ``Collapsed, ``collapse] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
