import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockActivate
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockLocalRule
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockLine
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

open scoped Topology
theorem exclude [Nonempty R] (N : Chan Bit Bit (Fin 4))
    (hn : (N.out 1).PosDef) (hp : (N.compl.out 1).PosDef)
    {m : ℕ} {A D : Op (R × Bit)} (hw : Witness N m A D) {t : ℝ} (ht : 0 < t) :
    ¬ MeasuredAt N (A + (t:ℂ) • D) A :=
  fun h => hw.2.2.2.1.not_ge (measured_line N hn hp hw.2.1 hw.2.2.1 ht h)

theorem against_line (N : Chan Bit Bit (Fin 4))
    (hn : (N.out 1).PosDef) (hp : (N.compl.out 1).PosDef)
    {m : ℕ} {A D : Op (Bit × Bit)} (hw : Witness N m A D)
    (had : Admissible A D) : ¬ SeparatelyMeasured N := by
  intro h
  obtain ⟨sa,ht,hl,hu⟩ := had
  obtain ⟨x,hx,hc,hf⟩ := ((_root_.Filter.eventually_mem_set.mpr
    (Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))).and
      (hu.filter_mono nhdsWithin_le_nhds)).exists
  have hs : IsState (A + (x:ℂ) • D) :=
    ⟨hf.posSemidef,by rw [trace_add,trace_smul,ht,smul_zero,add_zero,hw.1.2]⟩
  have he : trL (A + (x:ℂ) • D) = trL A := by
    have ht' : trL (A + (x:ℂ) • D) = trL A + trL ((x:ℂ) • D) := by
      ext i j
      simp [trL,Finset.sum_add_distrib]
    rw [ht',trL_scale,hl,smul_zero,add_zero]
  exact exclude N hn hp hw hx.1
    (h _ _ hs hw.1 hf hw.2.1 hc sa he)

theorem unmeasured (c : Filter.Chen) (a : Filter.Axes) (d : Filter.ChoiAD)
    (N : Chan Bit Bit E) (hn : ¬ N.AD) : ¬ SeparatelyMeasured N := by
  intro hh
  obtain ⟨p,hp,K,W,_,hw,hk,he,_,_,_,hr⟩ := align_pauli c a d N hn
  have h : BranchRule (Pauli p hp) N K W := fun A => congrFun he A
  have ht := (Filter.at_margin c N.choi_state (Filter.not_K d hn)).1
  obtain ⟨_,δ,hδ,A,D,hwit,had⟩ := perturb hp ht hr
  have hq := mix_weights hp ⟨hδ.1.le,hδ.2⟩
  exact against_line (Pauli _ hq) (by rw [unital];exact PosDef.one)
    (env_full hq (positive_mix hp hδ)) hwit had
    (noisy_rule hp hq hδ rfl h hw (fun j => (hk j).1) hh)
end Block
open Lean in
run_cmd do
  for n in #[``Block.exclude, ``Block.against_line, ``Block.unmeasured] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
