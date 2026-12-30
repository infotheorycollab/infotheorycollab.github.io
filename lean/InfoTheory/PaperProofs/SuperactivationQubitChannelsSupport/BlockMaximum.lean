import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockSLD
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

def scores (W D : Op I) := {x : ℝ | ∃ G, G.IsHermitian ∧ score W D G = x}

theorem maximum {W D : Op I} (hw : IsStrictlyPos W) (hd : D.IsHermitian) :
    IsGreatest (scores W D) (fisher W D (1/2)) := by
  have hs : (1/2:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  obtain ⟨Y,hy⟩ := exists_solution hw D hs
  have hh := sld_hermitian hw hd hy
  rw [at_solution (invertible hw hs) hy,hd.eq]
  constructor
  · exact ⟨Y,hh,by simp [complete_square hy]⟩
  · rintro _ ⟨G,hg,rfl⟩
    rw [complete_square hy]
    exact sub_le_self _ (quadratic hw.posSemidef (hg.sub hh))

/-- The variational order stated via real upper bounds includes the case
where the right-hand supremum is infinite. -/
def Dominates (V E : Op I) {J : Type} [Fintype J] (W D : Op J) :=
  upperBounds (scores V E) ⊆ upperBounds (scores W D)

theorem dominates_iff {J : Type} [Fintype J] [DecidableEq J]
    {V E : Op I} {W D : Op J}
    (hv : IsStrictlyPos V) (he : E.IsHermitian)
    (hw : IsStrictlyPos W) (hd : D.IsHermitian) :
    Dominates V E W D ↔ fisher W D (1/2) ≤ fisher V E (1/2) := by
  have ha := maximum hv he
  have hb := maximum hw hd
  exact ⟨fun h => h ha.2 hb.1,fun h _ hu _ hx => (hb.2 hx).trans (h.trans (hu ha.1))⟩

end Block
open Lean in
run_cmd do
  for n in #[``Block.maximum, ``Block.dominates_iff] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
