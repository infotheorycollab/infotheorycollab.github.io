import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockScores
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockBranches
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

theorem approximate {V F : Op I} {W D G : Op B}
    (h : Dominates V F W D) (hg : G.IsHermitian) {ε : ℝ} (he : 0 < ε) :
    ∃ H : Op I, H.IsHermitian ∧ score W D G - ε < score V F H := by
  by_contra! hm
  have hu : score W D G - ε ∈ upperBounds (scores V F) := by
    rintro _ ⟨H,hh,rfl⟩
    exact hm _ hh
  exact (sub_lt_self _ he).not_ge (h hu ⟨G,hg,rfl⟩)

theorem rotated {Z : Op I} (hz : Zᴴ*Z = 1) (W D G : Op I) :
    score (Z*W*Zᴴ) (Z*D*Zᴴ) G = score W D (Zᴴ*G*Z) := by
  have hh := mul_eq_one_comm.mp hz
  rw [← conjugate_score hz W D (Zᴴ*G*Z),Matrix.mul_assoc Zᴴ G Z,← Matrix.mul_assoc Z Zᴴ,hh,Matrix.one_mul,
    Matrix.mul_assoc G,hh,Matrix.mul_one]

theorem comparison [Nonempty J] {V F : J → Op L} {W D Z : J → Op I}
    (hz : ∀ j, (Z j)ᴴ * Z j = 1)
    (h : ∀ j, Dominates (V j) (F j) (W j) (D j)) {u : ℝ}
    (hu : ∀ H : J → Op L, (∀ j, (H j).IsHermitian) →
      ∑ j, score (V j) (F j) (H j) ≤ u) :
    u ∈ upperBounds (scores (∑ j, Z j * W j * (Z j)ᴴ) (∑ j, Z j * D j * (Z j)ᴴ)) := by
  rintro _ ⟨G,hg,rfl⟩
  rw [score_sum]
  let f := fun j => score (W j) (D j) ((Z j)ᴴ*G*Z j)
  simp_rw [rotated (hz _)]
  change ∑ j, f j ≤ u
  by_contra! hl
  have hn : (0:ℝ) < Fintype.card J := by positivity
  let ε := ((∑ j, f j) - u) / Fintype.card J
  have he : 0 < ε := div_pos (sub_pos.mpr hl) hn
  have hk (j : J) : ((Z j)ᴴ*G*Z j).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      hg.eq,Matrix.mul_assoc]
  choose H hh hh' using fun j => approximate (h j) (hk j) he
  have hs : ∑ j, (f j - ε) < ∑ j, score (V j) (F j) (H j) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hh' j
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show (Fintype.card J:ℝ) * ε = _ from mul_div_cancel₀ _ hn.ne',sub_sub_cancel] at hs
  exact hs.not_ge (hu H hh)
end Block
open Lean in
run_cmd do
  for n in #[``Block.approximate, ``Block.rotated, ``Block.comparison] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
