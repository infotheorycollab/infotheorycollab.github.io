import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockSplit
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockNormalize
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockCompose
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

theorem local_rule [Nonempty J] {P : Chan Bit Bit L} {N : Chan Bit Bit E}
    {K W : J → Op Bit} (h : BranchRule P N K W)
    (hw : ∀ j, (W j)ᴴ * W j = 1) (hk : ∀ j, IsUnit (K j)) (hp : (P.compl.out 1).PosDef)
    (hn : SeparatelyMeasured N) : SeparatelyMeasured P := by
  intro C A _ ha hc hf sc sa he
  exact measured_descent h hw hp ha C (fun j => local_measured N hn (hk j) hf hc sa sc he)

theorem noisy_rule {p r : Fin 4 → ℝ} (hp : Weights p) (hr : Weights r)
    {δ : ℝ} (hδ : δ ∈ Ioc (0:ℝ) 1) (he : r = fun i => (1-δ)*p i + δ/4)
    {N : Chan Bit Bit E} {K W : Fin 4 → Op Bit} (h : BranchRule (Pauli p hp) N K W)
    (hw : ∀ j, (W j)ᴴ * W j = 1) (hk : ∀ j, IsUnit (K j))
    (hn : SeparatelyMeasured N) : SeparatelyMeasured (Pauli r hr) := by
  obtain ⟨q,_,hq,hb⟩ := Noise.depol_rule hp hr hδ he
  have ht : ∀ i, 0 < r i := by rw [he];exact positive_mix hp hδ
  refine local_rule (compose_rule hb h) ?_ ?_ (env_full hr ht) hn
  · rintro ⟨i,j⟩
    change (σ i * W j)ᴴ * (σ i * W j) = 1
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (σ i)ᴴ,
      sigma_star,sigma_sq,Matrix.one_mul,hw]
  · rintro ⟨i,j⟩
    refine (hk j).mul ?_
    rw [Noise.rootBranch,isUnit_iff_isUnit_det,det_smul,det_one,mul_one]
    exact (isUnit_iff_ne_zero.mpr
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hq i)).ne')).pow _
end Block
open Lean in
run_cmd do
  for n in #[``Block.local_rule, ``Block.noisy_rule] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
