import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockAttenuate
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.AlignPauli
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

theorem split_fraction {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    let m := ⌈1/(4*t)⌉₊
    0 < m ∧ ∃ δ s : ℝ, δ ∈ Ioc (0:ℝ) 1 ∧ s ∈ Ioc (0:ℝ) 1 ∧
      (1-s)*(1-δ) = 1-t ∧ (4*m+1:ℝ)*(1-s) < 4*m := by
  intro m
  obtain ⟨hp,hq⟩ := ht
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hn : 1 ≤ 4*t*m := by
    rw [mul_comm (4*t)]
    exact (div_le_iff₀ (by positivity : 0 < 4*t)).mp (Nat.le_ceil _)
  let δ := t/(8*m)
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hδ : 0 < δ := by unfold δ; positivity
  have hdt : δ < t := (div_lt_iff₀ (by positivity : (0:ℝ)<8*m)).mpr
    (by nlinarith)
  have hh : 0 < 1-δ := by linarith
  have h8 : δ * (8*m) = t := div_mul_cancel₀ _ (by positivity)
  refine ⟨hm,δ,1-(1-t)/(1-δ),⟨hδ,by linarith⟩,⟨?_,?_⟩,?_,?_⟩
  · exact sub_pos.mpr ((div_lt_one hh).mpr (by linarith))
  · exact sub_le_self _ (div_nonneg (by linarith) hh.le)
  · rw [sub_sub_cancel,div_mul_cancel₀ _ hh.ne']
  · rw [sub_sub_cancel,← mul_div_assoc,div_lt_iff₀ hh]
    linarith

theorem positive_mix {p : Fin 4 → ℝ} (hp : Weights p) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) (i : Fin 4) : 0 < (1-t)*p i + t/4 :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hp.1 i))
    (div_pos ht.1 (by norm_num))

theorem mix_twice {δ s t : ℝ} (h : (1-s)*(1-δ)=1-t) (p : Fin 4 → ℝ) :
    (fun i => (1-t)*p i + t/4) = fun i => (1-s)*((1-δ)*p i + δ/4) + s/4 := by
  funext i
  rw [mul_add,← mul_assoc,h]
  linarith
end Block
open Lean in
run_cmd do
  for n in #[``Block.split_fraction, ``Block.positive_mix, ``Block.mix_twice] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
