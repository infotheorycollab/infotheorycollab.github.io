import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.GainPositive
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

variable {G H O : Type} [Fintype G] [Fintype H] [Fintype O]
namespace Channel
variable (C : Channel A B X Y G H O D E) (U : Cloud X Y)

def trim (x : Point) (η : ℝ) : Point :=
  (max 0 (x.1-η),max 0 (x.2.1-η),x.2.2)

theorem trim_sum {a b t η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (he : 0 ≤ η) (h : a+b ≤ t+η) : max 0 (a-η) + max 0 (b-η) ≤ t := by
  simp only [max_def]
  split_ifs <;> linarith

theorem trim_diff {a b η : ℝ} (h : a ≤ b) :
    max 0 (b-η) - max 0 (a-η) ≤ b-a := by
  rw [sub_le_iff_le_add]
  have hx := le_max_right (0:ℝ) (a-η)
  have hy := le_max_left (0:ℝ) (a-η)
  exact max_le (by linarith) (by linarith)

/-- One Fano allowance per total rate suffices even for a vanishing private part. -/
theorem absorb {z x : Point} {r s η : ℝ} (he : 0 ≤ η)
    (hd : z.2.2.1 ≤ x.2.2.1) (hk : z.2.2.2 ≤ x.2.2.2)
    (hr : r ∈ Set.Icc 0 x.1) (hs : s ∈ Set.Icc 0 x.2.1)
    (hb : x.1-r+(shannonEntropy C.a-z.1) ≤ C.budget₁ U)
    (hc : x.2.1-s+(shannonEntropy C.b-z.2.1) ≤ C.budget₂ U)
    (h1 : r ≤ C.cut U C.first + η) (h2 : s ≤ C.cut U C.second + η)
    (h3 : r+s ≤ C.cut U C.tag + η) (h4 : total x ≤ C.joint U + η) :
    C.feasible U z (trim x η) := by
  refine ⟨le_max_left _ _,le_max_left _ _,hd,hk,max 0 (r-η),max 0 (s-η),
    ⟨le_max_left _ _,max_le_max le_rfl (sub_le_sub hr.2 le_rfl)⟩,
    ⟨le_max_left _ _,max_le_max le_rfl (sub_le_sub hs.2 le_rfl)⟩,
    (add_le_add_left (trim_diff hr.2) _).trans hb,
    (add_le_add_left (trim_diff hs.2) _).trans hc,
    max_le (C.cut_nonneg _ _) (sub_le_iff_le_add.mpr h1),
    max_le (C.cut_nonneg _ _) (sub_le_iff_le_add.mpr h2),
    trim_sum hr.1 hs.1 (C.cut_nonneg _ _) he h3,
    trim_sum (hr.1.trans hr.2) (hs.1.trans hs.2) (C.joint_nonneg _) he h4⟩
end Channel
open Lean in
run_cmd do
  for n in #[``Channel.trim, ``Channel.trim_sum, ``Channel.trim_diff, ``Channel.absorb] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
