import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityCapacity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
open InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


theorem modulus_formula {m : ℕ} (h : 2 ≤ m) (δ : ℝ) :
    modulus m δ = binaryEntropy (min δ (1-1/(m:ℝ))) +
      min δ (1-1/(m:ℝ))*log2 ((m:ℝ)-1) := by
  rw [modulus,if_pos h,phi_eq_fanoFn_min h,fanoFn]

theorem capacity_continuity [Nonempty X] [Nonempty Z] {K : ℕ} [NeZero K]
    {D : Fin K → Type} [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
    {W W' : ∀ j, DMC X (D j)} {E E' : DMC X Z} {δ : Fin K → ℝ} {η : ℝ}
    (h : ∀ j, Close (W j) (W' j) (δ j)) (g : Close E E' η) :
    |capacity W E - capacity W' E'| ≤ 2*receiverMod D δ + 2*modulus (Fintype.card Z) η := by
  have H := capacity_close h g
  linarith [abs_nonneg (capacity W E - capacity W' E')]

theorem fixed_auxiliary [Nonempty Y] [Nonempty B] [Nonempty Z]
    {W W' : DMC X Y} {V V' : DMC X B} {E E' : DMC X Z} {δ ξ η : ℝ}
    (h : Close W W' δ) (g : Close V V' ξ) (he : Close E E' η) (p : Aux X) :
    |(info₁ W p-info₁ E p)-(info₁ W' p-info₁ E' p)| ≤
      2*modulus (Fintype.card Y) δ + 2*modulus (Fintype.card Z) η ∧
    |(info₂ V p-info₂ E p)-(info₂ V' p-info₂ E' p)| ≤
      2*modulus (Fintype.card B) ξ + 2*modulus (Fintype.card Z) η := by
  constructor
  · have h₁ := first_gap h he p
    linarith [abs_nonneg ((info₁ W p-info₁ E p)-(info₁ W' p-info₁ E' p))]
  · have h₂ := second_gap g he p
    linarith [abs_nonneg ((info₂ V p-info₂ E p)-(info₂ V' p-info₂ E' p))]

open Lean in
run_cmd do
  for n in #[``capacity_continuity, ``fixed_auxiliary, ``YAG_continuity, ``modulus_formula] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
end
