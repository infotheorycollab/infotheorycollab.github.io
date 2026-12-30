import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityCouple
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityFano
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
open InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


variable [Nonempty Y] {W W' : DMC X Y} {δ : ℝ}

theorem block_diff (h : Close W W' δ) (p : Prefix X) :
    blockInfo W p - blockInfo W' p ≤ p.n * modulus (Fintype.card Y) δ := by
  let D := paired W W'
  let T := transmitted (D.power p.n) p.law
  let P := T.map fun t => (t.1, Prod.fst ∘ t.2, Prod.snd ∘ t.2)
  have first : P.map (fun t => (t.1,t.2.1)) = transmitted (W.power p.n) p.law := by
    unfold P
    rw [map_comp_eq]
    exact transmitted_push _ _ (fun y => Prod.fst ∘ y)
      (push_power D W Prod.fst (paired_left W W')) p.law
  have second : P.map (fun t => (t.1,t.2.2)) = transmitted (W'.power p.n) p.law := by
    unfold P
    rw [map_comp_eq]
    exact transmitted_push _ _ (fun y => Prod.snd ∘ y)
      (push_power D W' Prod.snd (paired_right W W')) p.law
  unfold blockInfo
  rw [← first,← second]
  refine (info_diff_le P).trans (product_fano _ ?_)
  intro i
  unfold P
  rw [← map_right,map_comp_eq,map_comp_eq]
  exact coord_err h p i

theorem block_close (h : Close W W' δ) (p : Prefix X) :
    |blockInfo W p - blockInfo W' p| ≤ p.n * modulus (Fintype.card Y) δ := by
  have hr : Close W' W δ := fun x => (tvDistance_comm _ _).trans_le (h x)
  exact abs_le.mpr ⟨by linarith [block_diff hr p],block_diff h p⟩

theorem block_bound (W : DMC X Y) (p : Prefix X) :
    blockInfo W p ≤ p.n * log2 (Fintype.card Y) := by
  let P := transmitted (W.power p.n) p.law
  have H := shannonEntropy_le_log2_card P.snd
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log2,Real.log_pow,mul_div_assoc] at H
  have h := shannonEntropy_map_le Prod.fst P
  change mutualInfo P ≤ _
  unfold mutualInfo
  rw [map_left] at h
  unfold log2
  linarith

open Lean in
run_cmd do
  for n in #[``block_diff, ``block_close, ``block_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
end
