import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Separate
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Scale
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {D : MultiSourceDAG V 3} {cap : Edge V} {e : Encoder D M cap}

def Frame.rightLocal (F : Frame D) (e : Encoder D M cap) :=
  ∀ x y : Msg 3 M, x 2 = y 2 → e.send x F.right F.merge = e.send y F.right F.merge

theorem cut_count (F : Frame D) (hl : cap F.left F.merge = 2^t)
    (hr : F.rightLocal e) {S : Finset (Msg 3 M)} (hd : Decodes e S) :
    S.card ≤ M * 2^t := by
  let f (x : Msg 3 M) : Fin M × Fin (2^t) :=
    (x 2,⟨e.send x F.left F.merge,hl ▸ e.fits x F.left F.merge⟩)
  have hi : Set.InjOn f S := by
    intro x hx y hy he
    exact F.cut hd hx hy (congrArg (fun z => z.2.val) he) (hr x y (congrArg Prod.fst he))
  simpa using (card_le_card_of_injOn f (fun _ _ => mem_univ _) hi :
    S.card ≤ (univ : Finset (Fin M × Fin (2^t))).card)

theorem cut_weight (F : Frame D) (hl : cap F.left F.merge = 2^t)
    (hr : F.rightLocal e) {S : Finset (Msg 3 M)} (hd : Decodes e S)
    (hm : 0 < M) {δ : ℝ} (he : loss S ≤ 1-δ) :
    δ*(M:ℝ)^2 ≤ 2^t := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast hm
  have hs : (S.card:ℝ) + Sᶜ.card = (M:ℝ)^3 := by
    have h := card_add_card_compl S
    simp only [Msg,Fintype.card_fun,Fintype.card_fin] at h
    exact_mod_cast h
  have hc : (S.card : ℝ) ≤ M*(2:ℝ)^t := by exact_mod_cast cut_count F hl hr hd
  have hu := (div_le_iff₀ (by positivity : 0 < (M:ℝ)^3)).mp he
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith only [hc,hu,hs]

open Lean in
run_cmd do
  for n in #[``Frame.rightLocal, ``cut_count, ``cut_weight] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
