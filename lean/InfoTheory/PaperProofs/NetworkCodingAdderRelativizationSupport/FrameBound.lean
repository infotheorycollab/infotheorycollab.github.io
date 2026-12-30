import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Cut
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.FloorRates
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Corner
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {D : MultiSourceDAG V 3} {cap : Edge V} {e : Encoder D M cap}

open Filter Real

theorem Frame.zero_bound (external : AKKN) (F : Frame D) (hp : F.prescribed e t)
    (hs : F.separate e) (ht : 0 < t) (hm : 0 < M) (hd : Decodes e univ) :
    rate t M ≤ threshold := by
  obtain ⟨f,g,h⟩ := F.resolves hp hs hm hd
  have hu : (univ : Finset (Msg 3 M)).image (tuple M) = univ := by
    ext x
    simp only [mem_image,mem_univ,true_and,iff_true]
    exact (tuple M).surjective x
  rw [hu] at h
  exact corner external ht hm h

theorem floor_rate_bound {R r : ℝ} (h : ∀ᶠ t : ℕ in atTop, rate t (messages t R) ≤ r) :
    R ≤ r := by
  by_contra! hr
  obtain ⟨u,hu,hu'⟩ := exists_between hr
  obtain ⟨t,ht,he,hn⟩ := (h.and ((floor_lower R u hu').and (eventually_gt_atTop 0))).exists
  apply hu.not_ge
  apply le_trans _ ht
  apply power_order hn
  rw [rate_power hn (msg_pos _ _)]
  linarith only [he,show 0 < (2:ℝ)^(u*t) by positivity]

theorem Frame.strong_converse (F : Frame D) {C : ℕ → Edge V} {R δ : ℝ} (hd : 0 < δ)
    (hl : ∀ t, C t F.left F.merge = 2^t)
    (h : ∀ᶠ t : ℕ in atTop, ∃ e : Encoder D (messages t R) (C t),
      F.rightLocal e ∧ ∃ S, Decodes e S ∧ loss S ≤ 1-δ) : R ≤ 1/2 := by
  apply strong_limit hd
  filter_upwards [h] with t ht
  obtain ⟨e,hr,S,hs,he⟩ := ht
  exact cut_weight F (hl t) hr hs (msg_pos _ _) he

open Lean in
run_cmd do
  for n in #[``Frame.zero_bound, ``floor_rate_bound, ``Frame.strong_converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
