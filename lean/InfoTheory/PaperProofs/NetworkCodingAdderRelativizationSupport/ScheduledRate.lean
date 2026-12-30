import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Reprogram
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.SortSources
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.SequenceRate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

open Real Filter

theorem payload_fits {r : ℝ} (hr : 0 ≤ r) (hb : r*b ≤ 1) (t : ℕ) :
    messages t r ^ b ≤ 2^t := by
  have h := pow_le_pow_left₀ (by positivity) (msg_le t hr) b
  rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_assoc] at h
  have he := (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) t))
  rw [mul_one] at he
  have k := h.trans (rpow_le_rpow_of_exponent_le (by norm_num) he)
  rw [rpow_natCast] at k
  exact_mod_cast k

theorem good_count {ε : ℝ} (hm : 0 < M) (G : Finset (Msg K M)) (he : loss G ≤ ε) :
    (1-ε)*(M:ℝ)^K ≤ (G.card : ℝ) := by
  rw [loss,div_le_iff₀ (by positivity),card_compl,Nat.cast_sub (card_le_univ _)] at he
  simp only [Msg,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at he
  linarith

theorem Schedule.achieve (P : Schedule N b) (hk : 0 < K) {ε r R : ℝ}
    (he : 0 < ε) (hu : ε < 1) (hr : 0 ≤ r) (h : r < R) (hb : r*b ≤ 1)
    (ha : WithLoss (Free (N := N)) R (fun _ => ε)) :
    Exact (Free (N := N)) r := by
  refine ⟨hr,?_⟩
  filter_upwards [ha.2,size_eventual hk he hu hr h] with t ht hn
  obtain ⟨e,_,G,hd,hl⟩ := ht
  obtain ⟨w,hw,hg⟩ := sorted_sequence N hk (msg_pos t R) he hu (msg_pos t r) hn G
    (good_count (msg_pos t R) G hl)
  exact ⟨_,trivial,P.exact_code (payload_fits hr hb t) hw hd hg⟩

open Lean in
run_cmd do
  for n in #[``payload_fits, ``good_count, ``Schedule.achieve] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
