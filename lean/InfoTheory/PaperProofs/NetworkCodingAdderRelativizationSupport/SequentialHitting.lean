import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.SequentialStep
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.SequenceBudget
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
variable {K M n L : ℕ} {q : ℝ}

open Real
variable {ε : ℝ}

theorem sequential_hitting (hk : 0 < K) (hm : 0 < M) (he : 0 < ε) (hu : ε < 1)
    (hn : 0 < n) (hb : n ≤ seqSize K M ε) (G : Finset (Msg K M))
    (hg : (1-ε)*(M:ℝ)^K ≤ (G.card : ℝ)) : HasSequence G n := by
  letI : NeZero M := ⟨hm.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  let q := ε^((K:ℝ)⁻¹)
  have hq : 0 < q := rpow_pos_of_pos he _
  have h₁ : q ≤ 1 := rpow_le_one he.le hu.le (by positivity)
  have h : q^K = ε := rpow_inv_natCast_pow he.le hk.ne'
  have hl : 0 < seqLength K M ε := Nat.succ_pos _
  have hc := (Nat.le_div_iff_mul_le hl).mp (hb.trans (min_le_right _ _))
  refine sequential_induction hq h₁ hc ?_ hk ?_ G ?_
  · apply le_trans (hb.trans (min_le_left _ _))
    apply Nat.ceil_mono
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by positivity),mul_comm,← h]
    exact seq_first hq h₁ K
  · have hm' : n ≤ M := (Nat.le_mul_of_pos_right n hl).trans hc
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hm') K) (by positivity))
      (seq_union hk hm hq h hu)
  · rwa [h]

theorem sequential_full (hk : 0 < K) (hm : 0 < M) (he : 0 < ε) (hu : ε < 1)
    (hl : seqLength K M ε ≤ M) (G : Finset (Msg K M))
    (hg : (1-ε)*(M:ℝ)^K ≤ (G.card : ℝ)) : HasSequence G (seqSize K M ε) :=
  sequential_hitting hk hm he hu (seq_size_pos hk hm hu hl) le_rfl G hg

open Lean in
run_cmd do
  for n in #[``sequential_hitting, ``sequential_full] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
