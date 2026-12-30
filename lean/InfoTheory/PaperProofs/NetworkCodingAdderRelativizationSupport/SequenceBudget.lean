import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Budget
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
variable {K M n L : ℕ} {q : ℝ}

open Real
variable {ε : ℝ}

def seqLength (K M : ℕ) (ε : ℝ) := ⌊(K:ℝ)^2 * log M / log (1/ε)⌋₊ + 1

def seqSize (K M : ℕ) (ε : ℝ) :=
  min ⌈(1-ε)/(K:ℝ)*M⌉₊ (M / seqLength K M ε)

theorem seq_union (hk : 0 < K) (hm : 0 < M) (hq : 0 < q) (h : q^K = ε)
    (he : ε < 1) : (M:ℝ)^K*q^(seqLength K M ε) < 1 := by
  have hp : 0 < ε := h ▸ pow_pos hq K
  have hl : 0 < log (1/ε) := by rw [one_div,log_inv]; exact neg_pos.mpr (log_neg hp he)
  have hw : (K:ℝ)^2 * log M < seqLength K M ε * log (1/ε) := by
    apply (div_lt_iff₀ hl).mp
    unfold seqLength
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have heq : log ε = K*log q := by rw [← h,log_pow]
  rw [one_div,log_inv,heq] at hw
  apply (log_lt_log_iff (by positivity) (by norm_num)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_one]
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) K)
  rw [mul_zero]
  linarith only [hw]

theorem seq_first (hq : 0 < q) (hu : q ≤ 1) (K : ℕ) :
    1-q^K ≤ K*(1-q) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have h := mul_le_of_le_one_left (sub_nonneg.mpr hu) (pow_le_one₀ hq.le hu (n := k))
    rw [pow_succ,Nat.cast_succ]
    linarith

theorem seq_size_pos (hk : 0 < K) (hm : 0 < M) (he : ε < 1)
    (hl : seqLength K M ε ≤ M) : 0 < seqSize K M ε := by
  have h : 0 < 1-ε := sub_pos.mpr he
  exact lt_min (Nat.ceil_pos.mpr (by positivity)) (Nat.div_pos hl (Nat.succ_pos _))

open Lean in
run_cmd do
  for n in #[``seqLength, ``seqSize, ``seq_union, ``seq_first, ``seq_size_pos] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
