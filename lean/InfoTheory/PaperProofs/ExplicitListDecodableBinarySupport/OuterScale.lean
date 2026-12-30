import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.OuterBudget
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Entropy

/-! Explicit finite size conditions for an outer rate R and projection
strength R/3. The binary block length per outer symbol is m. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
open Real Set Filter

variable {R : ℝ} {m N n : ℕ}

structure Large (R : ℝ) (n m N : ℕ) : Prop where
  width : 0 < m
  length : 3 ≤ N
  passes : 8*n ≤ N
  rank : 3 ≤ R*N
  redundancy : 3 ≤ (1-R)*N
  alphabet : 6 ≤ R*m

theorem eventually_large (h : R ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    ∃ k : ℕ, ∀ m N, k ≤ m → k ≤ N → Large R n m N := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (6/R) (3/(1-R)))
  have hr := (div_lt_iff₀ h.1).mp ((le_max_left _ _).trans_lt hk)
  have hd := (div_lt_iff₀ (sub_pos.mpr h.2)).mp ((le_max_right _ _).trans_lt hk)
  refine ⟨k+8*n+3,?_⟩
  intro m N hm hN
  have ht := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show k ≤ N by omega)) h.1.le
  have hs := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show k ≤ N by omega)) (sub_nonneg.mpr h.2.le)
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show k ≤ m by omega)) h.1.le
  exact ⟨by omega,by omega,by omega,by linarith,by linarith,by linarith⟩

lemma log_two_pow (m : ℕ) : log ((2:ℕ)^m:ℕ) = m*log 2 := by
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]

lemma log_size (m K : ℕ) : log (((2:ℕ)^m)^K : ℕ) = K*(m*log 2) := by
  rw [Nat.cast_pow,log_pow,log_two_pow]

lemma Large.failure (h : Large R n m N) :
    linearFailure (2^m) N ((2^m)^⌊R*N⌋₊) ⌊R/3*N⌋₊ n < 1 := by
  have hu : 0 ≤ R*N := by linarith [h.rank]
  have hK := Nat.floor_le hu
  have hK' := Nat.lt_floor_add_one (R*N)
  have hk := Nat.floor_le (show 0 ≤ R/3*N by linarith)
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h.width
  have hn : (3:ℝ) ≤ N := by exact_mod_cast h.length
  have h8 : log 8 = 3*log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,log_pow]; norm_num
  apply linear_budget (by positivity) (by positivity) h.passes
  · rw [h8,log_size,log_two_pow]
    have hi := mul_le_mul_of_nonneg_right (show (3:ℝ) + ⌊R*N⌋₊ ≤ N by
      linarith [h.redundancy]) (Nat.cast_nonneg m)
    linarith [mul_le_mul_of_nonneg_right (show (3:ℝ)+⌊R*N⌋₊*m ≤ (N:ℝ)*m by linarith) ln2.le]
  · rw [h8,log_size,log_two_pow]
    have hi := mul_le_mul_of_nonneg_right
      (show R*N/3+(⌊R/3*N⌋₊:ℝ) ≤ ⌊R*N⌋₊ by linarith [h.rank]) (Nat.cast_nonneg m)
    have hv := mul_le_mul_of_nonneg_right h.alphabet (Nat.cast_nonneg N)
    linarith [mul_le_mul_of_nonneg_right (show (3:ℝ)+N+⌊R/3*N⌋₊*m ≤ (⌊R*N⌋₊:ℝ)*m by
      linarith) ln2.le]

open Lean in
run_cmd do
  for n in #[``Large, ``eventually_large, ``log_two_pow, ``log_size, ``Large.failure] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
end
