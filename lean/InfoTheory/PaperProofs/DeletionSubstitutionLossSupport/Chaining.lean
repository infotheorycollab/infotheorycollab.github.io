import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Middle

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
variable {m : ℕ}

def err (w : Word m) (j i : ℕ) := if bit w i ≠ bit w (i+j) then 1 else (0:ℕ)

theorem count_err (w : Word m) (j : ℕ) :
    mismatch w j = ∑ i ∈ Finset.range (m-j), err w j i := by
  unfold mismatch err
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

theorem mismatch_add (w : Word m) (j k : ℕ) :
    mismatch w (j+k) ≤ mismatch w j + mismatch w k := by
  by_cases h : m ≤ j+k
  · simp [count_err,Nat.sub_eq_zero_of_le h]
  simp only [count_err]
  calc
    _ ≤ ∑ i ∈ Finset.range (m-(j+k)), (err w j i + err w k (j+i)) := by
      apply Finset.sum_le_sum
      intro i _
      unfold err
      rw [Nat.add_comm j i,Nat.add_assoc i j k]
      split_ifs <;> grind
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      apply Nat.add_le_add
      · exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have he := Finset.sum_range_add (err w k) j (m-(j+k))
      rw [show j+(m-(j+k))=m-k by omega] at he
      rw [he]
      exact Nat.le_add_left _ _

theorem mismatch_chain (w : Word m) {H : ℕ} (hH : 0 < H) {C : ℝ}
    (hg : ∀ j ≤ H, (mismatch w j:ℝ) ≤ C) (j : ℕ) :
    (mismatch w j:ℝ) ≤ (1 + (j:ℝ) / H) * C := by
  have hc : 0 ≤ C := le_trans (by positivity) (hg 0 (Nat.zero_le _))
  have hh (k : ℕ) : (mismatch w (k*H):ℝ) ≤ (k:ℝ)*C := by
    induction k with
    | zero => simp [mismatch]
    | succ k ih =>
      rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
      exact le_trans (by exact_mod_cast mismatch_add w (k*H) H) (add_le_add ih (hg H le_rfl))
  have hj : ((j/H:ℕ):ℝ) ≤ (j:ℝ)/H := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self j H
  have he := mismatch_add w (j%H) (j/H*H)
  rw [Nat.mul_comm (j/H), Nat.mod_add_div,Nat.mul_comm H (j/H)] at he
  rw [add_mul,one_mul]
  exact le_trans (by exact_mod_cast he) (add_le_add (hg _ (Nat.mod_lt j hH).le)
    ((hh _).trans (mul_le_mul_of_nonneg_right hj hc)))

run_cmd do
  for result in #[``count_err, ``mismatch_add, ``mismatch_chain] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
