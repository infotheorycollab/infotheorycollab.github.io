import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Chaining

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
variable {n m : ℕ}

theorem bit_left (x : Word n) (z : Word m) {i : ℕ} (hi : i < n) :
    bit (Fin.append x z) i = bit x i := by
  simp only [bit,dif_pos hi,dif_pos (show i < n+m by omega)]
  exact Fin.append_left x z (⟨i,hi⟩ : Fin n)

theorem bit_right (x : Word n) (z : Word m) {i : ℕ} (hi : i < m) :
    bit (Fin.append x z) (n+i) = bit z i := by
  simp only [bit,dif_pos hi,dif_pos (show n+i < n+m by omega)]
  exact Fin.append_right x z (⟨i,hi⟩ : Fin m)

theorem mismatch_append (x : Word n) (z : Word m) (j : ℕ) :
    mismatch (Fin.append x z) j ≤ mismatch x j + j + mismatch z j := by
  simp only [count_err]
  let f := err (Fin.append x z) j
  apply le_trans (b := ∑ i ∈ Finset.range (n+(m-j)), f i)
    (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  rw [Finset.sum_range_add]
  apply Nat.add_le_add
  · have h : ∑ i ∈ Finset.range n, f i =
        (∑ i ∈ Finset.range (n-j), f i) +
          ∑ i ∈ Finset.range (n-(n-j)), f (n-j+i) := by
      rw [← Finset.sum_range_add,Nat.add_sub_of_le (Nat.sub_le n j)]
    rw [h]
    apply Nat.add_le_add
    · apply Finset.sum_le_sum
      intro i hi
      have he := Finset.mem_range.mp hi
      simp [f,err,bit_left x z (by omega : i < n),bit_left x z (by omega : i+j < n)]
    apply le_trans (b := ∑ _i ∈ Finset.range (n-(n-j)), (1:ℕ))
    · apply Finset.sum_le_sum
      intro i _
      unfold f err
      split <;> omega
    simp <;> omega
  apply Finset.sum_le_sum
  intro i hi
  have he := Finset.mem_range.mp hi
  simp [f,err,Nat.add_assoc,bit_right x z (by omega : i < m),bit_right x z (by omega : i+j < m)]

def variation (L : ℕ) (w : Word n) := (Finset.range (L+1)).sup (mismatch w)

theorem variation_le (w : Word n) (L : ℕ) : variation L w ≤ n := by
  apply Finset.sup_le
  intro j _
  apply le_trans (Finset.card_filter_le _ _)
  rw [Finset.card_range]
  exact Nat.sub_le _ _

theorem mismatch_le (w : Word n) {j L : ℕ} (hj : j ≤ L) :
    mismatch w j ≤ variation L w := Finset.le_sup (f := mismatch w) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem variation_append (x : Word n) (z : Word m) (L : ℕ) :
    variation L (Fin.append x z) ≤ variation L x + L + variation L z := by
  apply Finset.sup_le
  intro j hj
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact (mismatch_append x z j).trans
    (Nat.add_le_add (Nat.add_le_add (mismatch_le x h) h) (mismatch_le z h))

run_cmd do
  for result in #[``bit_left, ``bit_right, ``mismatch_append, ``variation_le, ``mismatch_le, ``variation_append] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
