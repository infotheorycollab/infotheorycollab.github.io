import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Offset

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real

theorem mass_down {n k : ℕ} (hk : n/2 ≤ k) : mass n (k+1) ≤ mass n k := by
  have he : n.choose (k+1) ≤ n.choose k := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by omega)
  exact div_le_div_of_nonneg_right (by exact_mod_cast he) (by positivity)

noncomputable def cap (n i : ℕ) := mass n (max (n/2) i)

theorem cap_step (n i : ℕ) :
    max (mass n i - mass n (i+1)) 0 = cap n i - cap n (i+1) := by
  unfold cap
  by_cases hi : i < n/2
  · have h : mass n i ≤ mass n (i+1) := div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.choose_le_succ_of_lt_half_left hi) (by positivity)
    rw [max_eq_left hi.le,max_eq_left (show i+1 ≤ n/2 from hi),sub_self,
      max_eq_right (sub_nonpos.mpr h)]
  rw [max_eq_right (le_of_not_gt hi),max_eq_right (by omega : n/2 ≤ i+1),
    max_eq_left (sub_nonneg.mpr (mass_down (le_of_not_gt hi)))]

theorem cap_shift (n i j : ℕ) :
    max (mass n i - mass n (i+j)) 0 ≤ cap n i - cap n (i+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc]
    have h := cap_step n (i+j)
    apply max_le <;> linarith [le_max_left (mass n i - mass n (i+j)) 0,
      le_max_right (mass n i - mass n (i+j)) 0,
      le_max_left (mass n (i+j) - mass n (i+j+1)) 0,
      le_max_right (mass n (i+j) - mass n (i+j+1)) 0]

theorem shift_sum (f : ℕ → ℝ) (n j : ℕ) :
    ∑ i ∈ Finset.range n, (f i - f (i+j)) =
      ∑ i ∈ Finset.range j, (f i - f (i+n)) := by
  have h : ∑ i ∈ Finset.range (j+n), f i = ∑ i ∈ Finset.range (n+j), f i := by
    rw [Nat.add_comm j n]
  rw [Finset.sum_range_add,Finset.sum_range_add] at h
  simp only [Finset.sum_sub_distrib, Nat.add_comm _ j, Nat.add_comm _ n]
  linarith

theorem overlap (n j : ℕ) :
    1 - j / √((n:ℝ)+1) ≤
      ∑ i ∈ Finset.range (n+1), min (mass n i) (mass n (i+j)) := by
  have h : ∑ i ∈ Finset.range (n+1), (mass n i - min (mass n i) (mass n (i+j))) ≤
      j / √((n:ℝ)+1) := by
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1), (cap n i - cap n (i+j)) := by
        apply Finset.sum_le_sum
        intro i _
        apply le_trans _ (cap_shift n i j)
        rcases le_total (mass n i) (mass n (i+j)) with h|h
        · rw [min_eq_left h,sub_self]; exact le_max_right _ _
        rw [min_eq_right h]; exact le_max_left _ _
      _ = _ := shift_sum (cap n) (n+1) j
      _ ≤ ∑ _i ∈ Finset.range j, 1 / √((n:ℝ)+1) := by
        apply Finset.sum_le_sum
        intro i _
        apply (sub_le_self _ (mass_nonneg _ _)).trans
        apply le_trans _ ((le_div_iff₀ (by positivity)).mpr (peak n))
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_middle _ _) (by positivity)
      _ = _ := by simp [div_eq_mul_inv]
  rw [Finset.sum_sub_distrib,mass_sum] at h
  linarith

run_cmd do
  for result in #[``mass_down, ``cap_step, ``cap_shift, ``shift_sum, ``overlap] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
