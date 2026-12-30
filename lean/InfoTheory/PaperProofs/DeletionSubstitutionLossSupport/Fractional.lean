import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Distance
import Mathlib.MeasureTheory.Group.Integral

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open MeasureTheory
variable {n : ℕ} {q h t : ℝ}

theorem truncate_lag (w : Word n) (j N : ℕ) :
    ∑ i ∈ Finset.range N, gap (bit w i) (bit w (i+j)) ≤ (mismatch w j:ℝ)+j := by
  apply le_trans _ (lag_sum w j)
  rcases le_total N n with he|he
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono he)
      (fun _ _ _ => (gap_bound _ _).1)
  exact le_of_eq (Finset.sum_subset (Finset.range_mono he) (by
    intro i _ hi
    have hz := Nat.le_of_not_gt (mt Finset.mem_range.mpr hi)
    simp [bit,show ¬ i < n by omega,show ¬ i+j < n by omega,gap])).symm

noncomputable def lagCost (x u : Word n) (j : ℕ) :=
  stair 1 (fun i : Fin n => gap (digit (survivors x u) i.val) (digit (survivors x u) (i.val+j)))

theorem lagCost_nonneg (x u : Word n) (j : ℕ) (t : ℝ) : 0 ≤ lagCost x u j t :=
  stair_nonneg (fun _ => (gap_bound _ _).1) t

theorem lagCost_integral (x u : Word n) {j L : ℕ} (hj : j ≤ L) :
    Integrable (lagCost x u j) ∧ (∫ t, lagCost x u j t) ≤ (variation L (extract u x):ℝ)+L := by
  obtain ⟨hi,he⟩ := stair_integral zero_lt_one (fun i : Fin n =>
    gap (digit (survivors x u) i.val) (digit (survivors x u) (i.val+j)))
  refine ⟨hi,?_⟩
  rw [lagCost,he,one_mul]
  simp only [← ofFn_extract,digit_ofFn]
  rw [Fin.sum_univ_eq_sum_range (fun i => gap (bit (extract u x) i) (bit (extract u x) (i+j)))]
  exact (truncate_lag _ _ _).trans (by exact_mod_cast Nat.add_le_add (mismatch_le _ hj) hj)

theorem floor_pair (ht : 0 ≤ t) (hh : 0 ≤ h) :
    ⌊t+h⌋₊ = ⌊t⌋₊ + ⌊h⌋₊ ∨ ⌊t+h⌋₊ = ⌊t⌋₊ + (⌊h⌋₊+1) := by
  have hl : ⌊t⌋₊+⌊h⌋₊ ≤ ⌊t+h⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact add_le_add (Nat.floor_le ht) (Nat.floor_le hh)
  have hu : ⌊t+h⌋₊ < ⌊t⌋₊+⌊h⌋₊+2 := by
    apply (Nat.floor_lt (add_nonneg ht hh)).mpr
    push_cast
    linarith [Nat.lt_floor_add_one t,Nat.lt_floor_add_one h]
  omega

theorem lagCost_value (x u : Word n) (j : ℕ) (ht : t ∈ Set.Ico 0 (n:ℝ)) :
    lagCost x u j t = gap (sample x u t) (digit (survivors x u) (⌊t⌋₊+j)) := by
  obtain ⟨i,hi,he⟩ := stair_value zero_lt_one (fun i : Fin n => gap
    (digit (survivors x u) i.val) (digit (survivors x u) (i.val+j))) (by simpa using ht : t ∈ Set.Ico 0 ((n:ℝ)*1))
  simp only [div_one] at hi
  rw [lagCost,he,hi]
  rfl

theorem fractional (x u : Word n) (ht : t ∈ Set.Ico 0 (n:ℝ)) (hh : 0 ≤ h) :
    gap (sample x u t) (sample x u (t+h)) ≤ lagCost x u ⌊h⌋₊ t + lagCost x u (⌊h⌋₊+1) t := by
  rw [lagCost_value x u _ ht,lagCost_value x u _ ht]
  unfold sample
  rcases floor_pair ht.1 hh with he|he
  · rw [he]; exact le_add_of_nonneg_right (gap_bound _ _).1
  rw [he]; exact le_add_of_nonneg_left (gap_bound _ _).1

run_cmd do
  for result in #[``truncate_lag, ``lagCost_nonneg, ``lagCost_integral, ``floor_pair, ``lagCost_value, ``fractional] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
