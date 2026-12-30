import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Singletons

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

/-- Count indices with a large weighted energy. -/
lemma large_count {ι : Type*} [Fintype ι] (s : Finset ι) (f : ι → ℝ)
    (hn : ∀ i, 0 ≤ f i) {b B : ℝ} (hb : 0 < b)
    (hs : ∀ i ∈ s, b ≤ f i) (ht : ∑ i, f i < B) :
    (s.card : ℝ) < B/b := by
  rw [lt_div_iff₀ hb]
  calc
    _ = ∑ _ ∈ s, b := by simp
    _ ≤ ∑ i ∈ s, f i := sum_le_sum hs
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => hn i)
    _ < _ := ht

theorem singletonBound (A : Finset (Word k)) (ha : A.Nonempty)
    (Y : Word k → ℝ) (hy : ∀ x ∈ A, |Y x| ≤ 1) :
    (∑ i, (corr A Y i)^2) < 2 * divKL A + 5 := by
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  linarith [singletonEnergy A ha Y hy]

/-- Lemma 3(ii). -/
theorem singletonCount (A : Finset (Word k)) (ha : A.Nonempty)
    (C : Code k n) (hn : 0 < n) {η : ℝ} (he : 0 < η) :
    ((badIndices A C η).card : ℝ) <
      (2 * divKL A + 5) * (1/η^2 + 1/η^3) := by
  let B := 2 * divKL A + 5
  let f (i : Fin k) (j : Fin n) := (corr A (fun x => signs C x j) i)^2
  let s := univ.filter fun i : Fin k => η < |corr A (fun _ => 1) i|
  let t := univ.filter fun i : Fin k => η * n ≤ ((badCoords A C η i).card : ℝ)
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h₁ : (s.card : ℝ) < B / η^2 := by
    apply large_count s (fun i => (corr A (fun _ => 1) i)^2)
      (fun _ => sq_nonneg _) (by positivity)
    · intro i hi
      exact (sq_lt_sq.mpr (by rw [abs_of_pos he]; exact (mem_filter.mp hi).2)).le
    · exact singletonBound A ha _ (by intros; simp)
  have h₂ : (t.card : ℝ) < (n * B) / (η^3 * n) := by
    apply large_count t (fun i => ∑ j, f i j)
      (fun _ => sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    · intro i hi
      calc
        _ = η * n * η^2 := by ring
        _ ≤ ((badCoords A C η i).card : ℝ) * η^2 :=
          mul_le_mul_of_nonneg_right (mem_filter.mp hi).2 (sq_nonneg η)
        _ = ∑ _ ∈ badCoords A C η i, η^2 := by simp
        _ ≤ ∑ j ∈ badCoords A C η i, f i j := by
          apply sum_le_sum
          intro j hj
          exact (sq_lt_sq.mpr (by rw [abs_of_pos he]; exact (mem_filter.mp hj).2)).le
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => sq_nonneg _)
    · rw [sum_comm]
      haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      calc
        _ < ∑ _ : Fin n, B := by
          apply sum_lt_sum_of_nonempty univ_nonempty
          intro j _
          exact singletonBound A ha (fun x => signs C x j)
            (fun x _ => (abs_bitSign _).le)
        _ = _ := by simp
  have hsub : badIndices A C η ⊆ s ∪ t := by
    intro i hi
    simp only [s,t,mem_union,mem_filter,mem_univ,true_and]
    by_cases h : η < |corr A (fun _ => 1) i|
    · exact .inl h
    · exact .inr (le_of_not_gt (fun h' => (mem_filter.mp hi).2 ⟨le_of_not_gt h,h'⟩))
  have hcard := (card_le_card hsub).trans (card_union_le s t)
  have hcast : ((badIndices A C η).card : ℝ) ≤ s.card + (t.card : ℝ) := by exact_mod_cast hcard
  refine lt_of_le_of_lt hcast ((add_lt_add h₁ h₂).trans_eq ?_)
  change B / η^2 + n * B / (η^3 * n) = B * _
  field_simp
  <;> ring

open Lean in
run_cmd do
  for nm in #[``large_count, ``singletonBound, ``singletonCount] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
