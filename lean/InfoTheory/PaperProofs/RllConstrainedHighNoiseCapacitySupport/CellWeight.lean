import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellLaw

/-! Counting a class of subsets by encoding a distinguished tuple and
a residual subset. The encoding need not be unique. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset
noncomputable section

lemma weight_cover {A B : Type} (s : Finset A) (t : Finset B)
    (f : A → ℝ) (g : B → ℝ) (read : B → A) (hg : ∀ b ∈ t, 0 ≤ g b)
    (h : ∀ a ∈ s, ∃ b ∈ t, read b = a ∧ f a ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  calc
    _ ≤ ∑ a ∈ s, ∑ b ∈ t, if read b = a then g b else 0 := by
      apply sum_le_sum
      intro a ha
      obtain ⟨b,hb,he,hle⟩ := h a ha
      refine hle.trans ?_
      have hnon (x : B) (hx : x ∈ t) : 0 ≤ if read x = a then g x else 0 := by
        split
        · exact hg x hx
        · exact le_rfl
      simpa only [he,ite_true] using single_le_sum hnon hb
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro b hb
      rw [sum_ite_eq]
      split
      · exact le_rfl
      · exact hg b hb

variable {T : ℕ}

lemma weight_product (x : ℝ) :
    ∑ s : Finset (Fin T), x^s.card = (1+x)^T := by
  simpa [Finset.powerset_univ] using
    (prod_one_add (f := fun _ : Fin T => x) univ).symm

lemma weight_product_bound {x : ℝ} (hx : 0 ≤ x) (ht : T*x ≤ 1) :
    (1+x)^T ≤ 1 + 2*(T:ℝ)*x := by
  have hu : 1+x ≤ Real.exp x := by simpa [add_comm] using Real.add_one_le_exp x
  have hl : 0 ≤ (T:ℝ)*x := by positivity
  calc
    _ ≤ (Real.exp x)^T := pow_le_pow_left₀ (by positivity) hu _
    _ = Real.exp (T*x) := (Real.exp_nat_mul x T).symm
    _ ≤ _ := by
      have h := (le_abs_self _).trans (Real.abs_exp_sub_one_le
        (show |(T:ℝ)*x| ≤ 1 by rwa [abs_of_nonneg hl]))
      rw [abs_of_nonneg hl] at h
      linarith

lemma weight_nonempty {x : ℝ} (hx : 0 ≤ x) (ht : T*x ≤ 1) :
    ∑ s ∈ (univ : Finset (Finset (Fin T))).erase ∅, x^s.card ≤ 2*(T:ℝ)*x := by
  rw [sum_erase_eq_sub (mem_univ (∅ : Finset (Fin T))),weight_product]
  simp only [card_empty,pow_zero]
  linarith [weight_product_bound hx ht]

lemma weight_all {x : ℝ} (hx : 0 ≤ x) (ht : T*x ≤ 1) :
    ∑ s : Finset (Fin T), (x/4)^s.card ≤ 2 := by
  rw [weight_product]
  exact (weight_product_bound (by positivity : 0 ≤ x/4)
    (by linarith : (T:ℝ)*(x/4) ≤ 1)).trans (by linarith)

end
run_cmd do
  for result in #[``weight_cover, ``weight_product, ``weight_product_bound,
      ``weight_nonempty, ``weight_all] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
