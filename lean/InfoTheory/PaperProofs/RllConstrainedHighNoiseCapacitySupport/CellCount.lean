import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellWeight
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellEncode

/-! Weighted union bounds on close pairs and same-residue triples. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset
noncomputable section
variable {T L : ℕ} {x : ℝ}

lemma count_close (A : Finset (Finset (Fin T)))
    (ha : ∀ s ∈ A, 3 ≤ s.card ∧ ¬ Spread L s)
    (hx : 0 ≤ x) (ht : T*x ≤ 1) :
    ∑ s ∈ A, x^s.card ≤ 2*(T:ℝ)^2*(L:ℝ)*x^3 := by
  let I := Fin T × Fin L
  let B := (univ : Finset (Finset (Fin T))).erase ∅
  calc
    _ ≤ ∑ z ∈ (univ : Finset I) ×ˢ B, x^2 * x^z.2.card := by
      apply weight_cover _ _ _ _ closeRead
      · intro _ _; positivity
      intro s hs
      obtain ⟨z,hz,he,hc⟩ := close_code (ha s hs).1 (ha s hs).2
      exact ⟨z,by simp [B,hz],he,by rw [hc,pow_add]⟩
    _ = (T:ℝ)*L*(x^2 * ∑ r ∈ B, x^r.card) := by
      rw [sum_product]
      simp [I,mul_sum]
    _ ≤ (T:ℝ)*L*(x^2 * (2*(T:ℝ)*x)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (weight_nonempty hx ht) (sq_nonneg _)) (by positivity)
    _ = _ := by ring

lemma count_residue (A : Finset (Finset (Fin T))) (hL : 0 < L)
    (ha : ∀ s ∈ A, 3 ≤ s.card ∧ SameResidue L s)
    (hx : 0 ≤ x) (ht : T*x ≤ 1) :
    ∑ s ∈ A, (x/4)^s.card ≤ (T:ℝ)^3*x^3/(8*(L:ℝ)^2) := by
  let I := Fin T × Fin (T/L) × Fin (T/L)
  have hd : ((T/L:ℕ):ℝ) ≤ (T:ℝ)/L := by
    rw [le_div_iff₀ (by positivity : 0 < (L:ℝ)),mul_comm]
    exact_mod_cast Nat.mul_div_le T L
  calc
    _ ≤ ∑ z : I × Finset (Fin T), (x/4)^3 * (x/4)^z.2.card := by
      apply weight_cover _ _ _ _ (residueRead L)
      · intro _ _; positivity
      intro s hs
      obtain ⟨z,he,hc⟩ := residue_code hL (ha s hs).1 (ha s hs).2
      exact ⟨z,mem_univ _,he,by rw [hc,pow_add]⟩
    _ = (T:ℝ)*(((T/L:ℕ):ℝ))^2*((x/4)^3 * ∑ r : Finset (Fin T), (x/4)^r.card) := by
      rw [Fintype.sum_prod_type]
      simp [I,mul_sum,pow_two]
    _ ≤ (T:ℝ)*((T:ℝ)/L)^2*((x/4)^3*2) := by
      have hw := weight_all hx ht
      gcongr
    _ = (T:ℝ)^3*x^3/(32*(L:ℝ)^2) := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
      norm_num

end
run_cmd do
  for result in #[``count_close, ``count_residue] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
