import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Orbit

open MeasureTheory Finset
noncomputable section
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
variable {q : ℕ}

private theorem face_sq {A : Finset (Fin q)} {a : ℝ} (p : Posterior q)
    (hp : ∀ i, p.val i = if i ∈ A then a else 0) :
    sqNorm p = a := by
  calc
    _ = ∑ i, a * p.val i := by
      apply sum_congr rfl
      intro i _
      rw [hp]
      split <;> ring
    _ = _ := by rw [← mul_sum, p.property.2, mul_one]

theorem face_equality (p r : Posterior q) (A B : Finset (Fin q)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hp : ∀ i, p.val i = if i ∈ A then a else 0)
    (hr : ∀ i, r.val i = if i ∈ B then b else 0) :
    (∑ π : Equiv.Perm (Fin q), orbitRatio p (permute π r) =
      ∑ _π : Equiv.Perm (Fin q), sqNorm p * sqNorm r) ↔ q < A.card + B.card := by
  rw [face_sq p hp, face_sq r hr]
  have he (π : Equiv.Perm (Fin q)) :
      orbitRatio p (permute π r) =
        if overlap p (permute π r) = 0 then 0 else a * b := by
    unfold orbitRatio
    have h : (∑ i, p.val i ^ 2 * (permute π r).val i ^ 2) =
        a * b * overlap p (permute π r) := by
      unfold overlap
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [permute, hp, hr]
      split_ifs <;> ring
    rw [h]
    split
    · simp_all only [mul_zero, div_zero]
    · exact mul_div_cancel_right₀ _ ‹_›
  constructor
  · intro h
    by_contra! hn
    have hc : A.card ≤ Bᶜ.card := by
      rw [card_compl, Fintype.card_fin]
      omega
    obtain ⟨C, hc, heq⟩ := exists_subset_card_eq hc
    obtain ⟨π,hπ⟩ := Equiv.Perm.exists_map_finset_eq A C heq.symm
    have hz : overlap p (permute π r) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ A
      · have hi' : π i ∈ C := hπ ▸ mem_map.mpr ⟨i, hi, rfl⟩
        simp [permute, hr, mem_compl.mp (hc hi')]
      · simp [hp, hi]
    apply (ne_of_lt (sum_lt_sum (s := univ) (f := fun π => orbitRatio p (permute π r))
      (g := fun _ => a * b) (fun σ _ => ?_) ⟨π, mem_univ _, ?_⟩)) h
    · rw [he, if_pos hz]; exact mul_pos ha hb
    · rw [he]; split <;> first | exact le_rfl | exact (mul_pos ha hb).le
  · intro h
    refine sum_congr rfl fun π _ => ?_
    rw [he, if_neg]
    intro hz
    have hs : A.map π.toEmbedding ⊆ Bᶜ := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
      apply mem_compl.mpr
      intro hB
      have hle := coord_le_overlap p (permute π r) i
      change π i ∈ B at hB
      rw [hz] at hle
      simpa [hp, hr, hi, hB, permute, (mul_pos ha hb).not_ge] using hle
    have hc := card_le_card hs
    rw [card_map, card_compl, Fintype.card_fin] at hc
    have := card_le_univ B
    rw [Fintype.card_fin] at this
    omega

def cyclicP : Posterior 4 :=
  ⟨![(50:ℝ)/100, 0, 47/100, 3/100],
    by intro i; fin_cases i <;> norm_num,
    by norm_num [Fin.sum_univ_succ]⟩

def cyclicR : Posterior 4 :=
  ⟨![(0:ℝ), 24/100, 43/100, 33/100],
    by intro i; fin_cases i <;> norm_num,
    by norm_num [Fin.sum_univ_succ]⟩

set_option maxHeartbeats 800000 in
theorem cyclic_obstruction :
    sqNorm cyclicP * sqNorm cyclicR = 0.16579052 ∧
      0.16979 < (∑ j : Fin 4, orbitRatio cyclicP (permute (Equiv.addRight j) cyclicR)) / 4 := by
  norm_num [cyclicP, cyclicR, sqNorm, overlap, permute, orbitRatio, Fin.sum_univ_succ,
    Fin.reduceAdd]

run_cmd do
  for result in #[``face_equality, ``cyclic_obstruction] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

