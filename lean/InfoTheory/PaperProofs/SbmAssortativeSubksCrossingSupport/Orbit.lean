import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitDefs

open Finset Equiv
noncomputable section
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

variable {q : ℕ}

theorem overlap_flip (p r : Posterior q) (π : Perm (Fin q)) :
    overlap p (permute π r) = overlap r (permute π.symm p) := by
  unfold overlap
  rw [← Equiv.sum_comp π (fun i => r.val i * (permute π.symm p).val i)]
  simp [permute, mul_comm]

theorem overlap_swap (p r : Posterior q) (π : Perm (Fin q)) (i j : Fin q) :
    overlap p (permute ((swap i j).trans π) r) - overlap p (permute π r) =
      (p.val j - p.val i) * (r.val (π i) - r.val (π j)) := by
  by_cases h : i = j
  · subst j; simp
  unfold overlap
  rw [← sum_sub_distrib, ← sum_subset (subset_univ ({i,j} : Finset (Fin q)))]
  · simp [h, permute]; ring
  · intro k _ hk
    simp only [mem_insert, mem_singleton, not_or] at hk
    simp [permute, swap_apply_of_ne_of_ne hk.1 hk.2]

/-- The cutoff permits swap averaging even when supports can be disjoint. -/
def swapScore (p r : Posterior q) (f : ℝ → ℝ) (ε : ℝ) (i : Fin q) :=
  ∑ π : Perm (Fin q), f (r.val (π i)) / max ε (overlap p (permute π r))

theorem swapScore_anti (p r : Posterior q) (f : ℝ → ℝ)
    (hf : MonotoneOn f (Set.Ici 0)) {ε : ℝ} (he : 0 < ε)
    {i j : Fin q} (h : p.val i ≤ p.val j) :
    swapScore p r f ε j ≤ swapScore p r f ε i := by
  let τ : Perm (Perm (Fin q)) := Equiv.mulRight (swap i j)
  let T (k : Fin q) (π : Perm (Fin q)) :=
    f (r.val (π k)) / max ε (overlap p (permute π r))
  change ∑ π, T j π ≤ ∑ π, T i π
  suffices (∑ π, (T j π + T j (τ π))) ≤ ∑ π, (T i π + T i (τ π)) by
    rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp τ (T j), Equiv.sum_comp τ (T i)] at this
    linarith
  apply sum_le_sum
  intro π _
  let σ := (swap i j).trans π
  have h1 : τ π i = π j := by change π (swap i j i) = _; simp
  have h2 : τ π j = π i := by change π (swap i j j) = _; simp
  have hd := overlap_swap p r π i j
  let a := max ε (overlap p (permute π r))
  let b := max ε (overlap p (permute σ r))
  have ha : 0 < a := lt_of_lt_of_le he (le_max_left _ _)
  have hb : 0 < b := lt_of_lt_of_le he (le_max_left _ _)
  simp only [T, h1, h2]
  change _ / a + _ / b ≤ _ / a + _ / b
  have H : 0 ≤ (f (r.val (π i)) - f (r.val (π j))) * (b - a) := by
    rcases le_total (r.val (π i)) (r.val (π j)) with hij|hji
    · apply mul_nonneg_of_nonpos_of_nonpos
      · exact sub_nonpos.mpr (hf (r.property.1 _) (r.property.1 _) hij)
      · apply sub_nonpos.mpr
        apply max_le_max le_rfl
        exact sub_nonpos.mp (hd.trans_le (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr h) (sub_nonpos.mpr hij)))
    · apply mul_nonneg
      · exact sub_nonneg.mpr (hf (r.property.1 _) (r.property.1 _) hji)
      · apply sub_nonneg.mpr
        apply max_le_max le_rfl
        exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hji)).trans hd.ge)
  field_simp
  linarith

private theorem weighted (p : Posterior q) (g : Fin q → ℝ)
    (hg : ∀ {i j}, p.val i ≤ p.val j → g j ≤ g i) :
    ∑ i, p.val i ^ 2 * g i ≤ sqNorm p * ∑ i, p.val i * g i := by
  have H (i j : Fin q) :
      p.val i ^ 2 * g i * p.val j + p.val i * (p.val j ^ 2 * g j) ≤
      p.val i ^ 2 * (p.val j * g j) + p.val i * g i * p.val j ^ 2 := by
    have h : (p.val i - p.val j) * (g i - g j) ≤ 0 := by
      rcases le_total (p.val i) (p.val j) with e|e
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) (sub_nonneg.mpr (hg e))
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr e) (sub_nonpos.mpr (hg e))
    linarith only [mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (p.property.1 i) (p.property.1 j)) h]
  have hs := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => H i j
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, p.property.2, mul_one, one_mul] at hs
  unfold sqNorm
  linarith

theorem overlap_nonneg (p r : Posterior q) : 0 ≤ overlap p r :=
  sum_nonneg fun i _ => mul_nonneg (p.property.1 i) (r.property.1 i)

theorem coord_le_overlap (p r : Posterior q) (i : Fin q) :
    p.val i * r.val i ≤ overlap p r :=
  single_le_sum (f := fun j => p.val j * r.val j)
    (fun j _ => mul_nonneg (p.property.1 j) (r.property.1 j)) (mem_univ i)

private theorem cutoff (p r : Posterior q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ π : Perm (Fin q),
      0 < overlap p (permute π r) → ε ≤ overlap p (permute π r) := by
  let S (π : Perm (Fin q)) := overlap p (permute π r)
  obtain ⟨π, _, hπ⟩ := exists_min_image univ
    (fun π => if 0 < S π then S π else 1) univ_nonempty
  refine ⟨_, ?_, fun σ h => (hπ σ (mem_univ σ)).trans (by rw [if_pos h])⟩
  split <;> first | assumption | exact zero_lt_one

private theorem swap_expand (p r : Posterior q) (w : Fin q → ℝ) (f : ℝ → ℝ) (ε : ℝ) :
    ∑ i, w i * swapScore p r f ε i =
      ∑ π : Perm (Fin q), (∑ i, w i * f (r.val (π i))) / max ε (overlap p (permute π r)) := by
  simp only [swapScore, mul_sum, ← mul_div_assoc, sum_div]
  rw [sum_comm]

theorem orbit_sum_le (p r : Posterior q) :
    ∑ π : Perm (Fin q), orbitRatio p (permute π r) ≤
      ∑ _π : Perm (Fin q), sqNorm p * sqNorm r := by
  obtain ⟨ε, he, hc⟩ := cutoff p r
  let f : ℝ → ℝ := fun x => x ^ 2
  have hf : MonotoneOn f (Set.Ici 0) := fun _ hx _ _ h => pow_le_pow_left₀ hx h 2
  have h₁ := weighted p (swapScore p r f ε) (swapScore_anti p r f hf he)
  have h₂ := weighted r (swapScore r p id ε) (swapScore_anti r p id (monotone_id.monotoneOn _) he)
  rw [swap_expand, swap_expand] at h₁ h₂
  refine le_trans (le_of_eq ?_) (h₁.trans ?_)
  · apply sum_congr rfl
    intro π _
    unfold orbitRatio
    rcases (overlap_nonneg p (permute π r)).eq_or_lt with hz | hp
    · have hz' (i : Fin q) : p.val i ^ 2 * (permute π r).val i ^ 2 = 0 := by
        rw [← mul_pow, le_antisymm ((coord_le_overlap p _ i).trans hz.ge)
          (mul_nonneg (p.property.1 _) ((permute π r).property.1 _))]
        norm_num
      change _ = (∑ i, p.val i ^ 2 * (permute π r).val i ^ 2) / _
      simp [hz']
    · rw [max_eq_right (hc π hp)]
      rfl
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by exact sum_nonneg fun i _ => sq_nonneg _)
  refine le_trans (le_of_eq ?_) (h₂.trans ?_)
  · refine Fintype.sum_equiv (Equiv.inv (Perm (Fin q))) _ _ ?_
    intro π
    change _ = (∑ i, r.val i ^ 2 * p.val (π.symm i)) / max ε (overlap r (permute π.symm p))
    rw [overlap_flip, ← Equiv.sum_comp π (fun i => r.val i ^ 2 * p.val (π.symm i))]
    simp [f, mul_comm]
  rw [mul_sum]
  apply sum_le_sum
  intro π _
  apply mul_le_of_le_one_right (by exact sum_nonneg fun i _ => sq_nonneg _)
  exact (div_le_one (he.trans_le (le_max_left _ _))).mpr (le_max_right _ _)

theorem transposition_swap (p r : Posterior q)
    (hp : ∀ i, 0 < p.val i) (hr : ∀ i, 0 < r.val i) {i j : Fin q} :
    (p.val i ≤ p.val j →
      (∑ π : Perm (Fin q), r.val (π j) ^ 2 / overlap p (permute π r)) ≤
      ∑ π : Perm (Fin q), r.val (π i) ^ 2 / overlap p (permute π r)) ∧
    (r.val i ≤ r.val j →
      (∑ π : Perm (Fin q), p.val (π.symm j) / overlap p (permute π r)) ≤
      ∑ π : Perm (Fin q), p.val (π.symm i) / overlap p (permute π r)) := by
  obtain ⟨ε, he, hc⟩ := cutoff p r
  obtain ⟨δ, hd, hg⟩ := cutoff r p
  have H (π : Perm (Fin q)) := max_eq_right
    (hc π ((mul_pos (hp i) (hr (π i))).trans_le (coord_le_overlap p (permute π r) i)))
  have G (π : Perm (Fin q)) := max_eq_right
    (hg π ((mul_pos (hr i) (hp (π i))).trans_le (coord_le_overlap r (permute π p) i)))
  constructor
  · intro hij
    have h := swapScore_anti p r (fun x => x ^ 2)
      (fun _ hx _ _ h => pow_le_pow_left₀ hx h 2) he hij
    simpa only [swapScore, H] using h
  · intro hij
    have e (k : Fin q) :
        (∑ π : Perm (Fin q), p.val (π.symm k) / overlap p (permute π r)) =
          swapScore r p id δ k := by
      unfold swapScore
      refine Fintype.sum_equiv (Equiv.inv _) _ _ fun π => ?_
      rw [overlap_flip, G]; rfl
    rw [e, e]
    exact swapScore_anti r p id (monotone_id.monotoneOn _) hd hij

run_cmd do
  for result in #[``transposition_swap, ``orbit_sum_le, ``coord_le_overlap, ``overlap_nonneg] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

