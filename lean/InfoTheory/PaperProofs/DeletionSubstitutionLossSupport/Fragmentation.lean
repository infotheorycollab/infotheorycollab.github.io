import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Mixture

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open InfoTheory InfoTheory.Bridge Real Filter Topology

variable {ρ q r : ℝ} (hr : ρ ∈ Interior) (hq : q ∈ Interior)

/-- A bounded additive slack controls all short blocks, uniformly in the
first thinning mask. This avoids a separate count concentration argument. -/
theorem affine_bound {b : ℝ} (hb : capacity ρ q < b) :
    ∃ B : ℝ, ∀ j : ℕ, (channel hr hq j).capacity * log 2 ≤ b*(j*q)+B := by
  have he := (capacity_limit hr hq).eventually (gt_mem_nhds hb)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.and (eventually_gt_atTop 0))
  let f := fun j => (channel hr hq j).capacity * log 2 - b*(j*q)
  let B := ∑ j ∈ Finset.range N, |f j|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B,?_⟩
  intro j
  by_cases hj : j < N
  · have h : f j ≤ B := (le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (f i)) (Finset.mem_range.mpr hj))
    unfold f at h
    linarith
  · obtain ⟨h1,h2⟩ := hN j (le_of_not_gt hj)
    change rate ρ q j < b at h1
    unfold rate at h1
    rw [dite_eq_left ⟨hr,hq⟩, div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr h2) hq.1)] at h1
    linarith

theorem thinning_affine (hs : r ∈ Interior) (hp : r/q ∈ Interior)
    {B b : ℝ} (hB : ∀ j : ℕ, (channel hr hq j).capacity * log 2 ≤ b*(j*q)+B) (n : ℕ) :
    (channel hr hs n).capacity * log 2 ≤ b*(n*r)+B := by
  apply le_trans (mul_le_mul_of_nonneg_right (mixture_capacity hr hq hs hp n)
    (log_nonneg (by norm_num)))
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ u, (masks hp n).pmf u * (b*(count u*q)+B) := by
      apply Finset.sum_le_sum
      intro u _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hB _) ((masks hp n).nonneg u)
    _ = (∑ u, (masks hp n).pmf u * count u) * (b*q) + (∑ u, (masks hp n).pmf u)*B := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = _ := by
      rw [count_mean,ProbDist.sum_one]
      have := hq.1
      field_simp
      <;> ring

include hr in
theorem fragmentation : MonotoneOn (capacity ρ) Interior := by
  intro r hs q hq h
  rcases h.eq_or_lt with he | hlt
  · rw [he]
  have hp : r/q ∈ Interior := ⟨div_pos hs.1 hq.1, (div_lt_one hq.1).mpr hlt⟩
  by_contra! hc
  obtain ⟨b,h₁,h₂⟩ := exists_between hc
  obtain ⟨B,hB⟩ := affine_bound hr hq h₁
  have hpos := mul_pos (sub_pos.mpr h₂) hs.1
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (B/((capacity ρ r-b)*r)))
  obtain ⟨hn₀,hnB⟩ := max_lt_iff.mp hn
  rw [div_lt_iff₀ hpos] at hnB
  have hrate := capacity_le ρ r (Nat.cast_pos.mp hn₀)
  unfold rate at hrate
  rw [dite_eq_left ⟨hr,hs⟩, le_div_iff₀ (mul_pos hn₀ hs.1)] at hrate
  linarith [thinning_affine hr hq hs hp hB n]

include hr in
theorem high_deletion_limit : Tendsto (capacity ρ) (𝓝[>] 0) (𝓝 (limitRate ρ)) :=
  thinning_limit (fragmentation hr)

run_cmd do
  for result in #[``affine_bound, ``thinning_affine, ``fragmentation, ``high_deletion_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
