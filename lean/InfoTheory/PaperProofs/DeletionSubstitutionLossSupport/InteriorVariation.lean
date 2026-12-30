import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Variation
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Fees

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
variable {n m H : ℕ} {ρ q : ℝ} (hr : ρ ∈ Interior) (hq : q ∈ Interior)

noncomputable def shortCost (ρ : ℝ) (H L : ℕ) := (1+(L:ℝ)/H) * (1/ρ^2)

include hr in
theorem good (w : Word n) (hg : ¬ Bad ρ H w) (hh : 0 < H) (L : ℕ) :
    (variation L w:ℝ) ≤ shortCost ρ H L := by
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup (Finset.range (L+1))
    (Finset.nonempty_range_iff.mpr (by omega)) (mismatch w)
  have h (k : ℕ) (hk : k ≤ H) : (mismatch w k:ℝ) ≤ 1/ρ^2 := by
    have hr' := hr.1
    exact (le_div_iff₀ (by positivity)).mpr (le_of_not_ge fun h => hg ⟨k,hk,h⟩)
  unfold variation shortCost
  rw [he]
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact (mismatch_chain w hh h j).trans (by gcongr)

include hr in
theorem variation_charge (w : Word n) (hh : 0 < H) (L : ℕ) {μ : ℝ} (hm : 0 < μ) :
    (variation L w:ℝ) ≤ shortCost ρ H L + 64*μ*fee ρ H w + ((n:ℝ)-μ)^2/μ := by
  by_cases hg : Bad ρ H w
  · have hc : 2*μ ≤ 64*μ*fee ρ H w := by
      rw [fee,if_pos hg]
      nlinarith [mul_le_mul_of_nonneg_left charge_bound hm.le]
    have hn : (n:ℝ) ≤ 2*μ + ((n:ℝ)-μ)^2/μ := by
      rw [← sub_le_iff_le_add',le_div_iff₀ hm]
      nlinarith [sq_nonneg ((n:ℝ)-2*μ)]
    have hs : 0 ≤ shortCost ρ H L := by unfold shortCost; positivity
    exact le_trans (by exact_mod_cast variation_le w L) (hn.trans (by linarith))
  rw [fee,if_neg hg,mul_zero,add_zero]
  exact le_add_of_le_of_nonneg (good hr w hg hh L) (by positivity)

noncomputable def avgVariation (hq : q ∈ Interior) (L : ℕ) (x : Word n) :=
  ∑ u, (masks hq n).pmf u * (variation L (extract u x):ℝ)

include hr in
theorem interior_variation (x : Word n) (hn : 0 < n) (hh : 0 < H) (L : ℕ) :
    avgVariation hq L x ≤ shortCost ρ H L + 64*(n*q)*avgFee ρ hq H x + 1 := by
  have hp : 0 < (n:ℝ)*q := mul_pos (by positivity) hq.1
  have he := Finset.sum_le_sum (s := Finset.univ) (fun u _ =>
    mul_le_mul_of_nonneg_left (variation_charge hr (extract u x) hh L hp) ((masks hq n).nonneg u))
  simp only [mul_add,mul_left_comm ((masks hq n).pmf _) (64*(n*q)),← mul_div_assoc ((masks hq n).pmf _),
    Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,← Finset.sum_mul,
    ProbDist.sum_one,one_mul,Bridge.count_variance] at he
  unfold avgVariation avgFee
  apply he.trans
  rw [mul_comm ((n:ℝ)*q) (1-q),mul_div_cancel_right₀ _ hp.ne']
  linarith [hq.1]

run_cmd do
  for result in #[``good, ``variation_charge, ``interior_variation] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
