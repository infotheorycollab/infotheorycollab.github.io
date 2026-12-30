import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.CircleBound
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.AgreementLimit

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory MeasureTheory Filter Topology
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {n L : ℕ} {q T a : ℝ} (hq : q ∈ Interior)

theorem modulus_average (P : ProbDist (Word n)) (ha : 0 ≤ a) (hl : a < L) :
    ∑ x, P.pmf x * modulus q x a ≤
      2*disagreement hq P + 2*rawVariation hq P L + 4*L := by
  have h (x : Word n) : modulus q x a ≤
      2 * (∑ u, (masks hq n).pmf u * ∫ t, discord q x u t) +
        2*avgVariation hq L x + 4*L := by
    have he := Finset.sum_le_sum (s := Finset.univ) fun u _ =>
      mul_le_mul_of_nonneg_left (modulus_bound hq x u ha hl) ((masks hq n).nonneg u)
    simp only [mul_add,mul_left_comm ((masks hq n).pmf _) 2,
      Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,ProbDist.sum_one,one_mul] at he
    exact he
  have he := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (h x) (P.nonneg x)
  simp only [mul_add,mul_left_comm (P.pmf _) 2,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,P.sum_one,one_mul] at he
  exact he

theorem root_scale (ha : 0 < a) (ha' : a ≤ 1/8) :
    ∃ u : ℝ, 0 < u ∧ u^2 ≤ 1/2 ∧ u^5 = a ∧ u^2 = a^(2/5:ℝ) := by
  let u := a^(1/5:ℝ)
  have hu : 0 < u := by unfold u; positivity
  have he : u^5 = a := by
    simpa [u,one_div] using Real.rpow_inv_natCast_pow ha.le (by decide : (5:ℕ) ≠ 0)
  refine ⟨u,hu,?_,he,?_⟩
  · by_contra! h
    have hs := pow_lt_pow_left₀ h (by norm_num) (by decide : (5:ℕ) ≠ 0)
    rw [← pow_mul,show 2*5=5*2 by decide,pow_mul,he] at hs
    nlinarith [pow_le_pow_left₀ ha.le ha' 2]
  unfold u
  rw [← Real.rpow_mul_natCast ha.le]
  norm_num

/-- Lemma 4, second conclusion. The bound holds eventually without adding an ε,
    uniformly over the prior. Divide the supremum of lengths by the duration
    to get the supremum of circular disagreement fractions. -/
theorem translation_modulus (p : Path) (hT : 2 ≤ T) (ha : 0 < a) (ha' : a ≤ 1/8) :
    ∀ᶠ j in atTop, ∀ (hr : p.ρ j ∈ Interior) (hq : p.q j ∈ Interior)
      (P : ProbDist (Word (sites p T j))), blockLoss hr hq P ≤ 100*T →
      (∑ x, P.pmf x * (modulus (p.q j) x (a * runLength (1-p.q j) (p.ρ j)) /
        duration p T j)) ≤ 10^6*a^(2/5:ℝ) := by
  obtain ⟨u,hu,h,he,hrp⟩ := root_scale ha ha'
  filter_upwards [tuned_bounds p hT hu h] with j hj
  intro hr hq P hg
  obtain ⟨hf,hl,hv,hd⟩ := hj hr hq P hg
  have hm : 0 < runLength (1-p.q j) (p.ρ j) := by
    have ht := sub_pos.mpr hq.2
    have hp := hr.1
    unfold runLength scale
    positivity
  have hb : a * runLength (1-p.q j) (p.ρ j) < (lag p u j:ℝ) := by
    unfold lag
    rw [he,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have ht := modulus_average hq P (mul_pos ha hm).le hb
  simp only [← mul_div_assoc,← Finset.sum_div]
  rw [div_le_iff₀ hf,← hrp]
  linarith [mul_pos (sq_pos_of_pos hu) hf]

run_cmd do
  for result in #[``modulus_average, ``root_scale, ``translation_modulus] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
