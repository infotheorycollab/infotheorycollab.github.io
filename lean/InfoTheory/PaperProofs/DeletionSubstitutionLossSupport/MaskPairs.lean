import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GroupWord
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] {n m k R : ℕ} {ρ q : ℝ}
noncomputable section

variable (hq : q ∈ Interior)

theorem mask_pair {i j : Fin n} (h : i ≠ j) (a : ℝ) :
    ∑ u, (masks hq n).pmf u * (if u i then if u j then a else 0 else 0) = q^2*a := by
  let F (b : Bool) : ℝ := if b then 1 else 0
  let P := ProbDist.bernoulli q hq.1.le hq.2.le
  have he (u : Word n) : (if u i then if u j then a else 0 else 0) = F (u i)*(F (u j)*a) := by
    cases hi : u i <;> cases hj : u j <;> simp [F]
  have hf : ∑ z, P.pmf z * F z = q := by
    rw [Fintype.sum_bool]
    simp [P,ProbDist.bernoulli,F]
  have hg : ∑ z, P.pmf z * (F z*a) = q*a := by
    simp only [← mul_assoc,← Finset.sum_mul,hf]
  simp_rw [he]
  exact (array_pair (fun _ : Fin n => P) h F (fun z => F z*a)).trans
    (by rw [hf,hg,sq,mul_assoc])

theorem selected_sum (u : Word n) (g : Fin n → ℝ) :
    ∑ i, g (siteAt u i) = ∑ i, if u i then g i else 0 := by
  rw [← Finset.sum_image (siteAt u).injective.injOn,site_range,kept,Finset.sum_filter]

theorem mask_pairs (g : Fin n → Fin n → ℝ) (h : ∀ i, g i i = 0) :
    ∑ u, (masks hq n).pmf u * ∑ i, ∑ j, g (siteAt u i) (siteAt u j) =
      q^2 * ∑ i, ∑ j, g i j := by
  have he (u : Word n) :
      ∑ i, ∑ j, g (siteAt u i) (siteAt u j) =
      ∑ i, ∑ j, if u i then if u j then g i j else 0 else 0 := by
    rw [selected_sum u (fun i => ∑ j, g i (siteAt u j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [selected_sum u (g i)]
    cases hu : u i <;> simp
  simp_rw [he]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i = j
  · subst j; simp [h]
  exact mask_pair hq hi _

end

run_cmd do
  for result in #[``mask_pair, ``selected_sum, ``mask_pairs] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
