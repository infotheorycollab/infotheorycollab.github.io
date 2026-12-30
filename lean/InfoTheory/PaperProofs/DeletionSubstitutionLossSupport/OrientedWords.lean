import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ProfileKnots
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Profile (Cell Space knot knot_bound knot_left knot_end prob pair pair_lag interpolate intensity)
open Quadratic (sign)
variable {b m k n R L : ℕ}
noncomputable section

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

def arrayLaw (P : ι → ProbDist α) : ProbDist (ι → α) where
  pmf x := ∏ i, (P i).pmf (x i)
  nonneg _ := Finset.prod_nonneg fun i _ => (P i).nonneg _
  sum_one := by
    rw [← Fintype.prod_sum (fun i a => (P i).pmf a)]
    simp [ProbDist.sum_one]

theorem array_product (P : ι → ProbDist α) (g : ι → α → ℝ) :
    ∑ x, (arrayLaw P).pmf x * ∏ i, g i (x i) =
      ∏ i, ∑ a, (P i).pmf a * g i a := by
  rw [Fintype.prod_sum]
  simp only [arrayLaw,Finset.prod_mul_distrib]

theorem array_single (P : ι → ProbDist α) (i : ι) (g : α → ℝ) :
    ∑ x, (arrayLaw P).pmf x * g (x i) = ∑ a, (P i).pmf a * g a := by
  let G (j : ι) (a : α) := if j = i then g a else 1
  have he (x : ι → α) : ∏ j, G j (x j) = g (x i) := by simp [G]
  have hh (j) : ∑ a, (P j).pmf a * G j a =
      if j = i then ∑ a, (P i).pmf a * g a else 1 := by
    by_cases hj : j = i
    · subst j; simp [G]
    simp [G,hj,ProbDist.sum_one]
  simpa only [he,hh,Finset.prod_ite_eq',Finset.mem_univ,ite_true] using array_product P G

theorem array_pair (P : ι → ProbDist α) {i j : ι} (h : i ≠ j) (f g : α → ℝ) :
    ∑ x, (arrayLaw P).pmf x * (f (x i) * g (x j)) =
      (∑ a, (P i).pmf a * f a) * ∑ a, (P j).pmf a * g a := by
  let G (k : ι) (a : α) := (if k = i then f a else 1)*(if k = j then g a else 1)
  have he (x : ι → α) : ∏ k, G k (x k) = f (x i)*g (x j) := by
    simp only [G,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
  have hh (k) : ∑ a, (P k).pmf a * G k a =
      (if k = i then ∑ a, (P i).pmf a * f a else 1) *
      (if k = j then ∑ a, (P j).pmf a * g a else 1) := by
    by_cases h₁ : k = i
    · subst k; simp [G,h]
    by_cases h₂ : k = j
    · subst k; simp [G,h.symm]
    simp [G,h₁,h₂,ProbDist.sum_one]
  simpa only [he,hh,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
    using array_product P G

abbrev Oriented (m : ℕ) := Word (m+1) × Bool
def orientedLaw (P : Cell m) := (prob P).prod (ProbDist.uniform (α := Bool))
def read (z : Oriented m) (i : Fin (m+1)) := z.1 i ^^ z.2

theorem oriented_mean (P : Cell m) (i : Fin (m+1)) :
    ∑ z, (orientedLaw P).pmf z * sign (read z i) = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [Fintype.sum_bool]
  simp only [orientedLaw,ProbDist.prod,ProbDist.uniform,read,sign]
  by_cases hi : w i = true <;> simp [hi]

theorem oriented_pair (P : Cell m) (i j : Fin (m+1)) :
    ∑ z, (orientedLaw P).pmf z * (sign (read z i) * sign (read z j)) = pair P i j := by
  rw [Fintype.sum_prod_type,pair]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.sum_bool]
  simp only [orientedLaw,prob,ProbDist.prod,ProbDist.uniform,read,sign]
  by_cases hi : w i = true <;> by_cases hj : w j = true <;> norm_num [hi,hj] <;> ring

end

run_cmd do
  for result in #[``array_product, ``array_single, ``array_pair, ``oriented_mean, ``oriented_pair] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
