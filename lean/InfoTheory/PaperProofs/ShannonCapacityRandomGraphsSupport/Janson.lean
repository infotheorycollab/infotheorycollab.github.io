import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Prob
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A thinned form of Janson's inequality

Events `S i ⊆ X` are weighted by `c i ∈ [0,1]`; with `c i = 1` this is the classical bound
`exp (-μ + Δ/2)`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityRandomGraphs

variable {ι : Type*} [DecidableEq ι]

lemma one_sub_sum_le_prod {α : Type*} (s : Finset α) (x : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self _ _)
    have ha1 := h1 a (Finset.mem_insert_self _ _)
    have hle : ∏ i ∈ s, (1 - x i) ≤ 1 := Finset.prod_le_one₀
      (fun i hi => sub_nonneg.2 (h1 i (Finset.mem_insert_of_mem hi)))
      (fun i hi => by linarith [h0 i (Finset.mem_insert_of_mem hi)])
    nlinarith

/-- The correlation sum over ordered pairs of distinct, intersecting events. -/
noncomputable def corr {α : Type*} (p : ℝ) (s : Finset α) (S : α → Finset ι) (c : α → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, ind (i ≠ j ∧ ¬ Disjoint (S i) (S j)) * (c i * c j * p ^ (S i ∪ S j).card)

/-- Thinned Janson inequality. -/
theorem thinned_janson {α : Type*} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (g : Finset ι)
    (s : Finset α) (S : α → Finset ι) (c : α → ℝ) (hS : ∀ i ∈ s, S i ⊆ g)
    (hc0 : ∀ i ∈ s, 0 ≤ c i) (hc1 : ∀ i ∈ s, c i ≤ 1) :
    Ex p g (fun X => ∏ i ∈ s, (1 - c i * ind (S i ⊆ X))) ≤
      Real.exp (-(∑ i ∈ s, c i * p ^ (S i).card) + corr p s S c / 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ex_const, corr]
  | insert a s ha ih =>
    have hS' : ∀ i ∈ s, S i ⊆ g := fun i hi => hS i (Finset.mem_insert_of_mem hi)
    have hc0' : ∀ i ∈ s, 0 ≤ c i := fun i hi => hc0 i (Finset.mem_insert_of_mem hi)
    have hc1' : ∀ i ∈ s, c i ≤ 1 := fun i hi => hc1 i (Finset.mem_insert_of_mem hi)
    have ih' := ih hS' hc0' hc1'
    have hSa := hS a (Finset.mem_insert_self _ _)
    have hca := hc0 a (Finset.mem_insert_self _ _)
    have hfac0 : ∀ i ∈ s, ∀ X, 0 ≤ 1 - c i * ind (S i ⊆ X) := fun i hi X => by
      nlinarith [hc0' i hi, hc1' i hi, ind_nonneg (S i ⊆ X), ind_le_one (S i ⊆ X)]
    have hfac1 : ∀ i ∈ s, ∀ X, 1 - c i * ind (S i ⊆ X) ≤ 1 := fun i hi X => by
      nlinarith [hc0' i hi, ind_nonneg (S i ⊆ X)]
    set D := s.filter (fun j => Disjoint (S a) (S j)) with hD
    set N := s.filter (fun j => ¬ Disjoint (S a) (S j)) with hN
    have hDs : ∀ i ∈ D, i ∈ s := fun i hi => (Finset.mem_filter.1 hi).1
    have hNs : ∀ i ∈ N, i ∈ s := fun i hi => (Finset.mem_filter.1 hi).1
    set Φ : Finset ι → ℝ := fun X => ∏ i ∈ s, (1 - c i * ind (S i ⊆ X)) with hΦ
    set Ψ : Finset ι → ℝ := fun X => ∏ i ∈ D, (1 - c i * ind (S i ⊆ X)) with hΨ
    have hΨ0 : ∀ X, 0 ≤ Ψ X := fun X => Finset.prod_nonneg fun i hi => hfac0 i (hDs i hi) X
    have hΦ0 : ∀ X, 0 ≤ Φ X := fun X => Finset.prod_nonneg fun i hi => hfac0 i hi X
    have hsplit : ∀ X, Φ X = Ψ X * ∏ i ∈ N, (1 - c i * ind (S i ⊆ X)) := fun X =>
      (Finset.prod_filter_mul_prod_filter_not s _ _).symm
    have hΦΨ : ∀ X, Φ X ≤ Ψ X := fun X => by
      rw [hsplit]
      exact mul_le_of_le_one_right (hΨ0 X) (Finset.prod_le_one₀
        (fun i hi => hfac0 i (hNs i hi) X) (fun i hi => hfac1 i (hNs i hi) X))
    have hanti : ∀ e : ι, ∀ X, Ψ (insert e X) ≤ Ψ X := by
      intro e X
      have hfac : ∀ i ∈ D, 1 - c i * ind (S i ⊆ insert e X) ≤ 1 - c i * ind (S i ⊆ X) := by
        intro i hi
        have h1 : ind (S i ⊆ X) ≤ ind (S i ⊆ insert e X) :=
          ind_mono fun h => h.trans (Finset.subset_insert _ _)
        have h2 := mul_le_mul_of_nonneg_left h1 (hc0' i (hDs i hi))
        linarith
      exact Finset.prod_le_prod₀ (fun i hi => hfac0 i (hDs i hi) (insert e X)) hfac
    have hinv : ∀ e ∈ S a, ∀ X, e ∉ X → Ψ (insert e X) = Ψ X := fun e he X _ => by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hdis := (Finset.mem_filter.1 hi).2
      have : e ∉ S i := fun h => (Finset.disjoint_left.1 hdis) he h
      rw [ind_congr (Finset.subset_insert_iff_of_notMem this)]
    set x : ℝ := p ^ (S a).card - ∑ j ∈ N, c j * p ^ (S a ∪ S j).card with hx
    have hlow : x * Ex p g Ψ ≤ Ex p g (fun X => ind (S a ⊆ X) * Φ X) := by
      have hpt : ∀ X ⊆ g, ind (S a ⊆ X) * Ψ X - ∑ j ∈ N, c j * (ind (S a ∪ S j ⊆ X) * Ψ X) ≤
          ind (S a ⊆ X) * Φ X := by
        intro X _
        have hb := one_sub_sum_le_prod N (fun i => c i * ind (S i ⊆ X))
          (fun i hi => mul_nonneg (hc0' i (hNs i hi)) (ind_nonneg _))
          (fun i hi => (mul_le_mul (hc1' i (hNs i hi)) (ind_le_one _) (ind_nonneg _) zero_le_one).trans (by norm_num))
        have hm := mul_le_mul_of_nonneg_left hb (mul_nonneg (ind_nonneg (S a ⊆ X)) (hΨ0 X))
        rw [hsplit]
        refine le_trans (le_of_eq ?_) (hm.trans (le_of_eq (by ring)))
        rw [mul_sub, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have : ind (S a ∪ S j ⊆ X) = ind (S a ⊆ X) * ind (S j ⊆ X) := by
          rw [← ind_and]; exact ind_congr Finset.union_subset_iff
        rw [this]; ring
      have h2 := Ex_mono (p := p) h0 h1 hpt
      rw [Ex_sub, Ex_sum, Ex_subset_eq hSa Ψ hinv] at h2
      refine le_trans ?_ h2
      rw [hx, sub_mul, Finset.sum_mul]
      refine sub_le_sub_left (Finset.sum_le_sum fun j hj => ?_) _
      rw [Ex_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Ex_subset_le h0 h1 (Finset.union_subset hSa (hS' j (hNs j hj))) Ψ
          fun e _ X _ => hanti e X) (hc0' j (hNs j hj))
    have hEΦ : 0 ≤ Ex p g Φ := Ex_nonneg h0 h1 fun X _ => hΦ0 X
    have hlow' : x * Ex p g Φ ≤ Ex p g (fun X => ind (S a ⊆ X) * Φ X) := by
      rcases le_total 0 x with hx0 | hx0
      · exact (mul_le_mul_of_nonneg_left (Ex_mono h0 h1 fun X _ => hΦΨ X) hx0).trans hlow
      · exact (mul_nonpos_of_nonpos_of_nonneg hx0 hEΦ).trans
          (Ex_nonneg h0 h1 fun X _ => mul_nonneg (ind_nonneg _) (hΦ0 X))
    have hstep : Ex p g (fun X => ∏ i ∈ insert a s, (1 - c i * ind (S i ⊆ X))) ≤
        Real.exp (-(c a * x)) * Ex p g Φ := by
      have he : Ex p g (fun X => ∏ i ∈ insert a s, (1 - c i * ind (S i ⊆ X))) =
          Ex p g Φ - c a * Ex p g (fun X => ind (S a ⊆ X) * Φ X) := by
        rw [← Ex_const_mul, ← Ex_sub]
        refine Ex_congr fun X _ => ?_
        rw [Finset.prod_insert ha]; ring
      rw [he]
      have := mul_le_mul_of_nonneg_left hlow' hca
      have hexp := Real.add_one_le_exp (-(c a * x))
      nlinarith
    refine hstep.trans ((mul_le_mul_of_nonneg_left ih' (Real.exp_nonneg _)).trans ?_)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 (le_of_eq ?_)
    have hcorr : corr p (insert a s) S c =
        corr p s S c + 2 * ∑ j ∈ N, c a * c j * p ^ (S a ∪ S j).card := by
      unfold corr
      have hA : ∑ j ∈ s, ind (a ≠ j ∧ ¬ Disjoint (S a) (S j)) *
          (c a * c j * p ^ (S a ∪ S j).card) = ∑ j ∈ N, c a * c j * p ^ (S a ∪ S j).card := by
        rw [hN, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : a ≠ j := fun h => ha (h ▸ hj)
        by_cases hd : Disjoint (S a) (S j)
        · rw [ind_false fun h => h.2 hd]; simp [hd]
        · rw [ind_true ⟨hne, hd⟩]; simp [hd]
      have hB : ∑ i ∈ s, ind (i ≠ a ∧ ¬ Disjoint (S i) (S a)) *
          (c i * c a * p ^ (S i ∪ S a).card) = ∑ j ∈ N, c a * c j * p ^ (S a ∪ S j).card := by
        rw [← hA]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.union_comm, mul_comm (c j) (c a), disjoint_comm]
        congr 1
        exact ind_congr (and_congr_left' ne_comm)
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hA]
      have hself : ind (a ≠ a ∧ ¬ Disjoint (S a) (S a)) = 0 := ind_false fun h => h.1 rfl
      rw [hself, zero_mul, zero_add]
      simp only [Finset.sum_insert ha]
      rw [Finset.sum_add_distrib, hB]
      ring
    rw [hcorr, Finset.sum_insert ha, hx, mul_sub, Finset.mul_sum]
    have : ∀ j ∈ N, c a * (c j * p ^ (S a ∪ S j).card) = c a * c j * p ^ (S a ∪ S j).card :=
      fun j _ => by ring
    rw [Finset.sum_congr rfl this]
    ring

end InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
