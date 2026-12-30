import Mathlib

/-!
# Basic objects for quenched Rényi resolvability

Expectations over i.i.d. codebooks are written as finite sums
`iidExp P M F = ∑ c : Fin M → X, (∏ i, P (c i)) * F c`.
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

variable {X : Type*} [Fintype X]

/-- Expectation of `F` over an i.i.d. codebook of `M` codewords drawn from `P`. -/
noncomputable def iidExp (P : X → ℝ) (M : ℕ) (F : (Fin M → X) → ℝ) : ℝ :=
  ∑ c : Fin M → X, (∏ i, P (c i)) * F c

theorem iidExp_zero (P : X → ℝ) (F : (Fin 0 → X) → ℝ) :
    iidExp P 0 F = F Fin.elim0 := by
  unfold iidExp
  rw [Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  congr 1

theorem iidExp_succ (P : X → ℝ) (M : ℕ) (F : (Fin (M + 1) → X) → ℝ) :
    iidExp P (M + 1) F = ∑ x, P x * iidExp P M (fun c => F (Fin.cons x c)) := by
  unfold iidExp
  rw [← (Fin.consEquiv fun _ : Fin (M + 1) => X).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

theorem iidExp_add (P : X → ℝ) (M : ℕ) (F G : (Fin M → X) → ℝ) :
    iidExp P M (fun c => F c + G c) = iidExp P M F + iidExp P M G := by
  unfold iidExp; rw [← Finset.sum_add_distrib]; congr 1; ext c; ring

theorem iidExp_sub (P : X → ℝ) (M : ℕ) (F G : (Fin M → X) → ℝ) :
    iidExp P M (fun c => F c - G c) = iidExp P M F - iidExp P M G := by
  unfold iidExp; rw [← Finset.sum_sub_distrib]; congr 1; ext c; ring

theorem iidExp_const_mul (P : X → ℝ) (M : ℕ) (a : ℝ) (F : (Fin M → X) → ℝ) :
    iidExp P M (fun c => a * F c) = a * iidExp P M F := by
  unfold iidExp; rw [Finset.mul_sum]; congr 1; ext c; ring

theorem iidExp_mono (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (M : ℕ) {F G : (Fin M → X) → ℝ}
    (h : ∀ c, F c ≤ G c) : iidExp P M F ≤ iidExp P M G := by
  unfold iidExp
  refine Finset.sum_le_sum fun c _ => ?_
  exact mul_le_mul_of_nonneg_left (h c) (Finset.prod_nonneg fun i _ => hP _)

theorem iidExp_nonneg (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (M : ℕ) {F : (Fin M → X) → ℝ}
    (h : ∀ c, 0 ≤ F c) : 0 ≤ iidExp P M F := by
  have := iidExp_mono P hP M (F := fun _ => 0) h
  simpa [iidExp] using this

theorem iidExp_prod (P : X → ℝ) (M : ℕ) (g : Fin M → X → ℝ) :
    iidExp P M (fun c => ∏ i, g i (c i)) = ∏ i, ∑ x, P x * g i x := by
  unfold iidExp
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.prod_mul_distrib]

theorem iidExp_const (P : X → ℝ) (hP1 : ∑ x, P x = 1) (M : ℕ) (a : ℝ) :
    iidExp P M (fun _ => a) = a := by
  have h := iidExp_prod P M (fun _ _ => (1 : ℝ))
  simp only [mul_one, hP1, Finset.prod_const_one] at h
  unfold iidExp at h ⊢
  simp only [mul_one] at h
  rw [← Finset.sum_mul, h, one_mul]

theorem iidExp_coord (P : X → ℝ) (hP1 : ∑ x, P x = 1) (M : ℕ) (i : Fin M) (g : X → ℝ) :
    iidExp P M (fun c => g (c i)) = ∑ x, P x * g x := by
  classical
  have h := iidExp_prod P M (fun j x => if j = i then g x else 1)
  have e1 : (fun c : Fin M → X => ∏ j, (if j = i then g (c j) else 1)) = fun c => g (c i) := by
    funext c; simp
  have e2 : ∏ j : Fin M, ∑ x, P x * (if j = i then g x else 1) = ∑ x, P x * g x := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj, hP1]
    · simp
  rw [e1, e2] at h
  exact h

/-- Expectation of a function of the sum `∑ u (c i)`: one-step recursion. -/
theorem iidExp_sum_succ (P : X → ℝ) (M : ℕ) (u : X → ℝ) (G : ℝ → ℝ) :
    iidExp P (M + 1) (fun c => G (∑ i, u (c i))) =
      ∑ x, P x * iidExp P M (fun c => G (u x + ∑ i, u (c i))) := by
  rw [iidExp_succ]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  unfold iidExp
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- Expectation of the empirical mean of `u`. -/
theorem iidExp_sum (P : X → ℝ) (hP1 : ∑ x, P x = 1) (M : ℕ) (u : X → ℝ) :
    iidExp P M (fun c => ∑ i, u (c i)) = M * ∑ x, P x * u x := by
  unfold iidExp
  have : ∀ c : Fin M → X, (∏ i, P (c i)) * ∑ i, u (c i) = ∑ i, (∏ j, P (c j)) * u (c i) := by
    intro c; rw [Finset.mul_sum]
  simp_rw [this]
  rw [Finset.sum_comm]
  have h2 := fun i => iidExp_coord P hP1 M i u
  unfold iidExp at h2
  simp_rw [h2]
  simp

/-- Weights of the i.i.d. law sum to one. -/
theorem iidExp_one (P : X → ℝ) (hP1 : ∑ x, P x = 1) (M : ℕ) :
    ∑ c : Fin M → X, ∏ i, P (c i) = 1 := by
  have h := iidExp_const P hP1 M 1
  simpa [iidExp] using h

theorem iidWeight_nonneg (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) {M : ℕ} (c : Fin M → X) :
    0 ≤ ∏ i, P (c i) := Finset.prod_nonneg fun i _ => hP _

/-- Union bound: probability that some codeword lies in a set. -/
theorem iidExp_exists_le (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) (M : ℕ)
    (bad : X → Prop) [DecidablePred bad] :
    iidExp P M (fun c => if ∃ i, bad (c i) then (1:ℝ) else 0) ≤
      M * ∑ x, P x * (if bad x then 1 else 0) := by
  have h : ∀ c : Fin M → X, (if ∃ i, bad (c i) then (1:ℝ) else 0) ≤
      ∑ i, (if bad (c i) then (1:ℝ) else 0) := by
    intro c
    have h0 : ∀ j ∈ (Finset.univ : Finset (Fin M)), (0:ℝ) ≤ if bad (c j) then 1 else 0 :=
      fun j _ => by split_ifs <;> norm_num
    by_cases hc : ∃ i, bad (c i)
    · obtain ⟨i, hi⟩ := hc
      rw [if_pos ⟨i, hi⟩]
      calc (1:ℝ) = (if bad (c i) then (1:ℝ) else 0) := (if_pos hi).symm
        _ ≤ ∑ j, (if bad (c j) then (1:ℝ) else 0) :=
          Finset.single_le_sum (f := fun j => if bad (c j) then (1:ℝ) else 0) h0
            (Finset.mem_univ i)
    · rw [if_neg hc]
      exact Finset.sum_nonneg h0
  calc iidExp P M (fun c => if ∃ i, bad (c i) then (1:ℝ) else 0)
      ≤ iidExp P M (fun c => ∑ i, (if bad (c i) then (1:ℝ) else 0)) := iidExp_mono P hP M h
    _ = M * ∑ x, P x * (if bad x then (1:ℝ) else 0) :=
        iidExp_sum P hP1 M (fun x => if bad x then (1:ℝ) else 0)

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
