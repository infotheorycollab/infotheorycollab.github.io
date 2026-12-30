import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Finite Bernoulli subsets

`Ex p g f` is the expectation of `f X`, where `X` is the random subset of the finite ground set `g`
that contains each element independently with probability `p`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityRandomGraphs

variable {ι : Type*} [DecidableEq ι]

/-- Weight of the outcome `X ⊆ g`. -/
def wt (p : ℝ) (g X : Finset ι) : ℝ := p ^ X.card * (1 - p) ^ (g.card - X.card)

/-- Expectation over the Bernoulli-`p` random subset of `g`. -/
def Ex (p : ℝ) (g : Finset ι) (f : Finset ι → ℝ) : ℝ := ∑ X ∈ g.powerset, wt p g X * f X

/-- Real indicator of a proposition. -/
noncomputable def ind (P : Prop) : ℝ := by classical exact if P then 1 else 0

lemma ind_true {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
lemma ind_false {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]
lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [ind, hP, hQ]
lemma ind_not (P : Prop) : ind (¬ P) = 1 - ind P := by
  by_cases hP : P <;> simp [ind, hP]
lemma ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hP : P
  · rw [ind_true hP, ind_true (h hP)]
  · rw [ind_false hP]; exact ind_nonneg _
lemma ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by rw [propext h]

/-- Probability of an event about the Bernoulli-`p` random subset of `g`. -/
noncomputable def Pr (p : ℝ) (g : Finset ι) (Q : Finset ι → Prop) : ℝ :=
  Ex p g (fun X => ind (Q X))

section basic
variable {p : ℝ} {g : Finset ι}

omit [DecidableEq ι] in
lemma wt_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (X : Finset ι) : 0 ≤ wt p g X :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

omit [DecidableEq ι] in
lemma Ex_const (c : ℝ) : Ex p g (fun _ => c) = c := by
  unfold Ex wt
  rw [← Finset.sum_mul, Finset.sum_pow_mul_eq_add_pow]
  simp

omit [DecidableEq ι] in
lemma Ex_mono (h0 : 0 ≤ p) (h1 : p ≤ 1) {f f' : Finset ι → ℝ} (h : ∀ X ⊆ g, f X ≤ f' X) :
    Ex p g f ≤ Ex p g f' :=
  Finset.sum_le_sum fun X hX =>
    mul_le_mul_of_nonneg_left (h X (Finset.mem_powerset.1 hX)) (wt_nonneg h0 h1 X)

omit [DecidableEq ι] in
lemma Ex_congr {f f' : Finset ι → ℝ} (h : ∀ X ⊆ g, f X = f' X) : Ex p g f = Ex p g f' :=
  Finset.sum_congr rfl fun X hX => by rw [h X (Finset.mem_powerset.1 hX)]

omit [DecidableEq ι] in
lemma Ex_add (f f' : Finset ι → ℝ) : Ex p g (fun X => f X + f' X) = Ex p g f + Ex p g f' := by
  simp only [Ex, mul_add, Finset.sum_add_distrib]

omit [DecidableEq ι] in
lemma Ex_sub (f f' : Finset ι → ℝ) : Ex p g (fun X => f X - f' X) = Ex p g f - Ex p g f' := by
  simp only [Ex, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq ι] in
lemma Ex_const_mul (c : ℝ) (f : Finset ι → ℝ) : Ex p g (fun X => c * f X) = c * Ex p g f := by
  simp only [Ex, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq ι] in
lemma Ex_sum {α : Type*} (s : Finset α) (f : α → Finset ι → ℝ) :
    Ex p g (fun X => ∑ i ∈ s, f i X) = ∑ i ∈ s, Ex p g (f i) := by
  simp only [Ex, Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq ι] in
lemma Ex_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : Finset ι → ℝ} (h : ∀ X ⊆ g, 0 ≤ f X) :
    0 ≤ Ex p g f :=
  Finset.sum_nonneg fun X hX => mul_nonneg (wt_nonneg h0 h1 X) (h X (Finset.mem_powerset.1 hX))

omit [DecidableEq ι] in
lemma Pr_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (Q : Finset ι → Prop) : 0 ≤ Pr p g Q :=
  Ex_nonneg h0 h1 fun _ _ => ind_nonneg _

omit [DecidableEq ι] in
lemma Pr_mono (h0 : 0 ≤ p) (h1 : p ≤ 1) {Q Q' : Finset ι → Prop} (h : ∀ X ⊆ g, Q X → Q' X) :
    Pr p g Q ≤ Pr p g Q' :=
  Ex_mono h0 h1 fun X hX => ind_mono (h X hX)

omit [DecidableEq ι] in
lemma Pr_not (Q : Finset ι → Prop) : Pr p g (fun X => ¬ Q X) = 1 - Pr p g Q := by
  unfold Pr
  simp only [ind_not]
  rw [Ex_sub, Ex_const]

omit [DecidableEq ι] in
/-- Union bound. -/
lemma Pr_exists_le (h0 : 0 ≤ p) (h1 : p ≤ 1) {α : Type*} (s : Finset α)
    (Q : α → Finset ι → Prop) :
    Pr p g (fun X => ∃ i ∈ s, Q i X) ≤ ∑ i ∈ s, Pr p g (Q i) := by
  unfold Pr
  rw [← Ex_sum]
  refine Ex_mono h0 h1 fun X _ => ?_
  by_cases h : ∃ i ∈ s, Q i X
  · obtain ⟨i, hi, hq⟩ := h
    rw [ind_true ⟨i, hi, hq⟩, ← ind_true hq]
    exact Finset.single_le_sum (f := fun i => ind (Q i X)) (fun i _ => ind_nonneg _) hi
  · rw [ind_false h]
    exact Finset.sum_nonneg fun i _ => ind_nonneg _

/-- Conditioning on one coordinate. -/
lemma Ex_split {e : ι} (he : e ∈ g) (f : Finset ι → ℝ) :
    Ex p g f = p * Ex p (g.erase e) (fun X => f (insert e X)) + (1 - p) * Ex p (g.erase e) f := by
  obtain ⟨g', hg', rfl⟩ : ∃ g', e ∉ g' ∧ g = insert e g' :=
    ⟨g.erase e, Finset.notMem_erase _ _, (Finset.insert_erase he).symm⟩
  rw [Finset.erase_insert hg']
  unfold Ex
  rw [Finset.sum_powerset_insert hg', Finset.mul_sum, Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun X hX => ?_
    have hX' : e ∉ X := fun h => hg' (Finset.mem_powerset.1 hX h)
    unfold wt
    rw [Finset.card_insert_of_notMem hX', Finset.card_insert_of_notMem hg',
      Nat.add_sub_add_right, pow_succ]
    ring
  · refine Finset.sum_congr rfl fun X hX => ?_
    have hc := Finset.card_le_card (Finset.mem_powerset.1 hX)
    unfold wt
    rw [Finset.card_insert_of_notMem hg', Nat.succ_sub hc, pow_succ]
    ring

/-- A two-valued factor on one coordinate that the other factor does not see. -/
lemma Ex_coord {e : ι} (he : e ∈ g) (a b : ℝ) (f : Finset ι → ℝ)
    (hf : ∀ X, e ∉ X → f (insert e X) = f X) :
    Ex p g (fun X => (if e ∈ X then a else b) * f X) = (p * a + (1 - p) * b) * Ex p g f := by
  rw [Ex_split he, Ex_split he f]
  have h1 : Ex p (g.erase e) (fun X => (if e ∈ insert e X then a else b) * f (insert e X)) =
      a * Ex p (g.erase e) f := by
    rw [← Ex_const_mul]
    refine Ex_congr fun X hX => ?_
    have hX' : e ∉ X := fun h => Finset.notMem_erase e g (hX h)
    simp [hf X hX']
  have h2 : Ex p (g.erase e) (fun X => (if e ∈ X then a else b) * f X) =
      b * Ex p (g.erase e) f := by
    rw [← Ex_const_mul]
    refine Ex_congr fun X hX => ?_
    have hX' : e ∉ X := fun h => Finset.notMem_erase e g (hX h)
    simp [hX']
  have h3 : Ex p (g.erase e) (fun X => f (insert e X)) = Ex p (g.erase e) f :=
    Ex_congr fun X hX => hf X fun h => Finset.notMem_erase e g (hX h)
  rw [h1, h2, h3]; ring

lemma Ex_coord_le (h0 : 0 ≤ p) (h1 : p ≤ 1) {e : ι} (he : e ∈ g) (f : Finset ι → ℝ)
    (hf : ∀ X, e ∉ X → f (insert e X) ≤ f X) :
    Ex p g (fun X => ind (e ∈ X) * f X) ≤ p * Ex p g f := by
  rw [Ex_split he, Ex_split he f]
  have h2 : Ex p (g.erase e) (fun X => ind (e ∈ insert e X) * f (insert e X)) =
      Ex p (g.erase e) (fun X => f (insert e X)) :=
    Ex_congr fun X _ => by rw [ind_true (Finset.mem_insert_self e X), one_mul]
  have h3 : Ex p (g.erase e) (fun X => ind (e ∈ X) * f X) = 0 := by
    rw [← Ex_const (p := p) (g := g.erase e) 0]
    refine Ex_congr fun X hX => ?_
    rw [ind_false fun h => Finset.notMem_erase e g (hX h), zero_mul]
  have h4 : Ex p (g.erase e) (fun X => f (insert e X)) ≤ Ex p (g.erase e) f :=
    Ex_mono h0 h1 fun X hX => hf X fun h => Finset.notMem_erase e g (hX h)
  rw [h2, h3]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left h4
    (mul_nonneg h0 (sub_nonneg.2 h1))]

omit [DecidableEq ι] in
private lemma ind_insert_subset [DecidableEq ι] (e : ι) (S X : Finset ι) :
    ind (insert e S ⊆ X) = ind (e ∈ X) * ind (S ⊆ X) := by
  rw [← ind_and]; exact ind_congr Finset.insert_subset_iff

private lemma ind_subset_insert {e : ι} {S : Finset ι} (he : e ∉ S) (X : Finset ι) :
    ind (S ⊆ insert e X) = ind (S ⊆ X) :=
  ind_congr (Finset.subset_insert_iff_of_notMem he)

/-- `P(S ⊆ X)` factors out of any function that does not depend on the coordinates in `S`. -/
lemma Ex_subset_eq {S : Finset ι} (hS : S ⊆ g) (f : Finset ι → ℝ)
    (hf : ∀ e ∈ S, ∀ X, e ∉ X → f (insert e X) = f X) :
    Ex p g (fun X => ind (S ⊆ X) * f X) = p ^ S.card * Ex p g f := by
  induction S using Finset.induction_on with
  | empty => simp [ind]
  | insert e S he ih =>
    have hS' := Finset.insert_subset_iff.1 hS
    have h := Ex_coord (p := p) hS'.1 1 0 (fun X => ind (S ⊆ X) * f X) (by
      intro X hX
      rw [ind_subset_insert he, hf e (Finset.mem_insert_self _ _) X hX])
    rw [ih hS'.2 fun e' he' => hf e' (Finset.mem_insert_of_mem he')] at h
    rw [Finset.card_insert_of_notMem he, pow_succ]
    calc _ = Ex p g (fun X => (if e ∈ X then 1 else 0) * (ind (S ⊆ X) * f X)) :=
          Ex_congr fun X _ => by rw [ind_insert_subset, mul_assoc]; congr 1; simp [ind]
      _ = _ := by rw [h]; ring

/-- One-sided version for functions decreasing in the coordinates of `S`. -/
lemma Ex_subset_le (h0 : 0 ≤ p) (h1 : p ≤ 1) {S : Finset ι} (hS : S ⊆ g) (f : Finset ι → ℝ)
    (hf : ∀ e ∈ S, ∀ X, e ∉ X → f (insert e X) ≤ f X) :
    Ex p g (fun X => ind (S ⊆ X) * f X) ≤ p ^ S.card * Ex p g f := by
  induction S using Finset.induction_on with
  | empty => simp [ind]
  | insert e S he ih =>
    have hS' := Finset.insert_subset_iff.1 hS
    have h := Ex_coord_le h0 h1 hS'.1 (fun X => ind (S ⊆ X) * f X) (by
      intro X hX
      rw [ind_subset_insert he]
      exact mul_le_mul_of_nonneg_left (hf e (Finset.mem_insert_self _ _) X hX) (ind_nonneg _))
    have ih' := ih hS'.2 fun e' he' => hf e' (Finset.mem_insert_of_mem he')
    rw [Finset.card_insert_of_notMem he, pow_succ]
    calc _ = Ex p g (fun X => ind (e ∈ X) * (ind (S ⊆ X) * f X)) :=
          Ex_congr fun X _ => by rw [ind_insert_subset, mul_assoc]
      _ ≤ p * (p ^ S.card * Ex p g f) := h.trans (mul_le_mul_of_nonneg_left ih' h0)
      _ = _ := by ring

lemma Pr_subset {S : Finset ι} (hS : S ⊆ g) : Pr p g (fun X => S ⊆ X) = p ^ S.card := by
  have h := Ex_subset_eq (p := p) hS (fun _ => 1) (fun _ _ _ _ => rfl)
  simpa [Ex_const, Pr] using h

/-- Generating function of the number of chosen elements of `S`. -/
lemma Ex_prod_ite {S : Finset ι} (hS : S ⊆ g) (a b : ℝ) :
    Ex p g (fun X => ∏ e ∈ S, if e ∈ X then a else b) = (p * a + (1 - p) * b) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [Ex_const]
  | insert e S he ih =>
    have hS' := Finset.insert_subset_iff.1 hS
    rw [Finset.card_insert_of_notMem he, pow_succ, ← ih hS'.2, mul_comm,
      ← Ex_coord hS'.1 a b _ (fun X _ => Finset.prod_congr rfl fun e' he' => by
        have : e' ≠ e := fun h => he (h ▸ he')
        simp [this])]
    exact Ex_congr fun X _ => Finset.prod_insert he

lemma prod_ite_eq_pow (S X : Finset ι) (a : ℝ) :
    (∏ e ∈ S, if e ∈ X then a else 1) = a ^ (S ∩ X).card := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter]

/-- `P(S ∩ X = ∅) = (1-p)^|S|`. -/
lemma Pr_disjoint {S : Finset ι} (hS : S ⊆ g) :
    Pr p g (fun X => S ∩ X = ∅) = (1 - p) ^ S.card := by
  have h := Ex_prod_ite (p := p) hS 0 1
  rw [mul_zero, zero_add, mul_one] at h
  rw [← h]
  refine Ex_congr fun X _ => ?_
  rw [prod_ite_eq_pow]
  by_cases hc : S ∩ X = ∅
  · simp [ind, hc]
  · rw [ind_false hc, zero_pow (by simpa [Finset.card_eq_zero] using hc)]

end basic

end InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
