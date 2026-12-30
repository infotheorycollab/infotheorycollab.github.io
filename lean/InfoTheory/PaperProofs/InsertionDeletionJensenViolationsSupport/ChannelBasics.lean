import InfoTheory.Problems.InsertionDeletionChannel
import InfoTheory.Bridge.Mathlib
import InfoTheory.Bridge.CoverThomas
import InfoTheory.Bridge.FeketeAndCopyLemma

/-!
# Core Channel Representation for Gallager's Binary Insertion–Deletion Channel

Constructs the explicit finite probability space `(X^n, E^n, R^n)` underlying Gallager's
memoryless binary insertion–deletion channel `IDS(p_d, p_i)` and proves that:
* `idsProb_eq_sum_edit_repl`: the recursive transition probability `idsProb` equals the
  pushforward mass of `(E^n, R^n)` under `idsOutList`.
* `idsProb_sum_one`: exact normalization over `OutType n = Σ k : Fin (2 * n + 1), Fin k.1 → Bool`.
* `idsMI_eq_mutualInfo`: `idsMI pd pi n P` equals `mutualInfo (idsXYDist pd pi ... n P)`.
* Basic bounds: `0 ≤ idsMI ≤ shannonEntropy P ≤ n` and `BddAbove` for `idsMaxMI`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.InsertionDeletionChannel

/-- Per-symbol edit type in Gallager's binary insertion–deletion channel:
    deletion (`D`), keep (`K`), or two-bit random replacement (`I`). -/
inductive Edit where
  | D
  | K
  | I
  deriving DecidableEq, Repr

instance : Fintype Edit where
  elems := {Edit.D, Edit.K, Edit.I}
  complete := by
    intro e
    cases e <;> simp

/-- Output alphabet for blocklength `n`: binary strings of length `0 ≤ k ≤ 2n`. -/
abbrev OutType (n : ℕ) := Σ k : Fin (2 * n + 1), Fin k.1 → Bool

/-- Per-symbol emitted bits for input bit `x`, edit `e`, and replacement pair `r`. -/
def editOut (x : Bool) (e : Edit) (r : Bool × Bool) : List Bool :=
  match e with
  | Edit.D => []
  | Edit.K => [x]
  | Edit.I => [r.1, r.2]

lemma editOut_length_le_two (x : Bool) (e : Edit) (r : Bool × Bool) :
    (editOut x e r).length ≤ 2 := by
  cases e <;> simp [editOut]

/-- Per-symbol output length (depends only on `e`). -/
def editLen : Edit → ℕ
  | Edit.D => 0
  | Edit.K => 1
  | Edit.I => 2

lemma editOut_length (x : Bool) (e : Edit) (r : Bool × Bool) :
    (editOut x e r).length = editLen e := by
  cases e <;> rfl

/-- List-level channel realization: concatenates per-symbol outputs. -/
def idsOutList : List Bool → List Edit → List (Bool × Bool) → List Bool
  | x :: xs, e :: es, r :: rs => editOut x e r ++ idsOutList xs es rs
  | _, _, _ => []

lemma idsOutList_length_le :
    ∀ (xs : List Bool) (es : List Edit) (rs : List (Bool × Bool)),
      (idsOutList xs es rs).length ≤ 2 * xs.length
  | [], _, _ => by simp [idsOutList]
  | _ :: _, [], _ => by simp [idsOutList]
  | _ :: _, _ :: _, [] => by simp [idsOutList]
  | x :: xs, e :: es, r :: rs => by
      simp only [idsOutList, List.length_append, List.length_cons]
      have h1 := editOut_length_le_two x e r
      have h2 := idsOutList_length_le xs es rs
      omega

lemma idsOutList_length_eq_sum {n : ℕ} (x : Fin n → Bool) (e : Fin n → Edit)
    (r : Fin n → Bool × Bool) :
    (idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r)).length =
      ∑ i : Fin n, editLen (e i) := by
  induction n with
  | zero => simp [idsOutList]
  | succ n ih =>
      simp only [List.ofFn_succ, idsOutList, List.length_append, editOut_length, Fin.sum_univ_succ]
      rw [ih (fun i => x i.succ) (fun i => e i.succ) (fun i => r i.succ)]

/-- Blocklength-`n` channel map into `OutType n`. -/
def idsOut {n : ℕ} (x : Fin n → Bool) (e : Fin n → Edit) (r : Fin n → Bool × Bool) :
    OutType n :=
  ⟨⟨(idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r)).length, by
    have h := idsOutList_length_le (List.ofFn x) (List.ofFn e) (List.ofFn r)
    rw [List.length_ofFn] at h
    exact Nat.lt_succ_of_le h⟩,
   fun i => (idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r)).get ⟨i.1, i.2⟩⟩

lemma idsOut_toList {n : ℕ} (x : Fin n → Bool) (e : Fin n → Edit) (r : Fin n → Bool × Bool) :
    List.ofFn (idsOut x e r).2 = idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) := by
  dsimp only [idsOut]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

lemma idsOut_fst_val {n : ℕ} (x : Fin n → Bool) (e : Fin n → Edit) (r : Fin n → Bool × Bool) :
    (idsOut x e r).1.1 = ∑ i : Fin n, editLen (e i) := by
  dsimp only [idsOut]
  exact idsOutList_length_eq_sum x e r

lemma outType_ext {n : ℕ} {y₁ y₂ : OutType n}
    (h : List.ofFn y₁.2 = List.ofFn y₂.2) : y₁ = y₂ := by
  rcases y₁ with ⟨⟨k₁, hk₁⟩, f₁⟩
  rcases y₂ with ⟨⟨k₂, hk₂⟩, f₂⟩
  have hlen : k₁ = k₂ := by
    have := congrArg List.length h
    simpa using this
  subst hlen
  have hf : f₁ = f₂ := List.ofFn_inj.mp h
  subst hf
  rfl

lemma probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) :
    P = Q := by
  cases P
  cases Q
  congr
  funext a
  exact h a

/-- Per-symbol edit probability. -/
def editProb1 (pd pi : ℝ) : Edit → ℝ
  | Edit.D => pd
  | Edit.K => 1 - pd - pi
  | Edit.I => pi

lemma editProb1_sum_one (pd pi : ℝ) : ∑ e : Edit, editProb1 pd pi e = 1 := by
  have : (Finset.univ : Finset Edit) = {Edit.D, Edit.K, Edit.I} := rfl
  rw [this]
  simp [editProb1]

lemma editProb1_nonneg {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (e : Edit) : 0 ≤ editProb1 pd pi e := by
  cases e with
  | D => exact hpd
  | K => simp [editProb1]; linarith
  | I => exact hpi

/-- Single-symbol edit distribution. -/
noncomputable def editDist1 (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1) :
    ProbDist Edit where
  pmf := editProb1 pd pi
  nonneg := editProb1_nonneg hpd hpi hp
  sum_one := editProb1_sum_one pd pi

/-- I.i.d. edit-vector distribution on `Fin n → Edit`. -/
noncomputable def editDist (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) : ProbDist (Fin n → Edit) :=
  iidDist (editDist1 pd pi hpd hpi hp) n

/-- Uniform replacement-pair distribution on `Fin n → Bool × Bool`. -/
noncomputable def replDist (n : ℕ) : ProbDist (Fin n → Bool × Bool) :=
  ProbDist.uniform

lemma replDist_pmf (n : ℕ) (r : Fin n → Bool × Bool) :
    (replDist n).pmf r = ((1 : ℝ) / 4) ^ n := by
  simp only [replDist, ProbDist.uniform, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [one_div, one_div, inv_pow]

/-- Exact representation of `idsProb` as the marginal over `(E^n, R^n)`. -/
theorem idsProb_eq_sum_edit_repl (pd pi : ℝ) :
    ∀ (n : ℕ) (x : Fin n → Bool) (y : List Bool),
      idsProb pd pi (List.ofFn x) y =
        ∑ e : Fin n → Edit, (∏ i : Fin n, editProb1 pd pi (e i)) *
          ∑ r : Fin n → Bool × Bool, ((1 : ℝ) / 4) ^ n *
            (if idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) = y then 1 else 0)
  | 0, x, y => by
      simp only [List.ofFn_zero, Finset.univ_unique, Finset.sum_singleton, one_mul, pow_zero,
        idsOutList]
      cases y with
      | nil => simp [idsProb]
      | cons b ys => simp [idsProb]
  | n + 1, x, y => by
      let x0 := x 0
      let xs : Fin n → Bool := fun i => x i.succ
      have hx : List.ofFn x = x0 :: List.ofFn xs := List.ofFn_succ
      rw [hx]
      let eEquiv : Edit × (Fin n → Edit) ≃ (Fin (n + 1) → Edit) :=
        Fin.consEquiv (fun _ => Edit)
      let rEquiv : (Bool × Bool) × (Fin n → Bool × Bool) ≃ (Fin (n + 1) → Bool × Bool) :=
        Fin.consEquiv (fun _ => Bool × Bool)
      rw [← eEquiv.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (e0 : Edit) (es : Fin n → Edit),
          (∏ i : Fin (n + 1), editProb1 pd pi (eEquiv (e0, es) i)) *
            (∑ r : Fin (n + 1) → Bool × Bool, ((1 : ℝ) / 4) ^ (n + 1) *
              (if idsOutList (x0 :: List.ofFn xs) (List.ofFn (eEquiv (e0, es))) (List.ofFn r) = y
                then 1 else 0)) =
          editProb1 pd pi e0 * (∏ i : Fin n, editProb1 pd pi (es i)) *
            (∑ r0 : Bool × Bool, (1 / 4 : ℝ) *
              ∑ rs : Fin n → Bool × Bool, ((1 : ℝ) / 4) ^ n *
                (if editOut x0 e0 r0 ++ idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = y
                  then 1 else 0)) := by
        intro e0 es
        have hprod : (∏ i : Fin (n + 1), editProb1 pd pi (eEquiv (e0, es) i)) =
            editProb1 pd pi e0 * ∏ i : Fin n, editProb1 pd pi (es i) := by
          rw [Fin.prod_univ_succ]
          rfl
        rw [hprod]
        congr 1
        rw [← rEquiv.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun r0 _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun rs _ => ?_)
        have heList : List.ofFn (eEquiv (e0, es)) = e0 :: List.ofFn es := by
          rw [List.ofFn_succ]; rfl
        have hrList : List.ofFn (rEquiv (r0, rs)) = r0 :: List.ofFn rs := by
          rw [List.ofFn_succ]; rfl
        rw [heList, hrList, idsOutList, pow_succ', mul_assoc]
      simp_rw [hterm]
      have hEditSum : ∀ (f : Edit → ℝ), (∑ e0 : Edit, f e0) = f Edit.D + f Edit.K + f Edit.I := by
        intro f
        have : (Finset.univ : Finset Edit) = {Edit.D, Edit.K, Edit.I} := rfl
        rw [this]
        simp [add_assoc]
      rw [hEditSum]
      have hConstR0 : ∀ (c : ℝ), (∑ _r0 : Bool × Bool, ((1 : ℝ) / 4) * c) = c := by
        intro c
        rw [Finset.sum_const, Finset.card_univ]
        simp only [Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
        ring
      have hPairR0 : ∀ (b₁ b₂ : Bool) (c : ℝ),
          (∑ r0 : Bool × Bool, ((1 : ℝ) / 4) * (if r0.1 = b₁ ∧ r0.2 = b₂ then c else 0)) =
            ((1 : ℝ) / 4) * c := by
        intro b₁ b₂ c
        have h : ∀ r0 : Bool × Bool,
            ((1 : ℝ) / 4) * (if r0.1 = b₁ ∧ r0.2 = b₂ then c else 0) =
              if r0 = (b₁, b₂) then ((1 : ℝ) / 4) * c else 0 := by
          intro ⟨a, b⟩
          by_cases h1 : a = b₁ <;> by_cases h2 : b = b₂ <;> simp [h1, h2]
        simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hD0 : editProb1 pd pi Edit.D = pd := rfl
      have hK0 : editProb1 pd pi Edit.K = 1 - pd - pi := rfl
      have hI0 : editProb1 pd pi Edit.I = pi := rfl
      -- General D-branch helper
      have hD_branch : ∀ (z : List Bool),
          (∑ es : Fin n → Edit, editProb1 pd pi Edit.D * (∏ i, editProb1 pd pi (es i)) *
            ∑ r0 : Bool × Bool, (1 / 4 : ℝ) * ∑ rs : Fin n → Bool × Bool,
              ((1 : ℝ) / 4) ^ n *
                (if editOut x0 Edit.D r0 ++ idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = z
                  then 1 else 0)) =
          pd * idsProb pd pi (List.ofFn xs) z := by
        intro z
        rw [hD0]
        have hnil : ∀ (es : Fin n → Edit) (r0 : Bool × Bool) (rs : Fin n → Bool × Bool),
            (if editOut x0 Edit.D r0 ++ idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = z
              then (1 : ℝ) else 0) =
            if idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = z then 1 else 0 := by
          intro es r0 rs; rfl
        simp_rw [hnil, hConstR0, mul_assoc]
        rw [← Finset.mul_sum, ← idsProb_eq_sum_edit_repl pd pi n xs z]
      match y with
      | [] =>
          rw [hD_branch []]
          simp only [idsProb, editOut, List.cons_append, List.cons_ne_nil,
            ite_false, mul_zero, Finset.sum_const_zero, add_zero]
      | [b] =>
          rw [hD_branch [b]]
          have hK : (∑ es : Fin n → Edit, editProb1 pd pi Edit.K * (∏ i, editProb1 pd pi (es i)) *
              ∑ r0 : Bool × Bool, (1 / 4 : ℝ) * ∑ rs : Fin n → Bool × Bool,
                ((1 : ℝ) / 4) ^ n *
                  (if editOut x0 Edit.K r0 ++ idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = [b]
                    then 1 else 0)) =
              if x0 = b then (1 - pd - pi) * idsProb pd pi (List.ofFn xs) [] else 0 := by
            simp only [hK0, editOut, List.cons_append, List.nil_append]
            by_cases hxb : x0 = b
            · subst hxb
              simp only [ite_true, List.cons.injEq, true_and]
              simp_rw [hConstR0, mul_assoc]
              rw [← Finset.mul_sum, ← idsProb_eq_sum_edit_repl pd pi n xs []]
            · simp only [hxb, ite_false, List.cons.injEq, false_and, mul_zero,
                Finset.sum_const_zero]
          have hI : (∑ es : Fin n → Edit, editProb1 pd pi Edit.I * (∏ i, editProb1 pd pi (es i)) *
              ∑ r0 : Bool × Bool, (1 / 4 : ℝ) * ∑ rs : Fin n → Bool × Bool,
                ((1 : ℝ) / 4) ^ n *
                  (if editOut x0 Edit.I r0 ++ idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = [b]
                    then 1 else 0)) = 0 := by
            simp [editOut]
          rw [hK, hI, add_zero]
          rfl
      | b₁ :: b₂ :: ys =>
          rw [hD_branch (b₁ :: b₂ :: ys)]
          have hK : (∑ es : Fin n → Edit, editProb1 pd pi Edit.K * (∏ i, editProb1 pd pi (es i)) *
              ∑ r0 : Bool × Bool, (1 / 4 : ℝ) * ∑ rs : Fin n → Bool × Bool,
                ((1 : ℝ) / 4) ^ n *
                  (if editOut x0 Edit.K r0 ++ idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = b₁ :: b₂ :: ys
                    then 1 else 0)) =
              if x0 = b₁ then (1 - pd - pi) * idsProb pd pi (List.ofFn xs) (b₂ :: ys) else 0 := by
            simp only [hK0, editOut, List.cons_append, List.nil_append]
            by_cases hxb : x0 = b₁
            · subst hxb
              simp only [ite_true, List.cons.injEq, true_and]
              simp_rw [hConstR0, mul_assoc]
              rw [← Finset.mul_sum, ← idsProb_eq_sum_edit_repl pd pi n xs (b₂ :: ys)]
            · simp only [hxb, ite_false, List.cons.injEq, false_and, mul_zero,
                Finset.sum_const_zero]
          have hI : (∑ es : Fin n → Edit, editProb1 pd pi Edit.I * (∏ i, editProb1 pd pi (es i)) *
              ∑ r0 : Bool × Bool, (1 / 4 : ℝ) * ∑ rs : Fin n → Bool × Bool,
                ((1 : ℝ) / 4) ^ n *
                  (if editOut x0 Edit.I r0 ++ idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = b₁ :: b₂ :: ys
                    then 1 else 0)) = (pi / 4) * idsProb pd pi (List.ofFn xs) ys := by
            simp only [hI0]
            have hinner : ∀ (es : Fin n → Edit) (r0 : Bool × Bool),
                (∑ rs : Fin n → Bool × Bool, ((1 : ℝ) / 4) ^ n *
                  (if editOut x0 Edit.I r0 ++ idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = b₁ :: b₂ :: ys
                    then 1 else 0)) =
                if r0.1 = b₁ ∧ r0.2 = b₂ then
                  ∑ rs : Fin n → Bool × Bool, ((1 : ℝ) / 4) ^ n *
                    (if idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = ys then 1 else 0)
                else 0 := by
              intro es r0
              by_cases hr1 : r0.1 = b₁ <;> by_cases hr2 : r0.2 = b₂ <;>
                simp [editOut, hr1, hr2]
            simp_rw [hinner, hPairR0]
            have hpull : (∑ es : Fin n → Edit, pi * (∏ i, editProb1 pd pi (es i)) *
                ((1 / 4 : ℝ) * ∑ rs : Fin n → Bool × Bool, ((1 : ℝ) / 4) ^ n *
                  (if idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = ys then 1 else 0))) =
                (pi / 4) * ∑ es : Fin n → Edit, (∏ i, editProb1 pd pi (es i)) *
                  ∑ rs : Fin n → Bool × Bool, ((1 : ℝ) / 4) ^ n *
                    (if idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = ys then 1 else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun es _ => ?_)
              ring
            rw [hpull, ← idsProb_eq_sum_edit_repl pd pi n xs ys]
          rw [hK, hI]
          rfl

/-- Nonnegativity of `idsProb` on the parameter simplex `Δ`. -/
theorem idsProb_nonneg {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (x y : List Bool) : 0 ≤ idsProb pd pi x y := by
  have hx : x = List.ofFn (fun i : Fin x.length => x.get i) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hx, idsProb_eq_sum_edit_repl]
  apply Finset.sum_nonneg
  intro e _
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun i _ => editProb1_nonneg hpd hpi hp (e i))
  · apply Finset.sum_nonneg
    intro r _
    apply mul_nonneg (by positivity)
    split_ifs <;> norm_num

/-- Normalization: `∑ y : OutType n, idsProb pd pi (List.ofFn x) (List.ofFn y.2) = 1`. -/
theorem idsProb_sum_one (pd pi : ℝ) (n : ℕ) (x : Fin n → Bool) :
    ∑ y : OutType n, idsProb pd pi (List.ofFn x) (List.ofFn y.2) = 1 := by
  simp_rw [idsProb_eq_sum_edit_repl]
  rw [Finset.sum_comm]
  have hinner : ∀ (e : Fin n → Edit),
      (∑ y : OutType n, (∏ i, editProb1 pd pi (e i)) *
        ∑ r : Fin n → Bool × Bool, ((1 : ℝ) / 4) ^ n *
          (if idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) = List.ofFn y.2 then 1 else 0)) =
      ∏ i, editProb1 pd pi (e i) := by
    intro e
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hr : ∀ r : Fin n → Bool × Bool,
        (∑ y : OutType n, ((1 : ℝ) / 4) ^ n *
          (if idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) = List.ofFn y.2 then 1 else 0)) =
        ((1 : ℝ) / 4) ^ n := by
      intro r
      rw [← Finset.mul_sum]
      have hite : ∀ y : OutType n,
          (if idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) = List.ofFn y.2 then (1 : ℝ) else 0) =
          if y = idsOut x e r then 1 else 0 := by
        intro y
        by_cases h : y = idsOut x e r
        · subst h; simp [idsOut_toList]
        · have hne : idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) ≠ List.ofFn y.2 := by
            intro heq
            apply h
            apply outType_ext
            rw [idsOut_toList, heq]
          simp [h, hne]
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one]
    simp_rw [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    have h4 : (((2 * 2 : ℕ) ^ n : ℕ) : ℝ) * ((1 : ℝ) / 4) ^ n = 1 := by
      push_cast
      rw [← mul_pow]
      norm_num
    rw [h4, mul_one]
  simp_rw [hinner]
  rw [← Fintype.prod_sum]
  simp [editProb1_sum_one]

/-- Joint distribution of `(X^n, E^n, R^n)`. -/
noncomputable def idsJointDist (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (P : ProbDist (Fin n → Bool)) :
    ProbDist ((Fin n → Bool) × (Fin n → Edit) × (Fin n → Bool × Bool)) :=
  P.prod ((editDist pd pi hpd hpi hp n).prod (replDist n))

/-- Joint input-output distribution `(X^n, Y)` of Gallager's channel. -/
noncomputable def idsXYDist (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (P : ProbDist (Fin n → Bool)) :
    ProbDist ((Fin n → Bool) × OutType n) :=
  (idsJointDist pd pi hpd hpi hp n P).map (fun t => (t.1, idsOut t.1 t.2.1 t.2.2))

lemma idsXYDist_pmf (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (P : ProbDist (Fin n → Bool)) (x : Fin n → Bool) (y : OutType n) :
    (idsXYDist pd pi hpd hpi hp n P).pmf (x, y) =
      P.pmf x * idsProb pd pi (List.ofFn x) (List.ofFn y.2) := by
  simp only [idsXYDist, ProbDist.map, idsJointDist, ProbDist.prod]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x' : Fin n → Bool,
      (∑ er : (Fin n → Edit) × (Fin n → Bool × Bool),
        if (x', idsOut x' er.1 er.2) = (x, y) then
          P.pmf x' * ((editDist pd pi hpd hpi hp n).pmf er.1 * (replDist n).pmf er.2)
        else 0) =
      if x' = x then
        P.pmf x * ∑ er : (Fin n → Edit) × (Fin n → Bool × Bool),
          if idsOut x er.1 er.2 = y then
            (editDist pd pi hpd hpi hp n).pmf er.1 * (replDist n).pmf er.2
          else 0
      else 0 := by
    intro x'
    by_cases hx : x' = x
    · subst hx
      simp only [ite_true, Prod.mk.injEq, true_and]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun er _ => ?_)
      split_ifs <;> ring
    · simp [hx]
  simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  rw [idsProb_eq_sum_edit_repl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have he : (editDist pd pi hpd hpi hp n).pmf e = ∏ i, editProb1 pd pi (e i) := rfl
  rw [he, replDist_pmf]
  have hcond : (idsOut x e r = y) ↔
      (idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) = List.ofFn y.2) := by
    constructor
    · intro h; rw [← h, idsOut_toList]
    · intro h; apply outType_ext; rw [idsOut_toList, h]
  by_cases hc : idsOut x e r = y
  · simp [hc, hcond.mp hc]
  · simp [hc, mt hcond.mpr hc]

lemma idsXYDist_fst (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (P : ProbDist (Fin n → Bool)) :
    (idsXYDist pd pi hpd hpi hp n P).fst = P := by
  apply probDist_ext
  intro x
  simp only [ProbDist.fst, idsXYDist_pmf, ← Finset.mul_sum, idsProb_sum_one, mul_one]

lemma idsXYDist_snd_pmf (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (P : ProbDist (Fin n → Bool)) (y : OutType n) :
    (idsXYDist pd pi hpd hpi hp n P).snd.pmf y =
      ∑ x : Fin n → Bool, P.pmf x * idsProb pd pi (List.ofFn x) (List.ofFn y.2) := by
  simp only [ProbDist.snd, idsXYDist_pmf]

/-- **Core Bridge Theorem:** `idsMI` equals `mutualInfo (idsXYDist ...)`. -/
theorem idsMI_eq_mutualInfo (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (P : ProbDist (Fin n → Bool)) :
    idsMI pd pi n P = mutualInfo (idsXYDist pd pi hpd hpi hp n P) := by
  set Q := idsXYDist pd pi hpd hpi hp n P
  have hMI : mutualInfo Q = shannonEntropy Q.snd - condEntropy (Q.map Prod.swap) := by
    rw [← mutualInfo_swap Q]
    unfold mutualInfo condEntropy
    rw [fst_map_swap, shannonEntropy_swap]
    ring
  rw [hMI]
  unfold idsMI
  have hY : shannonEntropy Q.snd =
      ∑ y : OutType n, negPLogP (∑ x : Fin n → Bool,
        P.pmf x * idsProb pd pi (List.ofFn x) (List.ofFn y.2)) := by
    unfold shannonEntropy
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [idsXYDist_snd_pmf]
  rw [hY]
  have hcond : condEntropy (Q.map Prod.swap) =
      ∑ x : Fin n → Bool, P.pmf x *
        ∑ y : OutType n, negPLogP (idsProb pd pi (List.ofFn x) (List.ofFn y.2)) := by
    unfold condEntropy
    rw [shannonEntropy_swap, snd_map_swap, idsXYDist_fst]
    unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    have hjoint : ∀ x : Fin n → Bool,
        (∑ y : OutType n, negPLogP (Q.pmf (x, y))) =
          negPLogP (P.pmf x) +
            P.pmf x * ∑ y : OutType n, negPLogP (idsProb pd pi (List.ofFn x) (List.ofFn y.2)) := by
      intro x
      by_cases hpx : P.pmf x = 0
      · simp only [Q, idsXYDist_pmf, hpx, zero_mul, negPLogP_zero, Finset.sum_const_zero, add_zero]
      · have hpx_pos : 0 < P.pmf x := lt_of_le_of_ne (P.nonneg x) (Ne.symm hpx)
        have hterm : ∀ y : OutType n,
            negPLogP (Q.pmf (x, y)) =
              idsProb pd pi (List.ofFn x) (List.ofFn y.2) * negPLogP (P.pmf x) +
                P.pmf x * negPLogP (idsProb pd pi (List.ofFn x) (List.ofFn y.2)) := by
          intro y
          change negPLogP ((idsXYDist pd pi hpd hpi hp n P).pmf (x, y)) = _
          rw [idsXYDist_pmf]
          set w := idsProb pd pi (List.ofFn x) (List.ofFn y.2)
          by_cases hw : w = 0
          · simp [hw, negPLogP_zero]
          · have hw_pos : 0 < w :=
              lt_of_le_of_ne (idsProb_nonneg hpd hpi hp _ _) (Ne.symm hw)
            have hmul_pos : 0 < P.pmf x * w := mul_pos hpx_pos hw_pos
            simp only [negPLogP, not_le.mpr hmul_pos, not_le.mpr hpx_pos, not_le.mpr hw_pos,
              ite_false, log2_mul_pos hpx_pos hw_pos]
            ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, idsProb_sum_one, one_mul,
          ← Finset.mul_sum]
    simp_rw [hjoint, Finset.sum_add_distrib]
    ring
  rw [hcond]

theorem idsMI_nonneg {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (P : ProbDist (Fin n → Bool)) : 0 ≤ idsMI pd pi n P := by
  rw [idsMI_eq_mutualInfo pd pi hpd hpi hp n P]
  exact mutualInfo_nonneg _

theorem idsMI_le_shannonEntropy {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (P : ProbDist (Fin n → Bool)) : idsMI pd pi n P ≤ shannonEntropy P := by
  rw [idsMI_eq_mutualInfo pd pi hpd hpi hp n P]
  set Q := idsXYDist pd pi hpd hpi hp n P
  have h1 : mutualInfo Q = shannonEntropy Q.fst - condEntropy Q := by
    unfold mutualInfo condEntropy; ring
  rw [h1, idsXYDist_fst]
  linarith [condEntropy_nonneg Q]

lemma log2_two_pow (n : ℕ) : log2 ((2 : ℝ) ^ n) = n := by
  unfold log2
  rw [Real.log_pow, mul_div_assoc, div_self (ne_of_gt (Real.log_pos one_lt_two)), mul_one]

theorem idsMI_le_n {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (P : ProbDist (Fin n → Bool)) : idsMI pd pi n P ≤ (n : ℝ) := by
  calc idsMI pd pi n P ≤ shannonEntropy P := idsMI_le_shannonEntropy hpd hpi hp n P
    _ ≤ log2 (Fintype.card (Fin n → Bool) : ℝ) := shannonEntropy_le_log2_card P
    _ = (n : ℝ) := by simp [Fintype.card_bool, Fintype.card_fin, log2_two_pow]

theorem idsMaxMI_bddAbove {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) : BddAbove { m : ℝ | ∃ P : ProbDist (Fin n → Bool), m = idsMI pd pi n P } := by
  refine ⟨(n : ℝ), ?_⟩
  rintro m ⟨P, rfl⟩
  exact idsMI_le_n hpd hpi hp n P

theorem idsMI_le_idsMaxMI {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (P : ProbDist (Fin n → Bool)) : idsMI pd pi n P ≤ idsMaxMI pd pi n :=
  le_csSup (idsMaxMI_bddAbove hpd hpi hp n) ⟨P, rfl⟩

theorem idsMaxMI_le_n {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) : idsMaxMI pd pi n ≤ (n : ℝ) := by
  apply csSup_le
  · exact ⟨_, ⟨ProbDist.uniform, rfl⟩⟩
  · rintro m ⟨P, rfl⟩
    exact idsMI_le_n hpd hpi hp n P

theorem idsMaxMI_zero {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1) :
    idsMaxMI pd pi 0 = 0 := by
  apply le_antisymm
  · simpa using idsMaxMI_le_n hpd hpi hp 0
  · exact le_trans (idsMI_nonneg hpd hpi hp 0 ProbDist.uniform)
      (idsMI_le_idsMaxMI hpd hpi hp 0 ProbDist.uniform)

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
