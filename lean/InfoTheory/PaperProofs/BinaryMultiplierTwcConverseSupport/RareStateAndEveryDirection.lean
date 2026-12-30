/-
Copyright (c) 2026 Information Theory Collaboration. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.EveryDirection
import Mathlib.Data.Nat.Choose.Sum

/-!
# Proposition 4 and Theorem 6: Rare-History Perturbations and All-Slope Strictness

This file proves:
- **Proposition 4 (`prop:rare_state_hessian`)**: `rare_state_closed_form_and_hessian` — exact
  closed form of `D_m(a', b')`, stationarity `∇D_m(a, b) = (0, 0)`, and exact `2 × 2` Hessian.
- **Theorem 6 (`thm:every_direction`)**: `shannon_inner_strictly_suboptimal_all_slopes` — under
  Shannon's 1961 derived-channel inner bound `ShannonDerivedChannelInnerBound`, for every interior
  slope `κ > 0`, `∃ p ∈ twcCapacityRegion binaryMultiplyingChannel, S_in κ < p.1 + κ * p.2`.
-/

namespace InfoTheory.PaperProofs.BinaryMultiplierTwcConverse

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.BinaryMultiplierTwoWayChannel

/-! ### Section 1: Rare-History `(m+1)`-Step Behavioral Strategy Pair -/

/-- Terminal 1's `(m+1)`-step rare-history behavioral strategy `S_m(a, b; a', b')`:
i.i.d. `Bern(a)` on slots `0, ..., m - 1`; at slot `m`, `Bern(a')` on `{X₁^m = 0^m}` and `Bern(a)` otherwise. -/
def rareStrategy1 (m : ℕ) (a a' : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ha'0 : 0 ≤ a') (ha'1 : a' ≤ 1) :
    BehavioralStrategy (m + 1) where
  prob := fun i xh _ =>
    if i.1 < m then a
    else if ∀ j : Fin i.1, xh j = false then a' else a
  nonneg := fun i xh _ => by split_ifs <;> assumption
  le_one := fun i xh _ => by split_ifs <;> assumption

/-- Terminal 2's `(m+1)`-step rare-history behavioral strategy `S_m(a, b; a', b')`:
i.i.d. `Bern(b)` on slots `0, ..., m - 1`; at slot `m`, `Bern(b')` on `{X₂^m = 1^m, Y^m = 0^m}` and `Bern(b)` otherwise. -/
def rareStrategy2 (m : ℕ) (b b' : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hb'0 : 0 ≤ b') (hb'1 : b' ≤ 1) :
    BehavioralStrategy (m + 1) where
  prob := fun i xh yh =>
    if i.1 < m then b
    else if ∀ j : Fin i.1, xh j = true ∧ yh j = false then b' else b
  nonneg := fun i xh yh => by split_ifs <;> assumption
  le_one := fun i xh yh => by split_ifs <;> assumption

/-- Closed-form expression `D_m(a', b')` of Proposition 4 (eq:Dm_exact). -/
noncomputable def DmFormula (m : ℕ) (κ a b a' b' : ℝ) : ℝ :=
  (1 - a) ^ m * b ^ m * (b' * binaryEntropy a' - b * binaryEntropy a) +
  (∑ j ∈ Finset.Icc 1 m, (Nat.choose m j : ℝ) * (1 - b) ^ j * (b * (1 - a)) ^ (m - j) * b *
    (binaryEntropy (a + (1 - a) ^ j * (a' - a)) - binaryEntropy a)) +
  κ * (1 - a) ^ m * (a' * binaryEntropy (b + b ^ m * (b' - b)) - a * binaryEntropy b)

/-! ### Section 2: Exact Closed-Form Evaluation of `D_m(a', b')` -/

/-- Helper: product of `bernWeight p (x j)` over `Fin k` sums to `1` over `x : Fin k → Bool`. -/
lemma sum_prod_bernWeight (k : ℕ) (p : ℝ) :
    ∑ x : Fin k → Bool, ∏ j : Fin k, bernWeight p (x j) = 1 := by
  rw [(Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => bernWeight p b)).symm]
  simp [bernWeight]

/-- Helper: prefix marginal of `behavioralJoint (rareStrategy1 ...) (rareStrategy2 ...)` on `Fin m`
is i.i.d. `Bern(a)^m × Bern(b)^m`. -/
lemma rare_prefix_pmf (m : ℕ) (a b a' b' : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (ha'0 : 0 ≤ a') (ha'1 : a' ≤ 1) (hb'0 : 0 ≤ b') (hb'1 : b' ≤ 1)
    (x₁ x₂ : Fin m → Bool) :
    ((behavioralJoint (rareStrategy1 m a a' ha0 ha1 ha'0 ha'1)
      (rareStrategy2 m b b' hb0 hb1 hb'0 hb'1)).map
      (fun xx => (fun j : Fin m => xx.1 j.castSucc, fun j : Fin m => xx.2 j.castSucc))).pmf (x₁, x₂) =
    (∏ j : Fin m, bernWeight a (x₁ j)) * (∏ j : Fin m, bernWeight b (x₂ j)) := by
  let p₁ := rareStrategy1 m a a' ha0 ha1 ha'0 ha'1
  let p₂ := rareStrategy2 m b b' hb0 hb1 hb'0 hb'1
  let e : ((Fin m → Bool) × (Fin m → Bool)) × (Bool × Bool) ≃
      (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) :=
    { toFun := fun t => (Fin.snoc t.1.1 t.2.1, Fin.snoc t.1.2 t.2.2)
      invFun := fun xx => ((fun i => xx.1 i.castSucc, fun i => xx.2 i.castSucc),
        (xx.1 (Fin.last m), xx.2 (Fin.last m)))
      left_inv := fun ⟨⟨f, g⟩, c, d⟩ => by
        apply Prod.ext
        · apply Prod.ext <;> funext i <;> simp [Fin.snoc_castSucc]
        · apply Prod.ext <;> simp [Fin.snoc_last]
      right_inv := fun ⟨f, g⟩ => by
        apply Prod.ext <;> funext i <;>
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc] }
  simp only [ProbDist.map]
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (x₁, x₂)]
  · have hterm : ∀ cd : Bool × Bool,
        (if (fun j : Fin m => (e ((x₁, x₂), cd)).1 j.castSucc, fun j : Fin m => (e ((x₁, x₂), cd)).2 j.castSucc) = (x₁, x₂) then
          (behavioralJoint p₁ p₂).pmf (e ((x₁, x₂), cd))
         else 0) =
        ((∏ j : Fin m, bernWeight a (x₁ j)) * (∏ j : Fin m, bernWeight b (x₂ j))) *
        (bernWeight (p₁.prob (Fin.last m) x₁ (fun j => x₁ j && x₂ j)) cd.1 *
         bernWeight (p₂.prob (Fin.last m) x₂ (fun j => x₁ j && x₂ j)) cd.2) := by
      intro cd
      have hcond : (fun j : Fin m => (e ((x₁, x₂), cd)).1 j.castSucc, fun j : Fin m => (e ((x₁, x₂), cd)).2 j.castSucc) = (x₁, x₂) := by
        apply Prod.ext <;> funext j <;> simp [e, Fin.snoc_castSucc]
      rw [if_pos hcond]
      simp only [behavioralJoint]
      rw [Fin.prod_univ_castSucc, ← Finset.prod_mul_distrib]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        have h1 : (e ((x₁, x₂), cd)).1 j.castSucc = x₁ j := by simp [e, Fin.snoc_castSucc]
        have h2 : (e ((x₁, x₂), cd)).2 j.castSucc = x₂ j := by simp [e, Fin.snoc_castSucc]
        simp [p₁, p₂, rareStrategy1, rareStrategy2, j.2, h1, h2]
      · have h1 : (fun j : Fin (Fin.last m).1 => (e ((x₁, x₂), cd)).1 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = x₁ := by
          funext j; exact Fin.snoc_castSucc (α := fun _ => Bool) cd.1 x₁ j
        have h2 : (fun j : Fin (Fin.last m).1 => (e ((x₁, x₂), cd)).2 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = x₂ := by
          funext j; exact Fin.snoc_castSucc (α := fun _ => Bool) cd.2 x₂ j
        have hy : (fun j : Fin (Fin.last m).1 => (e ((x₁, x₂), cd)).1 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩ &&
            (e ((x₁, x₂), cd)).2 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = fun j => x₁ j && x₂ j :=
          funext fun j => by rw [congrFun h1 j, congrFun h2 j]
        have h1' : (e ((x₁, x₂), cd)).1 (Fin.last m) = cd.1 := by simp [e, Fin.snoc_last]
        have h2' : (e ((x₁, x₂), cd)).2 (Fin.last m) = cd.2 := by simp [e, Fin.snoc_last]
        rw [h1, h2, hy, h1', h2']
        rfl
    refine (Finset.sum_congr rfl fun cd _ => by convert hterm cd).trans ?_
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    have hsum1 : ∑ a_1 : Bool, ∑ b_1 : Bool,
        bernWeight (p₁.prob (Fin.last m) x₁ (fun j => x₁ j && x₂ j)) a_1 *
        bernWeight (p₂.prob (Fin.last m) x₂ (fun j => x₁ j && x₂ j)) b_1 = 1 := by
      rw [Finset.sum_congr rfl fun a_1 _ => by rw [← Finset.mul_sum, bernWeight_sum, mul_one], bernWeight_sum]
    rw [hsum1, mul_one]
  · intro xx' _ hne
    refine Finset.sum_eq_zero fun cd _ => ?_
    have hcond : (fun j : Fin m => (e (xx', cd)).1 j.castSucc, fun j : Fin m => (e (xx', cd)).2 j.castSucc) = xx' := by
      apply Prod.ext <;> funext j <;> simp [e, Fin.snoc_castSucc]
    simp only [hcond, hne, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: for any `i : Fin m`, the `(i.1 + 1)`-prefix marginal of `behavioralJoint` for the rare-state
strategies is i.i.d. `Bern(a)^(i.1 + 1) × Bern(b)^(i.1 + 1)`, so slot `i.castSucc` contributes
exactly `b * h(a)` to `behavioralRate1` and `a * h(b)` to `behavioralRate2`. -/
lemma rare_early_slot_rates (m : ℕ) (a b a' b' : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (ha'0 : 0 ≤ a') (ha'1 : a' ≤ 1) (hb'0 : 0 ≤ b') (hb'1 : b' ≤ 1)
    (i : Fin m) :
    let J := behavioralJoint (rareStrategy1 m a a' ha0.le ha1.le ha'0 ha'1)
      (rareStrategy2 m b b' hb0.le hb1.le hb'0 hb'1)
    let Ufn : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) → (Fin i.castSucc.1 → Bool) × (Fin i.castSucc.1 → Bool) := fun xx =>
      (fun j => xx.2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩,
       fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)
    let Vfn : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) → (Fin i.castSucc.1 → Bool) × (Fin i.castSucc.1 → Bool) := fun xx =>
      (fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩,
       fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)
    (∑ u : (Fin i.castSucc.1 → Bool) × (Fin i.castSucc.1 → Bool),
      (J.map (fun xx => (xx.2 i.castSucc, Ufn xx))).pmf (true, u) *
        binaryEntropy (if (J.map Ufn).pmf u = 0 then 0 else (J.map (fun xx => (xx.1 i.castSucc, Ufn xx))).pmf (true, u) / (J.map Ufn).pmf u)) =
      b * binaryEntropy a ∧
    (∑ v : (Fin i.castSucc.1 → Bool) × (Fin i.castSucc.1 → Bool),
      (J.map (fun xx => (xx.1 i.castSucc, Vfn xx))).pmf (true, v) *
        binaryEntropy (if (J.map Vfn).pmf v = 0 then 0 else (J.map (fun xx => (xx.2 i.castSucc, Vfn xx))).pmf (true, v) / (J.map Vfn).pmf v)) =
      a * binaryEntropy b := by
  intro J Ufn Vfn
  let Jm : ProbDist ((Fin m → Bool) × (Fin m → Bool)) :=
    { pmf := fun xx => (∏ j : Fin m, bernWeight a (xx.1 j)) * (∏ j : Fin m, bernWeight b (xx.2 j))
      nonneg := fun xx => mul_nonneg (Finset.prod_nonneg fun _ _ => bernWeight_nonneg ha0.le ha1.le _)
        (Finset.prod_nonneg fun _ _ => bernWeight_nonneg hb0.le hb1.le _)
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, sum_prod_bernWeight, mul_one, sum_prod_bernWeight] }
  have hproj : J.map (fun xx => (fun j : Fin m => xx.1 j.castSucc, fun j : Fin m => xx.2 j.castSucc)) = Jm :=
    probDist_ext fun ⟨x₁, x₂⟩ => rare_prefix_pmf m a b a' b' ha0.le ha1.le hb0.le hb1.le ha'0 ha'1 hb'0 hb'1 x₁ x₂
  -- Under `Jm`, `xx.1 i` and `xx.2 i` are independent of `(xx.1^{<i}, xx.2^{<i})`!
  -- Specifically, for any predicate `Q` depending only on coordinates `< i`,
  -- `∑ xx, (if xx.1 i = true ∧ Q xx then Jm.pmf xx else 0) = a * ∑ xx, (if Q xx then Jm.pmf xx else 0)`!
  have hfactor1 : ∀ (Q : (Fin m → Bool) × (Fin m → Bool) → Prop) [DecidablePred Q],
      (∀ x₁ x₁' x₂, (∀ j : Fin m, j ≠ i → x₁ j = x₁' j) → (Q (x₁, x₂) ↔ Q (x₁', x₂))) →
      (∑ xx : (Fin m → Bool) × (Fin m → Bool), if xx.1 i = true ∧ Q xx then Jm.pmf xx else 0) =
      a * (∑ xx : (Fin m → Bool) × (Fin m → Bool), if Q xx then Jm.pmf xx else 0) := by
    intro Q _ hQ
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    -- Split `x₁ : Fin m → Bool` into `x₁ i` and `x₁` on `{j ≠ i}` via `Equiv.piSplitAt i`!
    let e := Equiv.piSplitAt i (fun _ : Fin m => Bool)
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    conv_rhs => rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun rest _ => ?_
    have hQ_indep : ∀ c : Bool, Q (e.symm (c, rest), x₂) ↔ Q (e.symm (true, rest), x₂) := fun c =>
      hQ _ _ _ fun j hj => by simp [e, Equiv.piSplitAt_symm_apply, hj]
    have hprod_split : ∀ c : Bool, (∏ j : Fin m, bernWeight a (e.symm (c, rest) j)) =
        bernWeight a c * ∏ j : {k : Fin m // k ≠ i}, bernWeight a (rest j) := fun c => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · simp [e]
      · refine Finset.prod_bij (fun x hx => (⟨x, (Finset.mem_erase.mp hx).1⟩ : {k : Fin m // k ≠ i}))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj => by simp [e, Equiv.piSplitAt_symm_apply, (Finset.mem_erase.mp hj).1])
    rw [Fintype.sum_bool, Fintype.sum_bool]
    have he_t : e.symm (true, rest) i = true := by simp [e]
    have he_f : e.symm (false, rest) i = false := by simp [e]
    simp only [he_t, he_f, true_and, false_and, ↓reduceIte, add_zero, Jm, hQ_indep false, hprod_split true, hprod_split false]
    by_cases hq : Q (e.symm (true, rest), x₂) <;> simp [hq, bernWeight] <;> ring
  have hfactor2 : ∀ (Q : (Fin m → Bool) × (Fin m → Bool) → Prop) [DecidablePred Q],
      (∀ x₁ x₂ x₂', (∀ j : Fin m, j ≠ i → x₂ j = x₂' j) → (Q (x₁, x₂) ↔ Q (x₁, x₂'))) →
      (∑ xx : (Fin m → Bool) × (Fin m → Bool), if xx.2 i = true ∧ Q xx then Jm.pmf xx else 0) =
      b * (∑ xx : (Fin m → Bool) × (Fin m → Bool), if Q xx then Jm.pmf xx else 0) := by
    intro Q _ hQ
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    let e := Equiv.piSplitAt i (fun _ : Fin m => Bool)
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    conv_rhs => rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun rest _ => ?_
    have hQ_indep : ∀ c : Bool, Q (x₁, e.symm (c, rest)) ↔ Q (x₁, e.symm (true, rest)) := fun c =>
      hQ _ _ _ fun j hj => by simp [e, Equiv.piSplitAt_symm_apply, hj]
    have hprod_split : ∀ c : Bool, (∏ j : Fin m, bernWeight b (e.symm (c, rest) j)) =
        bernWeight b c * ∏ j : {k : Fin m // k ≠ i}, bernWeight b (rest j) := fun c => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · simp [e]
      · refine Finset.prod_bij (fun x hx => (⟨x, (Finset.mem_erase.mp hx).1⟩ : {k : Fin m // k ≠ i}))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj => by simp [e, Equiv.piSplitAt_symm_apply, (Finset.mem_erase.mp hj).1])
    rw [Fintype.sum_bool, Fintype.sum_bool]
    have he_t : e.symm (true, rest) i = true := by simp [e]
    have he_f : e.symm (false, rest) i = false := by simp [e]
    simp only [he_t, he_f, true_and, false_and, ↓reduceIte, add_zero, Jm, hQ_indep false, hprod_split true, hprod_split false]
    by_cases hq : Q (x₁, e.symm (true, rest)) <;> simp [hq, bernWeight] <;> ring
  let Um : (Fin m → Bool) × (Fin m → Bool) → (Fin i.1 → Bool) × (Fin i.1 → Bool) := fun xx =>
    (fun j => xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩,
     fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)
  let Vm : (Fin m → Bool) × (Fin m → Bool) → (Fin i.1 → Bool) × (Fin i.1 → Bool) := fun xx =>
    (fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩,
     fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.2⟩)
  have hU_eq : J.map Ufn = Jm.map Um := by rw [← hproj, probDist_map_comp]; rfl
  have hX1U_eq : J.map (fun xx => (xx.1 i.castSucc, Ufn xx)) = Jm.map (fun xx => (xx.1 i, Um xx)) := by
    rw [← hproj, probDist_map_comp]; rfl
  have hX2U_eq : J.map (fun xx => (xx.2 i.castSucc, Ufn xx)) = Jm.map (fun xx => (xx.2 i, Um xx)) := by
    rw [← hproj, probDist_map_comp]; rfl
  have hV_eq : J.map Vfn = Jm.map Vm := by rw [← hproj, probDist_map_comp]; rfl
  have hX1V_eq : J.map (fun xx => (xx.1 i.castSucc, Vfn xx)) = Jm.map (fun xx => (xx.1 i, Vm xx)) := by
    rw [← hproj, probDist_map_comp]; rfl
  have hX2V_eq : J.map (fun xx => (xx.2 i.castSucc, Vfn xx)) = Jm.map (fun xx => (xx.2 i, Vm xx)) := by
    rw [← hproj, probDist_map_comp]; rfl
  constructor
  · simp only [hU_eq, hX1U_eq, hX2U_eq]
    have hterm : ∀ u : (Fin i.1 → Bool) × (Fin i.1 → Bool),
        (Jm.map (fun xx => (xx.2 i, Um xx))).pmf (true, u) *
          binaryEntropy (if (Jm.map Um).pmf u = 0 then 0 else (Jm.map (fun xx => (xx.1 i, Um xx))).pmf (true, u) / (Jm.map Um).pmf u) =
        b * (Jm.map Um).pmf u * binaryEntropy a := by
      intro u
      have hp1 : (Jm.map (fun xx => (xx.1 i, Um xx))).pmf (true, u) = a * (Jm.map Um).pmf u := by
        simp only [ProbDist.map]
        have hstep : (∑ xx, if (xx.1 i, Um xx) = (true, u) then Jm.pmf xx else 0) =
            (∑ xx, if xx.1 i = true ∧ Um xx = u then Jm.pmf xx else 0) :=
          Finset.sum_congr rfl fun xx _ => by
            by_cases h : xx.1 i = true ∧ Um xx = u
            · have heq : (xx.1 i, Um xx) = (true, u) := Prod.ext h.1 h.2
              simp [heq, h]
            · simp [show (xx.1 i, Um xx) ≠ (true, u) from fun heq => h ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩, h]
        have hfac := hfactor1 (fun xx => Um xx = u) fun x₁ x₁' x₂ h => by
          have : Um (x₁, x₂) = Um (x₁', x₂) := by
            apply Prod.ext; rfl; funext j; dsimp only [Um]
            rw [h ⟨j.1, Nat.lt_trans j.2 i.2⟩ (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega)]
          rw [this]
        have hstep2 : (∑ xx, if Um xx = u then Jm.pmf xx else 0) =
            (∑ x, if Um x = u then Jm.pmf x else 0) :=
          Finset.sum_congr rfl fun xx _ => by by_cases h : Um xx = u <;> simp [h]
        exact (Finset.sum_congr rfl fun xx _ => by by_cases h : (xx.1 i, Um xx) = (true, u) <;> simp [h]).trans
          (hstep.trans (hfac.trans (congrArg (a * ·) (hstep2.trans
            (Finset.sum_congr rfl fun xx _ => by by_cases h : Um xx = u <;> simp [h])))))
      have hp2 : (Jm.map (fun xx => (xx.2 i, Um xx))).pmf (true, u) = b * (Jm.map Um).pmf u := by
        simp only [ProbDist.map]
        have hstep : (∑ xx, if (xx.2 i, Um xx) = (true, u) then Jm.pmf xx else 0) =
            (∑ xx, if xx.2 i = true ∧ Um xx = u then Jm.pmf xx else 0) :=
          Finset.sum_congr rfl fun xx _ => by
            by_cases h : xx.2 i = true ∧ Um xx = u
            · have heq : (xx.2 i, Um xx) = (true, u) := Prod.ext h.1 h.2
              simp [heq, h]
            · simp [show (xx.2 i, Um xx) ≠ (true, u) from fun heq => h ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩, h]
        have hfac := hfactor2 (fun xx => Um xx = u) fun x₁ x₂ x₂' h => by
          have : Um (x₁, x₂) = Um (x₁, x₂') := by
            apply Prod.ext <;> funext j <;> dsimp only [Um]
            · exact h ⟨j.1, Nat.lt_trans j.2 i.2⟩ (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega)
            · rw [h ⟨j.1, Nat.lt_trans j.2 i.2⟩ (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega)]
          rw [this]
        have hstep2 : (∑ xx, if Um xx = u then Jm.pmf xx else 0) =
            (∑ x, if Um x = u then Jm.pmf x else 0) :=
          Finset.sum_congr rfl fun xx _ => by by_cases h : Um xx = u <;> simp [h]
        exact (Finset.sum_congr rfl fun xx _ => by by_cases h : (xx.2 i, Um xx) = (true, u) <;> simp [h]).trans
          (hstep.trans (hfac.trans (congrArg (b * ·) (hstep2.trans
            (Finset.sum_congr rfl fun xx _ => by by_cases h : Um xx = u <;> simp [h])))))
      rw [hp1, hp2]
      by_cases hu : (Jm.map Um).pmf u = 0
      · simp [hu]
      · simp only [hu, ↓reduceIte, mul_div_cancel_right₀ _ hu]
    calc (∑ u : (Fin i.1 → Bool) × (Fin i.1 → Bool),
            (Jm.map (fun xx => (xx.2 i, Um xx))).pmf (true, u) *
              binaryEntropy (if (Jm.map Um).pmf u = 0 then 0 else (Jm.map (fun xx => (xx.1 i, Um xx))).pmf (true, u) / (Jm.map Um).pmf u))
        = ∑ u : (Fin i.1 → Bool) × (Fin i.1 → Bool), b * (Jm.map Um).pmf u * binaryEntropy a :=
          Finset.sum_congr rfl fun u _ => hterm u
      _ = (∑ u, b * (Jm.map Um).pmf u) * binaryEntropy a := by rw [← Finset.sum_mul]
      _ = b * (∑ u, (Jm.map Um).pmf u) * binaryEntropy a := by rw [← Finset.mul_sum]
      _ = b * binaryEntropy a := by rw [(Jm.map Um).sum_one, mul_one]
  · simp only [hV_eq, hX1V_eq, hX2V_eq]
    have hterm : ∀ v : (Fin i.1 → Bool) × (Fin i.1 → Bool),
        (Jm.map (fun xx => (xx.1 i, Vm xx))).pmf (true, v) *
          binaryEntropy (if (Jm.map Vm).pmf v = 0 then 0 else (Jm.map (fun xx => (xx.2 i, Vm xx))).pmf (true, v) / (Jm.map Vm).pmf v) =
        a * (Jm.map Vm).pmf v * binaryEntropy b := by
      intro v
      have hp1 : (Jm.map (fun xx => (xx.1 i, Vm xx))).pmf (true, v) = a * (Jm.map Vm).pmf v := by
        simp only [ProbDist.map]
        have hstep : (∑ xx, if (xx.1 i, Vm xx) = (true, v) then Jm.pmf xx else 0) =
            (∑ xx, if xx.1 i = true ∧ Vm xx = v then Jm.pmf xx else 0) :=
          Finset.sum_congr rfl fun xx _ => by
            by_cases h : xx.1 i = true ∧ Vm xx = v
            · have heq : (xx.1 i, Vm xx) = (true, v) := Prod.ext h.1 h.2
              simp [heq, h]
            · simp [show (xx.1 i, Vm xx) ≠ (true, v) from fun heq => h ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩, h]
        have hfac := hfactor1 (fun xx => Vm xx = v) fun x₁ x₁' x₂ h => by
          have : Vm (x₁, x₂) = Vm (x₁', x₂) := by
            apply Prod.ext <;> funext j <;> dsimp only [Vm]
            · exact h ⟨j.1, Nat.lt_trans j.2 i.2⟩ (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega)
            · rw [h ⟨j.1, Nat.lt_trans j.2 i.2⟩ (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega)]
          rw [this]
        have hstep2 : (∑ xx, if Vm xx = v then Jm.pmf xx else 0) =
            (∑ x, if Vm x = v then Jm.pmf x else 0) :=
          Finset.sum_congr rfl fun xx _ => by by_cases h : Vm xx = v <;> simp [h]
        exact (Finset.sum_congr rfl fun xx _ => by by_cases h : (xx.1 i, Vm xx) = (true, v) <;> simp [h]).trans
          (hstep.trans (hfac.trans (congrArg (a * ·) (hstep2.trans
            (Finset.sum_congr rfl fun xx _ => by by_cases h : Vm xx = v <;> simp [h])))))
      have hp2 : (Jm.map (fun xx => (xx.2 i, Vm xx))).pmf (true, v) = b * (Jm.map Vm).pmf v := by
        simp only [ProbDist.map]
        have hstep : (∑ xx, if (xx.2 i, Vm xx) = (true, v) then Jm.pmf xx else 0) =
            (∑ xx, if xx.2 i = true ∧ Vm xx = v then Jm.pmf xx else 0) :=
          Finset.sum_congr rfl fun xx _ => by
            by_cases h : xx.2 i = true ∧ Vm xx = v
            · have heq : (xx.2 i, Vm xx) = (true, v) := Prod.ext h.1 h.2
              simp [heq, h]
            · simp [show (xx.2 i, Vm xx) ≠ (true, v) from fun heq => h ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩, h]
        have hfac := hfactor2 (fun xx => Vm xx = v) fun x₁ x₂ x₂' h => by
          have : Vm (x₁, x₂) = Vm (x₁, x₂') := by
            apply Prod.ext; rfl; funext j; dsimp only [Vm]
            rw [h ⟨j.1, Nat.lt_trans j.2 i.2⟩ (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega)]
          rw [this]
        have hstep2 : (∑ xx, if Vm xx = v then Jm.pmf xx else 0) =
            (∑ x, if Vm x = v then Jm.pmf x else 0) :=
          Finset.sum_congr rfl fun xx _ => by by_cases h : Vm xx = v <;> simp [h]
        exact (Finset.sum_congr rfl fun xx _ => by by_cases h : (xx.2 i, Vm xx) = (true, v) <;> simp [h]).trans
          (hstep.trans (hfac.trans (congrArg (b * ·) (hstep2.trans
            (Finset.sum_congr rfl fun xx _ => by by_cases h : Vm xx = v <;> simp [h])))))
      rw [hp1, hp2]
      by_cases hv : (Jm.map Vm).pmf v = 0
      · simp [hv]
      · simp only [hv, ↓reduceIte, mul_div_cancel_right₀ _ hv]
    calc (∑ v : (Fin i.1 → Bool) × (Fin i.1 → Bool),
            (Jm.map (fun xx => (xx.1 i, Vm xx))).pmf (true, v) *
              binaryEntropy (if (Jm.map Vm).pmf v = 0 then 0 else (Jm.map (fun xx => (xx.2 i, Vm xx))).pmf (true, v) / (Jm.map Vm).pmf v))
        = ∑ v : (Fin i.1 → Bool) × (Fin i.1 → Bool), a * (Jm.map Vm).pmf v * binaryEntropy b :=
          Finset.sum_congr rfl fun v _ => hterm v
      _ = (∑ v, a * (Jm.map Vm).pmf v) * binaryEntropy b := by rw [← Finset.sum_mul]
      _ = a * (∑ v, (Jm.map Vm).pmf v) * binaryEntropy b := by rw [← Finset.mul_sum]
      _ = a * binaryEntropy b := by rw [(Jm.map Vm).sum_one, mul_one]

/-- Exact closed-form evaluation of `D_m(a', b')` (Proposition 4, eq:Dm_exact). -/
theorem rare_state_Dm_eq_formula (m : ℕ) (κ a b a' b' : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (ha'0 : 0 ≤ a') (ha'1 : a' ≤ 1) (hb'0 : 0 ≤ b') (hb'1 : b' ≤ 1) :
    let p₁ := rareStrategy1 m a a' ha0.le ha1.le ha'0 ha'1
    let p₂ := rareStrategy2 m b b' hb0.le hb1.le hb'0 hb'1
    ((m + 1 : ℕ) : ℝ) * ((behavioralRate1 p₁ p₂ + κ * behavioralRate2 p₁ p₂) -
      (b * binaryEntropy a + κ * a * binaryEntropy b)) =
    DmFormula m κ a b a' b' := by
  intro p₁ p₂
  set J := behavioralJoint p₁ p₂
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  -- Expand `(m+1) * behavioralRate1` and `(m+1) * behavioralRate2` using `Fin.sum_univ_castSucc`!
  have hR1 : ((m + 1 : ℕ) : ℝ) * behavioralRate1 p₁ p₂ - (m + 1 : ℝ) * (b * binaryEntropy a) =
      (1 - a) ^ m * b ^ m * (b' * binaryEntropy a' - b * binaryEntropy a) +
      ∑ j ∈ Finset.Icc 1 m, (Nat.choose m j : ℝ) * (1 - b) ^ j * (b * (1 - a)) ^ (m - j) * b *
        (binaryEntropy (a + (1 - a) ^ j * (a' - a)) - binaryEntropy a) := by
    dsimp only [behavioralRate1]
    rw [← mul_assoc, mul_one_div_cancel hm1_ne, one_mul, Fin.sum_univ_castSucc]
    have hearly : (∑ i : Fin m,
        ∑ u : (Fin i.castSucc.1 → Bool) × (Fin i.castSucc.1 → Bool),
          (J.map (fun xx => (xx.2 i.castSucc, (fun j => xx.2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩,
            fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)))).pmf (true, u) *
            binaryEntropy (if (J.map (fun xx => (fun j => xx.2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩,
              fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩))).pmf u = 0 then 0
              else (J.map (fun xx => (xx.1 i.castSucc, (fun j => xx.2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩,
                fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)))).pmf (true, u) /
                (J.map (fun xx => (fun j => xx.2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩,
                  fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩))).pmf u)) =
        (m : ℝ) * (b * binaryEntropy a) := by
      have hcongr := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
        (rare_early_slot_rates m a b a' b' ha0 ha1 hb0 hb1 ha'0 ha'1 hb'0 hb'1 i).1
      rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hearly]
    -- Now evaluate the final slot `Fin.last m` minus `b * h(a)`:
    let Um : (Fin m → Bool) × (Fin m → Bool) → (Fin m → Bool) × (Fin m → Bool) :=
      fun xx => (xx.2, fun j => xx.1 j && xx.2 j)
    let Jm : ProbDist ((Fin m → Bool) × (Fin m → Bool)) :=
      { pmf := fun xx => (∏ j : Fin m, bernWeight a (xx.1 j)) * (∏ j : Fin m, bernWeight b (xx.2 j))
        nonneg := fun xx => mul_nonneg (Finset.prod_nonneg fun _ _ => bernWeight_nonneg ha0.le ha1.le _)
          (Finset.prod_nonneg fun _ _ => bernWeight_nonneg hb0.le hb1.le _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, sum_prod_bernWeight, mul_one, sum_prod_bernWeight] }
    have hproj : J.map (fun xx => (fun j : Fin m => xx.1 j.castSucc, fun j : Fin m => xx.2 j.castSucc)) = Jm :=
      probDist_ext fun ⟨x₁, x₂⟩ => rare_prefix_pmf m a b a' b' ha0.le ha1.le hb0.le hb1.le ha'0 ha'1 hb'0 hb'1 x₁ x₂
    -- Express `P(U_m = u)`, `P(X_{1,m} = true, U_m = u)`, `P(X_{2,m} = true, U_m = u)` via `Jm`:
    let Ufn_last : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) → (Fin m → Bool) × (Fin m → Bool) := fun xx =>
      (fun j => xx.2 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩,
       fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩)
    have hU_eq : J.map Ufn_last = Jm.map Um := by rw [← hproj, probDist_map_comp]; rfl
    -- Compute `P(X_{1,m} = true, U_m = u)` and `P(X_{2,m} = true, U_m = u)` by summing over `(x₁(last), x₂(last))`!
    have hX1_last : ∀ u : (Fin m → Bool) × (Fin m → Bool),
        (J.map (fun xx => (xx.1 (Fin.last m), Ufn_last xx))).pmf (true, u) =
        ∑ xx : (Fin m → Bool) × (Fin m → Bool),
          if Um xx = u then Jm.pmf xx * (if ∀ j : Fin m, xx.1 j = false then a' else a) else 0 := by
      intro u
      let e : ((Fin m → Bool) × (Fin m → Bool)) × (Bool × Bool) ≃
          (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) :=
        { toFun := fun t => (Fin.snoc t.1.1 t.2.1, Fin.snoc t.1.2 t.2.2)
          invFun := fun xx => ((fun i => xx.1 i.castSucc, fun i => xx.2 i.castSucc),
            (xx.1 (Fin.last m), xx.2 (Fin.last m)))
          left_inv := fun ⟨⟨f, g⟩, c, d⟩ => by
            apply Prod.ext
            · apply Prod.ext <;> funext i <;> simp [Fin.snoc_castSucc]
            · apply Prod.ext <;> simp [Fin.snoc_last]
          right_inv := fun ⟨f, g⟩ => by
            apply Prod.ext <;> funext i <;>
              refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc] }
      simp only [ProbDist.map]
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xx _ => ?_
      have hU_e : ∀ cd : Bool × Bool, Ufn_last (e (xx, cd)) = Um xx := fun cd => by
        apply Prod.ext <;> funext j
        · exact Fin.snoc_castSucc (α := fun _ => Bool) cd.2 xx.2 j
        · dsimp only [Ufn_last, Um, e]
          have h1 : Fin.snoc (α := fun _ => Bool) xx.1 cd.1 j.castSucc = xx.1 j := Fin.snoc_castSucc (α := fun _ => Bool) cd.1 xx.1 j
          have h2 : Fin.snoc (α := fun _ => Bool) xx.2 cd.2 j.castSucc = xx.2 j := Fin.snoc_castSucc (α := fun _ => Bool) cd.2 xx.2 j
          exact congrArg₂ (· && ·) h1 h2
      by_cases hu : Um xx = u
      · simp only [hu, ↓reduceIte]
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        have hzero : ∀ y : Bool, ((e (xx, (false, y))).1 (Fin.last m), Ufn_last (e (xx, (false, y)))) ≠ (true, u) := by
          intro y h; have h1 := (Prod.mk.inj h).1; simp [e, Fin.snoc_last] at h1
        simp only [hzero, ↓reduceIte, Finset.sum_const_zero, add_zero]
        have htrue : ∀ d : Bool,
            (if ((e (xx, (true, d))).1 (Fin.last m), Ufn_last (e (xx, (true, d)))) = (true, u) then
              J.pmf (e (xx, (true, d))) else 0) =
            Jm.pmf xx * (if ∀ j : Fin m, xx.1 j = false then a' else a) *
              bernWeight (p₂.prob (Fin.last m) xx.2 (fun j => xx.1 j && xx.2 j)) d := by
          intro d
          have hcond : ((e (xx, (true, d))).1 (Fin.last m), Ufn_last (e (xx, (true, d)))) = (true, u) :=
            Prod.ext (by simp [e, Fin.snoc_last]) ((hU_e _).trans hu)
          simp only [hcond, ↓reduceIte]
          simp only [J, behavioralJoint, Jm]
          rw [Fin.prod_univ_castSucc, ← Finset.prod_mul_distrib]
          have hpre : (∏ i : Fin m,
              bernWeight (p₁.prob i.castSucc (fun j => (e (xx, (true, d))).1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)
                (fun j => (e (xx, (true, d))).1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ && (e (xx, (true, d))).2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)) ((e (xx, (true, d))).1 i.castSucc) *
              bernWeight (p₂.prob i.castSucc (fun j => (e (xx, (true, d))).2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)
                (fun j => (e (xx, (true, d))).1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ && (e (xx, (true, d))).2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)) ((e (xx, (true, d))).2 i.castSucc)) =
              (∏ j : Fin m, bernWeight a (xx.1 j)) * (∏ j : Fin m, bernWeight b (xx.2 j)) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            simp only [p₁, p₂, rareStrategy1, rareStrategy2, Fin.val_castSucc, j.2, ↓reduceIte, e,
              Equiv.coe_fn_mk, Fin.snoc_castSucc]
          have h1 : (fun j : Fin (Fin.last m).1 => (e (xx, (true, d))).1 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = xx.1 :=
            funext fun j => Fin.snoc_castSucc (α := fun _ => Bool) true xx.1 j
          have h2 : (fun j : Fin (Fin.last m).1 => (e (xx, (true, d))).2 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = xx.2 :=
            funext fun j => Fin.snoc_castSucc (α := fun _ => Bool) d xx.2 j
          have hy : (fun j : Fin (Fin.last m).1 => (e (xx, (true, d))).1 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩ &&
              (e (xx, (true, d))).2 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = fun j => xx.1 j && xx.2 j :=
            funext fun j => by rw [congrFun h1 j, congrFun h2 j]
          have h1' : (e (xx, (true, d))).1 (Fin.last m) = true := by simp [e, Fin.snoc_last]
          have h2' : (e (xx, (true, d))).2 (Fin.last m) = d := by simp [e, Fin.snoc_last]
          rw [hpre, h1, h2, hy, h1', h2']
          simp only [p₁, rareStrategy1, Fin.val_last, lt_self_iff_false, ↓reduceIte, bernWeight]
          rw [Finset.prod_mul_distrib]; ring
        refine (Finset.sum_congr rfl fun d _ => by convert htrue d).trans ?_
        rw [← Finset.mul_sum, bernWeight_sum, mul_one]
      · simp only [hu, ↓reduceIte]
        refine Finset.sum_eq_zero fun cd _ => ?_
        rw [if_neg]; intro h; exact hu ((hU_e cd).symm.trans (Prod.mk.inj h).2)
    have hX2_last : ∀ u : (Fin m → Bool) × (Fin m → Bool),
        (J.map (fun xx => (xx.2 (Fin.last m), Ufn_last xx))).pmf (true, u) =
        (Jm.map Um).pmf u * (if ∀ j : Fin m, u.1 j = true ∧ u.2 j = false then b' else b) := by
      intro u
      let e : ((Fin m → Bool) × (Fin m → Bool)) × (Bool × Bool) ≃
          (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) :=
        { toFun := fun t => (Fin.snoc t.1.1 t.2.1, Fin.snoc t.1.2 t.2.2)
          invFun := fun xx => ((fun i => xx.1 i.castSucc, fun i => xx.2 i.castSucc),
            (xx.1 (Fin.last m), xx.2 (Fin.last m)))
          left_inv := fun ⟨⟨f, g⟩, c, d⟩ => by
            apply Prod.ext
            · apply Prod.ext <;> funext i <;> simp [Fin.snoc_castSucc]
            · apply Prod.ext <;> simp [Fin.snoc_last]
          right_inv := fun ⟨f, g⟩ => by
            apply Prod.ext <;> funext i <;>
              refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc] }
      simp only [ProbDist.map]
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun xx _ => ?_
      have hU_e : ∀ cd : Bool × Bool, Ufn_last (e (xx, cd)) = Um xx := fun cd => by
        apply Prod.ext <;> funext j
        · exact Fin.snoc_castSucc (α := fun _ => Bool) cd.2 xx.2 j
        · dsimp only [Ufn_last, Um, e]
          have h1 : Fin.snoc (α := fun _ => Bool) xx.1 cd.1 j.castSucc = xx.1 j := Fin.snoc_castSucc (α := fun _ => Bool) cd.1 xx.1 j
          have h2 : Fin.snoc (α := fun _ => Bool) xx.2 cd.2 j.castSucc = xx.2 j := Fin.snoc_castSucc (α := fun _ => Bool) cd.2 xx.2 j
          exact congrArg₂ (· && ·) h1 h2
      by_cases hu : Um xx = u
      · simp only [hu, ↓reduceIte]
        rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_bool]
        have hzero : ∀ c : Bool, ((e (xx, (c, false))).2 (Fin.last m), Ufn_last (e (xx, (c, false)))) ≠ (true, u) := by
          intro c h; have h1 := (Prod.mk.inj h).1; simp [e, Fin.snoc_last] at h1
        simp only [hzero, ↓reduceIte, Finset.sum_const_zero, add_zero]
        have htrue : ∀ c : Bool,
            (if ((e (xx, (c, true))).2 (Fin.last m), Ufn_last (e (xx, (c, true)))) = (true, u) then
              J.pmf (e (xx, (c, true))) else 0) =
            Jm.pmf xx * (if ∀ j : Fin m, u.1 j = true ∧ u.2 j = false then b' else b) *
              bernWeight (p₁.prob (Fin.last m) xx.1 (fun j => xx.1 j && xx.2 j)) c := by
          intro c
          have hcond : ((e (xx, (c, true))).2 (Fin.last m), Ufn_last (e (xx, (c, true)))) = (true, u) :=
            Prod.ext (by simp [e, Fin.snoc_last]) ((hU_e _).trans hu)
          simp only [hcond, ↓reduceIte]
          simp only [J, behavioralJoint, Jm]
          rw [Fin.prod_univ_castSucc, ← Finset.prod_mul_distrib]
          have hpre : (∏ i : Fin m,
              bernWeight (p₁.prob i.castSucc (fun j => (e (xx, (c, true))).1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)
                (fun j => (e (xx, (c, true))).1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ && (e (xx, (c, true))).2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)) ((e (xx, (c, true))).1 i.castSucc) *
              bernWeight (p₂.prob i.castSucc (fun j => (e (xx, (c, true))).2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)
                (fun j => (e (xx, (c, true))).1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ && (e (xx, (c, true))).2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)) ((e (xx, (c, true))).2 i.castSucc)) =
              (∏ j : Fin m, bernWeight a (xx.1 j)) * (∏ j : Fin m, bernWeight b (xx.2 j)) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            simp only [p₁, p₂, rareStrategy1, rareStrategy2, Fin.val_castSucc, j.2, ↓reduceIte, e,
              Equiv.coe_fn_mk, Fin.snoc_castSucc]
          have h1 : (fun j : Fin (Fin.last m).1 => (e (xx, (c, true))).1 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = xx.1 :=
            funext fun j => Fin.snoc_castSucc (α := fun _ => Bool) c xx.1 j
          have h2 : (fun j : Fin (Fin.last m).1 => (e (xx, (c, true))).2 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = xx.2 :=
            funext fun j => Fin.snoc_castSucc (α := fun _ => Bool) true xx.2 j
          have hy : (fun j : Fin (Fin.last m).1 => (e (xx, (c, true))).1 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩ &&
              (e (xx, (c, true))).2 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = fun j => xx.1 j && xx.2 j :=
            funext fun j => by rw [congrFun h1 j, congrFun h2 j]
          have h1' : (e (xx, (c, true))).1 (Fin.last m) = c := by simp [e, Fin.snoc_last]
          have h2' : (e (xx, (c, true))).2 (Fin.last m) = true := by simp [e, Fin.snoc_last]
          rw [hpre, h1, h2, hy, h1', h2']
          have hu1 : xx.2 = u.1 := (Prod.mk.inj hu).1
          have hu2 : (fun j => xx.1 j && xx.2 j) = u.2 := (Prod.mk.inj hu).2
          simp only [p₂, rareStrategy2, Fin.val_last, lt_self_iff_false, ↓reduceIte, bernWeight]
          have hcond_eq : (∀ j : Fin m, xx.2 j = true ∧ (xx.1 j && xx.2 j) = false) ↔
              (∀ j : Fin m, u.1 j = true ∧ u.2 j = false) := by
            rw [← hu1, ← hu2]
          simp only [hcond_eq, Finset.prod_mul_distrib]; ring
        refine (Finset.sum_congr rfl fun c _ => by convert htrue c).trans ?_
        rw [← Finset.mul_sum, bernWeight_sum, mul_one]
      · simp only [hu, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero fun cd _ => ?_
        rw [if_neg]; intro h; exact hu ((hU_e cd).symm.trans (Prod.mk.inj h).2)
    -- Subtract `b * h(a) = ∑ u, (Jm.map Um).pmf u * (b * h(a))`:
    have hsub_eq : (m : ℝ) * (b * binaryEntropy a) +
        (∑ u : (Fin m → Bool) × (Fin m → Bool),
          (J.map (fun xx => (xx.2 (Fin.last m), Ufn_last xx))).pmf (true, u) *
            binaryEntropy (if (J.map Ufn_last).pmf u = 0 then 0
              else (J.map (fun xx => (xx.1 (Fin.last m), Ufn_last xx))).pmf (true, u) / (J.map Ufn_last).pmf u)) -
        ((m : ℝ) + 1) * (b * binaryEntropy a) =
        ∑ u : (Fin m → Bool) × (Fin m → Bool),
          ((J.map (fun xx => (xx.2 (Fin.last m), Ufn_last xx))).pmf (true, u) *
            binaryEntropy (if (J.map Ufn_last).pmf u = 0 then 0
              else (J.map (fun xx => (xx.1 (Fin.last m), Ufn_last xx))).pmf (true, u) / (J.map Ufn_last).pmf u) -
           (Jm.map Um).pmf u * (b * binaryEntropy a)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (Jm.map Um).sum_one, one_mul]; ring
    refine hsub_eq.trans ?_
    -- Every `u` with `u.2 ≠ 0^m` contributes `0`!
    rw [Fintype.sum_prod_type]
    have hnonzero_y : ∀ x₂h yh : Fin m → Bool, yh ≠ (fun _ => false) →
        (J.map (fun xx => (xx.2 (Fin.last m), Ufn_last xx))).pmf (true, (x₂h, yh)) *
          binaryEntropy (if (J.map Ufn_last).pmf (x₂h, yh) = 0 then 0
            else (J.map (fun xx => (xx.1 (Fin.last m), Ufn_last xx))).pmf (true, (x₂h, yh)) / (J.map Ufn_last).pmf (x₂h, yh)) -
        (Jm.map Um).pmf (x₂h, yh) * (b * binaryEntropy a) = 0 := by
      intro x₂h yh hyh
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, yh j₀ = true := by
        by_contra hall; push Not at hall
        exact hyh (funext fun j => Bool.eq_false_iff.mpr (hall j))
      have hnot_s2 : ¬(∀ j : Fin m, x₂h j = true ∧ yh j = false) := fun h => by
        have := (h j₀).2; rw [hj₀] at this; exact Bool.noConfusion this
      rw [hX2_last, if_neg hnot_s2, hU_eq]
      have hX1_eq : (J.map (fun xx => (xx.1 (Fin.last m), Ufn_last xx))).pmf (true, (x₂h, yh)) =
          (Jm.map Um).pmf (x₂h, yh) * a := by
        rw [hX1_last]; simp only [ProbDist.map, Finset.sum_mul]
        refine Finset.sum_congr rfl fun xx _ => ?_
        by_cases hu : Um xx = (x₂h, yh)
        · simp only [hu, ↓reduceIte]
          have hnot_s1 : ¬(∀ j : Fin m, xx.1 j = false) := fun h => by
            have hyj := congrFun (Prod.mk.inj hu).2 j₀
            simp [Um, h j₀, hj₀] at hyj
          rw [if_neg hnot_s1]
        · simp [hu]
      rw [hX1_eq]
      by_cases hw : (Jm.map Um).pmf (x₂h, yh) = 0
      · simp [hw]
      · simp only [hw, ↓reduceIte, mul_div_cancel_left₀ _ hw]; ring
    have hsum_y0 : (∑ x₂h : Fin m → Bool, ∑ yh : Fin m → Bool,
        ((J.map (fun xx => (xx.2 (Fin.last m), Ufn_last xx))).pmf (true, (x₂h, yh)) *
          binaryEntropy (if (J.map Ufn_last).pmf (x₂h, yh) = 0 then 0
            else (J.map (fun xx => (xx.1 (Fin.last m), Ufn_last xx))).pmf (true, (x₂h, yh)) / (J.map Ufn_last).pmf (x₂h, yh)) -
        (Jm.map Um).pmf (x₂h, yh) * (b * binaryEntropy a))) =
      ∑ x₂h : Fin m → Bool,
        ((J.map (fun xx => (xx.2 (Fin.last m), Ufn_last xx))).pmf (true, (x₂h, fun _ => false)) *
          binaryEntropy (if (J.map Ufn_last).pmf (x₂h, fun _ => false) = 0 then 0
            else (J.map (fun xx => (xx.1 (Fin.last m), Ufn_last xx))).pmf (true, (x₂h, fun _ => false)) / (J.map Ufn_last).pmf (x₂h, fun _ => false)) -
        (Jm.map Um).pmf (x₂h, fun _ => false) * (b * binaryEntropy a)) := by
      refine Finset.sum_congr rfl fun x₂h _ => ?_
      rw [Finset.sum_eq_single (fun _ => false)]
      · intro yh _ hyh; exact hnonzero_y x₂h yh hyh
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_y0]
    -- Now for each `x₂h : Fin m → Bool`, compute `(Jm.map Um).pmf (x₂h, 0^m)` and `A_m(x₂h, 0^m)` in terms of `j := #{r | x₂h r = false}`!
    let zeroCount : (Fin m → Bool) → ℕ := fun x₂h => (Finset.univ.filter fun r : Fin m => x₂h r = false).card
    have hterm_x2h : ∀ x₂h : Fin m → Bool,
        let j := zeroCount x₂h
        (Jm.map Um).pmf (x₂h, fun _ => false) = (1 - b) ^ j * (b * (1 - a)) ^ (m - j) ∧
        (J.map (fun xx => (xx.1 (Fin.last m), Ufn_last xx))).pmf (true, (x₂h, fun _ => false)) =
          (1 - b) ^ j * (b * (1 - a)) ^ (m - j) * (a + (1 - a) ^ j * (a' - a)) := by
      intro x₂h j
      have hU_val : (Jm.map Um).pmf (x₂h, fun _ => false) =
          (∏ r : Fin m, bernWeight b (x₂h r)) * (∏ r : Fin m, if x₂h r = false then (1 : ℝ) else 1 - a) := by
        simp only [ProbDist.map, Jm, Fintype.sum_prod_type]
        rw [Finset.sum_comm, Finset.sum_eq_single x₂h]
        · have hrew : ∀ x₁ : Fin m → Bool,
              (if Um (x₁, x₂h) = (x₂h, fun _ => false) then
                (∏ r : Fin m, bernWeight a (x₁ r)) * (∏ r : Fin m, bernWeight b (x₂h r))
               else 0) =
              (∏ r : Fin m, bernWeight b (x₂h r)) *
              (∏ r : Fin m, if x₂h r = false then bernWeight a (x₁ r) else if x₁ r = false then 1 - a else 0) := by
            intro x₁
            have hcond : Um (x₁, x₂h) = (x₂h, fun _ => false) ↔ ∀ r : Fin m, x₂h r = true → x₁ r = false := by
              simp only [Um, Prod.mk.injEq, true_and, funext_iff]
              constructor
              · intro h r hr; have := h r; rw [hr, Bool.and_true] at this; exact this
              · intro h r; cases h2 : x₂h r with
                | false => simp
                | true => simp [h r h2]
            by_cases hc : ∀ r : Fin m, x₂h r = true → x₁ r = false
            · rw [if_pos (hcond.mpr hc), mul_comm]
              congr 1; refine Finset.prod_congr rfl fun r _ => ?_
              cases h2 : x₂h r with
              | false => simp
              | true => simp [hc r h2, bernWeight]
            · rw [if_neg (mt hcond.mp hc)]
              push Not at hc; obtain ⟨r₀, hr₀, hx₁⟩ := hc
              symm; rw [mul_eq_zero]; right
              exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀, hx₁])
          simp_rw [hrew, ← Finset.mul_sum]
          congr 1
          rw [(Fintype.prod_sum (fun (r : Fin m) (b : Bool) =>
            if x₂h r = false then bernWeight a b else if b = false then 1 - a else 0)).symm]
          refine Finset.prod_congr rfl fun r _ => ?_
          cases x₂h r <;> simp [bernWeight_sum, Fintype.sum_bool, bernWeight]
        · intro x₂' _ hx₂'; exact Finset.sum_eq_zero fun x₁ _ => by simp [Um, hx₂']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hpow_val : (∏ r : Fin m, bernWeight b (x₂h r)) * (∏ r : Fin m, if x₂h r = false then (1 : ℝ) else 1 - a) =
          (1 - b) ^ j * (b * (1 - a)) ^ (m - j) := by
        rw [← Finset.prod_mul_distrib]
        let S := Finset.univ.filter fun r : Fin m => x₂h r = false
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin m => x₂h r = false)]
        have h1 : (∏ r ∈ S, bernWeight b (x₂h r) * if x₂h r = false then (1 : ℝ) else 1 - a) = (1 - b) ^ j := by
          have : ∀ r ∈ S, bernWeight b (x₂h r) * (if x₂h r = false then (1 : ℝ) else 1 - a) = 1 - b := fun r hr => by
            have := (Finset.mem_filter.mp hr).2; simp [this, bernWeight]
          rw [Finset.prod_congr rfl this, Finset.prod_const]
        have h2 : (∏ r ∈ Finset.univ.filter (fun r : Fin m => ¬x₂h r = false),
            bernWeight b (x₂h r) * if x₂h r = false then (1 : ℝ) else 1 - a) = (b * (1 - a)) ^ (m - j) := by
          have : ∀ r ∈ Finset.univ.filter (fun r : Fin m => ¬x₂h r = false),
              bernWeight b (x₂h r) * (if x₂h r = false then (1 : ℝ) else 1 - a) = b * (1 - a) := fun r hr => by
            have hne := (Finset.mem_filter.mp hr).2
            have ht : x₂h r = true := Bool.eq_true_of_not_eq_false hne
            simp [ht, bernWeight]
          rw [Finset.prod_congr rfl this, Finset.prod_const]
          congr 1
          have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
            (p := fun r => x₂h r = false)
          rw [Finset.card_univ, Fintype.card_fin] at hcard
          dsimp only [j, zeroCount]; omega
        rw [h1, h2]
      have hU_final : (Jm.map Um).pmf (x₂h, fun _ => false) = (1 - b) ^ j * (b * (1 - a)) ^ (m - j) :=
        hU_val.trans hpow_val
      refine ⟨hU_final, ?_⟩
      -- Now compute `P(X_{1,m} = true, U_m = (x₂h, 0^m))`:
      rw [hX1_last]
      have hsplit : ∀ xx : (Fin m → Bool) × (Fin m → Bool),
          (if Um xx = (x₂h, fun _ => false) then Jm.pmf xx * (if ∀ r : Fin m, xx.1 r = false then a' else a) else 0) =
          (if Um xx = (x₂h, fun _ => false) then Jm.pmf xx * a else 0) +
          (if xx = (fun _ => false, x₂h) then Jm.pmf xx * (a' - a) else 0) := by
        intro ⟨x₁, x₂⟩
        by_cases h1 : x₁ = fun _ => false
        · subst h1
          by_cases h2 : x₂ = x₂h
          · subst h2; simp [Um]; ring
          · simp [Um, h2]
        · have hnot : ¬(∀ r : Fin m, x₁ r = false) := fun h => h1 (funext h)
          have hne : (x₁, x₂) ≠ (fun _ => false, x₂h) := fun h => h1 (Prod.mk.inj h).1
          simp [hnot, hne]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hpart1 : (∑ xx : (Fin m → Bool) × (Fin m → Bool),
          if Um xx = (x₂h, fun _ => false) then Jm.pmf xx * a else 0) =
          (Jm.map Um).pmf (x₂h, fun _ => false) * a := by
        simp only [ProbDist.map, Finset.sum_mul]
        refine Finset.sum_congr rfl fun xx _ => by split_ifs <;> ring
      have hpart2 : (∑ xx : (Fin m → Bool) × (Fin m → Bool),
          if xx = (fun _ => false, x₂h) then Jm.pmf xx * (a' - a) else 0) =
          Jm.pmf (fun _ => false, x₂h) * (a' - a) := by
        rw [Finset.sum_eq_single (fun _ => false, x₂h)]
        · simp
        · intro xx _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hpart1, hpart2, hU_final]
      have hJm0 : Jm.pmf (fun _ => false, x₂h) = (1 - b) ^ j * (b * (1 - a)) ^ (m - j) * (1 - a) ^ j := by
        dsimp only [Jm]
        have h1 : (∏ r : Fin m, bernWeight a false) = (1 - a) ^ m := by simp [bernWeight]
        have h2 : (∏ r : Fin m, bernWeight b (x₂h r)) = (1 - b) ^ j * b ^ (m - j) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin m => x₂h r = false)]
          have ha : (∏ r ∈ Finset.univ.filter (fun r : Fin m => x₂h r = false), bernWeight b (x₂h r)) = (1 - b) ^ j := by
            have h1' : ∀ r ∈ Finset.univ.filter (fun r : Fin m => x₂h r = false), bernWeight b (x₂h r) = 1 - b := fun r hr => by
              rw [(Finset.mem_filter.mp hr).2]; rfl
            rw [Finset.prod_congr rfl h1', Finset.prod_const]
          have hb : (∏ r ∈ Finset.univ.filter (fun r : Fin m => ¬x₂h r = false), bernWeight b (x₂h r)) = b ^ (m - j) := by
            have h2' : ∀ r ∈ Finset.univ.filter (fun r : Fin m => ¬x₂h r = false), bernWeight b (x₂h r) = b := fun r hr => by
              rw [Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hr).2]; rfl
            rw [Finset.prod_congr rfl h2', Finset.prod_const]
            congr 1
            have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
              (p := fun r => x₂h r = false)
            rw [Finset.card_univ, Fintype.card_fin] at hcard; dsimp only [j, zeroCount]; omega
          rw [ha, hb]
        rw [h1, h2]
        have hj_le : j ≤ m := by
          calc j ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
            _ = m := by rw [Finset.card_univ, Fintype.card_fin]
        rw [mul_pow]
        have hpow_m : (1 - a) ^ m = (1 - a) ^ (m - j) * (1 - a) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hj_le]
        rw [hpow_m]; ring
      rw [hJm0]; ring
    -- Group `x₂h : Fin m → Bool` by `j = zeroCount x₂h ∈ Finset.range (m + 1)`!
    have hgroup : ∀ x₂h : Fin m → Bool, zeroCount x₂h ∈ Finset.range (m + 1) := fun x₂h => by
      rw [Finset.mem_range]
      have : zeroCount x₂h ≤ m := (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])
      omega
    rw [← Finset.sum_fiberwise_of_maps_to (g := zeroCount) (t := Finset.range (m + 1)) (fun x _ => hgroup x)]
    rw [Finset.sum_range_succ']
    -- `j = 0` term (`x₂h = 1^m`):
    have hj0 : (∑ x₂h ∈ Finset.univ.filter (fun x₂h : Fin m → Bool => zeroCount x₂h = 0),
        ((J.map (fun xx => (xx.2 (Fin.last m), Ufn_last xx))).pmf (true, (x₂h, fun _ => false)) *
          binaryEntropy (if (J.map Ufn_last).pmf (x₂h, fun _ => false) = 0 then 0
            else (J.map (fun xx => (xx.1 (Fin.last m), Ufn_last xx))).pmf (true, (x₂h, fun _ => false)) / (J.map Ufn_last).pmf (x₂h, fun _ => false)) -
        (Jm.map Um).pmf (x₂h, fun _ => false) * (b * binaryEntropy a))) =
      (1 - a) ^ m * b ^ m * (b' * binaryEntropy a' - b * binaryEntropy a) := by
      have hfilt : Finset.univ.filter (fun x₂h : Fin m → Bool => zeroCount x₂h = 0) = {fun _ => true} := by
        ext x₂h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, zeroCount,
          Finset.card_eq_zero, Finset.filter_eq_empty_iff, funext_iff]
        constructor
        · intro h r; exact Bool.eq_true_of_not_eq_false (@h r trivial)
        · intro h r _; simp [h r]
      rw [hfilt, Finset.sum_singleton]
      obtain ⟨hU0, hX10⟩ := hterm_x2h (fun _ => true)
      have hz0 : zeroCount (fun _ : Fin m => true) = 0 := by simp [zeroCount]
      rw [hz0, pow_zero, one_mul, Nat.sub_zero] at hU0 hX10
      have hpos : (b * (1 - a)) ^ m ≠ 0 := pow_ne_zero m (mul_ne_zero hb0.ne' (sub_pos.mpr ha1).ne')
      rw [hX2_last, hU_eq, hU0, hX10]
      rw [if_neg hpos, mul_div_cancel_left₀ _ hpos]
      have ha'eq : a + (1 - a) ^ 0 * (a' - a) = a' := by simp
      rw [ha'eq, if_pos (fun _ => ⟨rfl, rfl⟩), mul_pow]
      ring
    -- `1 ≤ j ≤ m` terms:
    have hj_pos : (∑ k ∈ Finset.range m,
        ∑ x₂h ∈ Finset.univ.filter (fun x₂h : Fin m → Bool => zeroCount x₂h = k + 1),
          ((J.map (fun xx => (xx.2 (Fin.last m), Ufn_last xx))).pmf (true, (x₂h, fun _ => false)) *
            binaryEntropy (if (J.map Ufn_last).pmf (x₂h, fun _ => false) = 0 then 0
              else (J.map (fun xx => (xx.1 (Fin.last m), Ufn_last xx))).pmf (true, (x₂h, fun _ => false)) / (J.map Ufn_last).pmf (x₂h, fun _ => false)) -
          (Jm.map Um).pmf (x₂h, fun _ => false) * (b * binaryEntropy a))) =
      ∑ j ∈ Finset.Icc 1 m, (Nat.choose m j : ℝ) * (1 - b) ^ j * (b * (1 - a)) ^ (m - j) * b *
        (binaryEntropy (a + (1 - a) ^ j * (a' - a)) - binaryEntropy a) := by
      have hrew_range : Finset.Icc 1 m = (Finset.range m).image (fun k => k + 1) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega
      rw [hrew_range, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < m := Finset.mem_range.mp hk
      have hterm_k : ∀ x₂h ∈ Finset.univ.filter (fun x₂h : Fin m → Bool => zeroCount x₂h = k + 1),
          (J.map (fun xx => (xx.2 (Fin.last m), Ufn_last xx))).pmf (true, (x₂h, fun _ => false)) *
            binaryEntropy (if (J.map Ufn_last).pmf (x₂h, fun _ => false) = 0 then 0
              else (J.map (fun xx => (xx.1 (Fin.last m), Ufn_last xx))).pmf (true, (x₂h, fun _ => false)) / (J.map Ufn_last).pmf (x₂h, fun _ => false)) -
          (Jm.map Um).pmf (x₂h, fun _ => false) * (b * binaryEntropy a) =
          (1 - b) ^ (k + 1) * (b * (1 - a)) ^ (m - (k + 1)) * b *
            (binaryEntropy (a + (1 - a) ^ (k + 1) * (a' - a)) - binaryEntropy a) := by
        intro x₂h hx₂h
        have hzc : zeroCount x₂h = k + 1 := (Finset.mem_filter.mp hx₂h).2
        have hnot_all_true : ¬(∀ r : Fin m, x₂h r = true ∧ false = false) := fun h => by
          have : zeroCount x₂h = 0 := by
            dsimp only [zeroCount]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro r _; simp [(h r).1]
          omega
        obtain ⟨hUk, hX1k⟩ := hterm_x2h x₂h
        rw [hzc] at hUk hX1k
        have hpos : (1 - b) ^ (k + 1) * (b * (1 - a)) ^ (m - (k + 1)) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (sub_pos.mpr hb1).ne') (pow_ne_zero _ (mul_ne_zero hb0.ne' (sub_pos.mpr ha1).ne'))
        rw [hX2_last, if_neg hnot_all_true, hU_eq, hUk, hX1k]
        simp only [hpos, ↓reduceIte, mul_div_cancel_left₀ _ hpos]
        ring
      rw [Finset.sum_congr rfl hterm_k, Finset.sum_const, nsmul_eq_mul]
      -- Count `{x₂h : Fin m → Bool | zeroCount x₂h = k + 1}` = `Nat.choose m (k + 1)`!
      have hcard : (Finset.univ.filter (fun x₂h : Fin m → Bool => zeroCount x₂h = k + 1)).card = Nat.choose m (k + 1) := by
        let f : (Fin m → Bool) → Finset (Fin m) := fun x₂h => Finset.univ.filter (fun r => x₂h r = false)
        have hbij : Finset.card (Finset.univ.filter (fun x₂h : Fin m → Bool => zeroCount x₂h = k + 1)) =
            Finset.card ((Finset.univ : Finset (Fin m)).powersetCard (k + 1)) := by
          refine Finset.card_bij (fun x₂h _ => f x₂h) ?_ ?_ ?_
          · intro x₂h hx
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
          · intro x₁ _ x₂ _ heq
            funext r
            have hr : (r ∈ f x₁) ↔ (r ∈ f x₂) := by rw [heq]
            simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hr
            cases h1 : x₁ r <;> cases h2 : x₂ r <;> simp [h1, h2] at hr ⊢
          · intro S hS
            rw [Finset.mem_powersetCard] at hS
            refine ⟨fun r => if r ∈ S then false else true, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, zeroCount]
              have : Finset.univ.filter (fun r : Fin m => (if r ∈ S then false else true) = false) = S := by
                ext r; simp
              rw [this]; exact hS.2
            · ext r; simp [f]
        rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hcard]
      simp only [mul_assoc]
    rw [hj0, hj_pos]; ring
  -- Now evaluate `(m + 1) * behavioralRate2 - (m + 1) * (a * h(b))`!
  have hR2 : ((m + 1 : ℕ) : ℝ) * behavioralRate2 p₁ p₂ - (m + 1 : ℝ) * (a * binaryEntropy b) =
      (1 - a) ^ m * (a' * binaryEntropy (b + b ^ m * (b' - b)) - a * binaryEntropy b) := by
    dsimp only [behavioralRate2]
    rw [← mul_assoc, mul_one_div_cancel hm1_ne, one_mul, Fin.sum_univ_castSucc]
    have hearly : (∑ i : Fin m,
        ∑ v : (Fin i.castSucc.1 → Bool) × (Fin i.castSucc.1 → Bool),
          (J.map (fun xx => (xx.1 i.castSucc, (fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩,
            fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)))).pmf (true, v) *
            binaryEntropy (if (J.map (fun xx => (fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩,
              fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩))).pmf v = 0 then 0
              else (J.map (fun xx => (xx.2 i.castSucc, (fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩,
                fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)))).pmf (true, v) /
                (J.map (fun xx => (fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩,
                  fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩))).pmf v)) =
        (m : ℝ) * (a * binaryEntropy b) := by
      have hcongr := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
        (rare_early_slot_rates m a b a' b' ha0 ha1 hb0 hb1 ha'0 ha'1 hb'0 hb'1 i).2
      rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hearly]
    let Vm : (Fin m → Bool) × (Fin m → Bool) → (Fin m → Bool) × (Fin m → Bool) :=
      fun xx => (xx.1, fun j => xx.1 j && xx.2 j)
    let Jm : ProbDist ((Fin m → Bool) × (Fin m → Bool)) :=
      { pmf := fun xx => (∏ j : Fin m, bernWeight a (xx.1 j)) * (∏ j : Fin m, bernWeight b (xx.2 j))
        nonneg := fun xx => mul_nonneg (Finset.prod_nonneg fun _ _ => bernWeight_nonneg ha0.le ha1.le _)
          (Finset.prod_nonneg fun _ _ => bernWeight_nonneg hb0.le hb1.le _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, sum_prod_bernWeight, mul_one, sum_prod_bernWeight] }
    have hproj : J.map (fun xx => (fun j : Fin m => xx.1 j.castSucc, fun j : Fin m => xx.2 j.castSucc)) = Jm :=
      probDist_ext fun ⟨x₁, x₂⟩ => rare_prefix_pmf m a b a' b' ha0.le ha1.le hb0.le hb1.le ha'0 ha'1 hb'0 hb'1 x₁ x₂
    let Vfn_last : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) → (Fin m → Bool) × (Fin m → Bool) := fun xx =>
      (fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩,
       fun j => xx.1 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩ && xx.2 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩)
    have hV_eq : J.map Vfn_last = Jm.map Vm := by rw [← hproj, probDist_map_comp]; rfl
    have hX1_last : ∀ v : (Fin m → Bool) × (Fin m → Bool),
        (J.map (fun xx => (xx.1 (Fin.last m), Vfn_last xx))).pmf (true, v) =
        (Jm.map Vm).pmf v * (if ∀ j : Fin m, v.1 j = false then a' else a) := by
      intro v
      let e : ((Fin m → Bool) × (Fin m → Bool)) × (Bool × Bool) ≃
          (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) :=
        { toFun := fun t => (Fin.snoc t.1.1 t.2.1, Fin.snoc t.1.2 t.2.2)
          invFun := fun xx => ((fun i => xx.1 i.castSucc, fun i => xx.2 i.castSucc),
            (xx.1 (Fin.last m), xx.2 (Fin.last m)))
          left_inv := fun ⟨⟨f, g⟩, c, d⟩ => by
            apply Prod.ext
            · apply Prod.ext <;> funext i <;> simp [Fin.snoc_castSucc]
            · apply Prod.ext <;> simp [Fin.snoc_last]
          right_inv := fun ⟨f, g⟩ => by
            apply Prod.ext <;> funext i <;>
              refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc] }
      simp only [ProbDist.map]
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun xx _ => ?_
      have hV_e : ∀ cd : Bool × Bool, Vfn_last (e (xx, cd)) = Vm xx := fun cd => by
        apply Prod.ext <;> funext j
        · exact Fin.snoc_castSucc (α := fun _ => Bool) cd.1 xx.1 j
        · dsimp only [Vfn_last, Vm, e]
          have h1 : Fin.snoc (α := fun _ => Bool) xx.1 cd.1 j.castSucc = xx.1 j := Fin.snoc_castSucc (α := fun _ => Bool) cd.1 xx.1 j
          have h2 : Fin.snoc (α := fun _ => Bool) xx.2 cd.2 j.castSucc = xx.2 j := Fin.snoc_castSucc (α := fun _ => Bool) cd.2 xx.2 j
          exact congrArg₂ (· && ·) h1 h2
      by_cases hv : Vm xx = v
      · simp only [hv, ↓reduceIte]
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        have hzero : ∀ d : Bool, ((e (xx, (false, d))).1 (Fin.last m), Vfn_last (e (xx, (false, d)))) ≠ (true, v) := by
          intro d h; have h1 := (Prod.mk.inj h).1; simp [e, Fin.snoc_last] at h1
        simp only [hzero, ↓reduceIte, Finset.sum_const_zero, add_zero]
        have htrue : ∀ d : Bool,
            (if ((e (xx, (true, d))).1 (Fin.last m), Vfn_last (e (xx, (true, d)))) = (true, v) then
              J.pmf (e (xx, (true, d))) else 0) =
            Jm.pmf xx * (if ∀ j : Fin m, v.1 j = false then a' else a) *
              bernWeight (p₂.prob (Fin.last m) xx.2 (fun j => xx.1 j && xx.2 j)) d := by
          intro d
          have hcond : ((e (xx, (true, d))).1 (Fin.last m), Vfn_last (e (xx, (true, d)))) = (true, v) :=
            Prod.ext (by simp [e, Fin.snoc_last]) ((hV_e _).trans hv)
          simp only [hcond, ↓reduceIte]
          simp only [J, behavioralJoint, Jm]
          rw [Fin.prod_univ_castSucc, ← Finset.prod_mul_distrib]
          have hpre : (∏ i : Fin m,
              bernWeight (p₁.prob i.castSucc (fun j => (e (xx, (true, d))).1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)
                (fun j => (e (xx, (true, d))).1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ && (e (xx, (true, d))).2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)) ((e (xx, (true, d))).1 i.castSucc) *
              bernWeight (p₂.prob i.castSucc (fun j => (e (xx, (true, d))).2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)
                (fun j => (e (xx, (true, d))).1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ && (e (xx, (true, d))).2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)) ((e (xx, (true, d))).2 i.castSucc)) =
              (∏ j : Fin m, bernWeight a (xx.1 j)) * (∏ j : Fin m, bernWeight b (xx.2 j)) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            simp only [p₁, p₂, rareStrategy1, rareStrategy2, Fin.val_castSucc, j.2, ↓reduceIte, e,
              Equiv.coe_fn_mk, Fin.snoc_castSucc]
          have h1 : (fun j : Fin (Fin.last m).1 => (e (xx, (true, d))).1 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = xx.1 :=
            funext fun j => Fin.snoc_castSucc (α := fun _ => Bool) true xx.1 j
          have h2 : (fun j : Fin (Fin.last m).1 => (e (xx, (true, d))).2 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = xx.2 :=
            funext fun j => Fin.snoc_castSucc (α := fun _ => Bool) d xx.2 j
          have hy : (fun j : Fin (Fin.last m).1 => (e (xx, (true, d))).1 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩ &&
              (e (xx, (true, d))).2 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = fun j => xx.1 j && xx.2 j :=
            funext fun j => by rw [congrFun h1 j, congrFun h2 j]
          have h1' : (e (xx, (true, d))).1 (Fin.last m) = true := by simp [e, Fin.snoc_last]
          have h2' : (e (xx, (true, d))).2 (Fin.last m) = d := by simp [e, Fin.snoc_last]
          rw [hpre, h1, h2, hy, h1', h2']
          have hv1 : xx.1 = v.1 := (Prod.mk.inj hv).1
          simp only [p₁, rareStrategy1, Fin.val_last, lt_self_iff_false, ↓reduceIte, bernWeight, hv1]
          rw [Finset.prod_mul_distrib]; ring
        refine (Finset.sum_congr rfl fun d _ => by convert htrue d).trans ?_
        rw [← Finset.mul_sum, bernWeight_sum, mul_one]
      · simp only [hv, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero fun cd _ => ?_
        rw [if_neg]; intro h; exact hv ((hV_e cd).symm.trans (Prod.mk.inj h).2)
    have hX2_last : ∀ v : (Fin m → Bool) × (Fin m → Bool),
        (J.map (fun xx => (xx.2 (Fin.last m), Vfn_last xx))).pmf (true, v) =
        ∑ xx : (Fin m → Bool) × (Fin m → Bool),
          if Vm xx = v then Jm.pmf xx * (if ∀ j : Fin m, xx.2 j = true ∧ (xx.1 j && xx.2 j) = false then b' else b) else 0 := by
      intro v
      let e : ((Fin m → Bool) × (Fin m → Bool)) × (Bool × Bool) ≃
          (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) :=
        { toFun := fun t => (Fin.snoc t.1.1 t.2.1, Fin.snoc t.1.2 t.2.2)
          invFun := fun xx => ((fun i => xx.1 i.castSucc, fun i => xx.2 i.castSucc),
            (xx.1 (Fin.last m), xx.2 (Fin.last m)))
          left_inv := fun ⟨⟨f, g⟩, c, d⟩ => by
            apply Prod.ext
            · apply Prod.ext <;> funext i <;> simp [Fin.snoc_castSucc]
            · apply Prod.ext <;> simp [Fin.snoc_last]
          right_inv := fun ⟨f, g⟩ => by
            apply Prod.ext <;> funext i <;>
              refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc] }
      simp only [ProbDist.map]
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xx _ => ?_
      have hV_e : ∀ cd : Bool × Bool, Vfn_last (e (xx, cd)) = Vm xx := fun cd => by
        apply Prod.ext <;> funext j
        · exact Fin.snoc_castSucc (α := fun _ => Bool) cd.1 xx.1 j
        · dsimp only [Vfn_last, Vm, e]
          have h1 : Fin.snoc (α := fun _ => Bool) xx.1 cd.1 j.castSucc = xx.1 j := Fin.snoc_castSucc (α := fun _ => Bool) cd.1 xx.1 j
          have h2 : Fin.snoc (α := fun _ => Bool) xx.2 cd.2 j.castSucc = xx.2 j := Fin.snoc_castSucc (α := fun _ => Bool) cd.2 xx.2 j
          exact congrArg₂ (· && ·) h1 h2
      by_cases hv : Vm xx = v
      · simp only [hv, ↓reduceIte]
        rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_bool]
        have hzero : ∀ c : Bool, ((e (xx, (c, false))).2 (Fin.last m), Vfn_last (e (xx, (c, false)))) ≠ (true, v) := by
          intro c h; have h1 := (Prod.mk.inj h).1; simp [e, Fin.snoc_last] at h1
        simp only [hzero, ↓reduceIte, Finset.sum_const_zero, add_zero]
        have htrue : ∀ c : Bool,
            (if ((e (xx, (c, true))).2 (Fin.last m), Vfn_last (e (xx, (c, true)))) = (true, v) then
              J.pmf (e (xx, (c, true))) else 0) =
            Jm.pmf xx * (if ∀ j : Fin m, xx.2 j = true ∧ (xx.1 j && xx.2 j) = false then b' else b) *
              bernWeight (p₁.prob (Fin.last m) xx.1 (fun j => xx.1 j && xx.2 j)) c := by
          intro c
          have hcond : ((e (xx, (c, true))).2 (Fin.last m), Vfn_last (e (xx, (c, true)))) = (true, v) :=
            Prod.ext (by simp [e, Fin.snoc_last]) ((hV_e _).trans hv)
          simp only [hcond, ↓reduceIte]
          simp only [J, behavioralJoint, Jm]
          rw [Fin.prod_univ_castSucc, ← Finset.prod_mul_distrib]
          have hpre : (∏ i : Fin m,
              bernWeight (p₁.prob i.castSucc (fun j => (e (xx, (c, true))).1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)
                (fun j => (e (xx, (c, true))).1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ && (e (xx, (c, true))).2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)) ((e (xx, (c, true))).1 i.castSucc) *
              bernWeight (p₂.prob i.castSucc (fun j => (e (xx, (c, true))).2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)
                (fun j => (e (xx, (c, true))).1 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ && (e (xx, (c, true))).2 ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩)) ((e (xx, (c, true))).2 i.castSucc)) =
              (∏ j : Fin m, bernWeight a (xx.1 j)) * (∏ j : Fin m, bernWeight b (xx.2 j)) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            simp only [p₁, p₂, rareStrategy1, rareStrategy2, Fin.val_castSucc, j.2, ↓reduceIte, e,
              Equiv.coe_fn_mk, Fin.snoc_castSucc]
          have h1 : (fun j : Fin (Fin.last m).1 => (e (xx, (c, true))).1 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = xx.1 :=
            funext fun j => Fin.snoc_castSucc (α := fun _ => Bool) c xx.1 j
          have h2 : (fun j : Fin (Fin.last m).1 => (e (xx, (c, true))).2 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = xx.2 :=
            funext fun j => Fin.snoc_castSucc (α := fun _ => Bool) true xx.2 j
          have hy : (fun j : Fin (Fin.last m).1 => (e (xx, (c, true))).1 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩ &&
              (e (xx, (c, true))).2 ⟨j.1, Nat.lt_trans j.2 (Fin.last m).2⟩) = fun j => xx.1 j && xx.2 j :=
            funext fun j => by rw [congrFun h1 j, congrFun h2 j]
          have h1' : (e (xx, (c, true))).1 (Fin.last m) = c := by simp [e, Fin.snoc_last]
          have h2' : (e (xx, (c, true))).2 (Fin.last m) = true := by simp [e, Fin.snoc_last]
          rw [hpre, h1, h2, hy, h1', h2']
          simp only [p₂, rareStrategy2, Fin.val_last, lt_self_iff_false, ↓reduceIte, bernWeight]
          rw [Finset.prod_mul_distrib]; ring
        refine (Finset.sum_congr rfl fun c _ => by convert htrue c).trans ?_
        rw [← Finset.mul_sum, bernWeight_sum, mul_one]
      · simp only [hv, ↓reduceIte]
        refine Finset.sum_eq_zero fun cd _ => ?_
        rw [if_neg]; intro h; exact hv ((hV_e cd).symm.trans (Prod.mk.inj h).2)
    have hsub_eq : (m : ℝ) * (a * binaryEntropy b) +
        (∑ v : (Fin m → Bool) × (Fin m → Bool),
          (J.map (fun xx => (xx.1 (Fin.last m), Vfn_last xx))).pmf (true, v) *
            binaryEntropy (if (J.map Vfn_last).pmf v = 0 then 0
              else (J.map (fun xx => (xx.2 (Fin.last m), Vfn_last xx))).pmf (true, v) / (J.map Vfn_last).pmf v)) -
        ((m : ℝ) + 1) * (a * binaryEntropy b) =
        ∑ v : (Fin m → Bool) × (Fin m → Bool),
          ((J.map (fun xx => (xx.1 (Fin.last m), Vfn_last xx))).pmf (true, v) *
            binaryEntropy (if (J.map Vfn_last).pmf v = 0 then 0
              else (J.map (fun xx => (xx.2 (Fin.last m), Vfn_last xx))).pmf (true, v) / (J.map Vfn_last).pmf v) -
           (Jm.map Vm).pmf v * (a * binaryEntropy b)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (Jm.map Vm).sum_one, one_mul]; ring
    refine hsub_eq.trans ?_
    rw [Finset.sum_eq_single ((fun _ => false), (fun _ => false))]
    · -- Only `v = (0^m, 0^m)` contributes!
      have hV0 : (Jm.map Vm).pmf ((fun _ => false), (fun _ => false)) = (1 - a) ^ m := by
        simp only [ProbDist.map, Jm, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (fun _ => false)]
        · have hcongr : ∀ x₂ : Fin m → Bool,
              (if Vm (fun _ => false, x₂) = (fun _ => false, fun _ => false) then
                (∏ j : Fin m, bernWeight a false) * (∏ j : Fin m, bernWeight b (x₂ j))
               else 0) =
              (∏ j : Fin m, bernWeight a false) * (∏ j : Fin m, bernWeight b (x₂ j)) := fun x₂ => by
            have heq : Vm (fun _ => false, x₂) = (fun _ => false, fun _ => false) := by
              apply Prod.ext <;> funext j <;> simp [Vm]
            simp [heq]
          rw [Finset.sum_congr rfl fun x₂ _ => hcongr x₂, ← Finset.mul_sum, sum_prod_bernWeight, mul_one]
          simp [bernWeight]
        · intro x₁ _ hx₁; exact Finset.sum_eq_zero fun x₂ _ => by simp [Vm, hx₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hX2_0 : (J.map (fun xx => (xx.2 (Fin.last m), Vfn_last xx))).pmf (true, ((fun _ => false), (fun _ => false))) =
          (1 - a) ^ m * (b + b ^ m * (b' - b)) := by
        rw [hX2_last]
        have hsplit : ∀ xx : (Fin m → Bool) × (Fin m → Bool),
            (if Vm xx = ((fun _ => false), (fun _ => false)) then
              Jm.pmf xx * (if ∀ j : Fin m, xx.2 j = true ∧ (xx.1 j && xx.2 j) = false then b' else b)
             else 0) =
            (if Vm xx = ((fun _ => false), (fun _ => false)) then Jm.pmf xx * b else 0) +
            (if xx = (fun _ => false, fun _ => true) then Jm.pmf xx * (b' - b) else 0) := by
          intro ⟨x₁, x₂⟩
          by_cases h1 : x₁ = fun _ => false
          · subst h1
            by_cases h2 : x₂ = fun _ => true
            · subst h2
              have hvm : Vm (fun _ : Fin m => false, fun _ : Fin m => true) = (fun _ => false, fun _ => false) := by
                apply Prod.ext <;> funext j <;> simp [Vm]
              simp only [hvm, ↓reduceIte, Bool.false_and, and_self, implies_true]; ring
            · have hvm : Vm (fun _ : Fin m => false, x₂) = (fun _ => false, fun _ => false) := by
                apply Prod.ext <;> funext j <;> simp [Vm]
              have hnot : ¬(∀ j : Fin m, x₂ j = true ∧ (false && x₂ j) = false) := fun h => h2 (funext fun j => (h j).1)
              have hne : (fun _ : Fin m => false, x₂) ≠ (fun _ => false, fun _ => true) := fun h => h2 (Prod.mk.inj h).2
              simp only [hvm, hnot, hne, ↓reduceIte, add_zero]
          · have hne : (x₁, x₂) ≠ (fun _ => false, fun _ => true) := fun h => h1 (Prod.mk.inj h).1
            simp [Vm, h1, hne]
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hpart1 : (∑ xx : (Fin m → Bool) × (Fin m → Bool),
            if Vm xx = ((fun _ => false), (fun _ => false)) then Jm.pmf xx * b else 0) =
            (Jm.map Vm).pmf ((fun _ => false), (fun _ => false)) * b := by
          simp only [ProbDist.map, Finset.sum_mul]
          refine Finset.sum_congr rfl fun xx _ => by split_ifs <;> ring
        have hpart2 : (∑ xx : (Fin m → Bool) × (Fin m → Bool),
            if xx = (fun _ => false, fun _ => true) then Jm.pmf xx * (b' - b) else 0) =
            Jm.pmf (fun _ => false, fun _ => true) * (b' - b) := by
          rw [Finset.sum_eq_single (fun _ => false, fun _ => true)]
          · simp
          · intro xx _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hpart1, hpart2, hV0]
        have hJm01 : Jm.pmf (fun _ => false, fun _ => true) = (1 - a) ^ m * b ^ m := by
          simp [Jm, bernWeight]
        rw [hJm01]; ring
      have hpos : (1 - a) ^ m ≠ 0 := pow_ne_zero m (sub_pos.mpr ha1).ne'
      rw [hX1_last, hV_eq, hV0, hX2_0]
      simp only [hpos, ↓reduceIte, mul_div_cancel_left₀ _ hpos, implies_true]
      ring
    · intro v _ hv
      by_cases hv1 : v.1 = fun _ => false
      · -- `v.1 = 0^m` but `v.2 ≠ 0^m` -> `(Jm.map Vm).pmf v = 0`!
        have hV0 : (Jm.map Vm).pmf v = 0 := by
          simp only [ProbDist.map]
          refine Finset.sum_eq_zero fun xx _ => ?_
          rw [if_neg]; intro h
          have h1 : xx.1 = fun _ => false := ((Prod.mk.inj h).1).trans hv1
          have h2 : v.2 = fun _ => false := ((Prod.mk.inj h).2).symm.trans (by funext j; simp [Vm, h1])
          exact hv (Prod.ext hv1 h2)
        rw [hX1_last, hV_eq, hV0]; simp
      · -- `v.1 ≠ 0^m`: `s₁` and `s₂` are both impossible, so net change is `0`!
        have hnot1 : ¬(∀ j : Fin m, v.1 j = false) := fun h => hv1 (funext h)
        rw [hX1_last, if_neg hnot1, hV_eq]
        have hX2_eq : (J.map (fun xx => (xx.2 (Fin.last m), Vfn_last xx))).pmf (true, v) =
            (Jm.map Vm).pmf v * b := by
          rw [hX2_last]; simp only [ProbDist.map, Finset.sum_mul]
          refine Finset.sum_congr rfl fun xx _ => ?_
          by_cases hvm : Vm xx = v
          · simp only [hvm, ↓reduceIte]
            have hnot2 : ¬(∀ j : Fin m, xx.2 j = true ∧ (xx.1 j && xx.2 j) = false) := fun h => by
              have : ∀ j : Fin m, v.1 j = false := fun j => by
                have hx1 : xx.1 j = v.1 j := congrFun (Prod.mk.inj hvm).1 j
                have := (h j).2; rw [(h j).1, Bool.and_true, hx1] at this; exact this
              exact hnot1 this
            rw [if_neg hnot2]
          · simp [hvm]
        rw [hX2_eq]
        by_cases hw : (Jm.map Vm).pmf v = 0
        · simp [hw]
        · simp only [hw, ↓reduceIte, mul_div_cancel_left₀ _ hw]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Combine `hR1 + κ * hR2`:
  unfold DmFormula
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hlin : ((m + 1 : ℕ) : ℝ) * ((behavioralRate1 p₁ p₂ + κ * behavioralRate2 p₁ p₂) -
        (b * binaryEntropy a + κ * a * binaryEntropy b)) =
      (((m + 1 : ℕ) : ℝ) * behavioralRate1 p₁ p₂ - ((m : ℝ) + 1) * (b * binaryEntropy a)) +
      κ * (((m + 1 : ℕ) : ℝ) * behavioralRate2 p₁ p₂ - ((m : ℝ) + 1) * (a * binaryEntropy b)) := by
    rw [hcast]; ring
  rw [hlin, hR1, hR2]; ring

/-! ### Section 3: Stationarity, Exact Hessian (Proposition 4), and Theorem 6 -/

/-- Exact 1st and 2nd directional derivatives of `τ ↦ DmFormula m κ a b (a + τ v₁) (b + τ v₂)` at `τ = 0`
for a stationary point `(a, b) ∈ (0, 1)²` of `b h(a) + κ a h(b)` (Proposition 4, eq:Dm_hessian). -/
theorem rare_state_stationarity_and_hessian (m : ℕ) (κ a b v₁ v₂ : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hstat1 : b * binaryEntropyDeriv a + κ * binaryEntropy b = 0)
    (hstat2 : binaryEntropy a + κ * a * binaryEntropyDeriv b = 0) :
    let φ : ℝ → ℝ := fun τ => DmFormula m κ a b (a + τ * v₁) (b + τ * v₂)
    let H11 : ℝ := (1 - a) ^ m * b * binaryEntropyDeriv2 a * (1 - a * (1 - b)) ^ m
    let H12 : ℝ := (1 - a) ^ m * b ^ m * (binaryEntropyDeriv a + κ * binaryEntropyDeriv b)
    let H22 : ℝ := κ * (1 - a) ^ m * a * b ^ (2 * m) * binaryEntropyDeriv2 b
    φ 0 = 0 ∧
    HasDerivAt φ 0 0 ∧
    HasDerivAt (deriv φ) (H11 * v₁ ^ 2 + 2 * H12 * v₁ * v₂ + H22 * v₂ ^ 2) 0 := by
  intro φ H11 H12 H22
  -- First, `φ 0 = 0`:
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ, DmFormula]
    simp only [zero_mul, add_zero, sub_self, mul_zero, Finset.sum_const_zero]
  -- Compute exact first derivative `φ'(τ)` on a small neighborhood of `0`!
  -- Choose `δ > 0` so that for `|τ| < δ`, all entropy arguments remain strictly in `(0, 1)`:
  let δ : ℝ := min (min a (1 - a)) (min b (1 - b)) / (2 * (|v₁| + |v₂| + 1))
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact div_pos (lt_min (lt_min ha0 (sub_pos.mpr ha1)) (lt_min hb0 (sub_pos.mpr hb1))) (by positivity)
  have harg_in : ∀ τ : ℝ, |τ| < δ →
      (0 < a + τ * v₁ ∧ a + τ * v₁ < 1) ∧
      (0 < b + τ * v₂ ∧ b + τ * v₂ < 1) ∧
      (∀ j : ℕ, 0 < a + (1 - a) ^ j * (τ * v₁) ∧ a + (1 - a) ^ j * (τ * v₁) < 1) ∧
      (0 < b + b ^ m * (τ * v₂) ∧ b + b ^ m * (τ * v₂) < 1) := by
    intro τ hτ
    have hτv1 : |τ * v₁| < min a (1 - a) := by
      rw [abs_mul]
      have h1 : |τ| * |v₁| ≤ |τ| * (|v₁| + |v₂| + 1) := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg v₂]) (abs_nonneg τ)
      have h2 : δ * (|v₁| + |v₂| + 1) = min (min a (1 - a)) (min b (1 - b)) / 2 := by
        dsimp only [δ]; field_simp [(by positivity : |v₁| + |v₂| + 1 ≠ 0)]
      have h3 : |τ| * (|v₁| + |v₂| + 1) < δ * (|v₁| + |v₂| + 1) :=
        mul_lt_mul_of_pos_right hτ (by positivity)
      have h4 : min (min a (1 - a)) (min b (1 - b)) / 2 < min a (1 - a) := by
        have hpos : 0 < min a (1 - a) := lt_min ha0 (sub_pos.mpr ha1)
        linarith [min_le_left (min a (1 - a)) (min b (1 - b))]
      linarith
    have hτv2 : |τ * v₂| < min b (1 - b) := by
      rw [abs_mul]
      have h1 : |τ| * |v₂| ≤ |τ| * (|v₁| + |v₂| + 1) := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg v₁]) (abs_nonneg τ)
      have h2 : δ * (|v₁| + |v₂| + 1) = min (min a (1 - a)) (min b (1 - b)) / 2 := by
        dsimp only [δ]; field_simp [(by positivity : |v₁| + |v₂| + 1 ≠ 0)]
      have h3 : |τ| * (|v₁| + |v₂| + 1) < δ * (|v₁| + |v₂| + 1) :=
        mul_lt_mul_of_pos_right hτ (by positivity)
      have h4 : min (min a (1 - a)) (min b (1 - b)) / 2 < min b (1 - b) := by
        have hpos : 0 < min b (1 - b) := lt_min hb0 (sub_pos.mpr hb1)
        linarith [min_le_right (min a (1 - a)) (min b (1 - b))]
      linarith
    refine ⟨?_, ?_, fun j => ?_, ?_⟩
    · rw [abs_lt] at hτv1; constructor <;> linarith [min_le_left a (1 - a), min_le_right a (1 - a)]
    · rw [abs_lt] at hτv2; constructor <;> linarith [min_le_left b (1 - b), min_le_right b (1 - b)]
    · have hp_le : (1 - a) ^ j ≤ 1 := pow_le_one₀ (sub_nonneg.mpr ha1.le) (by linarith)
      have hp_nn : 0 ≤ (1 - a) ^ j := pow_nonneg (sub_nonneg.mpr ha1.le) j
      have hprod : |(1 - a) ^ j * (τ * v₁)| < min a (1 - a) := by
        rw [abs_mul, abs_of_nonneg hp_nn]
        exact (mul_le_of_le_one_left (abs_nonneg _) hp_le).trans_lt hτv1
      rw [abs_lt] at hprod; constructor <;> linarith [min_le_left a (1 - a), min_le_right a (1 - a)]
    · have hp_le : b ^ m ≤ 1 := pow_le_one₀ hb0.le hb1.le
      have hp_nn : 0 ≤ b ^ m := pow_nonneg hb0.le m
      have hprod : |b ^ m * (τ * v₂)| < min b (1 - b) := by
        rw [abs_mul, abs_of_nonneg hp_nn]
        exact (mul_le_of_le_one_left (abs_nonneg _) hp_le).trans_lt hτv2
      rw [abs_lt] at hprod; constructor <;> linarith [min_le_left b (1 - b), min_le_right b (1 - b)]
  -- Define explicit first derivative `φ'` on `(-δ, δ)`:
  let φ' : ℝ → ℝ := fun τ =>
    (1 - a) ^ m * b ^ m * (v₂ * binaryEntropy (a + τ * v₁) + (b + τ * v₂) * binaryEntropyDeriv (a + τ * v₁) * v₁) +
    (∑ j ∈ Finset.Icc 1 m, (Nat.choose m j : ℝ) * (1 - b) ^ j * (b * (1 - a)) ^ (m - j) * b *
      (binaryEntropyDeriv (a + (1 - a) ^ j * (τ * v₁)) * ((1 - a) ^ j * v₁))) +
    κ * (1 - a) ^ m * (v₁ * binaryEntropy (b + b ^ m * (τ * v₂)) +
      (a + τ * v₁) * binaryEntropyDeriv (b + b ^ m * (τ * v₂)) * (b ^ m * v₂))
  have hφ_deriv : ∀ τ : ℝ, |τ| < δ → HasDerivAt φ (φ' τ) τ := by
    intro τ hτ
    obtain ⟨⟨ha_p, ha_1⟩, ⟨hb_p, hb_1⟩, hj_in, ⟨hbm_p, hbm_1⟩⟩ := harg_in τ hτ
    have hlin1 : HasDerivAt (fun t : ℝ => a + t * v₁) v₁ τ := by
      simpa using ((hasDerivAt_id τ).mul_const v₁).const_add a
    have hlin2 : HasDerivAt (fun t : ℝ => b + t * v₂) v₂ τ := by
      simpa using ((hasDerivAt_id τ).mul_const v₂).const_add b
    have ht1 : HasDerivAt (fun t : ℝ => (1 - a) ^ m * b ^ m * ((b + t * v₂) * binaryEntropy (a + t * v₁) - b * binaryEntropy a))
        ((1 - a) ^ m * b ^ m * (v₂ * binaryEntropy (a + τ * v₁) + (b + τ * v₂) * binaryEntropyDeriv (a + τ * v₁) * v₁)) τ := by
      have hbe := (hasDerivAt_binaryEntropy ha_p ha_1).comp τ hlin1
      have hmul := (hlin2.mul hbe).sub_const (b * binaryEntropy a)
      convert hmul.const_mul ((1 - a) ^ m * b ^ m) using 1
      · funext t; dsimp only [Pi.mul_apply, Function.comp_apply]
      · dsimp only [Function.comp_apply]; ring
    have ht2 : HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.Icc 1 m, (Nat.choose m j : ℝ) * (1 - b) ^ j * (b * (1 - a)) ^ (m - j) * b *
          (binaryEntropy (a + (1 - a) ^ j * (t * v₁)) - binaryEntropy a))
        (∑ j ∈ Finset.Icc 1 m, (Nat.choose m j : ℝ) * (1 - b) ^ j * (b * (1 - a)) ^ (m - j) * b *
          (binaryEntropyDeriv (a + (1 - a) ^ j * (τ * v₁)) * ((1 - a) ^ j * v₁))) τ := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hlj : HasDerivAt (fun t : ℝ => a + (1 - a) ^ j * (t * v₁)) ((1 - a) ^ j * v₁) τ := by
        simpa [mul_assoc] using (((hasDerivAt_id τ).mul_const v₁).const_mul ((1 - a) ^ j)).const_add a
      have hbe := ((hasDerivAt_binaryEntropy (hj_in j).1 (hj_in j).2).comp τ hlj).sub_const (binaryEntropy a)
      exact hbe.const_mul _
    have ht3 : HasDerivAt (fun t : ℝ => κ * (1 - a) ^ m * ((a + t * v₁) * binaryEntropy (b + b ^ m * (t * v₂)) - a * binaryEntropy b))
        (κ * (1 - a) ^ m * (v₁ * binaryEntropy (b + b ^ m * (τ * v₂)) +
          (a + τ * v₁) * binaryEntropyDeriv (b + b ^ m * (τ * v₂)) * (b ^ m * v₂))) τ := by
      have hlbm : HasDerivAt (fun t : ℝ => b + b ^ m * (t * v₂)) (b ^ m * v₂) τ := by
        simpa [mul_assoc] using (((hasDerivAt_id τ).mul_const v₂).const_mul (b ^ m)).const_add b
      have hbe := (hasDerivAt_binaryEntropy hbm_p hbm_1).comp τ hlbm
      have hmul := (hlin1.mul hbe).sub_const (a * binaryEntropy b)
      convert hmul.const_mul (κ * (1 - a) ^ m) using 1
      · funext t; dsimp only [Pi.mul_apply, Function.comp_apply]
      · dsimp only [Function.comp_apply]; ring
    have hsum := (ht1.add ht2).add ht3
    convert hsum using 1
    funext t; dsimp only [φ, DmFormula, Pi.add_apply]; ring_nf
  -- Evaluate `φ' 0 = 0` using the binomial theorem!
  have hbinom1 : b ^ m + ∑ j ∈ Finset.Icc 1 m, (Nat.choose m j : ℝ) * (1 - b) ^ j * b ^ (m - j) = 1 := by
    have h := add_pow (1 - b) b m
    rw [sub_add_cancel, one_pow] at h
    rw [Finset.sum_range_succ'] at h
    have hIcc : Finset.Icc 1 m = (Finset.range m).image (fun k => k + 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hIcc, Finset.sum_image (fun _ _ _ _ heq => Nat.succ.inj heq)]
    have h0 : (1 - b) ^ 0 * b ^ (m - 0) * (Nat.choose m 0 : ℝ) = b ^ m := by simp
    have hcongr : ∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : ℝ) * (1 - b) ^ (k + 1) * b ^ (m - (k + 1)) =
        ∑ k ∈ Finset.range m, (1 - b) ^ (k + 1) * b ^ (m - (k + 1)) * (Nat.choose m (k + 1) : ℝ) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [hcongr]; linarith
  have hφ'0 : φ' 0 = 0 := by
    dsimp only [φ']
    simp only [zero_mul, add_zero, mul_zero]
    have hsum_j : ∑ j ∈ Finset.Icc 1 m, (Nat.choose m j : ℝ) * (1 - b) ^ j * (b * (1 - a)) ^ (m - j) * b *
        (binaryEntropyDeriv a * ((1 - a) ^ j * v₁)) =
        (1 - a) ^ m * b * binaryEntropyDeriv a * v₁ *
          (∑ j ∈ Finset.Icc 1 m, (Nat.choose m j : ℝ) * (1 - b) ^ j * b ^ (m - j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ m := (Finset.mem_Icc.mp hj).2
      rw [mul_pow]
      have hpow_m : (1 - a) ^ m = (1 - a) ^ (m - j) * (1 - a) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hj_le]
      rw [hpow_m]; ring
    rw [hsum_j]
    have hcomb : (1 - a) ^ m * b ^ m * (v₂ * binaryEntropy a + b * binaryEntropyDeriv a * v₁) +
        (1 - a) ^ m * b * binaryEntropyDeriv a * v₁ *
          (∑ j ∈ Finset.Icc 1 m, (Nat.choose m j : ℝ) * (1 - b) ^ j * b ^ (m - j)) +
        κ * (1 - a) ^ m * (v₁ * binaryEntropy b + a * binaryEntropyDeriv b * (b ^ m * v₂)) =
        (1 - a) ^ m * v₁ * (b * binaryEntropyDeriv a * (b ^ m + ∑ j ∈ Finset.Icc 1 m, (Nat.choose m j : ℝ) * (1 - b) ^ j * b ^ (m - j)) +
          κ * binaryEntropy b) +
        (1 - a) ^ m * b ^ m * v₂ * (binaryEntropy a + κ * a * binaryEntropyDeriv b) := by ring
    rw [hcomb, hbinom1, mul_one, hstat1, hstat2]; ring
  -- Differentiate `φ'` at `0` and use `deriv φ =ᶠ[nhds 0] φ'`!
  have hderiv_eq : deriv φ =ᶠ[nhds 0] φ' := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with τ hτ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hτ
    exact (hφ_deriv τ hτ).deriv
  have hbinom2 : b ^ m + ∑ j ∈ Finset.Icc 1 m, (Nat.choose m j : ℝ) * ((1 - a) * (1 - b)) ^ j * b ^ (m - j) =
      (1 - a * (1 - b)) ^ m := by
    have h := add_pow ((1 - a) * (1 - b)) b m
    have hbase : (1 - a) * (1 - b) + b = 1 - a * (1 - b) := by ring
    rw [hbase, Finset.sum_range_succ'] at h
    have hIcc : Finset.Icc 1 m = (Finset.range m).image (fun k => k + 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hIcc, Finset.sum_image (fun _ _ _ _ heq => Nat.succ.inj heq)]
    have h0 : ((1 - a) * (1 - b)) ^ 0 * b ^ (m - 0) * (Nat.choose m 0 : ℝ) = b ^ m := by simp
    have hcongr : ∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : ℝ) * ((1 - a) * (1 - b)) ^ (k + 1) * b ^ (m - (k + 1)) =
        ∑ k ∈ Finset.range m, ((1 - a) * (1 - b)) ^ (k + 1) * b ^ (m - (k + 1)) * (Nat.choose m (k + 1) : ℝ) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [hcongr]; linarith
  have hφ'_deriv : HasDerivAt φ' (H11 * v₁ ^ 2 + 2 * H12 * v₁ * v₂ + H22 * v₂ ^ 2) 0 := by
    have hlin1 : HasDerivAt (fun t : ℝ => a + t * v₁) v₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v₁).const_add a
    have hlin2 : HasDerivAt (fun t : ℝ => b + t * v₂) v₂ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v₂).const_add b
    have ht1 : HasDerivAt (fun t : ℝ => (1 - a) ^ m * b ^ m * (v₂ * binaryEntropy (a + t * v₁) +
          (b + t * v₂) * binaryEntropyDeriv (a + t * v₁) * v₁))
        ((1 - a) ^ m * b ^ m * (2 * v₁ * v₂ * binaryEntropyDeriv a + b * binaryEntropyDeriv2 a * v₁ ^ 2)) 0 := by
      have ha0' : a + 0 * v₁ = a := by ring
      have ha_be : HasDerivAt (fun t : ℝ => binaryEntropy (a + t * v₁)) (binaryEntropyDeriv a * v₁) 0 := by
        have h := (hasDerivAt_binaryEntropy (ha0'.symm ▸ ha0) (ha0'.symm ▸ ha1)).comp 0 hlin1
        rw [ha0'] at h; exact h
      have ha_bed : HasDerivAt (fun t : ℝ => binaryEntropyDeriv (a + t * v₁)) (binaryEntropyDeriv2 a * v₁) 0 := by
        have h := (hasDerivAt_binaryEntropyDeriv (ha0'.symm ▸ ha0) (ha0'.symm ▸ ha1)).comp 0 hlin1
        rw [ha0'] at h; exact h
      have hp1 := ha_be.const_mul v₂
      have hp2 := (hlin2.mul ha_bed).mul_const v₁
      have hadd := (hp1.add hp2).const_mul ((1 - a) ^ m * b ^ m)
      convert hadd using 1; rw [zero_mul, add_zero, zero_mul, add_zero]; ring
    have ht2 : HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.Icc 1 m, (Nat.choose m j : ℝ) * (1 - b) ^ j * (b * (1 - a)) ^ (m - j) * b *
          (binaryEntropyDeriv (a + (1 - a) ^ j * (t * v₁)) * ((1 - a) ^ j * v₁)))
        (∑ j ∈ Finset.Icc 1 m, (Nat.choose m j : ℝ) * (1 - b) ^ j * (b * (1 - a)) ^ (m - j) * b *
          (binaryEntropyDeriv2 a * ((1 - a) ^ j * v₁) * ((1 - a) ^ j * v₁))) 0 := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hlj : HasDerivAt (fun t : ℝ => a + (1 - a) ^ j * (t * v₁)) ((1 - a) ^ j * v₁) 0 := by
        simpa [mul_assoc] using (((hasDerivAt_id (0 : ℝ)).mul_const v₁).const_mul ((1 - a) ^ j)).const_add a
      have haj0 : a + (1 - a) ^ j * (0 * v₁) = a := by ring
      have hbed : HasDerivAt (fun t : ℝ => binaryEntropyDeriv (a + (1 - a) ^ j * (t * v₁)))
          (binaryEntropyDeriv2 a * ((1 - a) ^ j * v₁)) 0 := by
        have h := (hasDerivAt_binaryEntropyDeriv (haj0.symm ▸ ha0) (haj0.symm ▸ ha1)).comp 0 hlj
        rw [haj0] at h; exact h
      exact (hbed.mul_const _).const_mul _
    have ht3 : HasDerivAt (fun t : ℝ => κ * (1 - a) ^ m * (v₁ * binaryEntropy (b + b ^ m * (t * v₂)) +
          (a + t * v₁) * binaryEntropyDeriv (b + b ^ m * (t * v₂)) * (b ^ m * v₂)))
        (κ * (1 - a) ^ m * (2 * b ^ m * v₁ * v₂ * binaryEntropyDeriv b + a * b ^ (2 * m) * binaryEntropyDeriv2 b * v₂ ^ 2)) 0 := by
      have hlbm : HasDerivAt (fun t : ℝ => b + b ^ m * (t * v₂)) (b ^ m * v₂) 0 := by
        simpa [mul_assoc] using (((hasDerivAt_id (0 : ℝ)).mul_const v₂).const_mul (b ^ m)).const_add b
      have hbm0 : b + b ^ m * (0 * v₂) = b := by ring
      have hb_be : HasDerivAt (fun t : ℝ => binaryEntropy (b + b ^ m * (t * v₂))) (binaryEntropyDeriv b * (b ^ m * v₂)) 0 := by
        have h := (hasDerivAt_binaryEntropy (hbm0.symm ▸ hb0) (hbm0.symm ▸ hb1)).comp 0 hlbm
        rw [hbm0] at h; exact h
      have hb_bed : HasDerivAt (fun t : ℝ => binaryEntropyDeriv (b + b ^ m * (t * v₂))) (binaryEntropyDeriv2 b * (b ^ m * v₂)) 0 := by
        have h := (hasDerivAt_binaryEntropyDeriv (hbm0.symm ▸ hb0) (hbm0.symm ▸ hb1)).comp 0 hlbm
        rw [hbm0] at h; exact h
      have hp1 := hb_be.const_mul v₁
      have hp2 := (hlin1.mul hb_bed).mul_const (b ^ m * v₂)
      have hadd := (hp1.add hp2).const_mul (κ * (1 - a) ^ m)
      convert hadd using 1; rw [hbm0, zero_mul, add_zero, pow_mul']; ring
    have hsum := (ht1.add ht2).add ht3
    convert hsum using 1
    have hsum_j : ∑ j ∈ Finset.Icc 1 m, (Nat.choose m j : ℝ) * (1 - b) ^ j * (b * (1 - a)) ^ (m - j) * b *
        (binaryEntropyDeriv2 a * ((1 - a) ^ j * v₁) * ((1 - a) ^ j * v₁)) =
        (1 - a) ^ m * b * binaryEntropyDeriv2 a * v₁ ^ 2 *
          (∑ j ∈ Finset.Icc 1 m, (Nat.choose m j : ℝ) * ((1 - a) * (1 - b)) ^ j * b ^ (m - j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ m := (Finset.mem_Icc.mp hj).2
      rw [mul_pow, mul_pow]
      have hpow_m : (1 - a) ^ m = (1 - a) ^ (m - j) * (1 - a) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hj_le]
      rw [hpow_m]; ring
    rw [hsum_j]
    dsimp only [H11, H12, H22]
    rw [← hbinom2]; ring
  refine ⟨hφ0, ?_, hφ'_deriv.congr_of_eventuallyEq hderiv_eq⟩
  have h0 := hφ_deriv 0 (by simpa using hδ)
  rwa [hφ'0] at h0

/-- **Proposition 4 (`prop:rare_state_hessian`)**: Combined statement of exact closed form,
stationarity, and exact `2 × 2` Hessian of `D_m(a', b')`. -/
theorem rare_state_closed_form_and_hessian (m : ℕ) (κ a b : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hstat1 : b * binaryEntropyDeriv a + κ * binaryEntropy b = 0)
    (hstat2 : binaryEntropy a + κ * a * binaryEntropyDeriv b = 0) :
    (∀ a' b' (ha'0 : 0 ≤ a') (ha'1 : a' ≤ 1) (hb'0 : 0 ≤ b') (hb'1 : b' ≤ 1),
      let p₁ := rareStrategy1 m a a' ha0.le ha1.le ha'0 ha'1
      let p₂ := rareStrategy2 m b b' hb0.le hb1.le hb'0 hb'1
      ((m + 1 : ℕ) : ℝ) * ((behavioralRate1 p₁ p₂ + κ * behavioralRate2 p₁ p₂) -
        (b * binaryEntropy a + κ * a * binaryEntropy b)) = DmFormula m κ a b a' b') ∧
    (∀ v₁ v₂ : ℝ,
      let φ : ℝ → ℝ := fun τ => DmFormula m κ a b (a + τ * v₁) (b + τ * v₂)
      let H11 : ℝ := (1 - a) ^ m * b * binaryEntropyDeriv2 a * (1 - a * (1 - b)) ^ m
      let H12 : ℝ := (1 - a) ^ m * b ^ m * (binaryEntropyDeriv a + κ * binaryEntropyDeriv b)
      let H22 : ℝ := κ * (1 - a) ^ m * a * b ^ (2 * m) * binaryEntropyDeriv2 b
      φ 0 = 0 ∧ HasDerivAt φ 0 0 ∧
      HasDerivAt (deriv φ) (H11 * v₁ ^ 2 + 2 * H12 * v₁ * v₂ + H22 * v₂ ^ 2) 0) :=
  ⟨fun a' b' ha'0 ha'1 hb'0 hb'1 =>
      rare_state_Dm_eq_formula m κ a b a' b' ha0 ha1 hb0 hb1 ha'0 ha'1 hb'0 hb'1,
   fun v₁ v₂ => rare_state_stationarity_and_hessian m κ a b v₁ v₂ ha0 ha1 hb0 hb1 hstat1 hstat2⟩

/-- **Theorem 6 (`thm:every_direction`)**: Under Shannon's 1961 derived-channel inner bound,
Shannon's single-letter independent-input inner bound `R_in` is strictly suboptimal in every
interior slope direction `κ ∈ (0, ∞)`. -/
theorem shannon_inner_strictly_suboptimal_all_slopes
    (H : ShannonDerivedChannelInnerBound) {κ : ℝ} (hκ : 0 < κ) :
    ∃ p ∈ twcCapacityRegion binaryMultiplyingChannel, S_in κ < p.1 + κ * p.2 := by
  -- Step 1: Express `S_in κ` as the maximum of `Φ(a, b) = b h(a) + κ a h(b)` on `[0, 1]²`!
  let Φ : ℝ × ℝ → ℝ := fun ab => ab.2 * binaryEntropy ab.1 + κ * ab.1 * binaryEntropy ab.2
  have hΦ_cont : Continuous Φ :=
    (continuous_snd.mul (continuous_binaryEntropy.comp continuous_fst)).add
      ((continuous_const.mul continuous_fst).mul (continuous_binaryEntropy.comp continuous_snd))
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).Nonempty := ⟨(1 / 2, 1 / 2), by norm_num, by norm_num⟩
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmax⟩ := hcomp.exists_isMaxOn hne hΦ_cont.continuousOn
  dsimp only at ha hb
  have hS_in_eq : S_in κ = Φ (a, b) := by
    unfold S_in
    apply le_antisymm
    · refine csSup_le ⟨0, (0, 0), subset_convexHull ℝ _ ⟨0, 0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, by
          simp [binaryEntropy_zero]⟩, by ring⟩ ?_
      rintro v ⟨p, hp, rfl⟩
      have hsub : R_in ⊆ { q : ℝ × ℝ | q.1 + κ * q.2 ≤ Φ (a, b) } := by
        apply convexHull_min
        · rintro q ⟨a', b', ha', hb', rfl⟩
          show b' * binaryEntropy a' + κ * (a' * binaryEntropy b') ≤ Φ (a, b)
          have hle : Φ (a', b') ≤ Φ (a, b) := hmax (show (a', b') ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 from ⟨ha', hb'⟩)
          dsimp only [Φ] at hle ⊢; linarith
        · intro x hx y hy u v hu hv huv
          change (u • x + v • y).1 + κ * (u • x + v • y).2 ≤ Φ (a, b)
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          have hx' : x.1 + κ * x.2 ≤ Φ (a, b) := hx
          have hy' : y.1 + κ * y.2 ≤ Φ (a, b) := hy
          have heq : u * x.1 + v * y.1 + κ * (u * x.2 + v * y.2) =
              u * (x.1 + κ * x.2) + v * (y.1 + κ * y.2) := by ring
          rw [heq]
          calc u * (x.1 + κ * x.2) + v * (y.1 + κ * y.2)
              ≤ u * Φ (a, b) + v * Φ (a, b) := add_le_add (mul_le_mul_of_nonneg_left hx' hu) (mul_le_mul_of_nonneg_left hy' hv)
            _ = Φ (a, b) := by rw [← add_mul, huv, one_mul]
      exact hsub hp
    · refine le_csSup ?_ ⟨(b * binaryEntropy a, a * binaryEntropy b),
        subset_convexHull ℝ _ ⟨a, b, ha, hb, rfl⟩, by dsimp only [Φ]; ring⟩
      refine ⟨1 + κ, ?_⟩
      rintro v ⟨p, hp, rfl⟩
      have hsub : R_in ⊆ { q : ℝ × ℝ | q.1 + κ * q.2 ≤ 1 + κ } := by
        apply convexHull_min
        · rintro q ⟨a', b', ha', hb', rfl⟩
          show b' * binaryEntropy a' + κ * (a' * binaryEntropy b') ≤ 1 + κ
          have h1 : binaryEntropy a' ≤ 1 := by
            have h := one_sub_binaryEntropy_ge_quad ha'.1 ha'.2
            linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.log_pos one_lt_two).le) (sq_nonneg (a' - 1 / 2))]
          have h2 : binaryEntropy b' ≤ 1 := by
            have h := one_sub_binaryEntropy_ge_quad hb'.1 hb'.2
            linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.log_pos one_lt_two).le) (sq_nonneg (b' - 1 / 2))]
          have h3 : b' * binaryEntropy a' ≤ 1 := by nlinarith [hb'.1, hb'.2, binaryEntropy_nonneg_unit ha'.1 ha'.2]
          have h4 : a' * binaryEntropy b' ≤ 1 := by nlinarith [ha'.1, ha'.2, binaryEntropy_nonneg_unit hb'.1 hb'.2]
          nlinarith
        · intro x hx y hy u v hu hv huv
          change (u • x + v • y).1 + κ * (u • x + v • y).2 ≤ 1 + κ
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          have hx' : x.1 + κ * x.2 ≤ 1 + κ := hx
          have hy' : y.1 + κ * y.2 ≤ 1 + κ := hy
          have heq : u * x.1 + v * y.1 + κ * (u * x.2 + v * y.2) =
              u * (x.1 + κ * x.2) + v * (y.1 + κ * y.2) := by ring
          rw [heq]; nlinarith
      exact hsub hp
  -- Step 2: Prove `(a, b) ∈ (0, 1)²`!
  have hhalf : (1 + κ) / 2 ≤ Φ (a, b) := by
    have hle : Φ (1 / 2, 1 / 2) ≤ Φ (a, b) := hmax (show ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 by norm_num)
    dsimp only [Φ] at hle ⊢; rw [binaryEntropy_half] at hle; linarith
  have ha0 : 0 < a := by
    rcases eq_or_lt_of_le ha.1 with h0 | hlt
    · exfalso; rw [← h0] at hhalf; dsimp only [Φ] at hhalf; simp [binaryEntropy_zero] at hhalf; linarith
    · exact hlt
  have hb0 : 0 < b := by
    rcases eq_or_lt_of_le hb.1 with h0 | hlt
    · exfalso; rw [← h0] at hhalf; dsimp only [Φ] at hhalf; simp [binaryEntropy_zero] at hhalf; linarith
    · exact hlt
  have ha1 : a < 1 := by
    rcases eq_or_lt_of_le ha.2 with h1 | hlt
    · exfalso
      -- `Φ(1, b) = κ * h(b) ≤ κ`, whereas `Φ(1 - ε, 1/2) = (1/2) h(ε) + κ(1 - ε) > κ` for small `ε`!
      have hbe_le1 : binaryEntropy b ≤ 1 := by
        have h := one_sub_binaryEntropy_ge_quad hb.1 hb.2
        linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.log_pos one_lt_two).le) (sq_nonneg (b - 1 / 2))]
      have hle_k : Φ (a, b) ≤ κ := by dsimp only [Φ]; rw [h1, binaryEntropy_one]; nlinarith
      -- Choose `ε = min (1/2) (2^(-(2 κ + 2)))` so `log₂(1/ε) ≥ 2 κ + 2 > 2 κ`, hence `(1/2) h(ε) ≥ (1/2) ε log₂(1/ε) > κ ε`!
      let ε : ℝ := min (1 / 2) ((2 : ℝ) ^ (-(2 * κ + 2)))
      have hε0 : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos zero_lt_two _)
      have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hlog_ge : 2 * κ + 2 ≤ log2 (1 / ε) := by
        have h1' : (2 : ℝ) ^ (2 * κ + 2) ≤ 1 / ε := by
          rw [le_div_iff₀ hε0]
          have : ε ≤ (2 : ℝ) ^ (-(2 * κ + 2)) := min_le_right _ _
          have hmul := mul_le_mul_of_nonneg_left this (Real.rpow_nonneg zero_le_two (2 * κ + 2))
          rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero] at hmul
          linarith
        unfold log2; rw [le_div_iff₀ (Real.log_pos one_lt_two)]
        have hlog := Real.log_le_log (Real.rpow_pos_of_pos zero_lt_two _) h1'
        rw [Real.log_rpow zero_lt_two] at hlog; linarith
      have hgt : κ < Φ (1 - ε, 1 / 2) := by
        dsimp only [Φ]; rw [binaryEntropy_half, ← binaryEntropy_symm ε]
        have hbe := mul_log2_inv_le_binaryEntropy hε0 hε1
        nlinarith
      have hle : Φ (1 - ε, 1 / 2) ≤ Φ (a, b) := hmax (show (1 - ε, (1 / 2 : ℝ)) ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 by
        exact ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩)
      linarith
    · exact hlt
  have hb1 : b < 1 := by
    rcases eq_or_lt_of_le hb.2 with h1 | hlt
    · exfalso
      have hbe_le1 : binaryEntropy a ≤ 1 := by
        have h := one_sub_binaryEntropy_ge_quad ha.1 ha.2
        linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.log_pos one_lt_two).le) (sq_nonneg (a - 1 / 2))]
      have hle_1 : Φ (a, b) ≤ 1 := by dsimp only [Φ]; rw [h1, binaryEntropy_one]; nlinarith
      let ε : ℝ := min (1 / 2) ((2 : ℝ) ^ (-(2 / κ + 2)))
      have hε0 : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos zero_lt_two _)
      have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hlog_ge : 2 / κ + 2 ≤ log2 (1 / ε) := by
        have h1' : (2 : ℝ) ^ (2 / κ + 2) ≤ 1 / ε := by
          rw [le_div_iff₀ hε0]
          have : ε ≤ (2 : ℝ) ^ (-(2 / κ + 2)) := min_le_right _ _
          have hmul := mul_le_mul_of_nonneg_left this (Real.rpow_nonneg zero_le_two (2 / κ + 2))
          rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero] at hmul
          linarith
        unfold log2; rw [le_div_iff₀ (Real.log_pos one_lt_two)]
        have hlog := Real.log_le_log (Real.rpow_pos_of_pos zero_lt_two _) h1'
        rw [Real.log_rpow zero_lt_two] at hlog; linarith
      have hgt : 1 < Φ (1 / 2, 1 - ε) := by
        dsimp only [Φ]; rw [binaryEntropy_half, ← binaryEntropy_symm ε]
        have hbe := mul_log2_inv_le_binaryEntropy hε0 hε1
        have h1' : 2 + 2 * κ ≤ κ * log2 (1 / ε) := by
          have := mul_le_mul_of_nonneg_left hlog_ge hκ.le
          have hcancel : κ * (2 / κ + 2) = 2 + 2 * κ := by field_simp [hκ.ne']
          linarith
        nlinarith
      have hle : Φ (1 / 2, 1 - ε) ≤ Φ (a, b) := hmax (show ((1 / 2 : ℝ), 1 - ε) ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 by
        exact ⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩)
      linarith
    · exact hlt
  -- Step 3: Stationarity equations by Fermat's theorem (`IsLocalMax.hasDerivAt_eq_zero`)!
  have hstat1 : b * binaryEntropyDeriv a + κ * binaryEntropy b = 0 := by
    have hloc : IsLocalMax (fun x => Φ (x, b)) a := by
      filter_upwards [Ioo_mem_nhds ha0 ha1] with x hx
      exact hmax ⟨⟨hx.1.le, hx.2.le⟩, hb⟩
    have hd : HasDerivAt (fun x => Φ (x, b)) (b * binaryEntropyDeriv a + κ * binaryEntropy b) a := by
      have h1 := (hasDerivAt_binaryEntropy ha0 ha1).const_mul b
      have h2 := ((hasDerivAt_id a).const_mul κ).mul_const (binaryEntropy b)
      convert h1.add h2 using 1
      funext x; dsimp only [Φ, Pi.add_apply, id_eq]; ring
    exact hloc.hasDerivAt_eq_zero hd
  have hstat2 : binaryEntropy a + κ * a * binaryEntropyDeriv b = 0 := by
    have hloc : IsLocalMax (fun y => Φ (a, y)) b := by
      filter_upwards [Ioo_mem_nhds hb0 hb1] with y hy
      exact hmax ⟨ha, ⟨hy.1.le, hy.2.le⟩⟩
    have hd : HasDerivAt (fun y => Φ (a, y)) (binaryEntropy a + κ * a * binaryEntropyDeriv b) b := by
      have h1 := (hasDerivAt_id b).mul_const (binaryEntropy a)
      have h2 := (hasDerivAt_binaryEntropy hb0 hb1).const_mul (κ * a)
      convert h1.add h2 using 1
      funext y; dsimp only [Φ, Pi.add_apply, id_eq]; ring
    exact hloc.hasDerivAt_eq_zero hd
  -- Step 4: Choose `m ≥ 1` so that `det(∇² D_m(a, b)) < 0`!
  have hha_pos : 0 < binaryEntropy a := by
    have h1 := mul_log2_inv_le_binaryEntropy ha0 ha1
    have h2 : 0 < log2 (1 / a) := by
      unfold log2; exact div_pos (Real.log_pos ((one_lt_div ha0).mpr ha1)) (Real.log_pos one_lt_two)
    nlinarith
  have hhb_pos : 0 < binaryEntropy b := by
    have h1 := mul_log2_inv_le_binaryEntropy hb0 hb1
    have h2 : 0 < log2 (1 / b) := by
      unfold log2; exact div_pos (Real.log_pos ((one_lt_div hb0).mpr hb1)) (Real.log_pos one_lt_two)
    nlinarith
  have hsum_neg : binaryEntropyDeriv a + κ * binaryEntropyDeriv b < 0 := by
    have h1 : binaryEntropyDeriv a = -(κ * binaryEntropy b / b) := by
      field_simp [hb0.ne']; linarith
    have h2 : κ * binaryEntropyDeriv b = -(binaryEntropy a / a) := by
      field_simp [ha0.ne']; linarith
    rw [h1, h2]
    have hp1 : 0 < κ * binaryEntropy b / b := by positivity
    have hp2 : 0 < binaryEntropy a / a := by positivity
    linarith
  set L : ℝ := (binaryEntropyDeriv a + κ * binaryEntropyDeriv b) ^ 2
  have hL_pos : 0 < L := sq_pos_of_neg hsum_neg
  have hbase_pos : 0 < 1 - a * (1 - b) := by nlinarith
  have hbase_lt1 : 1 - a * (1 - b) < 1 := by nlinarith
  have htend : Filter.Tendsto (fun m : ℕ => κ * a * b * binaryEntropyDeriv2 a * binaryEntropyDeriv2 b *
      (1 - a * (1 - b)) ^ m) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_pos.le hbase_lt1)
  have hev := htend.eventually (Iio_mem_nhds hL_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  let m : ℕ := max M₀ 1
  have hm_ge : M₀ ≤ m := le_max_left _ _
  have hdet_ineq : κ * a * b * binaryEntropyDeriv2 a * binaryEntropyDeriv2 b * (1 - a * (1 - b)) ^ m < L := hM₀ m hm_ge
  -- Step 5: Pick explicit positive-curvature direction `v = (H12, -H11)` and small `τ > 0`!
  set H11 : ℝ := (1 - a) ^ m * b * binaryEntropyDeriv2 a * (1 - a * (1 - b)) ^ m
  set H12 : ℝ := (1 - a) ^ m * b ^ m * (binaryEntropyDeriv a + κ * binaryEntropyDeriv b)
  set H22 : ℝ := κ * (1 - a) ^ m * a * b ^ (2 * m) * binaryEntropyDeriv2 b
  have hH11_neg : H11 < 0 := by
    have hd2 := binaryEntropyDeriv2_neg ha0 ha1
    have hp1 : 0 < (1 - a) ^ m * b := mul_pos (pow_pos (sub_pos.mpr ha1) m) hb0
    have hp2 : 0 < (1 - a * (1 - b)) ^ m := pow_pos hbase_pos m
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp1 hd2) hp2
  have hdet_neg : H11 * H22 - H12 ^ 2 < 0 := by
    have hfac : H11 * H22 - H12 ^ 2 =
        ((1 - a) ^ m) ^ 2 * b ^ (2 * m) *
          (κ * a * b * binaryEntropyDeriv2 a * binaryEntropyDeriv2 b * (1 - a * (1 - b)) ^ m - L) := by
      dsimp only [H11, H12, H22, L]; rw [pow_mul']; ring
    rw [hfac]
    have hpos : 0 < ((1 - a) ^ m) ^ 2 * b ^ (2 * m) := by
      exact mul_pos (sq_pos_of_pos (pow_pos (sub_pos.mpr ha1) m)) (pow_pos hb0 _)
    nlinarith
  set v₁ : ℝ := H12
  set v₂ : ℝ := -H11
  have hcurv_pos : 0 < H11 * v₁ ^ 2 + 2 * H12 * v₁ * v₂ + H22 * v₂ ^ 2 := by
    have hid : H11 * v₁ ^ 2 + 2 * H12 * v₁ * v₂ + H22 * v₂ ^ 2 = H11 * (H11 * H22 - H12 ^ 2) := by
      dsimp only [v₁, v₂]; ring
    rw [hid]; exact mul_pos_of_neg_of_neg hH11_neg hdet_neg
  -- By `rare_state_stationarity_and_hessian`, `φ(0) = 0`, `φ'(0) = 0`, `φ''(0) > 0`, so `φ(τ) > 0` for small `τ > 0`!
  obtain ⟨hφ0, hφ'0, hφ''0⟩ := rare_state_stationarity_and_hessian m κ a b v₁ v₂ ha0 ha1 hb0 hb1 hstat1 hstat2
  set φ : ℝ → ℝ := fun τ => DmFormula m κ a b (a + τ * v₁) (b + τ * v₂)
  -- Since `HasDerivAt (deriv φ) c 0` with `c > 0` and `deriv φ 0 = 0`, `deriv φ τ > 0` for all small `τ > 0`!
  have hderiv0 : deriv φ 0 = 0 := hφ'0.deriv
  have hslope := hφ''0.tendsto_slope_zero_right
  have hpos_ev := hslope.eventually (Ioi_mem_nhds (show (0 : ℝ) < (1 - a) ^ m * b * binaryEntropyDeriv2 a * (1 - a * (1 - b)) ^ m * v₁ ^ 2 +
      2 * ((1 - a) ^ m * b ^ m * (binaryEntropyDeriv a + κ * binaryEntropyDeriv b)) * v₁ * v₂ +
      κ * (1 - a) ^ m * a * b ^ (2 * m) * binaryEntropyDeriv2 b * v₂ ^ 2 from hcurv_pos))
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hpos_ev
  obtain ⟨r₁, hr₁, hr₁_spec⟩ := hpos_ev
  -- Also ensure `a + τ v₁ ∈ (0, 1)` and `b + τ v₂ ∈ (0, 1)` and `φ` is differentiable on `[0, r₂]`:
  let r₂ : ℝ := min r₁ (min (min a (1 - a)) (min b (1 - b)) / (2 * (|v₁| + |v₂| + 1)))
  have hr₂ : 0 < r₂ := lt_min hr₁ (div_pos (lt_min (lt_min ha0 (sub_pos.mpr ha1)) (lt_min hb0 (sub_pos.mpr hb1))) (by positivity))
  let τ : ℝ := r₂ / 2
  have hτ_pos : 0 < τ := by positivity
  -- Prove `0 < φ τ` via `strictMonoOn_of_deriv_pos` on `[0, τ]`!
  have hφ_pos : 0 < φ τ := by
    have hcont : ContinuousOn φ (Set.Icc 0 τ) := by
      apply Continuous.continuousOn
      have hlin1 : Continuous (fun t : ℝ => a + t * v₁) := continuous_const.add (continuous_id.mul continuous_const)
      have hlin2 : Continuous (fun t : ℝ => b + t * v₂) := continuous_const.add (continuous_id.mul continuous_const)
      have hlin3 : Continuous (fun t : ℝ => b + b ^ m * (t * v₂)) :=
        continuous_const.add (continuous_const.mul (continuous_id.mul continuous_const))
      have hc1 : Continuous (fun t : ℝ => (1 - a) ^ m * b ^ m * ((b + t * v₂) * binaryEntropy (a + t * v₁) - b * binaryEntropy a)) :=
        continuous_const.mul ((hlin2.mul (continuous_binaryEntropy.comp hlin1)).sub continuous_const)
      have hc2 : Continuous (fun t : ℝ => ∑ j ∈ Finset.Icc 1 m, (Nat.choose m j : ℝ) * (1 - b) ^ j * (b * (1 - a)) ^ (m - j) * b *
          (binaryEntropy (a + (1 - a) ^ j * (t * v₁)) - binaryEntropy a)) := by
        induction Finset.Icc 1 m using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert j s hj ih =>
          have hterm : Continuous (fun t : ℝ => (Nat.choose m j : ℝ) * (1 - b) ^ j * (b * (1 - a)) ^ (m - j) * b *
              (binaryEntropy (a + (1 - a) ^ j * (t * v₁)) - binaryEntropy a)) :=
            continuous_const.mul ((continuous_binaryEntropy.comp (continuous_const.add (continuous_const.mul
              (continuous_id.mul continuous_const)))).sub continuous_const)
          have hsum : (fun t : ℝ => ∑ i ∈ insert j s, (Nat.choose m i : ℝ) * (1 - b) ^ i * (b * (1 - a)) ^ (m - i) * b *
              (binaryEntropy (a + (1 - a) ^ i * (t * v₁)) - binaryEntropy a)) =
              fun t => (Nat.choose m j : ℝ) * (1 - b) ^ j * (b * (1 - a)) ^ (m - j) * b *
                (binaryEntropy (a + (1 - a) ^ j * (t * v₁)) - binaryEntropy a) +
                ∑ i ∈ s, (Nat.choose m i : ℝ) * (1 - b) ^ i * (b * (1 - a)) ^ (m - i) * b *
                  (binaryEntropy (a + (1 - a) ^ i * (t * v₁)) - binaryEntropy a) :=
            funext fun t => Finset.sum_insert hj
          rw [hsum]; exact hterm.add ih
      have hc3 : Continuous (fun t : ℝ => κ * (1 - a) ^ m * ((a + t * v₁) * binaryEntropy (b + b ^ m * (t * v₂)) - a * binaryEntropy b)) :=
        continuous_const.mul ((hlin1.mul (continuous_binaryEntropy.comp hlin3)).sub continuous_const)
      have heq : φ = fun t : ℝ =>
          (1 - a) ^ m * b ^ m * ((b + t * v₂) * binaryEntropy (a + t * v₁) - b * binaryEntropy a) +
          (∑ j ∈ Finset.Icc 1 m, (Nat.choose m j : ℝ) * (1 - b) ^ j * (b * (1 - a)) ^ (m - j) * b *
            (binaryEntropy (a + (1 - a) ^ j * (t * v₁)) - binaryEntropy a)) +
          κ * (1 - a) ^ m * ((a + t * v₁) * binaryEntropy (b + b ^ m * (t * v₂)) - a * binaryEntropy b) := by
        funext t; dsimp only [φ, DmFormula]; ring_nf
      rw [heq]; exact (hc1.add hc2).add hc3
    have hstrict : StrictMonoOn φ (Set.Icc 0 τ) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 τ) hcont
      intro t ht
      rw [interior_Icc] at ht
      have hdist : t ∈ Metric.ball (0 : ℝ) r₁ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact lt_trans ht.2 (lt_of_lt_of_le (show τ < r₂ from half_lt_self hr₂) (min_le_left _ _))
      have hsp : 0 < t⁻¹ • (deriv φ (0 + t) - deriv φ 0) := hr₁_spec ⟨hdist, ht.1⟩
      rw [zero_add, hderiv0, sub_zero, smul_eq_mul] at hsp
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht.1)).mp hsp
    rw [← hφ0]
    exact hstrict ⟨le_rfl, hτ_pos.le⟩ ⟨hτ_pos.le, le_rfl⟩ hτ_pos
  -- Step 6: Apply Lemma 2 (`derived_channel_behavioral_achievable`) to `(a + τ v₁, b + τ v₂)`!
  have ha'_in : 0 ≤ a + τ * v₁ ∧ a + τ * v₁ ≤ 1 := by
    have h1 : |τ * v₁| < min a (1 - a) := by
      rw [abs_mul, abs_of_pos hτ_pos]
      have h2 : τ < min (min a (1 - a)) (min b (1 - b)) / (2 * (|v₁| + |v₂| + 1)) :=
        lt_of_lt_of_le (show τ < r₂ from half_lt_self hr₂) (min_le_right _ _)
      have h3 : τ * |v₁| ≤ τ * (|v₁| + |v₂| + 1) := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg v₂]) hτ_pos.le
      have h4 : τ * (|v₁| + |v₂| + 1) < min (min a (1 - a)) (min b (1 - b)) / 2 := by
        have := mul_lt_mul_of_pos_right h2 (by positivity : 0 < |v₁| + |v₂| + 1)
        have heq : min (min a (1 - a)) (min b (1 - b)) / (2 * (|v₁| + |v₂| + 1)) * (|v₁| + |v₂| + 1) =
            min (min a (1 - a)) (min b (1 - b)) / 2 := by field_simp [(by positivity : |v₁| + |v₂| + 1 ≠ 0)]
        linarith
      have h5 : min (min a (1 - a)) (min b (1 - b)) / 2 < min a (1 - a) := by
        have hpos : 0 < min a (1 - a) := lt_min ha0 (sub_pos.mpr ha1)
        linarith [min_le_left (min a (1 - a)) (min b (1 - b))]
      linarith
    rw [abs_lt] at h1; constructor <;> linarith [min_le_left a (1 - a), min_le_right a (1 - a)]
  have hb'_in : 0 ≤ b + τ * v₂ ∧ b + τ * v₂ ≤ 1 := by
    have h1 : |τ * v₂| < min b (1 - b) := by
      rw [abs_mul, abs_of_pos hτ_pos]
      have h2 : τ < min (min a (1 - a)) (min b (1 - b)) / (2 * (|v₁| + |v₂| + 1)) :=
        lt_of_lt_of_le (show τ < r₂ from half_lt_self hr₂) (min_le_right _ _)
      have h3 : τ * |v₂| ≤ τ * (|v₁| + |v₂| + 1) := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg v₁]) hτ_pos.le
      have h4 : τ * (|v₁| + |v₂| + 1) < min (min a (1 - a)) (min b (1 - b)) / 2 := by
        have := mul_lt_mul_of_pos_right h2 (by positivity : 0 < |v₁| + |v₂| + 1)
        have heq : min (min a (1 - a)) (min b (1 - b)) / (2 * (|v₁| + |v₂| + 1)) * (|v₁| + |v₂| + 1) =
            min (min a (1 - a)) (min b (1 - b)) / 2 := by field_simp [(by positivity : |v₁| + |v₂| + 1 ≠ 0)]
        linarith
      have h5 : min (min a (1 - a)) (min b (1 - b)) / 2 < min b (1 - b) := by
        have hpos : 0 < min b (1 - b) := lt_min hb0 (sub_pos.mpr hb1)
        linarith [min_le_right (min a (1 - a)) (min b (1 - b))]
      linarith
    rw [abs_lt] at h1; constructor <;> linarith [min_le_left b (1 - b), min_le_right b (1 - b)]
  let p₁ := rareStrategy1 m a (a + τ * v₁) ha0.le ha1.le ha'_in.1 ha'_in.2
  let p₂ := rareStrategy2 m b (b + τ * v₂) hb0.le hb1.le hb'_in.1 hb'_in.2
  refine ⟨(behavioralRate1 p₁ p₂, behavioralRate2 p₁ p₂),
    derived_channel_behavioral_achievable H (Nat.succ_pos m) p₁ p₂, ?_⟩
  have hDm := rare_state_Dm_eq_formula m κ a b (a + τ * v₁) (b + τ * v₂) ha0 ha1 hb0 hb1
    ha'_in.1 ha'_in.2 hb'_in.1 hb'_in.2
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  rw [hS_in_eq]
  dsimp only [Φ]
  have hprod_pos : 0 < ((m + 1 : ℕ) : ℝ) * ((behavioralRate1 p₁ p₂ + κ * behavioralRate2 p₁ p₂) -
      (b * binaryEntropy a + κ * a * binaryEntropy b)) := by
    rw [hDm]; exact hφ_pos
  have hdiff_pos : 0 < (behavioralRate1 p₁ p₂ + κ * behavioralRate2 p₁ p₂) -
      (b * binaryEntropy a + κ * a * binaryEntropy b) :=
    (mul_pos_iff_of_pos_left hm1_pos).mp hprod_pos
  linarith

end InfoTheory.PaperProofs.BinaryMultiplierTwcConverse
