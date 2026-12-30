import Mathlib

/-!
# Finite Product Probability and Bernstein-Chernoff Concentration

Provides elementary finite-product probability spaces `(ι → α)` with independent
coordinate distributions `μ : ι → α → ℝ`, exponential MGF factorization, upper and
lower Bernstein-Chernoff tail bounds for independent bounded random variables
`X_i ∈ [0, c]` with `∑_i E[X_i] ≤ 1`, and a conditioning (Fubini) lemma for splitting
coordinates into rival draws and target-message draws.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace InfoTheory.PaperProofs.WatermarkPacking

section FiniteProductProb

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Product probability mass of an assignment `ω : ι → α`. -/
def prodProb (μ : ι → α → ℝ) (ω : ι → α) : ℝ :=
  ∏ i : ι, μ i (ω i)

lemma prodProb_nonneg {μ : ι → α → ℝ} (hμ : ∀ i a, 0 ≤ μ i a) (ω : ι → α) :
    0 ≤ prodProb μ ω :=
  Finset.prod_nonneg fun i _ => hμ i (ω i)

lemma prodProb_sum_one {μ : ι → α → ℝ} (hsum : ∀ i, ∑ a : α, μ i a = 1) :
    ∑ ω : ι → α, prodProb μ ω = 1 := by
  unfold prodProb
  rw [← Fintype.prod_sum]
  simp [hsum]

/-- Expectation of `f : (ι → α) → ℝ` under the product law `prodProb μ`. -/
def prodExpect (μ : ι → α → ℝ) (f : (ι → α) → ℝ) : ℝ :=
  ∑ ω : ι → α, prodProb μ ω * f ω

/-- Product of independent coordinate functions factors under `prodExpect`. -/
lemma prodExpect_prod (μ : ι → α → ℝ) (g : ι → α → ℝ) :
    prodExpect μ (fun ω => ∏ i : ι, g i (ω i)) =
      ∏ i : ι, ∑ a : α, μ i a * g i a := by
  unfold prodExpect prodProb
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => μ i a * g i a)).symm

/-- Probability of an event `E : (ι → α) → Prop` under `prodProb μ`. -/
noncomputable def prodProbEvent (μ : ι → α → ℝ) (E : (ι → α) → Prop) : ℝ :=
  letI := Classical.decPred E
  ∑ ω : ι → α, if E ω then prodProb μ ω else 0

lemma prodProbEvent_nonneg {μ : ι → α → ℝ} (hμ : ∀ i a, 0 ≤ μ i a)
    (E : (ι → α) → Prop) :
    0 ≤ prodProbEvent μ E := by
  classical
  unfold prodProbEvent
  exact Finset.sum_nonneg fun ω _ => by split_ifs; exact prodProb_nonneg hμ ω; exact le_rfl

lemma prodProbEvent_mono {μ : ι → α → ℝ} (hμ : ∀ i a, 0 ≤ μ i a)
    {E₁ E₂ : (ι → α) → Prop}
    (himp : ∀ ω, E₁ ω → E₂ ω) :
    prodProbEvent μ E₁ ≤ prodProbEvent μ E₂ := by
  classical
  unfold prodProbEvent
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h1 : E₁ ω
  · simp [h1, himp ω h1]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact prodProb_nonneg hμ ω
    · exact le_rfl

lemma prodProbEvent_union_le {μ : ι → α → ℝ} (hμ : ∀ i a, 0 ≤ μ i a)
    (E₁ E₂ : (ι → α) → Prop) :
    prodProbEvent μ (fun ω => E₁ ω ∨ E₂ ω) ≤ prodProbEvent μ E₁ + prodProbEvent μ E₂ := by
  classical
  unfold prodProbEvent
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hp := prodProb_nonneg hμ ω
  by_cases h1 : E₁ ω <;> by_cases h2 : E₂ ω <;> simp [h1, h2] <;> linarith

/-- Markov's inequality on a finite product space. -/
lemma prodProbEvent_markov {μ : ι → α → ℝ} (hμ : ∀ i a, 0 ≤ μ i a)
    {f : (ι → α) → ℝ} (hf : ∀ ω, 0 ≤ f ω) {a : ℝ} (ha : 0 < a)
    (E : (ι → α) → Prop) (hE : ∀ ω, E ω → a ≤ f ω) :
    prodProbEvent μ E ≤ prodExpect μ f / a := by
  classical
  rw [le_div_iff₀ ha]
  unfold prodProbEvent prodExpect
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : E ω
  · simp only [h, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (hE ω h) (prodProb_nonneg hμ ω)
  · simp only [h, ↓reduceIte, zero_mul]
    exact mul_nonneg (prodProb_nonneg hμ ω) (hf ω)

/-- Splitting coordinates by a decidable predicate `P : ι → Prop` factors `prodProb`. -/
lemma prodProbEvent_split (P : ι → Prop) [DecidablePred P]
    {μ : ι → α → ℝ} (hμ : ∀ i a, 0 ≤ μ i a) (hsum : ∀ i, ∑ a : α, μ i a = 1)
    (E : (ι → α) → Prop) {δ : ℝ}
    (hcond : ∀ ω₁ : {i // P i} → α,
      prodProbEvent (fun i : {i // ¬ P i} => μ i.1)
        (fun ω₂ => E (fun i => if h : P i then ω₁ ⟨i, h⟩ else ω₂ ⟨i, h⟩)) ≤ δ) :
    prodProbEvent μ E ≤ δ := by
  classical
  let e : (ι → α) ≃ ({i // P i} → α) × ({i // ¬ P i} → α) :=
    Equiv.piEquivPiSubtypeProd P (fun _ => α)
  have he_inv : ∀ (p : ({i // P i} → α) × ({i // ¬ P i} → α)) (i : ι),
      e.symm p i = if h : P i then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩ := by
    intro p i
    exact Equiv.piEquivPiSubtypeProd_symm_apply P (fun _ => α) p i
  -- Direct rewrite via Fintype.sum_equiv
  have hrew : prodProbEvent μ E =
      ∑ ω₁ : {i // P i} → α, prodProb (fun i : {i // P i} => μ i.1) ω₁ *
        prodProbEvent (fun i : {i // ¬ P i} => μ i.1)
          (fun ω₂ => E (fun i => if h : P i then ω₁ ⟨i, h⟩ else ω₂ ⟨i, h⟩)) := by
    unfold prodProbEvent
    rw [Fintype.sum_equiv e _ (fun p => if E (e.symm p) then prodProb μ (e.symm p) else 0)
      (fun ω => by simp)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    have hEq : e.symm (ω₁, ω₂) = (fun i => if h : P i then ω₁ ⟨i, h⟩ else ω₂ ⟨i, h⟩) := by
      ext i; exact he_inv (ω₁, ω₂) i
    have hprod : prodProb μ (e.symm (ω₁, ω₂)) =
        prodProb (fun i : {i // P i} => μ i.1) ω₁ *
        prodProb (fun i : {i // ¬ P i} => μ i.1) ω₂ := by
      unfold prodProb
      rw [← Fintype.prod_subtype_mul_prod_subtype P (fun i => μ i (e.symm (ω₁, ω₂) i))]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [hEq]; simp [i.2]
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [hEq]; simp [i.2]
    rw [hEq] at hprod ⊢
    by_cases hE : E (fun i => if h : P i then ω₁ ⟨i, h⟩ else ω₂ ⟨i, h⟩)
    · simp [hE, hprod]
    · simp [hE]
  rw [hrew]
  calc ∑ ω₁ : {i // P i} → α, prodProb (fun i : {i // P i} => μ i.1) ω₁ *
          prodProbEvent (fun i : {i // ¬ P i} => μ i.1)
            (fun ω₂ => E (fun i => if h : P i then ω₁ ⟨i, h⟩ else ω₂ ⟨i, h⟩))
      ≤ ∑ ω₁ : {i // P i} → α, prodProb (fun i : {i // P i} => μ i.1) ω₁ * δ :=
        Finset.sum_le_sum fun ω₁ _ =>
          mul_le_mul_of_nonneg_left (hcond ω₁) (prodProb_nonneg (fun i => hμ i.1) ω₁)
    _ = (∑ ω₁ : {i // P i} → α, prodProb (fun i : {i // P i} => μ i.1) ω₁) * δ := by
        rw [← Finset.sum_mul]
    _ = δ := by rw [prodProb_sum_one (μ := fun i : {i // P i} => μ i.1) (fun i => hsum i.1), one_mul]

end FiniteProductProb

section ExponentialBounds

lemma exp_mul_le_linear {u y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp (u * y) ≤ 1 + (Real.exp u - 1) * y := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ u)
    (sub_nonneg.mpr hy1) hy0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [mul_comm u y]
  linarith

lemma exp_sub_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    Real.exp t - 1 - t ≤ (2 / 3 : ℝ) * t ^ 2 := by
  have habs : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; linarith
  have hb := Real.exp_bound habs (by norm_num : 0 < 3)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
    Nat.succ_eq_add_one, abs_of_nonneg ht0] at hb
  have hle := (abs_sub_le_iff.mp hb).1
  have hfac : (3 : ℕ).factorial = 6 := by decide
  rw [hfac] at hle
  norm_num at hle
  nlinarith

lemma exp_neg_sub_one_add_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    Real.exp (-t) - 1 + t ≤ (2 / 3 : ℝ) * t ^ 2 := by
  have habs : |-t| ≤ 1 := by rw [abs_neg, abs_of_nonneg ht0]; linarith
  have hb := Real.exp_bound habs (by norm_num : 0 < 3)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
    Nat.succ_eq_add_one, abs_neg, abs_of_nonneg ht0] at hb
  have hle := (abs_sub_le_iff.mp hb).1
  have hfac : (3 : ℕ).factorial = 6 := by decide
  rw [hfac] at hle
  norm_num at hle
  nlinarith

end ExponentialBounds

section Bernstein

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

private lemma prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self _ _)) (hfg a (Finset.mem_insert_self _ _)))

/-- Upper-tail Bernstein-Chernoff inequality for independent random variables
`X_i ∈ [0, c]` with `∑_i E[X_i] ≤ 1` and `0 < η < 1/4`. -/
theorem bernstein_upper {μ : ι → α → ℝ} (hμ : ∀ i a, 0 ≤ μ i a) (hsum : ∀ i, ∑ a : α, μ i a = 1)
    {X : ι → α → ℝ} {c η : ℝ} (hc : 0 < c) (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (hX : ∀ i a, 0 ≤ X i a ∧ X i a ≤ c)
    (hmean : ∑ i : ι, ∑ a : α, μ i a * X i a ≤ 1) :
    prodProbEvent μ (fun ω =>
      η < ∑ i : ι, (X i (ω i) - ∑ a : α, μ i a * X i a)) ≤
      Real.exp (-(η ^ 2 / (3 * c))) := by
  let m : ι → ℝ := fun i => ∑ a : α, μ i a * X i a
  let lam : ℝ := η / c
  have hlam : 0 < lam := div_pos hη0 hc
  have hmarkov : prodProbEvent μ (fun ω => η < ∑ i : ι, (X i (ω i) - m i)) ≤
      prodExpect μ (fun ω => Real.exp (lam * ∑ i : ι, (X i (ω i) - m i))) /
        Real.exp (lam * η) := by
    refine prodProbEvent_markov hμ (fun _ => le_of_lt (Real.exp_pos _)) (Real.exp_pos _) _ ?_
    intro ω hω
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) (le_of_lt hlam))
  -- Factor the MGF
  have hmgf : prodExpect μ (fun ω => Real.exp (lam * ∑ i : ι, (X i (ω i) - m i))) =
      ∏ i : ι, ∑ a : α, μ i a * Real.exp (lam * (X i a - m i)) := by
    have hfun : (fun ω : ι → α => Real.exp (lam * ∑ i : ι, (X i (ω i) - m i))) =
        (fun ω => ∏ i : ι, Real.exp (lam * (X i (ω i) - m i))) := by
      ext ω
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hfun]
    exact prodExpect_prod μ (fun i a => Real.exp (lam * (X i a - m i)))
  -- Bound each factor
  have hfactor : ∀ i : ι,
      ∑ a : α, μ i a * Real.exp (lam * (X i a - m i)) ≤
        Real.exp ((Real.exp η - 1 - η) * (m i / c)) := by
    intro i
    have hinner : ∑ a : α, μ i a * Real.exp (lam * X i a) ≤
        1 + (Real.exp η - 1) * (m i / c) := by
      calc ∑ a : α, μ i a * Real.exp (lam * X i a)
          = ∑ a : α, μ i a * Real.exp (η * (X i a / c)) := by
            congr 1; ext a; congr 1; simp [lam]; ring
        _ ≤ ∑ a : α, μ i a * (1 + (Real.exp η - 1) * (X i a / c)) := by
            refine Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left ?_ (hμ i a)
            exact exp_mul_le_linear (div_nonneg (hX i a).1 (le_of_lt hc))
              ((div_le_one hc).mpr (hX i a).2)
        _ = (∑ a : α, μ i a) + (Real.exp η - 1) * ((∑ a : α, μ i a * X i a) / c) := by
            have hpt : ∀ a : α, μ i a * (1 + (Real.exp η - 1) * (X i a / c)) =
                μ i a + ((Real.exp η - 1) / c) * (μ i a * X i a) := fun a => by ring
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
        _ = 1 + (Real.exp η - 1) * (m i / c) := by rw [hsum i]
    have hexp1 : 1 + (Real.exp η - 1) * (m i / c) ≤ Real.exp ((Real.exp η - 1) * (m i / c)) := by
      linarith [Real.add_one_le_exp ((Real.exp η - 1) * (m i / c))]
    calc ∑ a : α, μ i a * Real.exp (lam * (X i a - m i))
        = Real.exp (-(lam * m i)) * ∑ a : α, μ i a * Real.exp (lam * X i a) := by
          rw [Finset.mul_sum]
          congr 1; ext a
          rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
          ring
      _ ≤ Real.exp (-(lam * m i)) * Real.exp ((Real.exp η - 1) * (m i / c)) :=
          mul_le_mul_of_nonneg_left (le_trans hinner hexp1) (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((Real.exp η - 1 - η) * (m i / c)) := by
          rw [← Real.exp_add]
          congr 1; simp [lam]; ring
  calc prodProbEvent μ (fun ω => η < ∑ i : ι, (X i (ω i) - m i))
      ≤ (∏ i : ι, ∑ a : α, μ i a * Real.exp (lam * (X i a - m i))) / Real.exp (lam * η) := by
        rw [← hmgf]; exact hmarkov
    _ ≤ (∏ i : ι, Real.exp ((Real.exp η - 1 - η) * (m i / c))) / Real.exp (lam * η) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
        exact prod_le_prod_real Finset.univ _ _
          (fun i _ => Finset.sum_nonneg fun a _ =>
            mul_nonneg (hμ i a) (le_of_lt (Real.exp_pos _)))
          (fun i _ => hfactor i)
    _ = Real.exp ((Real.exp η - 1 - η) * ((∑ i : ι, m i) / c) - lam * η) := by
        rw [← Real.exp_sum, ← Finset.mul_sum, ← Finset.sum_div, ← Real.exp_sub]
    _ ≤ Real.exp (-(η ^ 2 / (3 * c))) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : Real.exp η - 1 - η ≤ (2 / 3 : ℝ) * η ^ 2 :=
          exp_sub_one_sub_le (le_of_lt hη0) (le_of_lt hη1)
        have h2 : 0 ≤ Real.exp η - 1 - η := by linarith [Real.add_one_le_exp η]
        have h3 : (∑ i : ι, m i) / c ≤ 1 / c := div_le_div_of_nonneg_right hmean (le_of_lt hc)
        have h4 : 0 ≤ (∑ i : ι, m i) / c :=
          div_nonneg (Finset.sum_nonneg fun i _ =>
            Finset.sum_nonneg fun a _ => mul_nonneg (hμ i a) (hX i a).1) (le_of_lt hc)
        have h5 : (Real.exp η - 1 - η) * ((∑ i : ι, m i) / c) ≤
            ((2 / 3 : ℝ) * η ^ 2) * (1 / c) :=
          mul_le_mul h1 h3 h4 (by positivity)
        have h6 : ((2 / 3 : ℝ) * η ^ 2) * (1 / c) - lam * η = -(η ^ 2 / (3 * c)) := by
          simp only [lam]; field_simp; ring
        linarith

/-- Lower-tail Bernstein-Chernoff inequality for independent random variables
`X_i ∈ [0, c]` with `∑_i E[X_i] ≤ 1` and `0 < η < 1/4`. -/
theorem bernstein_lower {μ : ι → α → ℝ} (hμ : ∀ i a, 0 ≤ μ i a) (hsum : ∀ i, ∑ a : α, μ i a = 1)
    {X : ι → α → ℝ} {c η : ℝ} (hc : 0 < c) (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (hX : ∀ i a, 0 ≤ X i a ∧ X i a ≤ c)
    (hmean : ∑ i : ι, ∑ a : α, μ i a * X i a ≤ 1) :
    prodProbEvent μ (fun ω =>
      ∑ i : ι, (X i (ω i) - ∑ a : α, μ i a * X i a) < -η) ≤
      Real.exp (-(η ^ 2 / (3 * c))) := by
  let m : ι → ℝ := fun i => ∑ a : α, μ i a * X i a
  let lam : ℝ := η / c
  have hlam : 0 < lam := div_pos hη0 hc
  have hmarkov : prodProbEvent μ (fun ω => ∑ i : ι, (X i (ω i) - m i) < -η) ≤
      prodExpect μ (fun ω => Real.exp (lam * ∑ i : ι, (m i - X i (ω i)))) /
        Real.exp (lam * η) := by
    refine prodProbEvent_markov hμ (fun _ => le_of_lt (Real.exp_pos _)) (Real.exp_pos _) _ ?_
    intro ω hω
    have hneg : η < ∑ i : ι, (m i - X i (ω i)) := by
      have : ∑ i : ι, (m i - X i (ω i)) = -(∑ i : ι, (X i (ω i) - m i)) := by
        rw [← Finset.sum_neg_distrib]; congr 1; ext i; ring
      linarith
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hneg) (le_of_lt hlam))
  have hmgf : prodExpect μ (fun ω => Real.exp (lam * ∑ i : ι, (m i - X i (ω i)))) =
      ∏ i : ι, ∑ a : α, μ i a * Real.exp (lam * (m i - X i a)) := by
    have hfun : (fun ω : ι → α => Real.exp (lam * ∑ i : ι, (m i - X i (ω i)))) =
        (fun ω => ∏ i : ι, Real.exp (lam * (m i - X i (ω i)))) := by
      ext ω
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hfun]
    exact prodExpect_prod μ (fun i a => Real.exp (lam * (m i - X i a)))
  have hfactor : ∀ i : ι,
      ∑ a : α, μ i a * Real.exp (lam * (m i - X i a)) ≤
        Real.exp ((Real.exp (-η) - 1 + η) * (m i / c)) := by
    intro i
    have hinner : ∑ a : α, μ i a * Real.exp (-(lam * X i a)) ≤
        1 + (Real.exp (-η) - 1) * (m i / c) := by
      calc ∑ a : α, μ i a * Real.exp (-(lam * X i a))
          = ∑ a : α, μ i a * Real.exp ((-η) * (X i a / c)) := by
            congr 1; ext a; congr 1; simp [lam]; ring
        _ ≤ ∑ a : α, μ i a * (1 + (Real.exp (-η) - 1) * (X i a / c)) := by
            refine Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left ?_ (hμ i a)
            exact exp_mul_le_linear (div_nonneg (hX i a).1 (le_of_lt hc))
              ((div_le_one hc).mpr (hX i a).2)
        _ = (∑ a : α, μ i a) + (Real.exp (-η) - 1) * ((∑ a : α, μ i a * X i a) / c) := by
            have hpt : ∀ a : α, μ i a * (1 + (Real.exp (-η) - 1) * (X i a / c)) =
                μ i a + ((Real.exp (-η) - 1) / c) * (μ i a * X i a) := fun a => by ring
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
        _ = 1 + (Real.exp (-η) - 1) * (m i / c) := by rw [hsum i]
    have hexp1 : 1 + (Real.exp (-η) - 1) * (m i / c) ≤
        Real.exp ((Real.exp (-η) - 1) * (m i / c)) := by
      linarith [Real.add_one_le_exp ((Real.exp (-η) - 1) * (m i / c))]
    calc ∑ a : α, μ i a * Real.exp (lam * (m i - X i a))
        = Real.exp (lam * m i) * ∑ a : α, μ i a * Real.exp (-(lam * X i a)) := by
          rw [Finset.mul_sum]
          congr 1; ext a
          rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
          ring
      _ ≤ Real.exp (lam * m i) * Real.exp ((Real.exp (-η) - 1) * (m i / c)) :=
          mul_le_mul_of_nonneg_left (le_trans hinner hexp1) (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((Real.exp (-η) - 1 + η) * (m i / c)) := by
          rw [← Real.exp_add]
          congr 1; simp [lam]; ring
  calc prodProbEvent μ (fun ω => ∑ i : ι, (X i (ω i) - m i) < -η)
      ≤ (∏ i : ι, ∑ a : α, μ i a * Real.exp (lam * (m i - X i a))) / Real.exp (lam * η) := by
        rw [← hmgf]; exact hmarkov
    _ ≤ (∏ i : ι, Real.exp ((Real.exp (-η) - 1 + η) * (m i / c))) / Real.exp (lam * η) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
        exact prod_le_prod_real Finset.univ _ _
          (fun i _ => Finset.sum_nonneg fun a _ =>
            mul_nonneg (hμ i a) (le_of_lt (Real.exp_pos _)))
          (fun i _ => hfactor i)
    _ = Real.exp ((Real.exp (-η) - 1 + η) * ((∑ i : ι, m i) / c) - lam * η) := by
        rw [← Real.exp_sum, ← Finset.mul_sum, ← Finset.sum_div, ← Real.exp_sub]
    _ ≤ Real.exp (-(η ^ 2 / (3 * c))) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : Real.exp (-η) - 1 + η ≤ (2 / 3 : ℝ) * η ^ 2 :=
          exp_neg_sub_one_add_le (le_of_lt hη0) (le_of_lt hη1)
        have h2 : 0 ≤ Real.exp (-η) - 1 + η := by linarith [Real.add_one_le_exp (-η)]
        have h3 : (∑ i : ι, m i) / c ≤ 1 / c := div_le_div_of_nonneg_right hmean (le_of_lt hc)
        have h4 : 0 ≤ (∑ i : ι, m i) / c :=
          div_nonneg (Finset.sum_nonneg fun i _ =>
            Finset.sum_nonneg fun a _ => mul_nonneg (hμ i a) (hX i a).1) (le_of_lt hc)
        have h5 : (Real.exp (-η) - 1 + η) * ((∑ i : ι, m i) / c) ≤
            ((2 / 3 : ℝ) * η ^ 2) * (1 / c) :=
          mul_le_mul h1 h3 h4 (by positivity)
        have h6 : ((2 / 3 : ℝ) * η ^ 2) * (1 / c) - lam * η = -(η ^ 2 / (3 * c)) := by
          simp only [lam]; field_simp; ring
        linarith

/-- Combined conditioning + lower-tail Bernstein-Chernoff bound on a split product space. -/
theorem prodProbEvent_split_bernstein_lower (P : ι → Prop) [DecidablePred P]
    {μ : ι → α → ℝ} (hμ : ∀ i a, 0 ≤ μ i a) (hsum : ∀ i, ∑ a : α, μ i a = 1)
    (E : (ι → α) → Prop) {c η : ℝ} (hc : 0 < c) (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (hcond : ∀ ω₁ : {i // P i} → α,
      ∃ X : {i // ¬ P i} → α → ℝ,
        (∀ i a, 0 ≤ X i a ∧ X i a ≤ c) ∧
        (∑ i, ∑ a, μ i.1 a * X i a ≤ 1) ∧
        (∀ ω₂ : {i // ¬ P i} → α, E (fun i => if h : P i then ω₁ ⟨i, h⟩ else ω₂ ⟨i, h⟩) →
          ∑ i, (X i (ω₂ i) - ∑ a, μ i.1 a * X i a) < -η)) :
    prodProbEvent μ E ≤ Real.exp (-(η ^ 2 / (3 * c))) := by
  refine prodProbEvent_split P hμ hsum E fun ω₁ => ?_
  obtain ⟨X, hX, hmean, himp⟩ := hcond ω₁
  let μ₂ : {i // ¬ P i} → α → ℝ := fun i => μ i.1
  have hμ₂ : ∀ (i : {i // ¬ P i}) (a : α), 0 ≤ μ₂ i a := fun i a => hμ i.1 a
  have hsum₂ : ∀ (i : {i // ¬ P i}), ∑ a : α, μ₂ i a = 1 := fun i => hsum i.1
  have h1 := prodProbEvent_mono (μ := μ₂) hμ₂ himp
  have h2 := bernstein_lower (μ := μ₂) (X := X) hμ₂ hsum₂ hc hη0 hη1 hX hmean
  exact le_trans h1 h2

/-- Combined conditioning + upper-tail Bernstein-Chernoff bound on a split product space. -/
theorem prodProbEvent_split_bernstein_upper (P : ι → Prop) [DecidablePred P]
    {μ : ι → α → ℝ} (hμ : ∀ i a, 0 ≤ μ i a) (hsum : ∀ i, ∑ a : α, μ i a = 1)
    (E : (ι → α) → Prop) {c η : ℝ} (hc : 0 < c) (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (hcond : ∀ ω₁ : {i // P i} → α,
      ∃ X : {i // ¬ P i} → α → ℝ,
        (∀ i a, 0 ≤ X i a ∧ X i a ≤ c) ∧
        (∑ i, ∑ a, μ i.1 a * X i a ≤ 1) ∧
        (∀ ω₂ : {i // ¬ P i} → α, E (fun i => if h : P i then ω₁ ⟨i, h⟩ else ω₂ ⟨i, h⟩) →
          η < ∑ i, (X i (ω₂ i) - ∑ a, μ i.1 a * X i a))) :
    prodProbEvent μ E ≤ Real.exp (-(η ^ 2 / (3 * c))) := by
  refine prodProbEvent_split P hμ hsum E fun ω₁ => ?_
  obtain ⟨X, hX, hmean, himp⟩ := hcond ω₁
  let μ₂ : {i // ¬ P i} → α → ℝ := fun i => μ i.1
  have hμ₂ : ∀ (i : {i // ¬ P i}) (a : α), 0 ≤ μ₂ i a := fun i a => hμ i.1 a
  have hsum₂ : ∀ (i : {i // ¬ P i}), ∑ a : α, μ₂ i a = 1 := fun i => hsum i.1
  have h1 := prodProbEvent_mono (μ := μ₂) hμ₂ himp
  have h2 := bernstein_upper (μ := μ₂) (X := X) hμ₂ hsum₂ hc hη0 hη1 hX hmean
  exact le_trans h1 h2

end Bernstein

section CountableBernstein

open MeasureTheory ProbabilityTheory

private lemma factorial_add_two_ge (k : ℕ) : 2 * 3 ^ k ≤ (k + 2).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : (k + 1 + 2).factorial = (k + 3) * (k + 2).factorial := by
      have : k + 1 + 2 = (k + 2) + 1 := by omega
      rw [this, Nat.factorial_succ]
    rw [hstep, pow_succ]
    nlinarith

/-- Single-variable Bernstein MGF upper bound: for `|x| ≤ M` and `0 < λ < 3 / M`,
`exp(λ x) ≤ 1 + λ x + (λ² x²) / (2 (1 - λ M / 3))`. -/
private lemma exp_le_bernstein_quad {x M lam : ℝ} (hM : 0 < M) (hx : |x| ≤ M)
    (hlam0 : 0 < lam) (hlamM : lam * M < 3) :
    Real.exp (lam * x) ≤ 1 + lam * x + (lam ^ 2 * x ^ 2) / (2 * (1 - lam * M / 3)) := by
  have hsum_exp : HasSum (fun n : ℕ => (lam * x) ^ n / (n.factorial : ℝ)) (Real.exp (lam * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [NormedSpace.expSeries_div_hasSum_exp] using
      NormedSpace.expSeries_div_hasSum_exp (𝕂 := ℝ) (lam * x)
  have htail : HasSum (fun k : ℕ => (lam * x) ^ (k + 2) / ((k + 2).factorial : ℝ))
      (Real.exp (lam * x) - (1 + lam * x)) := by
    have h2 := (hasSum_nat_add_iff' 2).mpr hsum_exp
    simpa [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
      pow_zero, pow_one, div_one, zero_add] using h2
  have hr0 : 0 ≤ lam * M / 3 := by positivity
  have hr1 : lam * M / 3 < 1 := by linarith
  have hgeom : HasSum (fun k : ℕ => ((lam * x) ^ 2 / 2) * (lam * M / 3) ^ k)
      (((lam * x) ^ 2 / 2) * (1 - lam * M / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  have hle_term : ∀ k : ℕ,
      (lam * x) ^ (k + 2) / ((k + 2).factorial : ℝ) ≤
        ((lam * x) ^ 2 / 2) * (lam * M / 3) ^ k := by
    intro k
    have hfac_pos : (0 : ℝ) < ((k + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac_ge : (2 : ℝ) * (3 : ℝ) ^ k ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast factorial_add_two_ge k
    have hpow_le : (lam * x) ^ (k + 2) ≤ (lam * x) ^ 2 * (lam * M) ^ k := by
      calc (lam * x) ^ (k + 2) ≤ |(lam * x) ^ (k + 2)| := le_abs_self _
        _ = |lam * x| ^ (k + 2) := abs_pow _ _
        _ = |lam * x| ^ 2 * |lam * x| ^ k := by rw [pow_add, mul_comm]
        _ = (lam * x) ^ 2 * |lam * x| ^ k := by rw [sq_abs]
        _ ≤ (lam * x) ^ 2 * (lam * M) ^ k := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
            rw [abs_mul, abs_of_pos hlam0]
            exact mul_le_mul_of_nonneg_left hx (le_of_lt hlam0)
    calc (lam * x) ^ (k + 2) / ((k + 2).factorial : ℝ)
        ≤ ((lam * x) ^ 2 * (lam * M) ^ k) / ((k + 2).factorial : ℝ) :=
          div_le_div_of_nonneg_right hpow_le (le_of_lt hfac_pos)
      _ ≤ ((lam * x) ^ 2 * (lam * M) ^ k) / ((2 : ℝ) * (3 : ℝ) ^ k) :=
          div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (pow_nonneg (by positivity) _))
            (by positivity) hfac_ge
      _ = ((lam * x) ^ 2 / 2) * (lam * M / 3) ^ k := by
          rw [div_pow]; ring
  have hsum_le : Real.exp (lam * x) - (1 + lam * x) ≤
      ((lam * x) ^ 2 / 2) * (1 - lam * M / 3)⁻¹ :=
    hasSum_le hle_term htail hgeom
  have hrhs : ((lam * x) ^ 2 / 2) * (1 - lam * M / 3)⁻¹ =
      (lam ^ 2 * x ^ 2) / (2 * (1 - lam * M / 3)) := by
    have h1m : 1 - lam * M / 3 ≠ 0 := by linarith
    field_simp [h1m]
  linarith

/-- **Lemma 2 (`lem:bernstein`, General Countable-Sum Bernstein Inequality):**
For any finite or countably infinite family of independent real random variables `{X_i}`
with `E[X_i] = 0`, `|X_i| ≤ M` a.s. (`M > 0`), `∑_i E[X_i²] ≤ v < ∞`, and `∑_i |X_i| < ∞` a.s.,
we have `Pr(∑_i X_i ≥ τ) ≤ exp(-τ² / (2 (v + M τ / 3)))` for every `τ > 0`. -/
theorem lemma2_bernstein_countable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ)
    {M v τ : ℝ} (hM : 0 < M) (hv0 : 0 ≤ v) (hτ : 0 < τ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M)
    (hvar_sum : Summable (fun i => ∫ ω, (X i ω) ^ 2 ∂μ))
    (hvar : ∑' i, ∫ ω, (X i ω) ^ 2 ∂μ ≤ v)
    (habs_sum : ∀ᵐ ω ∂μ, Summable (fun i => |X i ω|)) :
    μ.real {ω | τ ≤ ∑' i, X i ω} ≤ Real.exp (-(τ ^ 2 / (2 * (v + M * τ / 3)))) := by
  -- Helper: integrability of X i, (X i)^2, and exp(lam * X i) from a.e. boundedness
  have hX_int : ∀ i, Integrable (X i) μ := fun i =>
    Integrable.of_bound (hmeas i).aestronglyMeasurable M (by
      filter_upwards [hbound i] with ω hω; simpa [Real.norm_eq_abs] using hω)
  have hX2_int : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ := fun i =>
    Integrable.of_bound ((hmeas i).pow_const 2).aestronglyMeasurable (M ^ 2) (by
      filter_upwards [hbound i] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (X i ω), sq_abs (X i ω)])
  -- Degenerate case v = 0
  rcases eq_or_lt_of_le hv0 with rfl | hv_pos
  · have hXi_zero : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 := by
      intro i
      have hnn : ∀ j, 0 ≤ ∫ ω, (X j ω) ^ 2 ∂μ := fun j =>
        integral_nonneg fun ω => sq_nonneg (X j ω)
      have hle0 : ∫ ω, (X i ω) ^ 2 ∂μ ≤ 0 :=
        le_trans (hvar_sum.le_tsum i (fun j _ => hnn j)) hvar
      have heq0 : ∫ ω, (X i ω) ^ 2 ∂μ = 0 := le_antisymm hle0 (hnn i)
      have hae0 : (fun ω => (X i ω) ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X i ω)) (hX2_int i)).mp heq0
      filter_upwards [hae0] with ω hω
      exact sq_eq_zero_iff.mp hω
    have hall_zero : ∀ᵐ ω ∂μ, ∀ i, X i ω = 0 := ae_all_iff.mpr hXi_zero
    have hmeas_zero : μ {ω | τ ≤ ∑' i, X i ω} = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hall_zero)
      intro hall
      change τ ≤ ∑' i, X i ω at hω
      have h0 : ∑' i, X i ω = 0 := by simp [hall]
      rw [h0] at hω
      linarith
    simp [Measure.real, hmeas_zero, le_of_lt (Real.exp_pos _)]
  -- Main case v > 0
  let lam : ℝ := τ / (v + M * τ / 3)
  have hdenom_pos : 0 < v + M * τ / 3 := by positivity
  have hlam0 : 0 < lam := div_pos hτ hdenom_pos
  have hlamM : lam * M < 3 := by
    dsimp only [lam]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom_pos]
    linarith
  have h1m_pos : 0 < 1 - lam * M / 3 := by linarith
  -- Step 1: Single-variable MGF bound
  have hmgf_single : ∀ i,
      ∫ ω, Real.exp (lam * X i ω) ∂μ ≤
        Real.exp ((lam ^ 2 * ∫ ω, (X i ω) ^ 2 ∂μ) / (2 * (1 - lam * M / 3))) := by
    intro i
    have hexp_int : Integrable (fun ω => Real.exp (lam * X i ω)) μ :=
      Integrable.of_bound ((Real.measurable_exp.comp (measurable_const.mul (hmeas i))).aestronglyMeasurable)
        (Real.exp (lam * M)) (by
          filter_upwards [hbound i] with ω hω
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hω) (le_of_lt hlam0)))
    have hrhs_int : Integrable (fun ω =>
        1 + lam * X i ω + (lam ^ 2 * (X i ω) ^ 2) / (2 * (1 - lam * M / 3))) μ := by
      have h1 : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
      have h2 : Integrable (fun ω => lam * X i ω) μ := (hX_int i).const_mul lam
      have h3 : Integrable (fun ω => (lam ^ 2 / (2 * (1 - lam * M / 3))) * (X i ω) ^ 2) μ :=
        (hX2_int i).const_mul _
      have heq : (fun ω => 1 + lam * X i ω + (lam ^ 2 * (X i ω) ^ 2) / (2 * (1 - lam * M / 3))) =
          (fun ω => (1 + lam * X i ω) + (lam ^ 2 / (2 * (1 - lam * M / 3))) * (X i ω) ^ 2) := by
        ext ω; ring
      rw [heq]
      exact (h1.add h2).add h3
    have hint_le : ∫ ω, Real.exp (lam * X i ω) ∂μ ≤
        ∫ ω, (1 + lam * X i ω + (lam ^ 2 * (X i ω) ^ 2) / (2 * (1 - lam * M / 3))) ∂μ :=
      integral_mono_ae hexp_int hrhs_int (by
        filter_upwards [hbound i] with ω hω
        exact exp_le_bernstein_quad hM hω hlam0 hlamM)
    have hint_eval :
        ∫ ω, (1 + lam * X i ω + (lam ^ 2 * (X i ω) ^ 2) / (2 * (1 - lam * M / 3))) ∂μ =
        1 + (lam ^ 2 * ∫ ω, (X i ω) ^ 2 ∂μ) / (2 * (1 - lam * M / 3)) := by
      have heq : (fun ω => 1 + lam * X i ω + (lam ^ 2 * (X i ω) ^ 2) / (2 * (1 - lam * M / 3))) =
          (fun ω => (1 + lam * X i ω) + (lam ^ 2 / (2 * (1 - lam * M / 3))) * (X i ω) ^ 2) := by
        ext ω; ring
      have h12 : Integrable (fun ω => 1 + lam * X i ω) μ :=
        (integrable_const (1 : ℝ)).add ((hX_int i).const_mul lam)
      have h3 : Integrable (fun ω => (lam ^ 2 / (2 * (1 - lam * M / 3))) * (X i ω) ^ 2) μ :=
        (hX2_int i).const_mul _
      rw [heq, integral_add h12 h3,
        integral_add (integrable_const (1 : ℝ)) ((hX_int i).const_mul lam),
        integral_const, integral_const_mul, integral_const_mul, hmean i]
      simp
      ring
    rw [hint_eval] at hint_le
    have hadd_exp := Real.add_one_le_exp
      ((lam ^ 2 * ∫ ω, (X i ω) ^ 2 ∂μ) / (2 * (1 - lam * M / 3)))
    linarith
  -- Step 2: Finite partial sum MGF bound via independence
  let C : ℝ := lam ^ 2 / (2 * (1 - lam * M / 3))
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hmgf_fin : ∀ s : Finset ι,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ∑ i ∈ s, X i ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (C * v)) := by
    intro s
    have hprod_eq : (fun ω => Real.exp (lam * ∑ i ∈ s, X i ω)) =
        (fun ω => ∏ i : s, Real.exp (lam * X i.1 ω)) := by
      ext ω
      rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_coe_sort s]
    have hsub_indep : iIndepFun (fun i : s => X i.1) μ :=
      hindep.precomp Subtype.val_injective
    have hint_prod : ∫ ω, Real.exp (lam * ∑ i ∈ s, X i ω) ∂μ =
        ∏ i : s, ∫ ω, Real.exp (lam * X i.1 ω) ∂μ := by
      rw [hprod_eq]
      exact hsub_indep.integral_fun_prod_comp (f := fun _ x => Real.exp (lam * x))
        (fun i => (hmeas i.1).aemeasurable)
        (fun _ => (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    have hexp_s_int : Integrable (fun ω => Real.exp (lam * ∑ i ∈ s, X i ω)) μ := by
      have hmeas_s : Measurable (fun ω => Real.exp (lam * ∑ i ∈ s, X i ω)) :=
        Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum s fun i _ => hmeas i))
      have hae_s : ∀ᵐ ω ∂μ, ∀ i ∈ s, |X i ω| ≤ M :=
        ae_ball_iff s.countable_toSet |>.mpr (fun i _ => hbound i)
      refine Integrable.of_bound hmeas_s.aestronglyMeasurable
        (Real.exp (lam * (s.card : ℝ) * M)) ?_
      filter_upwards [hae_s] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hsum_le : ∑ i ∈ s, X i ω ≤ (s.card : ℝ) * M := by
        calc ∑ i ∈ s, X i ω ≤ ∑ i ∈ s, M :=
              Finset.sum_le_sum fun i hi => le_trans (le_abs_self _) (hω i hi)
          _ = (s.card : ℝ) * M := by simp
      have := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hlam0)
      linarith
    have hlint_eq : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ∑ i ∈ s, X i ω)) ∂μ =
        ENNReal.ofReal (∫ ω, Real.exp (lam * ∑ i ∈ s, X i ω) ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hexp_s_int
        (Filter.Eventually.of_forall fun ω => le_of_lt (Real.exp_pos _))).symm
    rw [hlint_eq, hint_prod]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∏ i : s, ∫ ω, Real.exp (lam * X i.1 ω) ∂μ
        ≤ ∏ i : s, Real.exp (C * ∫ ω, (X i.1 ω) ^ 2 ∂μ) := by
          classical
          refine prod_le_prod_real Finset.univ _ _
            (fun i _ => integral_nonneg fun ω => le_of_lt (Real.exp_pos _))
            (fun i _ => ?_)
          have h1 := hmgf_single i.1
          simpa [C, mul_div_assoc, div_mul_eq_mul_div] using h1
      _ = Real.exp (C * ∑ i ∈ s, ∫ ω, (X i ω) ^ 2 ∂μ) := by
          rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_coe_sort s (fun i => ∫ ω, (X i ω) ^ 2 ∂μ)]
      _ ≤ Real.exp (C * v) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hC_nn)
          exact le_trans (hvar_sum.sum_le_tsum s (fun j _ => integral_nonneg fun ω => sq_nonneg _)) hvar
  -- Step 3: Exhaust ι by an increasing sequence of Finsets and apply Fatou's lemma
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Option ι, Function.Surjective g := by
    have : Nonempty (Option ι) := ⟨none⟩
    exact exists_surjective_nat (Option ι)
  let seq : ℕ → Finset ι := fun n => (Finset.range n).biUnion (fun k => (g k).toFinset)
  have hseq_tend : Filter.Tendsto seq Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    have hex : ∀ i : ι, ∃ k : ℕ, g k = some i := fun i => hg (some i)
    choose idx hidx using hex
    refine ⟨(s.image idx).sup id + 1, fun n hn i hi => ?_⟩
    have hk_lt : idx i < n := by
      have hle : idx i ≤ (s.image idx).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem idx hi)
      omega
    exact Finset.mem_biUnion.mpr ⟨idx i, Finset.mem_range.mpr hk_lt, by rw [hidx i]; simp⟩
  -- Pointwise convergence a.e.
  have hae_tend : ∀ᵐ ω ∂μ,
      Filter.Tendsto (fun n => ENNReal.ofReal (Real.exp (lam * ∑ i ∈ seq n, X i ω)))
        Filter.atTop (nhds (ENNReal.ofReal (Real.exp (lam * ∑' i, X i ω)))) := by
    filter_upwards [habs_sum] with ω hω
    have hsum : HasSum (fun i => X i ω) (∑' i, X i ω) := (Summable.of_abs hω).hasSum
    have hpar : Filter.Tendsto (fun n => ∑ i ∈ seq n, X i ω) Filter.atTop (nhds (∑' i, X i ω)) :=
      hsum.comp hseq_tend
    exact (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.tendsto.comp hpar
  -- Fatou's lemma gives the MGF bound for the countable sum
  have hmgf_lim : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ∑' i, X i ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (C * v)) := by
    have hliminf_eq : (fun ω => ENNReal.ofReal (Real.exp (lam * ∑' i, X i ω))) =ᵐ[μ]
        (fun ω => Filter.liminf (fun n => ENNReal.ofReal (Real.exp (lam * ∑ i ∈ seq n, X i ω)))
          Filter.atTop) := by
      filter_upwards [hae_tend] with ω hω
      exact hω.liminf_eq.symm
    rw [lintegral_congr_ae hliminf_eq]
    have hmeas_n : ∀ n, AEMeasurable
        (fun ω => ENNReal.ofReal (Real.exp (lam * ∑ i ∈ seq n, X i ω))) μ := fun n =>
      (ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul
          (Finset.measurable_sum (seq n) fun i _ => hmeas i)))).aemeasurable
    calc ∫⁻ ω, Filter.liminf (fun n => ENNReal.ofReal (Real.exp (lam * ∑ i ∈ seq n, X i ω)))
            Filter.atTop ∂μ
        ≤ Filter.liminf (fun n => ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ∑ i ∈ seq n, X i ω)) ∂μ)
            Filter.atTop := lintegral_liminf_le' hmeas_n
      _ ≤ ENNReal.ofReal (Real.exp (C * v)) := by
          refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n => hmgf_fin (seq n))
  -- Step 4: Markov's inequality on lintegral
  have hmarkov : ENNReal.ofReal (Real.exp (lam * τ)) * μ {ω | τ ≤ ∑' i, X i ω} ≤
      ENNReal.ofReal (Real.exp (C * v)) := by
    have hsub : {ω | τ ≤ ∑' i, X i ω} ⊆
        {ω | ENNReal.ofReal (Real.exp (lam * τ)) ≤
          ENNReal.ofReal (Real.exp (lam * ∑' i, X i ω))} := fun ω hω =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hω (le_of_lt hlam0)))
    have hae_meas_lim : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (lam * ∑' i, X i ω))) μ := by
      refine aemeasurable_of_tendsto_metrizable_ae Filter.atTop (fun n => ?_) hae_tend
      exact (ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul
          (Finset.measurable_sum (seq n) fun i _ => hmeas i)))).aemeasurable
    calc ENNReal.ofReal (Real.exp (lam * τ)) * μ {ω | τ ≤ ∑' i, X i ω}
        ≤ ENNReal.ofReal (Real.exp (lam * τ)) *
            μ {ω | ENNReal.ofReal (Real.exp (lam * τ)) ≤
              ENNReal.ofReal (Real.exp (lam * ∑' i, X i ω))} := by
          gcongr
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ∑' i, X i ω)) ∂μ :=
          mul_meas_ge_le_lintegral₀ hae_meas_lim _
      _ ≤ ENNReal.ofReal (Real.exp (C * v)) := hmgf_lim
  -- Convert ENNReal inequality to ℝ
  have hreal : Real.exp (lam * τ) * μ.real {ω | τ ≤ ∑' i, X i ω} ≤ Real.exp (C * v) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _)),
      ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))] at h1
    exact h1
  have hdiv : μ.real {ω | τ ≤ ∑' i, X i ω} ≤ Real.exp (C * v - lam * τ) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hreal
  have hexp_eq : C * v - lam * τ = -(τ ^ 2 / (2 * (v + M * τ / 3))) := by
    have h1m_ne : 1 - lam * M / 3 ≠ 0 := ne_of_gt h1m_pos
    have hden_ne : v + M * τ / 3 ≠ 0 := ne_of_gt hdenom_pos
    dsimp only [C, lam]
    field_simp [h1m_ne, hden_ne]
    ring
  rwa [hexp_eq] at hdiv

end CountableBernstein

end InfoTheory.PaperProofs.WatermarkPacking
