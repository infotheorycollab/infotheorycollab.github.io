import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.Sdpi

/-!
# Nested-Chain Martingale-Variance KL-SDPI and Jensen-Quadratic Criterion

Proves **Theorem 2** (`thm:martingale-sdpi`):
- Part 1: `martingale_variance_kl_sdpi_iff` (exact equivalence between nested-chain global MI
  inequality and martingale-variance inequality)
- Part 2: `jensen_quadratic_kl_sdpi` (three convex quadratics `ψ₀, ψ₁, Ψ` certify the
  nested-chain global MI inequality) and `nestedWeights_sum_and_cost`
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-- Binary variance quadratic `g(t) = t (1 - t)`. -/
def bernVar (t : ℝ) : ℝ := t * (1 - t)

/-- Conditional expectation `μ_a(u_a) = E_q[p(U) | U_a = u_a]` for `u_a : Bool`. -/
noncomputable def condExp1 (q : ProbDist (Fin 3 → Bool)) (p : (Fin 3 → Bool) → ℝ)
    (a : Fin 3) (ua : Bool) : ℝ :=
  let qa := ∑ u : Fin 3 → Bool, if u a = ua then q.pmf u else 0
  if 0 < qa then (∑ u : Fin 3 → Bool, if u a = ua then q.pmf u * p u else 0) / qa else 0

/-- Conditional expectation `μ_{ab}(u_a, u_b) = E_q[p(U) | U_a = u_a, U_b = u_b]`. -/
noncomputable def condExp2 (q : ProbDist (Fin 3 → Bool)) (p : (Fin 3 → Bool) → ℝ)
    (a b : Fin 3) (ua ub : Bool) : ℝ :=
  let qab := ∑ u : Fin 3 → Bool, if u a = ua ∧ u b = ub then q.pmf u else 0
  if 0 < qab then (∑ u : Fin 3 → Bool, if u a = ua ∧ u b = ub then q.pmf u * p u else 0) / qab else 0

/-- Nested-chain subset family `{{a}, {a, b}, {0, 1, 2}}`. -/
def nestedFamily (a b : Fin 3) : Finset (Finset (Fin 3)) :=
  {{a}, {a, b}, Finset.univ}

/-- Nested-chain weights `(c₁ - c₂, c₂ - c₃, c₃)`. -/
def nestedWeights (a b : Fin 3) (c₁ c₂ c₃ : ℝ) (A : Finset (Fin 3)) : ℝ :=
  if A = {a} then c₁ - c₂
  else if A = {a, b} then c₂ - c₃
  else if A = Finset.univ then c₃
  else 0

/-- A convex quadratic `ψ(t) = q2 * t^2 + q1 * t + q0` with `q2 ≥ 0`. -/
structure ConvexQuadratic where
  q2 : ℝ
  q1 : ℝ
  q0 : ℝ
  convex : 0 ≤ q2

def ConvexQuadratic.eval (ψ : ConvexQuadratic) (t : ℝ) : ℝ :=
  ψ.q2 * t ^ 2 + ψ.q1 * t + ψ.q0

/-- Jensen's inequality for a convex quadratic over a finite probability distribution. -/
lemma ConvexQuadratic.jensen {ι : Type*} [Fintype ι] (ψ : ConvexQuadratic)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (x : ι → ℝ) :
    ψ.eval (∑ i, w i * x i) ≤ ∑ i, w i * ψ.eval (x i) := by
  unfold ConvexQuadratic.eval
  have hsq := sq_sum_mul_le (w := w) (f := x) hw hsum
  have h1 : ∑ i, w i * (ψ.q2 * x i ^ 2 + ψ.q1 * x i + ψ.q0) =
      ψ.q2 * (∑ i, w i * x i ^ 2) + ψ.q1 * (∑ i, w i * x i) + ψ.q0 * ∑ i, w i := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [h1, hsum, mul_one]
  nlinarith [ψ.convex]

/-! ## Tower & Orthogonality Helpers on `(Fin 3 → Bool)` -/

private lemma sum_split_a (a : Fin 3) (F : (Fin 3 → Bool) → ℝ) :
    ∑ u : Fin 3 → Bool, F u = ∑ ua : Bool, ∑ u : Fin 3 → Bool, if u a = ua then F u else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  rw [Finset.sum_eq_single (u a)]
  · simp
  · intro ua _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_split_ab (a b : Fin 3) (F : (Fin 3 → Bool) → ℝ) :
    ∑ u : Fin 3 → Bool, F u =
      ∑ ua : Bool, ∑ ub : Bool, ∑ u : Fin 3 → Bool, if u a = ua ∧ u b = ub then F u else 0 := by
  calc
    ∑ u : Fin 3 → Bool, F u
        = ∑ u : Fin 3 → Bool, ∑ ua : Bool, ∑ ub : Bool, if u a = ua ∧ u b = ub then F u else 0 := by
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_eq_single (u a)]
      · rw [Finset.sum_eq_single (u b)]
        · simp
        · intro ub _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro ua _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ ua : Bool, ∑ u : Fin 3 → Bool, ∑ ub : Bool, if u a = ua ∧ u b = ub then F u else 0 :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

private lemma qa_mul_condExp1 (q : ProbDist (Fin 3 → Bool)) (f : (Fin 3 → Bool) → ℝ)
    (a : Fin 3) (ua : Bool) :
    (∑ u : Fin 3 → Bool, if u a = ua then q.pmf u else 0) * condExp1 q f a ua =
      ∑ u : Fin 3 → Bool, if u a = ua then q.pmf u * f u else 0 := by
  unfold condExp1
  dsimp only
  by_cases hqa : 0 < ∑ u : Fin 3 → Bool, if u a = ua then q.pmf u else 0
  · simp only [hqa, ↓reduceIte]; exact mul_div_cancel₀ _ hqa.ne'
  · have hqa0 : (∑ u : Fin 3 → Bool, if u a = ua then q.pmf u else 0) = 0 :=
      le_antisymm (not_lt.mp hqa)
        (Finset.sum_nonneg (fun u _ => by split_ifs; exact q.nonneg u; exact le_rfl))
    have hqa_each : ∀ u : Fin 3 → Bool, (if u a = ua then q.pmf u else 0) = 0 := fun u =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun u' _ => by
        by_cases h' : u' a = ua
        · simp [h', q.nonneg u']
        · simp [h'])).mp hqa0 u (Finset.mem_univ u)
    simp only [hqa, ↓reduceIte, mul_zero]; symm
    apply Finset.sum_eq_zero; intro u _
    by_cases hua : u a = ua
    · have hqu0 : q.pmf u = 0 := by simpa [hua] using hqa_each u
      simp [hua, hqu0]
    · simp [hua]

private lemma qab_mul_condExp2 (q : ProbDist (Fin 3 → Bool)) (f : (Fin 3 → Bool) → ℝ)
    (a b : Fin 3) (ua ub : Bool) :
    (∑ u : Fin 3 → Bool, if u a = ua ∧ u b = ub then q.pmf u else 0) * condExp2 q f a b ua ub =
      ∑ u : Fin 3 → Bool, if u a = ua ∧ u b = ub then q.pmf u * f u else 0 := by
  unfold condExp2
  dsimp only
  by_cases hqab : 0 < ∑ u : Fin 3 → Bool, if u a = ua ∧ u b = ub then q.pmf u else 0
  · simp only [hqab, ↓reduceIte]; exact mul_div_cancel₀ _ hqab.ne'
  · have hqab0 : (∑ u : Fin 3 → Bool, if u a = ua ∧ u b = ub then q.pmf u else 0) = 0 :=
      le_antisymm (not_lt.mp hqab)
        (Finset.sum_nonneg (fun u _ => by split_ifs; exact q.nonneg u; exact le_rfl))
    have hqab_each : ∀ u : Fin 3 → Bool, (if u a = ua ∧ u b = ub then q.pmf u else 0) = 0 := fun u =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun u' _ => by
        by_cases h' : u' a = ua ∧ u' b = ub
        · simp [h', q.nonneg u']
        · simp [h'])).mp hqab0 u (Finset.mem_univ u)
    simp only [hqab, ↓reduceIte, mul_zero]; symm
    apply Finset.sum_eq_zero; intro u _
    by_cases huab : u a = ua ∧ u b = ub
    · have hqu0 : q.pmf u = 0 := by simpa [huab] using hqab_each u
      simp [huab, hqu0]
    · simp [huab]

private lemma sum_condExp1_eq (q : ProbDist (Fin 3 → Bool)) (f : (Fin 3 → Bool) → ℝ) (a : Fin 3) :
    ∑ u : Fin 3 → Bool, q.pmf u * condExp1 q f a (u a) = ∑ u : Fin 3 → Bool, q.pmf u * f u := by
  rw [sum_split_a a (fun u => q.pmf u * condExp1 q f a (u a)), sum_split_a a (fun u => q.pmf u * f u)]
  apply Finset.sum_congr rfl; intro ua _
  have hconst : ∑ u : Fin 3 → Bool, (if u a = ua then q.pmf u * condExp1 q f a (u a) else 0) =
      (∑ u : Fin 3 → Bool, if u a = ua then q.pmf u else 0) * condExp1 q f a ua := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
    by_cases hua : u a = ua <;> simp [hua]
  rw [hconst, qa_mul_condExp1]

private lemma sum_condExp2_sub_condExp1_cond (q : ProbDist (Fin 3 → Bool)) (f : (Fin 3 → Bool) → ℝ)
    (a b : Fin 3) (ua : Bool) :
    ∑ u : Fin 3 → Bool,
      (if u a = ua then q.pmf u * (condExp2 q f a b (u a) (u b) - condExp1 q f a (u a)) else 0) = 0 := by
  have h1 : ∑ u : Fin 3 → Bool, (if u a = ua then q.pmf u * condExp2 q f a b (u a) (u b) else 0) =
      ∑ u : Fin 3 → Bool, (if u a = ua then q.pmf u * f u else 0) := by
    have hsplit : ∀ (G : (Fin 3 → Bool) → ℝ),
        ∑ u : Fin 3 → Bool, (if u a = ua then G u else 0) =
        ∑ ub : Bool, ∑ u : Fin 3 → Bool, if u a = ua ∧ u b = ub then G u else 0 := by
      intro G; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _
      by_cases hua : u a = ua
      · rw [Finset.sum_eq_single (u b)]
        · simp [hua]
        · intro ub _ hne; simp [hua, hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hua]
    rw [hsplit (fun u => q.pmf u * condExp2 q f a b (u a) (u b)), hsplit (fun u => q.pmf u * f u)]
    apply Finset.sum_congr rfl; intro ub _
    have hconst : ∑ u : Fin 3 → Bool, (if u a = ua ∧ u b = ub then q.pmf u * condExp2 q f a b (u a) (u b) else 0) =
        (∑ u : Fin 3 → Bool, if u a = ua ∧ u b = ub then q.pmf u else 0) * condExp2 q f a b ua ub := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
      by_cases huab : u a = ua ∧ u b = ub
      · simp [huab.1, huab.2]
      · simp [huab]
    rw [hconst, qab_mul_condExp2]
  have h2 : ∑ u : Fin 3 → Bool, (if u a = ua then q.pmf u * condExp1 q f a (u a) else 0) =
      ∑ u : Fin 3 → Bool, (if u a = ua then q.pmf u * f u else 0) := by
    have hconst : ∑ u : Fin 3 → Bool, (if u a = ua then q.pmf u * condExp1 q f a (u a) else 0) =
        (∑ u : Fin 3 → Bool, if u a = ua then q.pmf u else 0) * condExp1 q f a ua := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
      by_cases hua : u a = ua <;> simp [hua]
    rw [hconst, qa_mul_condExp1]
  have hsub : ∑ u : Fin 3 → Bool,
      (if u a = ua then q.pmf u * (condExp2 q f a b (u a) (u b) - condExp1 q f a (u a)) else 0) =
      (∑ u : Fin 3 → Bool, if u a = ua then q.pmf u * condExp2 q f a b (u a) (u b) else 0) -
      (∑ u : Fin 3 → Bool, if u a = ua then q.pmf u * condExp1 q f a (u a) else 0) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro u _
    split_ifs <;> ring
  rw [hsub, h1, h2, sub_self]

private lemma sum_sub_condExp2_cond (q : ProbDist (Fin 3 → Bool)) (f : (Fin 3 → Bool) → ℝ)
    (a b : Fin 3) (ua ub : Bool) :
    ∑ u : Fin 3 → Bool,
      (if u a = ua ∧ u b = ub then q.pmf u * (f u - condExp2 q f a b (u a) (u b)) else 0) = 0 := by
  have hconst : ∑ u : Fin 3 → Bool, (if u a = ua ∧ u b = ub then q.pmf u * condExp2 q f a b (u a) (u b) else 0) =
      (∑ u : Fin 3 → Bool, if u a = ua ∧ u b = ub then q.pmf u else 0) * condExp2 q f a b ua ub := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
    by_cases huab : u a = ua ∧ u b = ub
    · simp [huab.1, huab.2]
    · simp [huab]
  have hsub : ∑ u : Fin 3 → Bool,
      (if u a = ua ∧ u b = ub then q.pmf u * (f u - condExp2 q f a b (u a) (u b)) else 0) =
      (∑ u : Fin 3 → Bool, if u a = ua ∧ u b = ub then q.pmf u * f u else 0) -
      (∑ u : Fin 3 → Bool, if u a = ua ∧ u b = ub then q.pmf u * condExp2 q f a b (u a) (u b) else 0) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro u _
    split_ifs <;> ring
  rw [hsub, hconst, qab_mul_condExp2, sub_self]

private lemma orth_1a (q : ProbDist (Fin 3 → Bool)) (a : Fin 3) (g1 g2 : (Fin 3 → Bool) → ℝ)
    (hg1 : ∀ u u', u a = u' a → g1 u = g1 u')
    (hg2 : ∀ ua : Bool, (∑ u, if u a = ua then q.pmf u * g2 u else 0) = 0) :
    ∑ u, q.pmf u * (g1 u * g2 u) = 0 := by
  rw [sum_split_a a (fun u => q.pmf u * (g1 u * g2 u))]
  apply Finset.sum_eq_zero; intro ua _
  have hpull : ∑ u : Fin 3 → Bool, (if u a = ua then q.pmf u * (g1 u * g2 u) else 0) =
      g1 (fun _ => ua) * ∑ u : Fin 3 → Bool, if u a = ua then q.pmf u * g2 u else 0 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
    by_cases hua : u a = ua
    · simp only [hua, ↓reduceIte]; rw [hg1 u (fun _ => ua) hua]; ring
    · simp [hua]
  rw [hpull, hg2 ua, mul_zero]

private lemma orth_2ab (q : ProbDist (Fin 3 → Bool)) {a b : Fin 3} (hab : a ≠ b)
    (g1 g2 : (Fin 3 → Bool) → ℝ)
    (hg1 : ∀ u u', u a = u' a → u b = u' b → g1 u = g1 u')
    (hg2 : ∀ ua ub : Bool, (∑ u, if u a = ua ∧ u b = ub then q.pmf u * g2 u else 0) = 0) :
    ∑ u, q.pmf u * (g1 u * g2 u) = 0 := by
  rw [sum_split_ab a b (fun u => q.pmf u * (g1 u * g2 u))]
  apply Finset.sum_eq_zero; intro ua _
  apply Finset.sum_eq_zero; intro ub _
  have hpull : ∑ u : Fin 3 → Bool, (if u a = ua ∧ u b = ub then q.pmf u * (g1 u * g2 u) else 0) =
      g1 (fun j => if j = a then ua else ub) *
        ∑ u : Fin 3 → Bool, if u a = ua ∧ u b = ub then q.pmf u * g2 u else 0 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
    by_cases huab : u a = ua ∧ u b = ub
    · simp only [huab, and_self, ↓reduceIte]
      rw [hg1 u (fun j => if j = a then ua else ub) (by simp [huab.1]) (by simp [hab.symm, huab.2])]; ring
    · simp [huab]
  rw [hpull, hg2 ua ub, mul_zero]

private lemma martingale_telescoping (q : ProbDist (Fin 3 → Bool)) (p : (Fin 3 → Bool) → ℝ)
    {a b : Fin 3} (hab : a ≠ b) :
    let pbar := ∑ u, q.pmf u * p u
    let p₁ : (Fin 3 → Bool) → ℝ := fun u => condExp1 q p a (u a) - pbar
    let p₂ : (Fin 3 → Bool) → ℝ := fun u => condExp2 q p a b (u a) (u b) - condExp1 q p a (u a)
    let p₃ : (Fin 3 → Bool) → ℝ := fun u => p u - condExp2 q p a b (u a) (u b)
    (∑ u, q.pmf u * p₁ u ^ 2 = bernVar pbar - ∑ u, q.pmf u * bernVar (condExp1 q p a (u a))) ∧
    (∑ u, q.pmf u * p₂ u ^ 2 =
      (∑ u, q.pmf u * bernVar (condExp1 q p a (u a))) -
      ∑ u, q.pmf u * bernVar (condExp2 q p a b (u a) (u b))) ∧
    (∑ u, q.pmf u * p₃ u ^ 2 =
      (∑ u, q.pmf u * bernVar (condExp2 q p a b (u a) (u b))) -
      ∑ u, q.pmf u * bernVar (p u)) := by
  intro pbar p₁ p₂ p₃
  have hE1 : ∑ u, q.pmf u * condExp1 q p a (u a) = pbar := sum_condExp1_eq q p a
  have hEp2 : ∑ u, q.pmf u * p₂ u = 0 := by
    rw [sum_split_a a (fun u => q.pmf u * p₂ u)]
    exact Finset.sum_eq_zero (fun ua _ => sum_condExp2_sub_condExp1_cond q p a b ua)
  have hEp3 : ∑ u, q.pmf u * p₃ u = 0 := by
    rw [sum_split_ab a b (fun u => q.pmf u * p₃ u)]
    exact Finset.sum_eq_zero (fun ua _ => Finset.sum_eq_zero (fun ub _ => sum_sub_condExp2_cond q p a b ua ub))
  have hcr2 : ∑ u, q.pmf u * (condExp1 q p a (u a) * p₂ u) = 0 :=
    orth_1a q a (fun u => condExp1 q p a (u a)) p₂ (fun _ _ h => by simp [h])
      (sum_condExp2_sub_condExp1_cond q p a b)
  have hcr3 : ∑ u, q.pmf u * (condExp2 q p a b (u a) (u b) * p₃ u) = 0 :=
    orth_2ab q hab (fun u => condExp2 q p a b (u a) (u b)) p₃ (fun _ _ h1 h2 => by simp [h1, h2])
      (sum_sub_condExp2_cond q p a b)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (∑ u, q.pmf u * p₁ u ^ 2) + (∑ u, q.pmf u * bernVar (condExp1 q p a (u a))) =
        (1 - 2 * pbar) * (∑ u, q.pmf u * condExp1 q p a (u a)) + pbar ^ 2 * ∑ u, q.pmf u := by
      have hL : (∑ u, q.pmf u * p₁ u ^ 2) + (∑ u, q.pmf u * bernVar (condExp1 q p a (u a))) =
          ∑ u, ((1 - 2 * pbar) * (q.pmf u * condExp1 q p a (u a)) + pbar ^ 2 * q.pmf u) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro u _; dsimp [p₁, bernVar]; ring
      rw [hL, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hE1, q.sum_one] at h1
    have hbv : bernVar pbar = (1 - 2 * pbar) * pbar + pbar ^ 2 * 1 := by unfold bernVar; ring
    linarith
  · have h2 : (∑ u, q.pmf u * bernVar (condExp1 q p a (u a))) -
        (∑ u, q.pmf u * bernVar (condExp2 q p a b (u a) (u b))) =
        (∑ u, q.pmf u * p₂ u ^ 2) + 2 * (∑ u, q.pmf u * (condExp1 q p a (u a) * p₂ u)) -
        ∑ u, q.pmf u * p₂ u := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro u _; dsimp [p₂, bernVar]; ring
    linarith
  · have h3 : (∑ u, q.pmf u * bernVar (condExp2 q p a b (u a) (u b))) -
        (∑ u, q.pmf u * bernVar (p u)) =
        (∑ u, q.pmf u * p₃ u ^ 2) + 2 * (∑ u, q.pmf u * (condExp2 q p a b (u a) (u b) * p₃ u)) -
        ∑ u, q.pmf u * p₃ u := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro u _; dsimp [p₃, bernVar]; ring
    linarith

private lemma fisherQuad_nested_decomp (q : ProbDist (Fin 3 → Bool)) (v : (Fin 3 → Bool) → ℝ)
    (hv_supp : ∀ u, q.pmf u = 0 → v u = 0) {a b : Fin 3} (hab : a ≠ b) :
    let f : (Fin 3 → Bool) → ℝ := fun u => if 0 < q.pmf u then v u / q.pmf u else 0
    let f1 : (Fin 3 → Bool) → ℝ := fun u => condExp1 q f a (u a)
    let f2 : (Fin 3 → Bool) → ℝ := fun u => condExp2 q f a b (u a) (u b) - condExp1 q f a (u a)
    let f3 : (Fin 3 → Bool) → ℝ := fun u => f u - condExp2 q f a b (u a) (u b)
    fisherQuad (q.map (restrictTuple ({a} : Finset (Fin 3)))).pmf (margVec {a} v) =
      (∑ u, q.pmf u * f1 u ^ 2) ∧
    fisherQuad (q.map (restrictTuple ({a, b} : Finset (Fin 3)))).pmf (margVec {a, b} v) =
      (∑ u, q.pmf u * f1 u ^ 2) + (∑ u, q.pmf u * f2 u ^ 2) ∧
    fisherQuad (q.map (restrictTuple (Finset.univ : Finset (Fin 3)))).pmf (margVec Finset.univ v) =
      (∑ u, q.pmf u * f1 u ^ 2) + (∑ u, q.pmf u * f2 u ^ 2) + (∑ u, q.pmf u * f3 u ^ 2) := by
  classical
  intro f f1 f2 f3
  have hqf_eq : ∀ u, q.pmf u * f u = v u := fun u => by
    dsimp [f]
    by_cases hqu : 0 < q.pmf u
    · simp only [hqu, ↓reduceIte]; exact mul_div_cancel₀ _ hqu.ne'
    · have hq0 : q.pmf u = 0 := le_antisymm (not_lt.mp hqu) (q.nonneg u)
      simp [hqu, hq0, hv_supp u hq0]
  have hf12 : ∑ u, q.pmf u * (f1 u * f2 u) = 0 :=
    orth_1a q a f1 f2 (fun _ _ h => by simp [f1, h]) (sum_condExp2_sub_condExp1_cond q f a b)
  have hf13 : ∑ u, q.pmf u * (f1 u * f3 u) = 0 :=
    orth_2ab q hab f1 f3 (fun _ _ h _ => by simp [f1, h]) (sum_sub_condExp2_cond q f a b)
  have hf23 : ∑ u, q.pmf u * (f2 u * f3 u) = 0 :=
    orth_2ab q hab f2 f3 (fun _ _ h1 h2 => by simp [f2, h1, h2]) (sum_sub_condExp2_cond q f a b)
  refine ⟨?_, ?_, ?_⟩
  · -- `{a}`
    let e1 : Bool ≃ ((j : ({a} : Finset (Fin 3))) → Bool) :=
      { toFun := fun x _ => x
        invFun := fun g => g ⟨a, Finset.mem_singleton_self a⟩
        left_inv := fun _ => rfl
        right_inv := fun g => by funext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl }
    have hiff : ∀ (u : Fin 3 → Bool) (ua : Bool), restrictTuple ({a} : Finset (Fin 3)) u = e1 ua ↔ u a = ua := fun u ua =>
      ⟨fun h => congr_fun h ⟨a, Finset.mem_singleton_self a⟩,
       fun h => by funext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; exact h⟩
    have hq1 : ∀ ua, (q.map (restrictTuple ({a} : Finset (Fin 3)))).pmf (e1 ua) =
        ∑ u, if u a = ua then q.pmf u else 0 := fun ua => by
      simp only [ProbDist.map]; apply Finset.sum_congr rfl; intro u _; by_cases h : u a = ua <;> simp [hiff, h]
    have hv1 : ∀ ua, margVec ({a} : Finset (Fin 3)) v (e1 ua) =
        ∑ u, if u a = ua then q.pmf u * f u else 0 := fun ua => by
      simp only [margVec]; apply Finset.sum_congr rfl; intro u _; by_cases h : u a = ua <;> simp [hiff, h, hqf_eq]
    unfold fisherQuad; rw [← e1.sum_comp, sum_split_a a (fun u => q.pmf u * f1 u ^ 2)]
    apply Finset.sum_congr rfl; intro ua _
    rw [hq1 ua, hv1 ua]
    have hconst : ∑ u, (if u a = ua then q.pmf u * f1 u ^ 2 else 0) =
        (∑ u, if u a = ua then q.pmf u else 0) * (condExp1 q f a ua) ^ 2 := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
      by_cases hua : u a = ua <;> simp [f1, hua]
    rw [hconst]; unfold condExp1; dsimp only
    by_cases hqa : 0 < ∑ u, if u a = ua then q.pmf u else 0
    · simp only [hqa, ↓reduceIte]; field_simp [hqa.ne']
    · simp [hqa]
  · -- `{a, b}`
    let e2 : (Bool × Bool) ≃ ((j : ({a, b} : Finset (Fin 3))) → Bool) :=
      { toFun := fun r j => if j.1 = a then r.1 else r.2
        invFun := fun g => (g ⟨a, by simp⟩, g ⟨b, by simp⟩)
        left_inv := fun r => by ext <;> simp [hab.symm]
        right_inv := fun g => by
          funext ⟨j, hj⟩
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · simp
          · obtain rfl := Finset.mem_singleton.mp hj'; simp [hab.symm] }
    have hiff : ∀ (u : Fin 3 → Bool) (ua ub : Bool), restrictTuple ({a, b} : Finset (Fin 3)) u = e2 (ua, ub) ↔ u a = ua ∧ u b = ub := by
      intro u ua ub; constructor
      · intro h
        exact ⟨by simpa [e2, restrictTuple] using congr_fun h ⟨a, by simp⟩,
               by simpa [e2, restrictTuple, hab.symm] using congr_fun h ⟨b, by simp⟩⟩
      · rintro ⟨ha', hb'⟩; funext ⟨j, hj⟩
        dsimp [restrictTuple, e2]
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · simp [ha']
        · obtain rfl := Finset.mem_singleton.mp hj'
          simp [hab.symm, hb']
    have hq2 : ∀ ua ub, (q.map (restrictTuple ({a, b} : Finset (Fin 3)))).pmf (e2 (ua, ub)) =
        ∑ u, if u a = ua ∧ u b = ub then q.pmf u else 0 := fun ua ub => by
      simp only [ProbDist.map]; apply Finset.sum_congr rfl; intro u _
      by_cases h : u a = ua ∧ u b = ub <;> simp [hiff, h]
    have hv2 : ∀ ua ub, margVec ({a, b} : Finset (Fin 3)) v (e2 (ua, ub)) =
        ∑ u, if u a = ua ∧ u b = ub then q.pmf u * f u else 0 := fun ua ub => by
      simp only [margVec]; apply Finset.sum_congr rfl; intro u _
      by_cases h : u a = ua ∧ u b = ub <;> simp [hiff, h, hqf_eq]
    have hM12 : (∑ u, q.pmf u * f1 u ^ 2) + (∑ u, q.pmf u * f2 u ^ 2) =
        ∑ u, q.pmf u * (condExp2 q f a b (u a) (u b)) ^ 2 := by
      have : ∑ u, q.pmf u * (f1 u + f2 u) ^ 2 =
          (∑ u, q.pmf u * f1 u ^ 2) + (∑ u, q.pmf u * f2 u ^ 2) + 2 * ∑ u, q.pmf u * (f1 u * f2 u) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _; ring
      rw [hf12, mul_zero, add_zero] at this
      rw [← this]; apply Finset.sum_congr rfl; intro u _; simp [f1, f2]
    unfold fisherQuad; rw [← e2.sum_comp, Fintype.sum_prod_type, hM12,
        sum_split_ab a b (fun u => q.pmf u * condExp2 q f a b (u a) (u b) ^ 2)]
    apply Finset.sum_congr rfl; intro ua _
    apply Finset.sum_congr rfl; intro ub _
    rw [hq2 ua ub, hv2 ua ub]
    have hconst : ∑ u, (if u a = ua ∧ u b = ub then q.pmf u * condExp2 q f a b (u a) (u b) ^ 2 else 0) =
        (∑ u, if u a = ua ∧ u b = ub then q.pmf u else 0) * (condExp2 q f a b ua ub) ^ 2 := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
      by_cases huab : u a = ua ∧ u b = ub
      · simp [huab.1, huab.2]
      · simp [huab]
    rw [hconst]; unfold condExp2; dsimp only
    by_cases hqab : 0 < ∑ u, if u a = ua ∧ u b = ub then q.pmf u else 0
    · simp only [hqab, ↓reduceIte]; field_simp [hqab.ne']
    · have hqab0 : (∑ u, if u a = ua ∧ u b = ub then q.pmf u else 0) = 0 :=
        le_antisymm (not_lt.mp hqab) (Finset.sum_nonneg (fun u _ => by split_ifs; exact q.nonneg u; exact le_rfl))
      simp [hqab]
  · -- `Finset.univ`
    let e3 : (Fin 3 → Bool) ≃ ((j : (Finset.univ : Finset (Fin 3))) → Bool) :=
      { toFun := fun u j => u j.1
        invFun := fun g j => g ⟨j, Finset.mem_univ j⟩
        left_inv := fun _ => rfl
        right_inv := fun g => by funext ⟨j, hj⟩; rfl }
    have hq3 : ∀ u, (q.map (restrictTuple (Finset.univ : Finset (Fin 3)))).pmf (e3 u) = q.pmf u := fun u => by
      simp only [ProbDist.map]; rw [Finset.sum_eq_single u]
      · have : restrictTuple (Finset.univ : Finset (Fin 3)) u = e3 u := rfl
        simp [this]
      · intro u' _ hne
        have : restrictTuple (Finset.univ : Finset (Fin 3)) u' ≠ e3 u := fun h =>
          hne (funext fun j => congr_fun h ⟨j, Finset.mem_univ j⟩)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hv3 : ∀ u, margVec (Finset.univ : Finset (Fin 3)) v (e3 u) = v u := fun u => by
      simp only [margVec]; rw [Finset.sum_eq_single u]
      · have : restrictTuple (Finset.univ : Finset (Fin 3)) u = e3 u := rfl
        simp [this]
      · intro u' _ hne
        have : restrictTuple (Finset.univ : Finset (Fin 3)) u' ≠ e3 u := fun h =>
          hne (funext fun j => congr_fun h ⟨j, Finset.mem_univ j⟩)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold fisherQuad; rw [← e3.sum_comp]
    have hL : ∑ u, (if 0 < (q.map (restrictTuple (Finset.univ : Finset (Fin 3)))).pmf (e3 u) then
        margVec (Finset.univ : Finset (Fin 3)) v (e3 u) ^ 2 /
          (q.map (restrictTuple (Finset.univ : Finset (Fin 3)))).pmf (e3 u) else 0) =
        ∑ u, q.pmf u * f u ^ 2 := by
      apply Finset.sum_congr rfl; intro u _
      rw [hq3 u, hv3 u]
      by_cases hqu : 0 < q.pmf u
      · simp only [hqu, ↓reduceIte, f]; field_simp [hqu.ne']
      · have hq0 : q.pmf u = 0 := le_antisymm (not_lt.mp hqu) (q.nonneg u)
        simp [hqu, hq0]
    rw [hL]
    have hexp : ∑ u, q.pmf u * (f1 u + f2 u + f3 u) ^ 2 =
        (∑ u, q.pmf u * f1 u ^ 2) + (∑ u, q.pmf u * f2 u ^ 2) + (∑ u, q.pmf u * f3 u ^ 2) +
        2 * (∑ u, q.pmf u * (f1 u * f2 u)) + 2 * (∑ u, q.pmf u * (f1 u * f3 u)) +
        2 * (∑ u, q.pmf u * (f2 u * f3 u)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _; ring
    have hf_eq : ∀ u, q.pmf u * f u ^ 2 = q.pmf u * (f1 u + f2 u + f3 u) ^ 2 := fun u => by
      dsimp [f1, f2, f3]; ring
    rw [Finset.sum_congr rfl (fun u _ => hf_eq u), hexp, hf12, hf13, hf23]; ring

/-! ## Theorem 2: Martingale-Variance Equivalence and Jensen-Quadratic Criterion -/

set_option maxHeartbeats 800000 in
/-- **Theorem 2 (Part 1: Exact Martingale-Variance Equivalence).** -/
theorem martingale_variance_kl_sdpi_iff
    (T : Channel (Fin 3 → Bool) Bool)
    (hp_pos : ∀ u, 0 < (T u).pmf true) (hp_lt1 : ∀ u, (T u).pmf true < 1)
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {c₁ c₂ c₃ : ℝ} (hc₃ : 0 < c₃) (hc₂ : c₃ ≤ c₂) (hc₁ : c₂ ≤ c₁) :
    GlobalMiIneq T (nestedFamily a b) (nestedWeights a b c₁ c₂ c₃) ↔
    ∀ q : ProbDist (Fin 3 → Bool),
      let p : (Fin 3 → Bool) → ℝ := fun u => (T u).pmf true
      let pbar := ∑ u, q.pmf u * p u
      (c₁⁻¹ - 1) * bernVar pbar +
        (c₂⁻¹ - c₁⁻¹) * (∑ u, q.pmf u * bernVar (condExp1 q p a (u a))) +
        (c₃⁻¹ - c₂⁻¹) * (∑ u, q.pmf u * bernVar (condExp2 q p a b (u a) (u b))) ≤
        c₃⁻¹ * (∑ u, q.pmf u * bernVar (p u)) := by
  have hα_nn : ∀ A ∈ nestedFamily a b, 0 ≤ nestedWeights a b c₁ c₂ c₃ A := by
    intro A _; unfold nestedWeights; split_ifs <;> linarith
  rw [global_mi_iff_local_fisher T (nestedFamily a b) (nestedWeights a b c₁ c₂ c₃) hα_nn]
  have hs12 : ({a} : Finset (Fin 3)) ≠ {a, b} := by
    intro h; have : b ∈ ({a} : Finset (Fin 3)) := by rw [h]; simp
    exact hab.symm (Finset.mem_singleton.mp this)
  have hs13 : ({a} : Finset (Fin 3)) ≠ Finset.univ := by
    intro h; have : c ∈ ({a} : Finset (Fin 3)) := by rw [h]; exact Finset.mem_univ c
    exact hac.symm (Finset.mem_singleton.mp this)
  have hs23 : ({a, b} : Finset (Fin 3)) ≠ Finset.univ := by
    intro h; have : c ∈ ({a, b} : Finset (Fin 3)) := by rw [h]; exact Finset.mem_univ c
    rcases Finset.mem_insert.mp this with rfl | h'
    · exact hac rfl
    · exact hbc (Finset.mem_singleton.mp h').symm
  have hc2_pos : 0 < c₂ := lt_of_lt_of_le hc₃ hc₂
  have hc1_pos : 0 < c₁ := lt_of_lt_of_le hc2_pos hc₁
  have hpbar_in : ∀ q : ProbDist (Fin 3 → Bool),
      0 < (∑ u, q.pmf u * (T u).pmf true) ∧ (∑ u, q.pmf u * (T u).pmf true) < 1 := by
    intro q
    have hex : ∃ u, 0 < q.pmf u := by
      by_contra hall; push Not at hall
      have h0 : ∑ u, q.pmf u = 0 := Finset.sum_eq_zero (fun u _ => le_antisymm (hall u) (q.nonneg u))
      linarith [q.sum_one]
    obtain ⟨u₀, hu₀⟩ := hex
    refine ⟨lt_of_lt_of_le (mul_pos hu₀ (hp_pos u₀))
        (Finset.single_le_sum (fun u _ => mul_nonneg (q.nonneg u) (hp_pos u).le) (Finset.mem_univ u₀)), ?_⟩
    have hsum_lt : ∑ u, q.pmf u * (T u).pmf true < ∑ u, q.pmf u * 1 :=
      Finset.sum_lt_sum (fun u _ => mul_le_mul_of_nonneg_left (hp_lt1 u).le (q.nonneg u))
        ⟨u₀, Finset.mem_univ u₀, mul_lt_mul_of_pos_left (hp_lt1 u₀) hu₀⟩
    simpa [q.sum_one] using hsum_lt
  have hLHS_T : ∀ (q : ProbDist (Fin 3 → Bool)) (v : (Fin 3 → Bool) → ℝ),
      ∑ u, v u = 0 →
      fisherQuad (applyChannel T q).pmf (pushVec T v) =
        (pushVec T v true) ^ 2 / bernVar (∑ u, q.pmf u * (T u).pmf true) := by
    intro q v hv_sum
    have hp_false : ∀ u, (T u).pmf false = 1 - (T u).pmf true := fun u => by
      have hsum := (T u).sum_one; rw [Fintype.univ_bool] at hsum
      simp only [Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
        Finset.sum_singleton] at hsum; linarith
    have hTq_f : (applyChannel T q).pmf false = 1 - ∑ u, q.pmf u * (T u).pmf true := by
      simp only [applyChannel, hp_false]
      have : ∑ u, q.pmf u * (1 - (T u).pmf true) = (∑ u, q.pmf u) - ∑ u, q.pmf u * (T u).pmf true := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro u _; ring
      rw [this, q.sum_one]
    have hTv_f : pushVec T v false = -pushVec T v true := by
      simp only [pushVec, hp_false]
      have : ∑ u, v u * (1 - (T u).pmf true) = (∑ u, v u) - pushVec T v true := by
        simp only [pushVec, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro u _; ring
      rw [this, hv_sum, zero_sub]; rfl
    have ⟨hp1, hp2⟩ := hpbar_in q
    have h1p : 0 < 1 - ∑ u, q.pmf u * (T u).pmf true := by linarith
    have hTq_t : (applyChannel T q).pmf true = ∑ u, q.pmf u * (T u).pmf true := rfl
    unfold fisherQuad bernVar; rw [Fintype.univ_bool]
    simp only [Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_singleton, hTq_t, hTq_f, hTv_f, hp1, h1p, ↓reduceIte, neg_sq]
    rw [div_add_div _ _ hp1.ne' h1p.ne']; ring
  constructor
  · intro hloc q
    let p : (Fin 3 → Bool) → ℝ := fun u => (T u).pmf true
    let pbar := ∑ u, q.pmf u * p u
    let p₁ : (Fin 3 → Bool) → ℝ := fun u => condExp1 q p a (u a) - pbar
    let p₂ : (Fin 3 → Bool) → ℝ := fun u => condExp2 q p a b (u a) (u b) - condExp1 q p a (u a)
    let p₃ : (Fin 3 → Bool) → ℝ := fun u => p u - condExp2 q p a b (u a) (u b)
    have hEp1 : ∑ u, q.pmf u * p₁ u = 0 := by
      have : ∑ u, q.pmf u * p₁ u = (∑ u, q.pmf u * condExp1 q p a (u a)) - pbar * ∑ u, q.pmf u := by
        simp only [p₁, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
      rw [this, sum_condExp1_eq, q.sum_one, mul_one, sub_self]
    have hEp2 : ∑ u, q.pmf u * p₂ u = 0 := by
      rw [sum_split_a a (fun u => q.pmf u * p₂ u)]
      exact Finset.sum_eq_zero (fun ua _ => sum_condExp2_sub_condExp1_cond q p a b ua)
    have hEp3 : ∑ u, q.pmf u * p₃ u = 0 := by
      rw [sum_split_ab a b (fun u => q.pmf u * p₃ u)]
      exact Finset.sum_eq_zero (fun ua _ => Finset.sum_eq_zero (fun ub _ => sum_sub_condExp2_cond q p a b ua ub))
    have horth12 : ∑ u, q.pmf u * (p₁ u * p₂ u) = 0 :=
      orth_1a q a p₁ p₂ (fun _ _ h => by simp [p₁, h]) (sum_condExp2_sub_condExp1_cond q p a b)
    have horth13 : ∑ u, q.pmf u * (p₁ u * p₃ u) = 0 :=
      orth_2ab q hab p₁ p₃ (fun _ _ h _ => by simp [p₁, h]) (sum_sub_condExp2_cond q p a b)
    have horth23 : ∑ u, q.pmf u * (p₂ u * p₃ u) = 0 :=
      orth_2ab q hab p₂ p₃ (fun _ _ h1 h2 => by simp [p₂, h1, h2]) (sum_sub_condExp2_cond q p a b)
    let v : (Fin 3 → Bool) → ℝ := fun u => q.pmf u * (p₁ u / c₁ + p₂ u / c₂ + p₃ u / c₃)
    have hv_sum : ∑ u, v u = 0 := by
      have : ∑ u, v u = (∑ u, q.pmf u * p₁ u) / c₁ + (∑ u, q.pmf u * p₂ u) / c₂ + (∑ u, q.pmf u * p₃ u) / c₃ := by
        simp only [v, Finset.sum_div, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _; ring
      rw [this, hEp1, hEp2, hEp3]; ring
    have hv_supp : ∀ u, q.pmf u = 0 → v u = 0 := fun u hu => by simp [v, hu]
    have hloc_q := hloc q v hv_sum hv_supp
    let N1 := ∑ u, q.pmf u * p₁ u ^ 2
    let N2 := ∑ u, q.pmf u * p₂ u ^ 2
    let N3 := ∑ u, q.pmf u * p₃ u ^ 2
    let S := N1 / c₁ + N2 / c₂ + N3 / c₃
    have hS_nn : 0 ≤ S := by
      have h1 : 0 ≤ N1 := Finset.sum_nonneg (fun u _ => mul_nonneg (q.nonneg u) (sq_nonneg _))
      have h2 : 0 ≤ N2 := Finset.sum_nonneg (fun u _ => mul_nonneg (q.nonneg u) (sq_nonneg _))
      have h3 : 0 ≤ N3 := Finset.sum_nonneg (fun u _ => mul_nonneg (q.nonneg u) (sq_nonneg _))
      positivity
    have hTv_S : pushVec T v true = S := by
      have h1 : pushVec T v true = ∑ u, (p₁ u + p₂ u + p₃ u) * v u := by
        simp only [pushVec]
        have : ∑ u, v u * p u = pbar * (∑ u, v u) + ∑ u, (p₁ u + p₂ u + p₃ u) * v u := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro u _; dsimp [p₁, p₂, p₃]; ring
        rw [this, hv_sum, mul_zero, zero_add]
      rw [h1]
      have h2 : ∑ u, (p₁ u + p₂ u + p₃ u) * v u =
          S + (1 / c₁ + 1 / c₂) * (∑ u, q.pmf u * (p₁ u * p₂ u)) +
          (1 / c₁ + 1 / c₃) * (∑ u, q.pmf u * (p₁ u * p₃ u)) +
          (1 / c₂ + 1 / c₃) * (∑ u, q.pmf u * (p₂ u * p₃ u)) := by
        simp only [S, N1, N2, N3, v, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _; ring
      rw [h2, horth12, horth13, horth23]; ring
    -- Apply `fisherQuad_nested_decomp` to `v`: here `f1 = p₁/c₁`, `f2 = p₂/c₂`, `f3 = p₃/c₃` on `supp(q)`
    have ⟨hfq1, hfq2, hfq3⟩ := fisherQuad_nested_decomp q v hv_supp hab
    let f : (Fin 3 → Bool) → ℝ := fun u => if 0 < q.pmf u then v u / q.pmf u else 0
    have hqf : ∀ u, q.pmf u * f u = q.pmf u * (p₁ u / c₁ + p₂ u / c₂ + p₃ u / c₃) := fun u => by
      dsimp [f, v]
      by_cases hqu : 0 < q.pmf u
      · simp only [hqu, ↓reduceIte]; rw [mul_div_cancel_left₀ _ hqu.ne']
      · have hq0 : q.pmf u = 0 := le_antisymm (not_lt.mp hqu) (q.nonneg u)
        simp [hqu, hq0]
    have hce1_f : ∀ ua, (∑ u, if u a = ua then q.pmf u else 0) * condExp1 q f a ua =
        (∑ u, if u a = ua then q.pmf u else 0) * ((condExp1 q p a ua - pbar) / c₁) := by
      intro ua; rw [qa_mul_condExp1]
      have h1 : ∑ u, (if u a = ua then q.pmf u * f u else 0) =
          (∑ u, if u a = ua then q.pmf u * p₁ u else 0) / c₁ +
          (∑ u, if u a = ua then q.pmf u * p₂ u else 0) / c₂ +
          (∑ u, if u a = ua then q.pmf u * p₃ u else 0) / c₃ := by
        simp only [Finset.sum_div, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _
        by_cases hua : u a = ua
        · simp only [hua, ↓reduceIte]; rw [hqf u]; ring
        · simp [hua]
      have hp3_ua : ∑ u, (if u a = ua then q.pmf u * p₃ u else 0) = 0 := by
        have : ∑ u, (if u a = ua then q.pmf u * p₃ u else 0) =
            ∑ ub : Bool, ∑ u, if u a = ua ∧ u b = ub then q.pmf u * p₃ u else 0 := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _
          by_cases hua : u a = ua
          · rw [Finset.sum_eq_single (u b)]
            · simp [hua]
            · intro ub _ hne; simp [hua, hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [hua]
        rw [this]; exact Finset.sum_eq_zero (fun ub _ => sum_sub_condExp2_cond q p a b ua ub)
      rw [h1, sum_condExp2_sub_condExp1_cond q p a b ua, hp3_ua, zero_div, zero_div, add_zero, add_zero]
      rw [Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl; intro u _
      by_cases hua : u a = ua
      · simp only [hua, ↓reduceIte, p₁]; ring
      · simp [hua]
    have hce2_f : ∀ ua ub, (∑ u, if u a = ua ∧ u b = ub then q.pmf u else 0) * condExp2 q f a b ua ub =
        (∑ u, if u a = ua ∧ u b = ub then q.pmf u else 0) *
          ((condExp1 q p a ua - pbar) / c₁ + (condExp2 q p a b ua ub - condExp1 q p a ua) / c₂) := by
      intro ua ub; rw [qab_mul_condExp2]
      have h1 : ∑ u, (if u a = ua ∧ u b = ub then q.pmf u * f u else 0) =
          (∑ u, if u a = ua ∧ u b = ub then q.pmf u * (p₁ u / c₁ + p₂ u / c₂) else 0) +
          (∑ u, if u a = ua ∧ u b = ub then q.pmf u * p₃ u else 0) / c₃ := by
        simp only [Finset.sum_div, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _
        by_cases huab : u a = ua ∧ u b = ub
        · simp only [huab, and_self, ↓reduceIte]; rw [hqf u]; ring
        · simp [huab]
      rw [h1, sum_sub_condExp2_cond q p a b ua ub, zero_div, add_zero, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u _
      by_cases huab : u a = ua ∧ u b = ub
      · simp [p₁, p₂, huab.1, huab.2]
      · simp [huab]
    have hM1 : ∑ u, q.pmf u * condExp1 q f a (u a) ^ 2 = N1 / c₁ ^ 2 := by
      rw [sum_split_a a (fun u => q.pmf u * condExp1 q f a (u a) ^ 2)]
      rw [show N1 / c₁ ^ 2 = ∑ u, q.pmf u * (p₁ u / c₁) ^ 2 by simp only [N1, Finset.sum_div]; apply Finset.sum_congr rfl; intro u _; ring]
      rw [sum_split_a a (fun u => q.pmf u * (p₁ u / c₁) ^ 2)]
      apply Finset.sum_congr rfl; intro ua _
      have h1 : ∑ u, (if u a = ua then q.pmf u * condExp1 q f a (u a) ^ 2 else 0) =
          (∑ u, if u a = ua then q.pmf u else 0) * condExp1 q f a ua ^ 2 := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
        by_cases hua : u a = ua <;> simp [hua]
      have h2 : ∑ u, (if u a = ua then q.pmf u * (p₁ u / c₁) ^ 2 else 0) =
          (∑ u, if u a = ua then q.pmf u else 0) * ((condExp1 q p a ua - pbar) / c₁) ^ 2 := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
        by_cases hua : u a = ua <;> simp [p₁, hua]
      rw [h1, h2]
      by_cases hqa : ∑ u, (if u a = ua then q.pmf u else 0) = 0
      · simp [hqa]
      · have hEq := mul_left_cancel₀ hqa (hce1_f ua)
        rw [hEq]
    have hM12 : (∑ u, q.pmf u * condExp1 q f a (u a) ^ 2) +
        (∑ u, q.pmf u * (condExp2 q f a b (u a) (u b) - condExp1 q f a (u a)) ^ 2) =
        N1 / c₁ ^ 2 + N2 / c₂ ^ 2 := by
      have hf12 : ∑ u, q.pmf u * (condExp1 q f a (u a) * (condExp2 q f a b (u a) (u b) - condExp1 q f a (u a))) = 0 :=
        orth_1a q a (fun u => condExp1 q f a (u a)) _ (fun _ _ h => by simp [h]) (sum_condExp2_sub_condExp1_cond q f a b)
      have hL : (∑ u, q.pmf u * condExp1 q f a (u a) ^ 2) +
          (∑ u, q.pmf u * (condExp2 q f a b (u a) (u b) - condExp1 q f a (u a)) ^ 2) =
          ∑ u, q.pmf u * condExp2 q f a b (u a) (u b) ^ 2 := by
        have : ∑ u, q.pmf u * condExp2 q f a b (u a) (u b) ^ 2 =
            (∑ u, q.pmf u * condExp1 q f a (u a) ^ 2) +
            (∑ u, q.pmf u * (condExp2 q f a b (u a) (u b) - condExp1 q f a (u a)) ^ 2) +
            2 * ∑ u, q.pmf u * (condExp1 q f a (u a) * (condExp2 q f a b (u a) (u b) - condExp1 q f a (u a))) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro u _; ring
        rw [this, hf12, mul_zero, add_zero]
      have hR : N1 / c₁ ^ 2 + N2 / c₂ ^ 2 = ∑ u, q.pmf u * (p₁ u / c₁ + p₂ u / c₂) ^ 2 := by
        have : ∑ u, q.pmf u * (p₁ u / c₁ + p₂ u / c₂) ^ 2 =
            N1 / c₁ ^ 2 + N2 / c₂ ^ 2 + (2 / (c₁ * c₂)) * ∑ u, q.pmf u * (p₁ u * p₂ u) := by
          simp only [N1, N2, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro u _; ring
        rw [this, horth12, mul_zero, add_zero]
      rw [hL, hR, sum_split_ab a b (fun u => q.pmf u * condExp2 q f a b (u a) (u b) ^ 2),
          sum_split_ab a b (fun u => q.pmf u * (p₁ u / c₁ + p₂ u / c₂) ^ 2)]
      apply Finset.sum_congr rfl; intro ua _
      apply Finset.sum_congr rfl; intro ub _
      have h1 : ∑ u, (if u a = ua ∧ u b = ub then q.pmf u * condExp2 q f a b (u a) (u b) ^ 2 else 0) =
          (∑ u, if u a = ua ∧ u b = ub then q.pmf u else 0) * condExp2 q f a b ua ub ^ 2 := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
        by_cases h : u a = ua ∧ u b = ub
        · simp [h.1, h.2]
        · simp [h]
      have h2 : ∑ u, (if u a = ua ∧ u b = ub then q.pmf u * (p₁ u / c₁ + p₂ u / c₂) ^ 2 else 0) =
          (∑ u, if u a = ua ∧ u b = ub then q.pmf u else 0) *
            ((condExp1 q p a ua - pbar) / c₁ + (condExp2 q p a b ua ub - condExp1 q p a ua) / c₂) ^ 2 := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
        by_cases h : u a = ua ∧ u b = ub
        · simp [p₁, p₂, h.1, h.2]
        · simp [h]
      rw [h1, h2]
      by_cases hqab : ∑ u, (if u a = ua ∧ u b = ub then q.pmf u else 0) = 0
      · simp [hqab]
      · rw [mul_left_cancel₀ hqab (hce2_f ua ub)]
    have hM123 : (∑ u, q.pmf u * condExp1 q f a (u a) ^ 2) +
        (∑ u, q.pmf u * (condExp2 q f a b (u a) (u b) - condExp1 q f a (u a)) ^ 2) +
        (∑ u, q.pmf u * (f u - condExp2 q f a b (u a) (u b)) ^ 2) =
        N1 / c₁ ^ 2 + N2 / c₂ ^ 2 + N3 / c₃ ^ 2 := by
      have hf12 : ∑ u, q.pmf u * (condExp1 q f a (u a) * (condExp2 q f a b (u a) (u b) - condExp1 q f a (u a))) = 0 :=
        orth_1a q a (fun u => condExp1 q f a (u a)) _ (fun _ _ h => by simp [h]) (sum_condExp2_sub_condExp1_cond q f a b)
      have hf13 : ∑ u, q.pmf u * (condExp1 q f a (u a) * (f u - condExp2 q f a b (u a) (u b))) = 0 :=
        orth_2ab q hab (fun u => condExp1 q f a (u a)) _ (fun _ _ h _ => by simp [h]) (sum_sub_condExp2_cond q f a b)
      have hf23 : ∑ u, q.pmf u * ((condExp2 q f a b (u a) (u b) - condExp1 q f a (u a)) * (f u - condExp2 q f a b (u a) (u b))) = 0 :=
        orth_2ab q hab _ _ (fun _ _ h1 h2 => by simp [h1, h2]) (sum_sub_condExp2_cond q f a b)
      have hL : (∑ u, q.pmf u * condExp1 q f a (u a) ^ 2) +
          (∑ u, q.pmf u * (condExp2 q f a b (u a) (u b) - condExp1 q f a (u a)) ^ 2) +
          (∑ u, q.pmf u * (f u - condExp2 q f a b (u a) (u b)) ^ 2) = ∑ u, q.pmf u * f u ^ 2 := by
        have : ∑ u, q.pmf u * f u ^ 2 =
            (∑ u, q.pmf u * condExp1 q f a (u a) ^ 2) +
            (∑ u, q.pmf u * (condExp2 q f a b (u a) (u b) - condExp1 q f a (u a)) ^ 2) +
            (∑ u, q.pmf u * (f u - condExp2 q f a b (u a) (u b)) ^ 2) +
            2 * (∑ u, q.pmf u * (condExp1 q f a (u a) * (condExp2 q f a b (u a) (u b) - condExp1 q f a (u a)))) +
            2 * (∑ u, q.pmf u * (condExp1 q f a (u a) * (f u - condExp2 q f a b (u a) (u b)))) +
            2 * (∑ u, q.pmf u * ((condExp2 q f a b (u a) (u b) - condExp1 q f a (u a)) * (f u - condExp2 q f a b (u a) (u b)))) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro u _; ring
        rw [this, hf12, hf13, hf23]; ring
      have hR : N1 / c₁ ^ 2 + N2 / c₂ ^ 2 + N3 / c₃ ^ 2 = ∑ u, q.pmf u * (p₁ u / c₁ + p₂ u / c₂ + p₃ u / c₃) ^ 2 := by
        have : ∑ u, q.pmf u * (p₁ u / c₁ + p₂ u / c₂ + p₃ u / c₃) ^ 2 =
            N1 / c₁ ^ 2 + N2 / c₂ ^ 2 + N3 / c₃ ^ 2 +
            (2 / (c₁ * c₂)) * (∑ u, q.pmf u * (p₁ u * p₂ u)) +
            (2 / (c₁ * c₃)) * (∑ u, q.pmf u * (p₁ u * p₃ u)) +
            (2 / (c₂ * c₃)) * (∑ u, q.pmf u * (p₂ u * p₃ u)) := by
          simp only [N1, N2, N3, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro u _; ring
        rw [this, horth12, horth13, horth23]; ring
      rw [hL, hR]; apply Finset.sum_congr rfl; intro u _
      by_cases hqu : 0 < q.pmf u
      · have hfeq := mul_left_cancel₀ hqu.ne' (hqf u); rw [hfeq]
      · have hq0 : q.pmf u = 0 := le_antisymm (not_lt.mp hqu) (q.nonneg u); simp [hq0]
    rw [hLHS_T q v hv_sum, hTv_S] at hloc_q
    unfold nestedFamily at hloc_q
    rw [Finset.sum_insert (by simp [hs12, hs13]), Finset.sum_insert (by simp [hs23]), Finset.sum_singleton] at hloc_q
    simp only [nestedWeights, ↓reduceIte, hs12.symm, hs13.symm, hs23.symm] at hloc_q
    dsimp only at hfq1 hfq2 hfq3
    rw [hfq1, hfq2, hfq3, hM123, hM12, hM1] at hloc_q
    have hRHS_S : (c₁ - c₂) * (N1 / c₁ ^ 2) + (c₂ - c₃) * (N1 / c₁ ^ 2 + N2 / c₂ ^ 2) +
        c₃ * (N1 / c₁ ^ 2 + N2 / c₂ ^ 2 + N3 / c₃ ^ 2) = S := by
      dsimp [S]; field_simp [hc1_pos.ne', hc2_pos.ne', hc₃.ne']; ring
    rw [← add_assoc, hRHS_S] at hloc_q
    have ⟨hp1, hp2⟩ := hpbar_in q
    have hg_pos : 0 < bernVar pbar := mul_pos hp1 (by linarith)
    have hS_le : S ≤ bernVar pbar := by
      by_cases hS0 : S = 0
      · rw [hS0]; exact hg_pos.le
      · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
        rw [div_le_iff₀ hg_pos] at hloc_q; nlinarith
    have ⟨hN1, hN2, hN3⟩ := martingale_telescoping q p hab
    dsimp only [S, N1, N2, N3] at hS_le
    rw [hN1, hN2, hN3] at hS_le
    simp only [div_eq_mul_inv] at hS_le
    linarith
  · -- Reverse direction
    intro hmv q v hv_sum hv_supp
    let p : (Fin 3 → Bool) → ℝ := fun u => (T u).pmf true
    let pbar := ∑ u, q.pmf u * p u
    let p₁ : (Fin 3 → Bool) → ℝ := fun u => condExp1 q p a (u a) - pbar
    let p₂ : (Fin 3 → Bool) → ℝ := fun u => condExp2 q p a b (u a) (u b) - condExp1 q p a (u a)
    let p₃ : (Fin 3 → Bool) → ℝ := fun u => p u - condExp2 q p a b (u a) (u b)
    let f : (Fin 3 → Bool) → ℝ := fun u => if 0 < q.pmf u then v u / q.pmf u else 0
    let f1 : (Fin 3 → Bool) → ℝ := fun u => condExp1 q f a (u a)
    let f2 : (Fin 3 → Bool) → ℝ := fun u => condExp2 q f a b (u a) (u b) - condExp1 q f a (u a)
    let f3 : (Fin 3 → Bool) → ℝ := fun u => f u - condExp2 q f a b (u a) (u b)
    have hqf_eq : ∀ u, q.pmf u * f u = v u := fun u => by
      dsimp [f]
      by_cases hqu : 0 < q.pmf u
      · simp only [hqu, ↓reduceIte]; exact mul_div_cancel₀ _ hqu.ne'
      · have hq0 : q.pmf u = 0 := le_antisymm (not_lt.mp hqu) (q.nonneg u)
        simp [hqu, hq0, hv_supp u hq0]
    have ⟨hN1, hN2, hN3⟩ := martingale_telescoping q p hab
    let N1 := ∑ u, q.pmf u * p₁ u ^ 2
    let N2 := ∑ u, q.pmf u * p₂ u ^ 2
    let N3 := ∑ u, q.pmf u * p₃ u ^ 2
    have hsumN : N1 / c₁ + N2 / c₂ + N3 / c₃ ≤ bernVar pbar := by
      have hmv_q := hmv q; dsimp only at hmv_q
      dsimp only [N1, N2, N3]; rw [hN1, hN2, hN3]; simp only [div_eq_mul_inv]; linarith
    have ⟨hfq1, hfq2, hfq3⟩ := fisherQuad_nested_decomp q v hv_supp hab
    let M1 := ∑ u, q.pmf u * f1 u ^ 2
    let M2 := ∑ u, q.pmf u * f2 u ^ 2
    let M3 := ∑ u, q.pmf u * f3 u ^ 2
    have hRHS_eq : ∑ A ∈ nestedFamily a b,
        nestedWeights a b c₁ c₂ c₃ A * fisherQuad (q.map (restrictTuple A)).pmf (margVec A v) =
        c₁ * M1 + c₂ * M2 + c₃ * M3 := by
      unfold nestedFamily
      rw [Finset.sum_insert (by simp [hs12, hs13]), Finset.sum_insert (by simp [hs23]), Finset.sum_singleton]
      simp only [nestedWeights, ↓reduceIte, hs12.symm, hs13.symm, hs23.symm, hfq1, hfq2, hfq3]
      dsimp [M1, M2, M3]; ring
    rw [hLHS_T q v hv_sum, hRHS_eq]
    have ⟨hp1, hp2⟩ := hpbar_in q
    have hg_pos : 0 < bernVar pbar := mul_pos hp1 (by linarith)
    rw [div_le_iff₀ hg_pos]
    have hTv_ip : pushVec T v true =
        (∑ u, q.pmf u * (p₁ u * f1 u)) + (∑ u, q.pmf u * (p₂ u * f2 u)) +
        (∑ u, q.pmf u * (p₃ u * f3 u)) := by
      have h1 : pushVec T v true = ∑ u, q.pmf u * ((p₁ u + p₂ u + p₃ u) * (f1 u + f2 u + f3 u)) := by
        simp only [pushVec]
        have : ∑ u, v u * p u = pbar * (∑ u, v u) + ∑ u, (p₁ u + p₂ u + p₃ u) * (q.pmf u * f u) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro u _; rw [hqf_eq u]; dsimp [p₁, p₂, p₃]; ring
        rw [this, hv_sum, mul_zero, zero_add]
        apply Finset.sum_congr rfl; intro u _; dsimp [f1, f2, f3]; ring
      rw [h1]
      have h12 := orth_1a q a p₁ f2 (fun _ _ h => by simp [p₁, h]) (sum_condExp2_sub_condExp1_cond q f a b)
      have h13 := orth_2ab q hab p₁ f3 (fun _ _ h _ => by simp [p₁, h]) (sum_sub_condExp2_cond q f a b)
      have h21 := orth_1a q a f1 p₂ (fun _ _ h => by simp [f1, h]) (sum_condExp2_sub_condExp1_cond q p a b)
      have h23 := orth_2ab q hab p₂ f3 (fun _ _ h1 h2 => by simp [p₂, h1, h2]) (sum_sub_condExp2_cond q f a b)
      have h31 := orth_2ab q hab f1 p₃ (fun _ _ h _ => by simp [f1, h]) (sum_sub_condExp2_cond q p a b)
      have h32 := orth_2ab q hab f2 p₃ (fun _ _ h1 h2 => by simp [f2, h1, h2]) (sum_sub_condExp2_cond q p a b)
      have hexp : ∑ u, q.pmf u * ((p₁ u + p₂ u + p₃ u) * (f1 u + f2 u + f3 u)) =
          (∑ u, q.pmf u * (p₁ u * f1 u)) + (∑ u, q.pmf u * (p₂ u * f2 u)) + (∑ u, q.pmf u * (p₃ u * f3 u)) +
          (∑ u, q.pmf u * (p₁ u * f2 u)) + (∑ u, q.pmf u * (p₁ u * f3 u)) +
          (∑ u, q.pmf u * (f1 u * p₂ u)) + (∑ u, q.pmf u * (p₂ u * f3 u)) +
          (∑ u, q.pmf u * (f1 u * p₃ u)) + (∑ u, q.pmf u * (f2 u * p₃ u)) := by
        simp_rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro u _; ring
      rw [hexp, h12, h13, h21, h23, h31, h32]; ring
    have hcs_ip : ∀ (g h : (Fin 3 → Bool) → ℝ),
        (∑ u, q.pmf u * (g u * h u)) ^ 2 ≤ (∑ u, q.pmf u * g u ^ 2) * (∑ u, q.pmf u * h u ^ 2) := by
      intro g h
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun u => Real.sqrt (q.pmf u) * g u) (fun u => Real.sqrt (q.pmf u) * h u)
      have h1 : ∑ u, (Real.sqrt (q.pmf u) * g u) * (Real.sqrt (q.pmf u) * h u) =
          ∑ u, q.pmf u * (g u * h u) := by
        apply Finset.sum_congr rfl; intro u _
        calc (Real.sqrt (q.pmf u) * g u) * (Real.sqrt (q.pmf u) * h u)
            = (Real.sqrt (q.pmf u) * Real.sqrt (q.pmf u)) * (g u * h u) := by ring
          _ = q.pmf u * (g u * h u) := by rw [Real.mul_self_sqrt (q.nonneg u)]
      have h2 : ∑ u, (Real.sqrt (q.pmf u) * g u) ^ 2 = ∑ u, q.pmf u * g u ^ 2 := by
        apply Finset.sum_congr rfl; intro u _; rw [mul_pow, Real.sq_sqrt (q.nonneg u)]
      have h3 : ∑ u, (Real.sqrt (q.pmf u) * h u) ^ 2 = ∑ u, q.pmf u * h u ^ 2 := by
        apply Finset.sum_congr rfl; intro u _; rw [mul_pow, Real.sq_sqrt (q.nonneg u)]
      rw [h1, h2, h3] at hcs; exact hcs
    have hM1_nn : 0 ≤ M1 := Finset.sum_nonneg (fun u _ => mul_nonneg (q.nonneg u) (sq_nonneg _))
    have hM2_nn : 0 ≤ M2 := Finset.sum_nonneg (fun u _ => mul_nonneg (q.nonneg u) (sq_nonneg _))
    have hM3_nn : 0 ≤ M3 := Finset.sum_nonneg (fun u _ => mul_nonneg (q.nonneg u) (sq_nonneg _))
    have hN1_nn : 0 ≤ N1 := Finset.sum_nonneg (fun u _ => mul_nonneg (q.nonneg u) (sq_nonneg _))
    have hN2_nn : 0 ≤ N2 := Finset.sum_nonneg (fun u _ => mul_nonneg (q.nonneg u) (sq_nonneg _))
    have hN3_nn : 0 ≤ N3 := Finset.sum_nonneg (fun u _ => mul_nonneg (q.nonneg u) (sq_nonneg _))
    have ha1 : |∑ u, q.pmf u * (p₁ u * f1 u)| ≤ Real.sqrt (N1 / c₁) * Real.sqrt (c₁ * M1) := by
      rw [← Real.sqrt_mul (div_nonneg hN1_nn hc1_pos.le)]; apply Real.abs_le_sqrt
      have : N1 / c₁ * (c₁ * M1) = N1 * M1 := by field_simp [hc1_pos.ne']
      rw [this]; exact hcs_ip p₁ f1
    have ha2 : |∑ u, q.pmf u * (p₂ u * f2 u)| ≤ Real.sqrt (N2 / c₂) * Real.sqrt (c₂ * M2) := by
      rw [← Real.sqrt_mul (div_nonneg hN2_nn hc2_pos.le)]; apply Real.abs_le_sqrt
      have : N2 / c₂ * (c₂ * M2) = N2 * M2 := by field_simp [hc2_pos.ne']
      rw [this]; exact hcs_ip p₂ f2
    have ha3 : |∑ u, q.pmf u * (p₃ u * f3 u)| ≤ Real.sqrt (N3 / c₃) * Real.sqrt (c₃ * M3) := by
      rw [← Real.sqrt_mul (div_nonneg hN3_nn hc₃.le)]; apply Real.abs_le_sqrt
      have : N3 / c₃ * (c₃ * M3) = N3 * M3 := by field_simp [hc₃.ne']
      rw [this]; exact hcs_ip p₃ f3
    have habs : |pushVec T v true| ≤
        Real.sqrt (N1 / c₁) * Real.sqrt (c₁ * M1) +
        Real.sqrt (N2 / c₂) * Real.sqrt (c₂ * M2) +
        Real.sqrt (N3 / c₃) * Real.sqrt (c₃ * M3) := by
      rw [hTv_ip]
      have h1 := abs_add_le ((∑ u, q.pmf u * (p₁ u * f1 u)) + ∑ u, q.pmf u * (p₂ u * f2 u))
        (∑ u, q.pmf u * (p₃ u * f3 u))
      have h2 := abs_add_le (∑ u, q.pmf u * (p₁ u * f1 u)) (∑ u, q.pmf u * (p₂ u * f2 u))
      linarith
    have hsq : (pushVec T v true) ^ 2 ≤
        (Real.sqrt (N1 / c₁) * Real.sqrt (c₁ * M1) +
         Real.sqrt (N2 / c₂) * Real.sqrt (c₂ * M2) +
         Real.sqrt (N3 / c₃) * Real.sqrt (c₃ * M3)) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (pushVec T v true)]) habs
    have hcs3 : (Real.sqrt (N1 / c₁) * Real.sqrt (c₁ * M1) +
         Real.sqrt (N2 / c₂) * Real.sqrt (c₂ * M2) +
         Real.sqrt (N3 / c₃) * Real.sqrt (c₃ * M3)) ^ 2 ≤
        (N1 / c₁ + N2 / c₂ + N3 / c₃) * (c₁ * M1 + c₂ * M2 + c₃ * M3) := by
      have hsq1 := Real.sq_sqrt (div_nonneg hN1_nn hc1_pos.le)
      have hsq2 := Real.sq_sqrt (div_nonneg hN2_nn hc2_pos.le)
      have hsq3 := Real.sq_sqrt (div_nonneg hN3_nn hc₃.le)
      have hsqm1 := Real.sq_sqrt (mul_nonneg hc1_pos.le hM1_nn)
      have hsqm2 := Real.sq_sqrt (mul_nonneg hc2_pos.le hM2_nn)
      have hsqm3 := Real.sq_sqrt (mul_nonneg hc₃.le hM3_nn)
      have hgen : ∀ x1 x2 x3 y1 y2 y3 : ℝ,
          (x1 * y1 + x2 * y2 + x3 * y3) ^ 2 ≤
            (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := fun x1 x2 x3 y1 y2 y3 => by
        have hnn : 0 ≤ (x1 * y2 - x2 * y1) ^ 2 + (x1 * y3 - x3 * y1) ^ 2 + (x2 * y3 - x3 * y2) ^ 2 := by
          positivity
        have hid : (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) -
            (x1 * y1 + x2 * y2 + x3 * y3) ^ 2 =
            (x1 * y2 - x2 * y1) ^ 2 + (x1 * y3 - x3 * y1) ^ 2 + (x2 * y3 - x3 * y2) ^ 2 := by ring
        linarith
      have h := hgen (Real.sqrt (N1 / c₁)) (Real.sqrt (N2 / c₂)) (Real.sqrt (N3 / c₃))
        (Real.sqrt (c₁ * M1)) (Real.sqrt (c₂ * M2)) (Real.sqrt (c₃ * M3))
      rw [hsq1, hsq2, hsq3, hsqm1, hsqm2, hsqm3] at h
      exact h
    have hR_nn : 0 ≤ c₁ * M1 + c₂ * M2 + c₃ * M3 := by positivity
    calc
      (pushVec T v true) ^ 2
          ≤ (N1 / c₁ + N2 / c₂ + N3 / c₃) * (c₁ * M1 + c₂ * M2 + c₃ * M3) := hsq.trans hcs3
      _ ≤ bernVar pbar * (c₁ * M1 + c₂ * M2 + c₃ * M3) := mul_le_mul_of_nonneg_right hsumN hR_nn
      _ = (c₁ * M1 + c₂ * M2 + c₃ * M3) * bernVar pbar := by ring

/-- Cell quadratic `h_{u_a, u_b}(t)` of Theorem 2(2). -/
noncomputable def cellQuad (c₂ c₃ L R t : ℝ) : ℝ :=
  (c₃⁻¹ - c₂⁻¹) * t ^ 2 + ((1 - L - R) / c₃ - (c₃⁻¹ - c₂⁻¹)) * t + L * R / c₃

/-- **Theorem 2 (Part 2: Jensen-Quadratic Certificate Criterion).** -/
theorem jensen_quadratic_kl_sdpi
    (T : Channel (Fin 3 → Bool) Bool)
    (hp_pos : ∀ u, 0 < (T u).pmf true) (hp_lt1 : ∀ u, (T u).pmf true < 1)
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {c₁ c₂ c₃ : ℝ} (hc₃ : 0 < c₃) (hc₂ : c₃ ≤ c₂) (hc₁ : c₂ ≤ c₁)
    (L R : Bool → Bool → ℝ)
    (hLR_le : ∀ ua ub, L ua ub ≤ R ua ub)
    (hLR_vals : ∀ u : Fin 3 → Bool,
      (T u).pmf true = L (u a) (u b) ∨ (T u).pmf true = R (u a) (u b))
    (ψ : Bool → ConvexQuadratic) (Ψ : ConvexQuadratic)
    (ha_cond : ∀ ua ub t, L ua ub ≤ t → t ≤ R ua ub →
      (ψ ua).eval t ≤ cellQuad c₂ c₃ (L ua ub) (R ua ub) t)
    (hb_cond : ∀ ua t, min (L ua false) (L ua true) ≤ t → t ≤ max (R ua false) (R ua true) →
      Ψ.eval t ≤ (ψ ua).eval t - (c₂⁻¹ - c₁⁻¹) * bernVar t)
    (hc_cond : ∀ t, min (min (L false false) (L false true)) (min (L true false) (L true true)) ≤ t →
      t ≤ max (max (R false false) (R false true)) (max (R true false) (R true true)) →
      (c₁⁻¹ - 1) * bernVar t ≤ Ψ.eval t) :
    GlobalMiIneq T (nestedFamily a b) (nestedWeights a b c₁ c₂ c₃) := by
  rw [martingale_variance_kl_sdpi_iff T hp_pos hp_lt1 hab hac hbc hc₃ hc₂ hc₁]
  intro q
  let p : (Fin 3 → Bool) → ℝ := fun u => (T u).pmf true
  let pbar := ∑ u, q.pmf u * p u
  have h2pt : ∀ u : Fin 3 → Bool,
      bernVar (p u) = (1 - L (u a) (u b) - R (u a) (u b)) * p u + L (u a) (u b) * R (u a) (u b) := by
    intro u; unfold bernVar
    rcases hLR_vals u with hL | hR
    · dsimp [p]; rw [hL]; ring
    · dsimp [p]; rw [hR]; ring
  have hmu2_range : ∀ ua ub,
      0 < (∑ u : Fin 3 → Bool, if u a = ua ∧ u b = ub then q.pmf u else 0) →
      L ua ub ≤ condExp2 q p a b ua ub ∧ condExp2 q p a b ua ub ≤ R ua ub := by
    intro ua ub hqab; unfold condExp2; simp only [hqab, ↓reduceIte]
    constructor
    · rw [le_div_iff₀ hqab, Finset.mul_sum]; apply Finset.sum_le_sum; intro u _
      split_ifs with huab
      · have hpu : L ua ub ≤ p u := by
          rcases hLR_vals u with h | h
          · rw [← huab.1, ← huab.2]; exact h.symm.le
          · rw [← huab.1, ← huab.2]; exact (hLR_le _ _).trans h.symm.le
        have := mul_le_mul_of_nonneg_left hpu (q.nonneg u); linarith
      · simp
    · rw [div_le_iff₀ hqab, Finset.mul_sum]; apply Finset.sum_le_sum; intro u _
      split_ifs with huab
      · have hpu : p u ≤ R ua ub := by
          rcases hLR_vals u with h | h
          · rw [← huab.1, ← huab.2]; exact h.le.trans (hLR_le _ _)
          · rw [← huab.1, ← huab.2]; exact h.le
        have := mul_le_mul_of_nonneg_left hpu (q.nonneg u); linarith
      · simp
  -- Step 1
  have hstep1 : ∑ u, q.pmf u * (ψ (u a)).eval (condExp2 q p a b (u a) (u b)) ≤
      c₃⁻¹ * (∑ u, q.pmf u * bernVar (p u)) -
        (c₃⁻¹ - c₂⁻¹) * (∑ u, q.pmf u * bernVar (condExp2 q p a b (u a) (u b))) := by
    rw [sum_split_ab a b (fun u => q.pmf u * (ψ (u a)).eval (condExp2 q p a b (u a) (u b))),
        sum_split_ab a b (fun u => q.pmf u * bernVar (p u)),
        sum_split_ab a b (fun u => q.pmf u * bernVar (condExp2 q p a b (u a) (u b)))]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro ua _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro ub _
    let qab := ∑ u : Fin 3 → Bool, if u a = ua ∧ u b = ub then q.pmf u else 0
    by_cases hqab : 0 < qab
    · have hmu := hmu2_range ua ub hqab
      have ha := ha_cond ua ub (condExp2 q p a b ua ub) hmu.1 hmu.2
      have hLHS : ∑ u, (if u a = ua ∧ u b = ub then q.pmf u * (ψ (u a)).eval (condExp2 q p a b (u a) (u b)) else 0) =
          qab * (ψ ua).eval (condExp2 q p a b ua ub) := by
        dsimp [qab]; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
        by_cases huab : u a = ua ∧ u b = ub
        · simp [huab.1, huab.2]
        · simp [huab]
      have hR2 : ∑ u, (if u a = ua ∧ u b = ub then q.pmf u * bernVar (condExp2 q p a b (u a) (u b)) else 0) =
          qab * bernVar (condExp2 q p a b ua ub) := by
        dsimp [qab]; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
        by_cases huab : u a = ua ∧ u b = ub
        · simp [huab.1, huab.2]
        · simp [huab]
      have hR1 : ∑ u, (if u a = ua ∧ u b = ub then q.pmf u * bernVar (p u) else 0) =
          qab * ((1 - L ua ub - R ua ub) * condExp2 q p a b ua ub + L ua ub * R ua ub) := by
        have hsum_p := (qab_mul_condExp2 q p a b ua ub).symm
        calc
          ∑ u, (if u a = ua ∧ u b = ub then q.pmf u * bernVar (p u) else 0)
              = (1 - L ua ub - R ua ub) * (∑ u, if u a = ua ∧ u b = ub then q.pmf u * p u else 0) +
                (L ua ub * R ua ub) * qab := by
            dsimp [qab]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro u _
            by_cases huab : u a = ua ∧ u b = ub
            · simp only [huab, and_self, ↓reduceIte]; rw [h2pt u, huab.1, huab.2]; ring
            · simp [huab]
          _ = qab * ((1 - L ua ub - R ua ub) * condExp2 q p a b ua ub + L ua ub * R ua ub) := by
            rw [hsum_p]; ring
      rw [hLHS, hR1, hR2]
      have hcell : c₃⁻¹ * ((1 - L ua ub - R ua ub) * condExp2 q p a b ua ub + L ua ub * R ua ub) -
          (c₃⁻¹ - c₂⁻¹) * bernVar (condExp2 q p a b ua ub) =
          cellQuad c₂ c₃ (L ua ub) (R ua ub) (condExp2 q p a b ua ub) := by
        unfold cellQuad bernVar; field_simp [hc₃.ne']; ring
      calc
        qab * (ψ ua).eval (condExp2 q p a b ua ub)
            ≤ qab * cellQuad c₂ c₃ (L ua ub) (R ua ub) (condExp2 q p a b ua ub) :=
          mul_le_mul_of_nonneg_left ha hqab.le
        _ = c₃⁻¹ * (qab * ((1 - L ua ub - R ua ub) * condExp2 q p a b ua ub + L ua ub * R ua ub)) -
              (c₃⁻¹ - c₂⁻¹) * (qab * bernVar (condExp2 q p a b ua ub)) := by
          rw [← hcell]; ring
    · have hqab0 : qab = 0 :=
        le_antisymm (not_lt.mp hqab) (Finset.sum_nonneg (fun u _ => by split_ifs; exact q.nonneg u; exact le_rfl))
      have hqab_each : ∀ u, (if u a = ua ∧ u b = ub then q.pmf u else 0) = 0 := fun u =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun u' _ => by
          by_cases h' : u' a = ua ∧ u' b = ub
          · simp [h', q.nonneg u']
          · simp [h'])).mp hqab0 u (Finset.mem_univ u)
      have hzero : ∀ (F : (Fin 3 → Bool) → ℝ),
          ∑ u, (if u a = ua ∧ u b = ub then q.pmf u * F u else 0) = 0 := by
        intro F; apply Finset.sum_eq_zero; intro u _
        by_cases huab : u a = ua ∧ u b = ub
        · have hqu0 : q.pmf u = 0 := by simpa [huab] using hqab_each u
          simp [huab, hqu0]
        · simp [huab]
      rw [hzero, hzero, hzero]; norm_num
  -- Step 2
  have hstep2 : ∑ u, q.pmf u * Ψ.eval (condExp1 q p a (u a)) ≤
      (∑ u, q.pmf u * (ψ (u a)).eval (condExp2 q p a b (u a) (u b))) -
        (c₂⁻¹ - c₁⁻¹) * (∑ u, q.pmf u * bernVar (condExp1 q p a (u a))) := by
    rw [sum_split_a a (fun u => q.pmf u * Ψ.eval (condExp1 q p a (u a))),
        sum_split_a a (fun u => q.pmf u * (ψ (u a)).eval (condExp2 q p a b (u a) (u b))),
        sum_split_a a (fun u => q.pmf u * bernVar (condExp1 q p a (u a)))]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro ua _
    let qa := ∑ u : Fin 3 → Bool, if u a = ua then q.pmf u else 0
    by_cases hqa : 0 < qa
    · let w : (Fin 3 → Bool) → ℝ := fun u => (if u a = ua then q.pmf u else 0) / qa
      have hw_nn : ∀ u, 0 ≤ w u := fun u => div_nonneg (by split_ifs; exact q.nonneg u; exact le_rfl) hqa.le
      have hw_sum : ∑ u, w u = 1 := by simp only [w, ← Finset.sum_div]; exact div_self hqa.ne'
      have hE_mu2 : ∑ u, w u * condExp2 q p a b (u a) (u b) = condExp1 q p a ua := by
        have hdiff := sum_condExp2_sub_condExp1_cond q p a b ua
        have h1 : ∑ u, (if u a = ua then q.pmf u * condExp2 q p a b (u a) (u b) else 0) =
            ∑ u, (if u a = ua then q.pmf u * condExp1 q p a (u a) else 0) := by
          have : ∑ u, (if u a = ua then q.pmf u * (condExp2 q p a b (u a) (u b) - condExp1 q p a (u a)) else 0) =
              (∑ u, if u a = ua then q.pmf u * condExp2 q p a b (u a) (u b) else 0) -
              (∑ u, if u a = ua then q.pmf u * condExp1 q p a (u a) else 0) := by
            rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
          linarith
        have h2 : ∑ u, (if u a = ua then q.pmf u * condExp1 q p a (u a) else 0) = qa * condExp1 q p a ua := by
          dsimp [qa]; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
          by_cases hua : u a = ua <;> simp [hua]
        have h3 : ∑ u, w u * condExp2 q p a b (u a) (u b) =
            (∑ u, if u a = ua then q.pmf u * condExp2 q p a b (u a) (u b) else 0) / qa := by
          simp only [w, Finset.sum_div]; apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
        rw [h3, h1, h2, mul_div_cancel_left₀ _ hqa.ne']
      have hjen := (ψ ua).jensen w hw_nn hw_sum (fun u => condExp2 q p a b (u a) (u b))
      rw [hE_mu2] at hjen
      have hmu1_range : min (L ua false) (L ua true) ≤ condExp1 q p a ua ∧
          condExp1 q p a ua ≤ max (R ua false) (R ua true) := by
        have hqa' : 0 < ∑ u : Fin 3 → Bool, if u a = ua then q.pmf u else 0 := hqa
        unfold condExp1; rw [if_pos hqa']
        constructor
        · rw [le_div_iff₀ hqa', Finset.mul_sum]; apply Finset.sum_le_sum; intro u _
          split_ifs with hua
          · have hpu : min (L ua false) (L ua true) ≤ p u := by
              have h1 : min (L ua false) (L ua true) ≤ L ua (u b) := by cases u b <;> simp
              rcases hLR_vals u with h | h
              · rw [hua] at h; exact h1.trans h.symm.le
              · rw [hua] at h; exact h1.trans ((hLR_le _ _).trans h.symm.le)
            have := mul_le_mul_of_nonneg_left hpu (q.nonneg u); linarith
          · simp
        · rw [div_le_iff₀ hqa', Finset.mul_sum]; apply Finset.sum_le_sum; intro u _
          split_ifs with hua
          · have hpu : p u ≤ max (R ua false) (R ua true) := by
              have h1 : R ua (u b) ≤ max (R ua false) (R ua true) := by cases u b <;> simp
              rcases hLR_vals u with h | h
              · rw [hua] at h; exact (h.le.trans (hLR_le _ _)).trans h1
              · rw [hua] at h; exact h.le.trans h1
            have := mul_le_mul_of_nonneg_left hpu (q.nonneg u); linarith
          · simp
      have hb := hb_cond ua (condExp1 q p a ua) hmu1_range.1 hmu1_range.2
      have hL : ∑ u, (if u a = ua then q.pmf u * Ψ.eval (condExp1 q p a (u a)) else 0) =
          qa * Ψ.eval (condExp1 q p a ua) := by
        dsimp [qa]; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
        by_cases hua : u a = ua <;> simp [hua]
      have hR1 : ∑ u, (if u a = ua then q.pmf u * (ψ (u a)).eval (condExp2 q p a b (u a) (u b)) else 0) =
          qa * ∑ u, w u * (ψ ua).eval (condExp2 q p a b (u a) (u b)) := by
        simp only [w, Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
        by_cases hua : u a = ua
        · simp only [hua, ↓reduceIte]; field_simp [hqa.ne']
        · simp [hua]
      have hR2 : ∑ u, (if u a = ua then q.pmf u * bernVar (condExp1 q p a (u a)) else 0) =
          qa * bernVar (condExp1 q p a ua) := by
        dsimp [qa]; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
        by_cases hua : u a = ua <;> simp [hua]
      rw [hL, hR1, hR2]
      have hcomb : Ψ.eval (condExp1 q p a ua) ≤
          (∑ u, w u * (ψ ua).eval (condExp2 q p a b (u a) (u b))) -
            (c₂⁻¹ - c₁⁻¹) * bernVar (condExp1 q p a ua) := by linarith
      have := mul_le_mul_of_nonneg_left hcomb hqa.le
      linarith
    · have hqa0 : qa = 0 :=
        le_antisymm (not_lt.mp hqa) (Finset.sum_nonneg (fun u _ => by split_ifs; exact q.nonneg u; exact le_rfl))
      have hqa_each : ∀ u, (if u a = ua then q.pmf u else 0) = 0 := fun u =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun u' _ => by
          by_cases h' : u' a = ua
          · simp [h', q.nonneg u']
          · simp [h'])).mp hqa0 u (Finset.mem_univ u)
      have hzero : ∀ (F : (Fin 3 → Bool) → ℝ), ∑ u, (if u a = ua then q.pmf u * F u else 0) = 0 := by
        intro F; apply Finset.sum_eq_zero; intro u _
        by_cases hua : u a = ua
        · have hqu0 : q.pmf u = 0 := by simpa [hua] using hqa_each u
          simp [hua, hqu0]
        · simp [hua]
      rw [hzero, hzero, hzero]; norm_num
  -- Step 3
  have hjen3 := Ψ.jensen q.pmf q.nonneg q.sum_one (fun u => condExp1 q p a (u a))
  rw [sum_condExp1_eq] at hjen3
  have hpbar_range : min (min (L false false) (L false true)) (min (L true false) (L true true)) ≤ pbar ∧
      pbar ≤ max (max (R false false) (R false true)) (max (R true false) (R true true)) := by
    constructor
    · calc
        min (min (L false false) (L false true)) (min (L true false) (L true true))
            = ∑ u, q.pmf u * min (min (L false false) (L false true)) (min (L true false) (L true true)) := by
          rw [← Finset.sum_mul, q.sum_one, one_mul]
        _ ≤ ∑ u, q.pmf u * p u := by
          apply Finset.sum_le_sum; intro u _
          apply mul_le_mul_of_nonneg_left _ (q.nonneg u)
          have hmin : min (min (L false false) (L false true)) (min (L true false) (L true true)) ≤ L (u a) (u b) := by
            cases u a <;> cases u b <;> simp
          rcases hLR_vals u with h | h
          · exact hmin.trans h.symm.le
          · exact hmin.trans ((hLR_le _ _).trans h.symm.le)
    · calc
        ∑ u, q.pmf u * p u ≤ ∑ u, q.pmf u * max (max (R false false) (R false true)) (max (R true false) (R true true)) := by
          apply Finset.sum_le_sum; intro u _
          apply mul_le_mul_of_nonneg_left _ (q.nonneg u)
          have hmax : R (u a) (u b) ≤ max (max (R false false) (R false true)) (max (R true false) (R true true)) := by
            cases u a <;> cases u b <;> simp
          rcases hLR_vals u with h | h
          · exact (h.le.trans (hLR_le _ _)).trans hmax
          · exact h.le.trans hmax
        _ = max (max (R false false) (R false true)) (max (R true false) (R true true)) := by
          rw [← Finset.sum_mul, q.sum_one, one_mul]
  have hc := hc_cond pbar hpbar_range.1 hpbar_range.2
  linarith

/-- Sum of weights and weighted cost identities of Theorem 2(2). -/
lemma nestedWeights_sum_and_cost {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (c₁ c₂ c₃ : ℝ) (w : Fin 3 → ℝ) :
    (∑ A ∈ nestedFamily a b, nestedWeights a b c₁ c₂ c₃ A = c₁) ∧
    (∑ A ∈ nestedFamily a b, nestedWeights a b c₁ c₂ c₃ A * (∑ j ∈ A, w j) =
      c₁ * w a + c₂ * w b + c₃ * w c) := by
  have hs12 : ({a} : Finset (Fin 3)) ≠ {a, b} := by
    intro h; have : b ∈ ({a} : Finset (Fin 3)) := by rw [h]; simp
    exact hab.symm (Finset.mem_singleton.mp this)
  have hs13 : ({a} : Finset (Fin 3)) ≠ Finset.univ := by
    intro h; have : c ∈ ({a} : Finset (Fin 3)) := by rw [h]; exact Finset.mem_univ c
    exact hac.symm (Finset.mem_singleton.mp this)
  have hs23 : ({a, b} : Finset (Fin 3)) ≠ Finset.univ := by
    intro h; have : c ∈ ({a, b} : Finset (Fin 3)) := by rw [h]; exact Finset.mem_univ c
    rcases Finset.mem_insert.mp this with rfl | h'
    · exact hac rfl
    · exact hbc (Finset.mem_singleton.mp h').symm
  have huniv : (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all
  constructor
  · unfold nestedFamily
    rw [Finset.sum_insert (by simp [hs12, hs13]), Finset.sum_insert (by simp [hs23]), Finset.sum_singleton]
    simp only [nestedWeights, ↓reduceIte, hs12.symm, hs13.symm, hs23.symm]; ring
  · unfold nestedFamily
    rw [Finset.sum_insert (by simp [hs12, hs13]), Finset.sum_insert (by simp [hs23])]
    simp only [Finset.sum_singleton]
    have hw1 : nestedWeights a b c₁ c₂ c₃ {a} = c₁ - c₂ := by simp [nestedWeights]
    have hw2 : nestedWeights a b c₁ c₂ c₃ {a, b} = c₂ - c₃ := by simp [nestedWeights, hs12.symm]
    have hw3 : nestedWeights a b c₁ c₂ c₃ Finset.univ = c₃ := by simp [nestedWeights, hs13.symm, hs23.symm]
    rw [hw1, hw2, hw3, huniv, Finset.sum_pair hab,
        Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; ring

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
