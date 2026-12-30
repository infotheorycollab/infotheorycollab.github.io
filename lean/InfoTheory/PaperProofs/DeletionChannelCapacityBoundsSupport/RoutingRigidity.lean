import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.RunExtrema

/-!
# Proposition 1 (Routing Rigidity) and Multinomial Deductions `Δ₂`, `Δ₃`

Formalizes:
1. **Proposition 1 (`prop:routing-rigidity`)**: Any two-branch routing `U ∈ {1,2}^n` with
   `p₁ ≠ p₂` and conditionally independent `Bern(p_{U_j})` survivals that reproduces i.i.d.
   `Bern(p)` survivals (`p = λ p₁ + (1 - λ) p₂`) must itself be i.i.d. `Bern(λ)`.
2. Explicit formulas, nonnegativity, strict positivity (when ≥ 2 survivor shares are positive),
   and two-branch closed forms for `Δ₂(r)` and `Δ₃(r)` (Theorem 4).
-/

open scoped BigOperators
open Finset InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

/-! ### Proposition 1: Rigidity of Exact-Reproduction Routing -/

/-- Unconditional survival-mask law induced by a joint routing law `PU` on `{true, false}^n`
where branch `true` has survival probability `p₁` and branch `false` has survival probability `p₂`. -/
def routedSurvivalLaw {n : ℕ} (p₁ p₂ : ℝ) (PU : ProbDist (Fin n → Bool)) (D : Fin n → Bool) : ℝ :=
  ∑ U : Fin n → Bool, PU.pmf U *
    ∏ j : Fin n,
      if D j then (if U j then p₁ else p₂) else (if U j then 1 - p₁ else 1 - p₂)

/-- Inclusion--exclusion uniqueness on Boolean cubes: if two functions on `Fin n → Bool` have
identical upward-cone sums `∑_{U ≥ A} f(U)` for all `A : Finset (Fin n)`, they are equal. -/
private lemma eq_of_upward_cone_sums_eq {n : ℕ} (f g : (Fin n → Bool) → ℝ)
    (h : ∀ A : Finset (Fin n),
      (∑ U : Fin n → Bool, if ∀ j ∈ A, U j = true then f U else 0) =
      (∑ U : Fin n → Bool, if ∀ j ∈ A, U j = true then g U else 0)) :
    ∀ U₀ : Fin n → Bool, f U₀ = g U₀ := by
  -- Downward induction on the number of `false` coordinates of `U₀`
  have hind : ∀ k : ℕ, ∀ U₀ : Fin n → Bool,
      (Finset.univ.filter (fun j : Fin n => U₀ j = false)).card = k → f U₀ = g U₀ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro U₀ hk
      let A : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => U₀ j = true)
      have hA := h A
      -- Split both sums at U = U₀
      have hU0_mem : ∀ j ∈ A, U₀ j = true := by
        intro j hj; exact (Finset.mem_filter.mp hj).2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ U₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ U₀)] at hA
      rw [if_pos hU0_mem, if_pos hU0_mem] at hA
      -- Every other U ∈ univ.erase U₀ with (∀ j ∈ A, U j = true) has strictly fewer `false` entries than U₀
      have hrest :
          (∑ U ∈ Finset.univ.erase U₀, if ∀ j ∈ A, U j = true then f U else 0) =
          (∑ U ∈ Finset.univ.erase U₀, if ∀ j ∈ A, U j = true then g U else 0) := by
        refine Finset.sum_congr rfl (fun U hU => ?_)
        by_cases hUA : ∀ j ∈ A, U j = true
        · rw [if_pos hUA, if_pos hUA]
          have hne : U ≠ U₀ := (Finset.mem_erase.mp hU).1
          -- Show #{j | U j = false} < #{j | U₀ j = false} = k
          have hsub : Finset.univ.filter (fun j : Fin n => U j = false) ⊂
              Finset.univ.filter (fun j : Fin n => U₀ j = false) := by
            rw [Finset.ssubset_iff_of_subset]
            · -- Find j where U j ≠ U₀ j; since U ≥ U₀ on true coords, must have U₀ j = false and U j = true
              have hex : ∃ j : Fin n, U j ≠ U₀ j := by
                by_contra hall; push_neg at hall; exact hne (funext hall)
              rcases hex with ⟨j, hj⟩
              have hU0f : U₀ j = false := by
                cases h0 : U₀ j
                · rfl
                · have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
                  have := hUA j hjA
                  exact absurd (this.trans h0.symm) hj
              have hUt : U j = true := by cases h1 : U j <;> simp_all
              exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU0f⟩,
                by simp [hUt]⟩
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              cases h0 : U₀ j
              · rfl
              · have := hUA j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
                simp_all
          have hlt : (Finset.univ.filter (fun j : Fin n => U j = false)).card < k :=
            hk ▸ Finset.card_lt_card hsub
          exact ih _ hlt U rfl
        · rw [if_neg hUA, if_neg hUA]
      linarith
  intro U₀
  exact hind _ U₀ rfl

/-- **Proposition 1 (`prop:routing-rigidity`, Rigidity of Exact-Reproduction Routing):**
If `p₁ ≠ p₂`, conditional on `U ∈ {true, false}^n` the survival indicators `D_j` are independent
`Bern(p_{U_j})`, and unconditionally `D` is i.i.d. `Bern(p)` with `p = λ p₁ + (1 - λ) p₂`,
then `U` is i.i.d. `Bern(λ)`. -/
theorem prop_routing_rigidity {n : ℕ} {p₁ p₂ lam : ℝ} (hne : p₁ ≠ p₂)
    (PU : ProbDist (Fin n → Bool))
    (hrepro : ∀ D : Fin n → Bool,
      routedSurvivalLaw p₁ p₂ PU D = maskWeight (lam * p₁ + (1 - lam) * p₂) D) :
    ∀ U : Fin n → Bool, PU.pmf U = maskWeight lam U := by
  set p := lam * p₁ + (1 - lam) * p₂
  -- For every subset A ⊆ Fin n, compute ∑ D, routedSurvivalLaw D * ∏_{j ∈ A} (1_{D j} - p₂)
  have hcone : ∀ A : Finset (Fin n),
      (∑ U : Fin n → Bool, if ∀ j ∈ A, U j = true then PU.pmf U else 0) =
      (∑ U : Fin n → Bool, if ∀ j ∈ A, U j = true then maskWeight lam U else 0) := by
    intro A
    -- Evaluate LHS via the two ways of computing ∑ D, (routed D) * ∏_{j ∈ A} (1_{D j} - p₂)
    have hD_rhs :
        ∑ D : Fin n → Bool, maskWeight p D * ∏ j ∈ A, ((if D j then (1 : ℝ) else 0) - p₂) =
        (lam * (p₁ - p₂)) ^ A.card := by
      have hprod : ∀ D : Fin n → Bool,
          maskWeight p D * ∏ j ∈ A, ((if D j then (1 : ℝ) else 0) - p₂) =
          ∏ j : Fin n, (if D j then p else 1 - p) *
            (if j ∈ A then (if D j then (1 : ℝ) else 0) - p₂ else 1) := by
        intro D
        unfold maskWeight
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j ∈ A)]
        have hfilt : Finset.univ.filter (fun j : Fin n => j ∈ A) = A := by ext j; simp
        rw [hfilt]
        have h1 : ∏ j ∈ A, (if j ∈ A then (if D j then (1 : ℝ) else 0) - p₂ else 1) =
            ∏ j ∈ A, ((if D j then (1 : ℝ) else 0) - p₂) :=
          Finset.prod_congr rfl (fun j hj => by simp [hj])
        have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ A),
            (if j ∈ A then (if D j then (1 : ℝ) else 0) - p₂ else 1) = 1 :=
          Finset.prod_eq_one (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp [hj])
        rw [h1, h2, mul_one]
      simp_rw [hprod]
      rw [← Fintype.prod_sum (fun (j : Fin n) (b : Bool) =>
        (if b then p else 1 - p) * (if j ∈ A then (if b then (1 : ℝ) else 0) - p₂ else 1))]
      have hfactor : ∀ j : Fin n,
          ∑ b : Bool, (if b then p else 1 - p) *
            (if j ∈ A then (if b then (1 : ℝ) else 0) - p₂ else 1) =
          if j ∈ A then lam * (p₁ - p₂) else 1 := by
        intro j
        rw [Fintype.sum_bool]
        by_cases hj : j ∈ A
        · simp [hj, p]; ring
        · simp [hj]
      simp_rw [hfactor]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j ∈ A)]
      have hfilt : Finset.univ.filter (fun j : Fin n => j ∈ A) = A := by ext j; simp
      rw [hfilt]
      have h1 : ∏ j ∈ A, (if j ∈ A then lam * (p₁ - p₂) else 1) = (lam * (p₁ - p₂)) ^ A.card := by
        calc ∏ j ∈ A, (if j ∈ A then lam * (p₁ - p₂) else 1)
            = ∏ _j ∈ A, (lam * (p₁ - p₂)) := Finset.prod_congr rfl (fun j hj => by simp [hj])
          _ = (lam * (p₁ - p₂)) ^ A.card := Finset.prod_const _
      have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ A),
          (if j ∈ A then lam * (p₁ - p₂) else 1) = 1 :=
        Finset.prod_eq_one (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [hj])
      rw [h1, h2, mul_one]
    have hD_lhs :
        ∑ D : Fin n → Bool, routedSurvivalLaw p₁ p₂ PU D * ∏ j ∈ A, ((if D j then (1 : ℝ) else 0) - p₂) =
        (p₁ - p₂) ^ A.card * ∑ U : Fin n → Bool, if ∀ j ∈ A, U j = true then PU.pmf U else 0 := by
      unfold routedSurvivalLaw
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun U _ => ?_)
      have hpull : ∀ D : Fin n → Bool,
          PU.pmf U * (∏ j : Fin n, if D j then (if U j then p₁ else p₂) else (if U j then 1 - p₁ else 1 - p₂)) *
            (∏ j ∈ A, ((if D j then (1 : ℝ) else 0) - p₂)) =
          PU.pmf U * ∏ j : Fin n,
            (if D j then (if U j then p₁ else p₂) else (if U j then 1 - p₁ else 1 - p₂)) *
            (if j ∈ A then (if D j then (1 : ℝ) else 0) - p₂ else 1) := by
        intro D
        rw [mul_assoc]
        congr 1
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j ∈ A)]
        have hfilt : Finset.univ.filter (fun j : Fin n => j ∈ A) = A := by ext j; simp
        rw [hfilt]
        have h1 : ∏ j ∈ A, (if j ∈ A then (if D j then (1 : ℝ) else 0) - p₂ else 1) =
            ∏ j ∈ A, ((if D j then (1 : ℝ) else 0) - p₂) :=
          Finset.prod_congr rfl (fun j hj => by simp [hj])
        have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ A),
            (if j ∈ A then (if D j then (1 : ℝ) else 0) - p₂ else 1) = 1 :=
          Finset.prod_eq_one (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [hj])
        rw [h1, h2, mul_one]
      simp_rw [hpull, ← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun (j : Fin n) (b : Bool) =>
        (if b then (if U j then p₁ else p₂) else (if U j then 1 - p₁ else 1 - p₂)) *
        (if j ∈ A then (if b then (1 : ℝ) else 0) - p₂ else 1))]
      have hfactor : ∀ j : Fin n,
          ∑ b : Bool,
            (if b then (if U j then p₁ else p₂) else (if U j then 1 - p₁ else 1 - p₂)) *
            (if j ∈ A then (if b then (1 : ℝ) else 0) - p₂ else 1) =
          if j ∈ A then (if U j then p₁ - p₂ else 0) else 1 := by
        intro j
        rw [Fintype.sum_bool]
        by_cases hj : j ∈ A <;> cases hUj : U j <;> simp [hj] <;> ring
      simp_rw [hfactor]
      by_cases hUA : ∀ j ∈ A, U j = true
      · rw [if_pos hUA]
        have hprod1 : ∏ j : Fin n, (if j ∈ A then (if U j then p₁ - p₂ else 0) else 1) =
            (p₁ - p₂) ^ A.card := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j ∈ A)]
          have hfilt : Finset.univ.filter (fun j : Fin n => j ∈ A) = A := by ext j; simp
          rw [hfilt]
          have h1 : ∏ j ∈ A, (if j ∈ A then (if U j then p₁ - p₂ else 0) else 1) = (p₁ - p₂) ^ A.card := by
            calc ∏ j ∈ A, (if j ∈ A then (if U j then p₁ - p₂ else 0) else 1)
                = ∏ _j ∈ A, (p₁ - p₂) := Finset.prod_congr rfl (fun j hj => by simp [hj, hUA j hj])
              _ = (p₁ - p₂) ^ A.card := Finset.prod_const _
          have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ A),
              (if j ∈ A then (if U j then p₁ - p₂ else 0) else 1) = 1 :=
            Finset.prod_eq_one (fun j hj => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [hj])
          rw [h1, h2, mul_one]
        rw [hprod1]; ring
      · rw [if_neg hUA, mul_zero]
        push_neg at hUA
        rcases hUA with ⟨j, hjA, hUj⟩
        have hUjf : U j = false := Bool.eq_false_iff.mpr hUj
        have hzero : ∏ i : Fin n, (if i ∈ A then (if U i then p₁ - p₂ else 0) else 1) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjA, hUjf])
        rw [hzero, mul_zero]
    have heq : (p₁ - p₂) ^ A.card * (∑ U : Fin n → Bool, if ∀ j ∈ A, U j = true then PU.pmf U else 0) =
        (lam * (p₁ - p₂)) ^ A.card := by
      rw [← hD_lhs, ← hD_rhs]
      refine Finset.sum_congr rfl (fun D _ => by rw [hrepro D])
    rw [mul_pow] at heq
    have hpow_ne : (p₁ - p₂) ^ A.card ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hne)
    have hU_cone : (∑ U : Fin n → Bool, if ∀ j ∈ A, U j = true then PU.pmf U else 0) = lam ^ A.card :=
      mul_left_cancel₀ hpow_ne (by linarith)
    -- And the upward cone of maskWeight lam is also lam ^ A.card
    have hlam_cone : (∑ U : Fin n → Bool, if ∀ j ∈ A, U j = true then maskWeight lam U else 0) =
        lam ^ A.card := by
      have h := sum_maskWeight_cylinder lam A ∅ (Finset.disjoint_empty_right A)
      simpa using h
    rw [hU_cone, hlam_cone]
  exact eq_of_upward_cone_sums_eq PU.pmf (maskWeight lam) hcone

/-! ### Fragmentation deductions `Δ₂(r)` and `Δ₃(r)` (Theorem 4) -/

/-- Pairwise run-redundancy deduction `Δ₂(r) = 1 - ∑ r_i²`. -/
def Delta2 {m : ℕ} (r : ProbDist (Fin m)) : ℝ :=
  1 - ∑ i : Fin m, (r.pmf i) ^ 2

/-- Triple run-redundancy deduction `Δ₃(r) = (1 - ∑ r_i³) log₂ 3 - 1 - ∑ r_i² + 2 ∑ r_i³`. -/
noncomputable def Delta3 {m : ℕ} (r : ProbDist (Fin m)) : ℝ :=
  (1 - ∑ i : Fin m, (r.pmf i) ^ 3) * log2 3 - 1 - ∑ i : Fin m, (r.pmf i) ^ 2 +
    2 * ∑ i : Fin m, (r.pmf i) ^ 3

lemma log2_three_gt_four_thirds : (4 : ℝ) / 3 < log2 3 := by
  unfold log2
  rw [div_lt_div_iff₀ (by norm_num) (Real.log_pos one_lt_two)]
  have h1 : (4 : ℝ) * Real.log 2 = Real.log (2 ^ 4) := by rw [Real.log_pow]; norm_num
  have h2 : (3 : ℝ) * Real.log 3 = Real.log (3 ^ 3) := by rw [Real.log_pow]; norm_num
  rw [h1, mul_comm, h2]
  exact Real.log_lt_log (by norm_num) (by norm_num)

lemma Delta2_eq_sum_pairs {m : ℕ} (r : ProbDist (Fin m)) :
    Delta2 r = ∑ i : Fin m, r.pmf i * (1 - r.pmf i) := by
  unfold Delta2
  have h : ∑ i : Fin m, r.pmf i * (1 - r.pmf i) =
      (∑ i : Fin m, r.pmf i) - ∑ i : Fin m, (r.pmf i) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [h, r.sum_one]

lemma Delta3_decomp {m : ℕ} (r : ProbDist (Fin m)) :
    Delta3 r =
      (∑ i : Fin m, (r.pmf i) ^ 2 * (1 - r.pmf i)) * (3 * log2 3 - 4) +
      (1 - 3 * (∑ i : Fin m, (r.pmf i) ^ 2) + 2 * (∑ i : Fin m, (r.pmf i) ^ 3)) * (log2 3 - 1) := by
  unfold Delta3
  have h : ∑ i : Fin m, (r.pmf i) ^ 2 * (1 - r.pmf i) =
      (∑ i : Fin m, (r.pmf i) ^ 2) - ∑ i : Fin m, (r.pmf i) ^ 3 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [h]; ring

lemma sum_distinct_triples_eq {m : ℕ} (r : ProbDist (Fin m)) :
    ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
      (if i ≠ j ∧ j ≠ k ∧ i ≠ k then r.pmf i * r.pmf j * r.pmf k else 0) =
    1 - 3 * (∑ i : Fin m, (r.pmf i) ^ 2) + 2 * (∑ i : Fin m, (r.pmf i) ^ 3) := by
  -- Inclusion--exclusion on (Fin m)^3:
  -- 1_{i,j,k distinct} = 1 - 1_{i=j} - 1_{j=k} - 1_{i=k} + 2 * 1_{i=j=k}
  have hind : ∀ i j k : Fin m,
      (if i ≠ j ∧ j ≠ k ∧ i ≠ k then (1 : ℝ) else 0) =
      1 - (if i = j then 1 else 0) - (if j = k then 1 else 0) - (if i = k then 1 else 0) +
        2 * (if i = j ∧ j = k then 1 else 0) := by
    intro i j k
    by_cases h1 : i = j <;> by_cases h2 : j = k <;> by_cases h3 : i = k <;> simp_all <;> norm_num
  have hstep :
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        (if i ≠ j ∧ j ≠ k ∧ i ≠ k then r.pmf i * r.pmf j * r.pmf k else 0) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        (r.pmf i * r.pmf j * r.pmf k -
         (if i = j then r.pmf i * r.pmf j * r.pmf k else 0) -
         (if j = k then r.pmf i * r.pmf j * r.pmf k else 0) -
         (if i = k then r.pmf i * r.pmf j * r.pmf k else 0) +
         2 * (if i = j ∧ j = k then r.pmf i * r.pmf j * r.pmf k else 0)) := by
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun k _ => ?_)))
    have := hind i j k
    by_cases h1 : i = j <;> by_cases h2 : j = k <;> by_cases h3 : i = k <;> simp_all <;> norm_num <;> ring
  rw [hstep]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have s0 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, r.pmf i * r.pmf j * r.pmf k = 1 := by
    simp_rw [← Finset.mul_sum, r.sum_one, mul_one, ← Finset.mul_sum, r.sum_one, mul_one, r.sum_one]
  have s1 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
      (if i = j then r.pmf i * r.pmf j * r.pmf k else 0) = ∑ i : Fin m, (r.pmf i) ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, ← Finset.mul_sum, r.sum_one, mul_one, sq]
    · intro j _ hj; refine Finset.sum_eq_zero (fun k _ => by simp [Ne.symm hj])
    · intro h; exact absurd (Finset.mem_univ _) h
  have s2 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
      (if j = k then r.pmf i * r.pmf j * r.pmf k else 0) = ∑ j : Fin m, (r.pmf j) ^ 2 := by
    have hinner : ∀ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        (if j = k then r.pmf i * r.pmf j * r.pmf k else 0) = r.pmf i * ∑ j : Fin m, (r.pmf j) ^ 2 := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_eq_single j]
      · simp [sq, mul_assoc]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.sum_mul, r.sum_one, one_mul]
  have s3 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
      (if i = k then r.pmf i * r.pmf j * r.pmf k else 0) = ∑ i : Fin m, (r.pmf i) ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hinner : ∀ j : Fin m, ∑ k : Fin m,
        (if i = k then r.pmf i * r.pmf j * r.pmf k else 0) = r.pmf j * (r.pmf i) ^ 2 := by
      intro j
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.sum_mul, r.sum_one, one_mul]
  have s4 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
      2 * (if i = j ∧ j = k then r.pmf i * r.pmf j * r.pmf k else 0) =
      2 * ∑ i : Fin m, (r.pmf i) ^ 3 := by
    simp_rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp; ring
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      refine Finset.sum_eq_zero (fun k _ => by simp [Ne.symm hj])
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [s0, s1, s2, s3, s4]; ring

lemma Delta2_nonneg {m : ℕ} (r : ProbDist (Fin m)) : 0 ≤ Delta2 r := by
  rw [Delta2_eq_sum_pairs]
  refine Finset.sum_nonneg (fun i _ => mul_nonneg (r.nonneg i) ?_)
  have hle : r.pmf i ≤ 1 := by
    calc r.pmf i ≤ ∑ j : Fin m, r.pmf j := Finset.single_le_sum (fun j _ => r.nonneg j) (Finset.mem_univ i)
      _ = 1 := r.sum_one
  linarith

lemma Delta3_nonneg {m : ℕ} (r : ProbDist (Fin m)) : 0 ≤ Delta3 r := by
  rw [Delta3_decomp, ← sum_distinct_triples_eq r]
  have hlog := log2_three_gt_four_thirds
  have h1 : 0 ≤ ∑ i : Fin m, (r.pmf i) ^ 2 * (1 - r.pmf i) := by
    refine Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) ?_)
    have hle : r.pmf i ≤ 1 := by
      calc r.pmf i ≤ ∑ j : Fin m, r.pmf j := Finset.single_le_sum (fun j _ => r.nonneg j) (Finset.mem_univ i)
        _ = 1 := r.sum_one
    linarith
  have h2 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
      (if i ≠ j ∧ j ≠ k ∧ i ≠ k then r.pmf i * r.pmf j * r.pmf k else 0) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (r.nonneg i) (r.nonneg j)) (r.nonneg k)
      · exact le_rfl)))
  nlinarith

lemma Delta2_Delta3_pos_of_two_pos {m : ℕ} (r : ProbDist (Fin m))
    (h2 : ∃ i j : Fin m, i ≠ j ∧ 0 < r.pmf i ∧ 0 < r.pmf j) :
    0 < Delta2 r ∧ 0 < Delta3 r := by
  rcases h2 with ⟨i, j, hij, hi, hj⟩
  have hi_lt : r.pmf i < 1 := by
    have hsum : r.pmf i + r.pmf j ≤ ∑ k : Fin m, r.pmf k := by
      have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      calc r.pmf i + r.pmf j = ∑ k ∈ ({i, j} : Finset (Fin m)), r.pmf k := (Finset.sum_pair hij).symm
        _ ≤ ∑ k : Fin m, r.pmf k := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => r.nonneg k)
    linarith [r.sum_one]
  have hD2 : 0 < Delta2 r := by
    rw [Delta2_eq_sum_pairs]
    have hle : r.pmf i * (1 - r.pmf i) ≤ ∑ k : Fin m, r.pmf k * (1 - r.pmf k) :=
      Finset.single_le_sum (fun k _ => mul_nonneg (r.nonneg k) (by
        have : r.pmf k ≤ 1 := by
          calc r.pmf k ≤ ∑ t : Fin m, r.pmf t := Finset.single_le_sum (fun t _ => r.nonneg t) (Finset.mem_univ k)
            _ = 1 := r.sum_one
        linarith)) (Finset.mem_univ i)
    have hpos : 0 < r.pmf i * (1 - r.pmf i) := mul_pos hi (by linarith)
    linarith
  have hD3 : 0 < Delta3 r := by
    rw [Delta3_decomp, ← sum_distinct_triples_eq r]
    have hlog := log2_three_gt_four_thirds
    have hterm_pos : 0 < (r.pmf i) ^ 2 * (1 - r.pmf i) := mul_pos (sq_pos_of_pos hi) (by linarith)
    have hsum_pos : 0 < ∑ k : Fin m, (r.pmf k) ^ 2 * (1 - r.pmf k) := by
      have hle : (r.pmf i) ^ 2 * (1 - r.pmf i) ≤ ∑ k : Fin m, (r.pmf k) ^ 2 * (1 - r.pmf k) :=
        Finset.single_le_sum (f := fun k : Fin m => (r.pmf k) ^ 2 * (1 - r.pmf k))
          (fun k _ => mul_nonneg (sq_nonneg (r.pmf k)) (by
            have : r.pmf k ≤ 1 := by
              calc r.pmf k ≤ ∑ t : Fin m, r.pmf t := Finset.single_le_sum (fun t _ => r.nonneg t) (Finset.mem_univ k)
                _ = 1 := r.sum_one
            linarith)) (Finset.mem_univ i)
      linarith
    have htri : 0 ≤ ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
        (if a ≠ b ∧ b ≠ c ∧ a ≠ c then r.pmf a * r.pmf b * r.pmf c else 0) :=
      Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun c _ => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (r.nonneg a) (r.nonneg b)) (r.nonneg c)
        · exact le_rfl)))
    nlinarith
  exact ⟨hD2, hD3⟩

/-- Two-branch closed forms of `Δ₂` and `Δ₃` (Theorem 4). -/
lemma Delta2_Delta3_two_branch (r : ProbDist (Fin 2)) :
    Delta2 r = 2 * r.pmf 0 * (1 - r.pmf 0) ∧
    Delta3 r = r.pmf 0 * (1 - r.pmf 0) * (3 * log2 3 - 4) := by
  have hsum : r.pmf 0 + r.pmf 1 = 1 := by
    have := r.sum_one
    rw [Fin.sum_univ_two] at this
    exact this
  have hr1 : r.pmf 1 = 1 - r.pmf 0 := by linarith
  constructor
  · unfold Delta2
    rw [Fin.sum_univ_two, hr1]
    ring
  · unfold Delta3
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hr1]
    ring

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
