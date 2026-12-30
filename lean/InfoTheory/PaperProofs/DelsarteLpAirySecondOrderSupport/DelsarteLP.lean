import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.Krawtchouk

/-!
# Delsarte's Binary LP, Box-Constrained Even-Support LP Duality, and Parity Projection

Formalizes:
- Delsarte's primal LP `delsarteLP n d` (eq. (3) of the manuscript),
- Dual polynomials `dualPoly n b i = 1 + ∑_{j=1}^n b_j P_j(t_i)`,
- Parity projection `p_{n,i} = ((1 + (-1)^i)/2) g(t_i)` and `T(g) ≥ 1/2`,
- Box-constrained even-support primal LP `boxEvenLP n d B`, attainment, weak and strong
  LP duality via Hahn–Banach separation (`geometric_hahn_banach_compact_closed`), and
- Singleton convex-combination transfer for simultaneous binomial-capped feasibility.
-/

namespace InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

open scoped BigOperators

/-- Primal feasibility for Delsarte's binary LP (eq. (3)). -/
def IsPrimalFeasible (n d : ℕ) (A : Fin (n + 1) → ℝ) : Prop :=
  A 0 = 1 ∧
  (∀ i : Fin (n + 1), 1 ≤ i.1 → i.1 < d → A i = 0) ∧
  (∀ i : Fin (n + 1), 0 ≤ A i) ∧
  (∀ j : Fin (n + 1), 1 ≤ j.1 → 0 ≤ ∑ i : Fin (n + 1), A i * normKrawtchouk n j.1 i.1)

/-- Delsarte's primal LP optimum `LP(n, d)` (eq. (3)). -/
noncomputable def delsarteLP (n d : ℕ) : ℝ :=
  sSup { M : ℝ | ∃ A : Fin (n + 1) → ℝ, IsPrimalFeasible n d A ∧ ∑ i : Fin (n + 1), A i = M }

/-- Dual polynomial `g(t_i) = 1 + ∑_{j=1}^n b_j P_j(t_i)`. -/
noncomputable def dualPoly (n : ℕ) (b : Fin n → ℝ) (i : ℕ) : ℝ :=
  1 + ∑ j : Fin n, b j * normKrawtchouk n (j.1 + 1) i

lemma dualPoly_zero (n : ℕ) (b : Fin n → ℝ) :
    dualPoly n b 0 = 1 + ∑ j : Fin n, b j := by
  unfold dualPoly
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [normKrawtchouk_zero_right (Nat.succ_le_of_lt j.2), mul_one]

/-- Even-support total variation norm `T(g) = ∑_{0 ≤ i ≤ n, i even} ν_i |g(t_i)|`. -/
noncomputable def evenTotalVar (n : ℕ) (b : Fin n → ℝ) : ℝ :=
  ∑ i ∈ (Finset.range (n + 1)).filter Even, binomWeight n i * |dualPoly n b i|

/-- Even-support positive tail mass `∑_{d ≤ i ≤ n, i even} ν_i [g(t_i)]_+`. -/
noncomputable def evenTailPos (n d : ℕ) (b : Fin n → ℝ) : ℝ :=
  ∑ i ∈ (Finset.range (n + 1)).filter (fun i => d ≤ i ∧ Even i),
    binomWeight n i * max (dualPoly n b i) 0

/-- Extended dual coefficients `b_0 = 1`, `b_j` for `1 ≤ j ≤ n`. -/
noncomputable def extDualCoeff (n : ℕ) (b : Fin n → ℝ) (j : ℕ) : ℝ :=
  if hj : j = 0 then 1
  else if hjn : j ≤ n then b ⟨j - 1, by omega⟩
  else 0

lemma dualPoly_eq_sum_ext (n : ℕ) (b : Fin n → ℝ) (i : ℕ) :
    dualPoly n b i =
      ∑ j ∈ Finset.range (n + 1), extDualCoeff n b j * normKrawtchouk n j i := by
  unfold dualPoly
  rw [Finset.sum_range_succ']
  simp only [extDualCoeff, ↓reduceDIte, normKrawtchouk_zero_left, mul_one, add_comm]
  congr 1
  rw [Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < n := Finset.mem_range.mp hj
  have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
  have hle : j + 1 ≤ n := Nat.succ_le_of_lt hj'
  simp [hj', hne, hle]

/-- Symmetrized even-projection coefficients `b̃_j = (b_j + b_{n-j}) / 2`. -/
noncomputable def symDualCoeff (n : ℕ) (b : Fin n → ℝ) (j : ℕ) : ℝ :=
  (extDualCoeff n b j + extDualCoeff n b (n - j)) / 2

lemma symDualCoeff_nonneg {n : ℕ} {b : Fin n → ℝ} (hb : ∀ j, 0 ≤ b j) (j : ℕ) :
    0 ≤ symDualCoeff n b j := by
  have hext : ∀ k, 0 ≤ extDualCoeff n b k := by
    intro k
    unfold extDualCoeff
    split_ifs
    · linarith
    · exact hb _
    · linarith
  unfold symDualCoeff
  linarith [hext j, hext (n - j)]

lemma symDualCoeff_zero_ge_half {n : ℕ} {b : Fin n → ℝ} (hb : ∀ j, 0 ≤ b j) :
    (1 : ℝ) / 2 ≤ symDualCoeff n b 0 := by
  unfold symDualCoeff
  have h0 : extDualCoeff n b 0 = 1 := by simp [extDualCoeff]
  have hn : 0 ≤ extDualCoeff n b (n - 0) := by
    unfold extDualCoeff
    split_ifs
    · linarith
    · exact hb _
    · linarith
  linarith

lemma sum_symDualCoeff (n : ℕ) (b : Fin n → ℝ) :
    ∑ j ∈ Finset.range (n + 1), symDualCoeff n b j = dualPoly n b 0 := by
  unfold symDualCoeff
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have href : ∑ j ∈ Finset.range (n + 1), extDualCoeff n b (n - j) =
      ∑ j ∈ Finset.range (n + 1), extDualCoeff n b j := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [Nat.sub_sub_self hj']
  rw [href]
  have hsum : ∑ j ∈ Finset.range (n + 1), extDualCoeff n b j = dualPoly n b 0 := by
    rw [dualPoly_eq_sum_ext]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [normKrawtchouk_zero_right hj', mul_one]
  linarith

/-- Parity projection identity:
`((1 + (-1)^i) / 2) * g(t_i) = ∑_{j=0}^n b̃_j P_j(t_i)`. -/
lemma even_proj_dualPoly {n i : ℕ} (hi : i ≤ n) (b : Fin n → ℝ) :
    (if Even i then dualPoly n b i else 0) =
      ∑ j ∈ Finset.range (n + 1), symDualCoeff n b j * normKrawtchouk n j i := by
  have hpar : (if Even i then dualPoly n b i else 0) =
      ((1 + (-1 : ℝ) ^ i) / 2) * dualPoly n b i := by
    by_cases h : Even i
    · rw [if_pos h, h.neg_one_pow]; ring
    · rw [if_neg h, (Nat.not_even_iff_odd.mp h).neg_one_pow]; ring
  rw [hpar, dualPoly_eq_sum_ext, mul_comm, Finset.sum_mul]
  have hsplit :
      ∑ j ∈ Finset.range (n + 1),
        extDualCoeff n b j * normKrawtchouk n j i * ((1 + (-1 : ℝ) ^ i) / 2) =
      (∑ j ∈ Finset.range (n + 1), extDualCoeff n b j * normKrawtchouk n j i) / 2 +
      (∑ j ∈ Finset.range (n + 1),
        extDualCoeff n b j * ((-1 : ℝ) ^ i * normKrawtchouk n j i)) / 2 := by
    rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit]
  have href :
      ∑ j ∈ Finset.range (n + 1),
        extDualCoeff n b j * ((-1 : ℝ) ^ i * normKrawtchouk n j i) =
      ∑ j ∈ Finset.range (n + 1), extDualCoeff n b (n - j) * normKrawtchouk n j i := by
    have h1 :
        ∑ j ∈ Finset.range (n + 1),
          extDualCoeff n b j * ((-1 : ℝ) ^ i * normKrawtchouk n j i) =
        ∑ j ∈ Finset.range (n + 1), extDualCoeff n b j * normKrawtchouk n (n - j) i := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [normKrawtchouk_parity hi hj']
    rw [h1, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [Nat.sub_sub_self hj']
  rw [href, ← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold symDualCoeff
  ring

/-- `∑_{i even} ν_i g(t_i) = b̃_0 ≥ 1/2`. -/
lemma sum_even_dualPoly_eq {n : ℕ} (b : Fin n → ℝ) :
    ∑ i ∈ (Finset.range (n + 1)).filter Even, binomWeight n i * dualPoly n b i =
      symDualCoeff n b 0 := by
  have h1 :
      ∑ i ∈ (Finset.range (n + 1)).filter Even, binomWeight n i * dualPoly n b i =
      ∑ i ∈ Finset.range (n + 1), binomWeight n i * (if Even i then dualPoly n b i else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [h1]
  have h2 :
      ∑ i ∈ Finset.range (n + 1), binomWeight n i * (if Even i then dualPoly n b i else 0) =
      ∑ i ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (n + 1),
          symDualCoeff n b j * (binomWeight n i * normKrawtchouk n j i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [even_proj_dualPoly hi' b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h2, Finset.sum_comm]
  have h3 :
      ∑ j ∈ Finset.range (n + 1),
        ∑ i ∈ Finset.range (n + 1),
          symDualCoeff n b j * (binomWeight n i * normKrawtchouk n j i) =
      ∑ j ∈ Finset.range (n + 1), symDualCoeff n b j * (if j = 0 then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.mul_sum, normKrawtchouk_orthogonality hj']
  rw [h3, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0; simp [hj0]
  · intro h0; simp at h0

/-- Lower bound `T(g) ≥ 1/2` for any dual polynomial with `b_j ≥ 0`. -/
lemma evenTotalVar_ge_half {n : ℕ} {b : Fin n → ℝ} (hb : ∀ j, 0 ≤ b j) :
    (1 : ℝ) / 2 ≤ evenTotalVar n b := by
  calc
    (1 : ℝ) / 2 ≤ symDualCoeff n b 0 := symDualCoeff_zero_ge_half hb
    _ = ∑ i ∈ (Finset.range (n + 1)).filter Even, binomWeight n i * dualPoly n b i :=
        (sum_even_dualPoly_eq b).symm
    _ ≤ ∑ i ∈ (Finset.range (n + 1)).filter Even, binomWeight n i * |dualPoly n b i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (binomWeight_nonneg n i)

/-- Singleton distribution `e_0` (`A_0 = 1`, `A_{i>0} = 0`). -/
def singletonDist (n : ℕ) : Fin (n + 1) → ℝ :=
  fun i => if i = 0 then 1 else 0

lemma singletonDist_isPrimalFeasible (n d : ℕ) : IsPrimalFeasible n d (singletonDist n) := by
  refine ⟨by simp [singletonDist], ?_, ?_, ?_⟩
  · intro i hi _
    have hne : i ≠ 0 := by intro h; subst h; simp at hi
    simp [singletonDist, hne]
  · intro i
    unfold singletonDist
    split_ifs <;> linarith
  · intro j _
    rw [Finset.sum_eq_single 0]
    · simp [singletonDist, normKrawtchouk_zero_right (Nat.le_of_lt_succ j.2)]
    · intro i _ hi0; simp [singletonDist, hi0]
    · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Box-constrained even-support primal feasibility (used in Theorem 3). -/
def IsBoxEvenFeasible (n d : ℕ) (B : ℝ) (A : Fin (n + 1) → ℝ) : Prop :=
  A 0 = 1 ∧
  (∀ i : Fin (n + 1), 1 ≤ i.1 → (i.1 < d ∨ Odd i.1) → A i = 0) ∧
  (∀ i : Fin (n + 1), 0 ≤ A i) ∧
  (∀ i : Fin (n + 1), 1 ≤ i.1 → A i ≤ B * binomWeight n i.1) ∧
  (∀ j : Fin (n + 1), 1 ≤ j.1 → 0 ≤ ∑ i : Fin (n + 1), A i * normKrawtchouk n j.1 i.1)

lemma IsBoxEvenFeasible.isPrimalFeasible {n d : ℕ} {B : ℝ} {A : Fin (n + 1) → ℝ}
    (hA : IsBoxEvenFeasible n d B A) : IsPrimalFeasible n d A :=
  ⟨hA.1, fun i hi hid => hA.2.1 i hi (Or.inl hid), hA.2.2.1, hA.2.2.2.2⟩

lemma singletonDist_isBoxEvenFeasible {n d : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    IsBoxEvenFeasible n d B (singletonDist n) := by
  have hp := singletonDist_isPrimalFeasible n d
  refine ⟨hp.1, ?_, hp.2.2.1, ?_, hp.2.2.2⟩
  · intro i hi _
    have hne : i ≠ 0 := by intro h; subst h; simp at hi
    simp [singletonDist, hne]
  · intro i hi
    have hne : i ≠ 0 := by intro h; subst h; simp at hi
    simp only [singletonDist, hne, ↓reduceIte]
    exact mul_nonneg hB (binomWeight_nonneg n i.1)

/-- Optimum `M_n^*` of the box-constrained even-support primal LP. -/
noncomputable def boxEvenLP (n d : ℕ) (B : ℝ) : ℝ :=
  sSup { M : ℝ | ∃ A : Fin (n + 1) → ℝ, IsBoxEvenFeasible n d B A ∧ ∑ i : Fin (n + 1), A i = M }

/-- Weak duality for Delsarte's LP: any primal feasible `A` has `∑ A_i ≤ 2^n` (bounded above). -/
lemma primalFeasible_sum_le_pow {n d : ℕ} {A : Fin (n + 1) → ℝ} (hA : IsPrimalFeasible n d A) :
    ∑ i : Fin (n + 1), A i ≤ (2 : ℝ) ^ n := by
  -- Use `∑_{j=0}^n C(n, j) P_j(t_i) = 2^n * 1_{i = 0}` via `krawtchouk_homog_gen` at `(1, 1)`
  have hsum_K : ∀ i : Fin (n + 1),
      ∑ j : Fin (n + 1), (Nat.choose n j.1 : ℝ) * normKrawtchouk n j.1 i.1 =
        if i.1 = 0 then (2 : ℝ) ^ n else 0 := by
    intro i
    have hi : i.1 ≤ n := Nat.le_of_lt_succ i.2
    have h1 := krawtchouk_homog_gen hi (1 : ℂ) 1
    simp only [one_pow, mul_one, sub_self] at h1
    have h2 : (∑ j ∈ Finset.range (n + 1), (krawtchouk n j i.1 : ℂ)) =
        (if i.1 = 0 then (2 : ℂ) ^ n else 0) := by
      rw [← h1]
      cases h : i.1 with
      | zero => simp [Nat.sub_zero]; norm_num
      | succ k => simp
    have h3 : ∑ j ∈ Finset.range (n + 1), krawtchouk n j i.1 =
        if i.1 = 0 then (2 : ℝ) ^ n else 0 := by
      apply Complex.ofReal_injective
      push_cast
      rw [h2]
      split_ifs <;> simp
    rw [Finset.sum_fin_eq_sum_range, ← h3]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < n + 1 := Finset.mem_range.mp hj
    have hjle : j ≤ n := Nat.le_of_lt_succ hj'
    have hc : (Nat.choose n j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjle).ne'
    simp [hj', normKrawtchouk, mul_div_cancel₀ _ hc]
  have hnonneg : 0 ≤ ∑ j : Fin (n + 1),
      (Nat.choose n j.1 : ℝ) * (∑ i : Fin (n + 1), A i * normKrawtchouk n j.1 i.1) := by
    refine Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) ?_
    by_cases hj : j.1 = 0
    · refine Finset.sum_nonneg fun i _ => ?_
      rw [hj, normKrawtchouk_zero_left, mul_one]
      exact hA.2.2.1 i
    · exact hA.2.2.2 j (Nat.pos_of_ne_zero hj)
  have hswap :
      ∑ j : Fin (n + 1),
        (Nat.choose n j.1 : ℝ) * (∑ i : Fin (n + 1), A i * normKrawtchouk n j.1 i.1) =
      (2 : ℝ) ^ n := by
    calc
      ∑ j : Fin (n + 1),
          (Nat.choose n j.1 : ℝ) * (∑ i : Fin (n + 1), A i * normKrawtchouk n j.1 i.1)
          = ∑ i : Fin (n + 1), A i *
              (∑ j : Fin (n + 1), (Nat.choose n j.1 : ℝ) * normKrawtchouk n j.1 i.1) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = ∑ i : Fin (n + 1), A i * (if i.1 = 0 then (2 : ℝ) ^ n else 0) := by
            refine Finset.sum_congr rfl fun i _ => by rw [hsum_K i]
      _ = A 0 * (2 : ℝ) ^ n := by
            rw [Finset.sum_eq_single 0]
            · simp
            · intro i _ hi0
              have : i.1 ≠ 0 := Fin.val_ne_of_ne hi0
              simp [this]
            · intro h0; exact absurd (Finset.mem_univ 0) h0
      _ = (2 : ℝ) ^ n := by rw [hA.1, one_mul]
  -- Actually `∑_{j=0}^n C(n, j) * (∑_i A_i P_j) = 2^n` and the `j=0` term is `1 * ∑ A_i`!
  have hj0 :
      ∑ i : Fin (n + 1), A i ≤
      ∑ j : Fin (n + 1),
        (Nat.choose n j.1 : ℝ) * (∑ i : Fin (n + 1), A i * normKrawtchouk n j.1 i.1) := by
    have h0term : ∑ i : Fin (n + 1), A i =
        (Nat.choose n (0 : Fin (n + 1)).1 : ℝ) *
          (∑ i : Fin (n + 1), A i * normKrawtchouk n (0 : Fin (n + 1)).1 i.1) := by
      simp [normKrawtchouk_zero_left]
    rw [h0term]
    refine Finset.single_le_sum (f := fun j : Fin (n + 1) =>
      (Nat.choose n j.1 : ℝ) * (∑ i : Fin (n + 1), A i * normKrawtchouk n j.1 i.1)) ?_ (Finset.mem_univ 0)
    intro j _
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    by_cases hj : j.1 = 0
    · refine Finset.sum_nonneg fun i _ => ?_
      rw [hj, normKrawtchouk_zero_left, mul_one]
      exact hA.2.2.1 i
    · exact hA.2.2.2 j (Nat.pos_of_ne_zero hj)
  linarith

lemma boxEvenLP_le_delsarteLP {n d : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    boxEvenLP n d B ≤ delsarteLP n d := by
  unfold boxEvenLP delsarteLP
  apply csSup_le_csSup
  · refine ⟨(2 : ℝ) ^ n, ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    exact primalFeasible_sum_le_pow hA
  · exact ⟨∑ i, singletonDist n i, singletonDist n, singletonDist_isBoxEvenFeasible hB, rfl⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact ⟨A, hA.isPrimalFeasible, rfl⟩

/-- Attainment of `boxEvenLP n d B` by compactness of the feasible box. -/
theorem boxEvenLP_attained {n d : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    ∃ A : Fin (n + 1) → ℝ, IsBoxEvenFeasible n d B A ∧ ∑ i : Fin (n + 1), A i = boxEvenLP n d B := by
  let S : Set (Fin (n + 1) → ℝ) := { A | IsBoxEvenFeasible n d B A }
  have hne : S.Nonempty := ⟨singletonDist n, singletonDist_isBoxEvenFeasible hB⟩
  have hcomp : IsCompact S := by
    let Box : Set (Fin (n + 1) → ℝ) :=
      Set.pi Set.univ fun i => Set.Icc 0 (if i.1 = 0 then 1 else B * binomWeight n i.1)
    have hBox : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : S ⊆ Box := by
      intro A hA i _
      simp only [Set.mem_Icc]
      refine ⟨hA.2.2.1 i, ?_⟩
      by_cases hi : i.1 = 0
      · have hi0 : i = 0 := Fin.ext hi
        subst hi0
        simp [hA.1]
      · simp only [hi, ↓reduceIte]
        exact hA.2.2.2.1 i (Nat.pos_of_ne_zero hi)
    have hclosed : IsClosed S := by
      have h1 : IsClosed { A : Fin (n + 1) → ℝ | A 0 = 1 } :=
        isClosed_eq (continuous_apply 0) continuous_const
      have h2 : IsClosed { A : Fin (n + 1) → ℝ |
          ∀ i : Fin (n + 1), 1 ≤ i.1 → (i.1 < d ∨ Odd i.1) → A i = 0 } := by
        simp_rw [Set.setOf_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i) continuous_const
      have h3 : IsClosed { A : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), 0 ≤ A i } := by
        simp_rw [Set.setOf_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h4 : IsClosed { A : Fin (n + 1) → ℝ |
          ∀ i : Fin (n + 1), 1 ≤ i.1 → A i ≤ B * binomWeight n i.1 } := by
        simp_rw [Set.setOf_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_le (continuous_apply i) continuous_const
      have h5 : IsClosed { A : Fin (n + 1) → ℝ |
          ∀ j : Fin (n + 1), 1 ≤ j.1 →
            0 ≤ ∑ i : Fin (n + 1), A i * normKrawtchouk n j.1 i.1 } := by
        simp_rw [Set.setOf_forall]
        refine isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le continuous_const ?_
        fun_prop
      exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
    exact hBox.of_isClosed_subset hclosed hsub
  have hcont : Continuous (fun A : Fin (n + 1) → ℝ => ∑ i : Fin (n + 1), A i) := by
    fun_prop
  obtain ⟨A, hAS, hAmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨A, hAS, ?_⟩
  unfold boxEvenLP
  apply le_antisymm
  · apply le_csSup
    · refine ⟨∑ i, A i, ?_⟩
      rintro _ ⟨A', hA', rfl⟩
      exact hAmax hA'
    · exact ⟨A, hAS, rfl⟩
  · apply csSup_le
    · exact ⟨∑ i, A i, A, hAS, rfl⟩
    · rintro _ ⟨A', hA', rfl⟩
      exact hAmax hA'

/-- Strong LP duality for the box-constrained even-support LP:
for every `d ≥ 1` and `ε > 0`, there exists `b : Fin n → ℝ` with `b ≥ 0` such that
`dualPoly n b 0 + B * evenTailPos n d b ≤ boxEvenLP n d B + ε`. -/
theorem boxEvenLP_strong_duality {n d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 0 ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Fin n → ℝ, (∀ j, 0 ≤ b j) ∧
      dualPoly n b 0 + B * evenTailPos n d b ≤ boxEvenLP n d B + ε := by
  -- Define the compact convex box `K` of free variables
  let K : Set (Fin (n + 1) → ℝ) :=
    { A | A 0 = 1 ∧
      (∀ i : Fin (n + 1), 1 ≤ i.1 → (i.1 < d ∨ Odd i.1) → A i = 0) ∧
      (∀ i : Fin (n + 1), 0 ≤ A i) ∧
      (∀ i : Fin (n + 1), 1 ≤ i.1 → A i ≤ B * binomWeight n i.1) }
  have hK_conv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hx.1, hy.1, hab]
    · intro i hi hcond
      simp [hx.2.1 i hi hcond, hy.2.1 i hi hcond]
    · intro i
      exact add_nonneg (mul_nonneg ha (hx.2.2.1 i)) (mul_nonneg hb (hy.2.2.1 i))
    · intro i hi
      calc
        a * x i + b * y i ≤ a * (B * binomWeight n i.1) + b * (B * binomWeight n i.1) :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2.2.2 i hi) ha)
            (mul_le_mul_of_nonneg_left (hy.2.2.2 i hi) hb)
        _ = (a + b) * (B * binomWeight n i.1) := by ring
        _ = B * binomWeight n i.1 := by rw [hab, one_mul]
  have hK_comp : IsCompact K := by
    let Box : Set (Fin (n + 1) → ℝ) :=
      Set.pi Set.univ fun i => Set.Icc 0 (if i.1 = 0 then 1 else B * binomWeight n i.1)
    have hBox : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : K ⊆ Box := by
      intro A hA i _
      refine ⟨hA.2.2.1 i, ?_⟩
      by_cases hi : i.1 = 0
      · have hi0 : i = 0 := Fin.ext hi; subst hi0; simp [hA.1]
      · simp only [hi, ↓reduceIte]; exact hA.2.2.2 i (Nat.pos_of_ne_zero hi)
    have hclosed : IsClosed K := by
      have h1 : IsClosed { A : Fin (n + 1) → ℝ | A 0 = 1 } :=
        isClosed_eq (continuous_apply 0) continuous_const
      have h2 : IsClosed { A : Fin (n + 1) → ℝ |
          ∀ i : Fin (n + 1), 1 ≤ i.1 → (i.1 < d ∨ Odd i.1) → A i = 0 } := by
        simp_rw [Set.setOf_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i) continuous_const
      have h3 : IsClosed { A : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), 0 ≤ A i } := by
        simp_rw [Set.setOf_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h4 : IsClosed { A : Fin (n + 1) → ℝ |
          ∀ i : Fin (n + 1), 1 ≤ i.1 → A i ≤ B * binomWeight n i.1 } := by
        simp_rw [Set.setOf_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_le (continuous_apply i) continuous_const
      exact h1.inter (h2.inter (h3.inter h4))
    exact hBox.of_isClosed_subset hclosed hsub
  -- Linear map `Φ(A) = (∑ A_i, fun j => ∑_i A_i P_{j+1}(t_i))`
  let Φ : (Fin (n + 1) → ℝ) →ₗ[ℝ] (ℝ × (Fin n → ℝ)) :=
    { toFun := fun A => (∑ i : Fin (n + 1), A i,
        fun j : Fin n => ∑ i : Fin (n + 1), A i * normKrawtchouk n (j.1 + 1) i.1)
      map_add' := fun x y => by
        ext
        · simp [Finset.sum_add_distrib]
        · simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext
        · simp [Finset.mul_sum]
        · simp [mul_assoc, Finset.mul_sum] }
  have hΦ_cont : Continuous Φ := by
    change Continuous (fun A : Fin (n + 1) → ℝ =>
      (∑ i : Fin (n + 1), A i,
        fun j : Fin n => ∑ i : Fin (n + 1), A i * normKrawtchouk n (j.1 + 1) i.1))
    fun_prop
  let S : Set (ℝ × (Fin n → ℝ)) := Φ '' K
  let Mstar : ℝ := boxEvenLP n d B
  let C : Set (ℝ × (Fin n → ℝ)) := { p | Mstar + ε ≤ p.1 ∧ ∀ j : Fin n, 0 ≤ p.2 j }
  have hS_conv : Convex ℝ S := hK_conv.linear_image Φ
  have hS_comp : IsCompact S := hK_comp.image hΦ_cont
  have hC_conv : Convex ℝ C := by
    intro p hp q hq a b ha hb hab
    refine ⟨?_, ?_⟩
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      have h1 : a * (Mstar + ε) ≤ a * p.1 := mul_le_mul_of_nonneg_left hp.1 ha
      have h2 : b * (Mstar + ε) ≤ b * q.1 := mul_le_mul_of_nonneg_left hq.1 hb
      have h3 : (a + b) * (Mstar + ε) = Mstar + ε := by rw [hab, one_mul]
      linarith
    · intro j
      simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hp.2 j)) (mul_nonneg hb (hq.2 j))
  have hC_closed : IsClosed C := by
    have h1 : IsClosed { p : ℝ × (Fin n → ℝ) | Mstar + ε ≤ p.1 } :=
      isClosed_le continuous_const continuous_fst
    have h2 : IsClosed { p : ℝ × (Fin n → ℝ) | ∀ j : Fin n, 0 ≤ p.2 j } := by
      simp_rw [Set.setOf_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const ((continuous_apply j).comp continuous_snd)
    exact h1.inter h2
  have hdisj : Disjoint S C := by
    rw [Set.disjoint_left]
    rintro p ⟨A, hAK, rfl⟩ hpC
    have hfeas : IsBoxEvenFeasible n d B A := by
      refine ⟨hAK.1, hAK.2.1, hAK.2.2.1, hAK.2.2.2, ?_⟩
      intro j hj
      have hj' : j.1 - 1 < n := by omega
      have h := hpC.2 ⟨j.1 - 1, hj'⟩
      have heq : (j.1 - 1) + 1 = j.1 := Nat.sub_add_cancel hj
      simpa [Φ, heq] using h
    have hle : ∑ i : Fin (n + 1), A i ≤ Mstar := by
      obtain ⟨Astar, hAstar, hsum⟩ := boxEvenLP_attained (n := n) (d := d) hB
      unfold Mstar boxEvenLP
      apply le_csSup
      · refine ⟨(2 : ℝ) ^ n, ?_⟩
        rintro _ ⟨A', hA', rfl⟩
        exact primalFeasible_sum_le_pow hA'.isPrimalFeasible
      · exact ⟨A, hfeas, rfl⟩
    have hge : Mstar + ε ≤ ∑ i : Fin (n + 1), A i := hpC.1
    linarith
  obtain ⟨L, u, v, hLS, huv, hLC⟩ :=
    geometric_hahn_banach_compact_closed hS_conv hS_comp hC_conv hC_closed hdisj
  let c : ℝ := v
  -- Extract coordinates `α = L (1, 0)` and `β j = L (0, e_j)`
  let α : ℝ := L (1, 0)
  let β : Fin n → ℝ := fun j => L (0, Pi.single j 1)
  have hL_eval : ∀ p : ℝ × (Fin n → ℝ), L p = α * p.1 + ∑ j : Fin n, β j * p.2 j := by
    intro p
    have hp : p = p.1 • ((1 : ℝ), (0 : Fin n → ℝ)) +
        ∑ j : Fin n, p.2 j • ((0 : ℝ), Pi.single j (1 : ℝ)) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · ext k
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_sum]
    simp only [map_smul, smul_eq_mul, α, β, mul_comm]
  have hα_nonneg : 0 ≤ α := by
    by_contra hneg
    push Not at hneg
    have hmem : ∀ t : ℝ, 0 ≤ t → (Mstar + ε + t, (0 : Fin n → ℝ)) ∈ C := fun t ht =>
      ⟨by linarith, fun _ => le_refl 0⟩
    have hgt := hLC (Mstar + ε + ((|c| + |α * (Mstar + ε)| + 1) / (-α)), 0)
      (hmem _ (div_nonneg (by positivity) (by linarith)))
    rw [hL_eval] at hgt
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hgt
    have hmul : α * ((|c| + |α * (Mstar + ε)| + 1) / (-α)) = -(|c| + |α * (Mstar + ε)| + 1) := by
      have hne : α ≠ 0 := hneg.ne
      field_simp [hne]
    rw [mul_add, hmul] at hgt
    have h1 : α * (Mstar + ε) ≤ |α * (Mstar + ε)| := le_abs_self _
    have h2 : -|c| ≤ c := neg_abs_le c
    linarith
  have hβ_nonneg : ∀ j : Fin n, 0 ≤ β j := by
    intro j
    by_contra hneg
    push Not at hneg
    let t : ℝ := (|c| + |α * (Mstar + ε)| + 1) / (-β j)
    have ht : 0 ≤ t := div_nonneg (by positivity) (by linarith)
    have hmem : (Mstar + ε, Pi.single j t) ∈ C := by
      refine ⟨le_refl _, fun k => ?_⟩
      by_cases hkj : k = j
      · subst hkj; simp [ht]
      · simp [Pi.single_eq_of_ne hkj]
    have hgt := hLC _ hmem
    rw [hL_eval] at hgt
    have hsum : ∑ k : Fin n, β k * (Pi.single j t : Fin n → ℝ) k = β j * t := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum] at hgt
    have hmul : β j * t = -(|c| + |α * (Mstar + ε)| + 1) := by
      unfold t
      have hne : β j ≠ 0 := hneg.ne
      field_simp [hne]
    rw [hmul] at hgt
    have h1 : α * (Mstar + ε) ≤ |α * (Mstar + ε)| := le_abs_self _
    have h2 : -|c| ≤ c := neg_abs_le c
    linarith
  -- Strictly positive `α > 0` using the Slater point `singletonDist n ∈ K`
  have hα_pos : 0 < α := by
    rcases lt_or_eq_of_le hα_nonneg with hpos | hzero
    · exact hpos
    · exfalso
      have he0_mem : Φ (singletonDist n) ∈ S := by
        have hf := singletonDist_isBoxEvenFeasible (n := n) (d := d) hB
        exact ⟨singletonDist n, ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩, rfl⟩
      have h1 := hLS _ he0_mem
      have h2 := hLC (Mstar + ε, 0) ⟨le_refl _, fun _ => le_refl 0⟩
      rw [hL_eval] at h1 h2
      rw [← hzero] at h1 h2
      simp only [zero_mul, zero_add, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h1 h2
      have hsum_ge : 0 ≤ ∑ j : Fin n, β j * (Φ (singletonDist n)).2 j := by
        refine Finset.sum_nonneg fun j _ => mul_nonneg (hβ_nonneg j) ?_
        have hf := singletonDist_isBoxEvenFeasible (n := n) (d := d) hB
        exact hf.2.2.2.2 ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ (Nat.succ_pos j.1)
      linarith
  -- Set `b j = β j / α ≥ 0`
  let b : Fin n → ℝ := fun j => β j / α
  refine ⟨b, fun j => div_nonneg (hβ_nonneg j) hα_pos.le, ?_⟩
  -- Construct maximizer `A_max ∈ K` for `∑ A_i * dualPoly n b i`
  let Amax : Fin (n + 1) → ℝ := fun i =>
    if i.1 = 0 then 1
    else if d ≤ i.1 ∧ Even i.1 ∧ 0 ≤ dualPoly n b i.1 then B * binomWeight n i.1
    else 0
  have hAmax_K : Amax ∈ K := by
    refine ⟨by simp [Amax], ?_, ?_, ?_⟩
    · intro i hi hcond
      have hne : i.1 ≠ 0 := by omega
      have hnot : ¬ (d ≤ i.1 ∧ Even i.1 ∧ 0 ≤ dualPoly n b i.1) := by
        rintro ⟨hd', hev, _⟩
        rcases hcond with hlt | hodd
        · omega
        · exact (Nat.not_even_iff_odd.mpr hodd) hev
      unfold Amax
      simp [hne, hnot]
    · intro i
      unfold Amax
      split_ifs
      · linarith
      · exact mul_nonneg hB (binomWeight_nonneg n i.1)
      · linarith
    · intro i hi
      have hne : i.1 ≠ 0 := by omega
      unfold Amax
      simp only [hne, ↓reduceIte]
      split_ifs
      · exact le_refl _
      · exact mul_nonneg hB (binomWeight_nonneg n i.1)
  have h1 := hLS (Φ Amax) ⟨Amax, hAmax_K, rfl⟩
  have h2 := hLC (Mstar + ε, 0) ⟨le_refl _, fun _ => le_refl 0⟩
  rw [hL_eval] at h1 h2
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h2
  have h3 : L (Φ Amax) / α < Mstar + ε := by
    rw [div_lt_iff₀ hα_pos]
    linarith [hL_eval (Φ Amax)]
  have hdiv : L (Φ Amax) / α = ∑ i : Fin (n + 1), Amax i * dualPoly n b i.1 := by
    rw [hL_eval (Φ Amax)]
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    calc
      (α * ∑ i : Fin (n + 1), Amax i +
          ∑ j : Fin n, β j * ∑ i : Fin (n + 1), Amax i * normKrawtchouk n (j.1 + 1) i.1) / α
          = ∑ i : Fin (n + 1), Amax i +
              ∑ j : Fin n, b j * ∑ i : Fin (n + 1), Amax i * normKrawtchouk n (j.1 + 1) i.1 := by
            rw [add_div, mul_div_cancel_left₀ _ hα_pos.ne', Finset.sum_div]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold b
            ring
      _ = ∑ i : Fin (n + 1), Amax i * (1 + ∑ j : Fin n, b j * normKrawtchouk n (j.1 + 1) i.1) := by
            simp_rw [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
  have hval : ∑ i : Fin (n + 1), Amax i * dualPoly n b i.1 =
      dualPoly n b 0 + B * evenTailPos n d b := by
    rw [Finset.sum_fin_eq_sum_range]
    -- Split `i = 0` from `i ≥ 1`
    have hsplit0 :
        ∑ i ∈ Finset.range (n + 1),
          (if h : i < n + 1 then Amax ⟨i, h⟩ * dualPoly n b i else 0) =
        dualPoly n b 0 +
          ∑ i ∈ (Finset.range (n + 1)).filter (fun i => 1 ≤ i),
            (if h : i < n + 1 then Amax ⟨i, h⟩ * dualPoly n b i else 0) := by
      have h0mem : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
      rw [← Finset.add_sum_erase _ _ h0mem]
      congr 1
      · simp [Amax]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
        omega
    rw [hsplit0]
    congr 1
    unfold evenTailPos
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < n + 1 := Finset.mem_range.mp hi
    by_cases h1i : 1 ≤ i
    · have hne : i ≠ 0 := by omega
      simp only [h1i, ↓reduceIte, hi', Amax, hne]
      by_cases hcond : d ≤ i ∧ Even i
      · simp only [hcond, true_and, ↓reduceIte]
        by_cases hpos : 0 ≤ dualPoly n b i
        · simp [hpos, max_eq_left hpos]; ring
        · push_neg at hpos
          simp [not_le.mpr hpos, max_eq_right hpos.le]
      · simp only [hcond, ↓reduceIte]
        have hnot : ¬ (d ≤ i ∧ Even i ∧ 0 ≤ dualPoly n b i) := fun ⟨h1, h2, _⟩ => hcond ⟨h1, h2⟩
        simp [hnot]
    · have hi0 : i = 0 := by omega
      subst hi0
      simp [Nat.not_succ_le_zero]
      intro hd0
      omega
  linarith

/-- If every dual polynomial `g` with `b ≥ 0` and `g(1) < M_n` satisfies
`evenTailPos n d b ≥ η * evenTotalVar n b`, then `boxEvenLP n d ((2 / η) * M_n) ≥ M_n`. -/
theorem boxEvenLP_ge_of_leakage {n d : ℕ} (hd : 1 ≤ d) {M_n η : ℝ} (hM : 0 ≤ M_n) (hη : 0 < η)
    (hleak : ∀ b : Fin n → ℝ, (∀ j, 0 ≤ b j) → dualPoly n b 0 < M_n →
      η * evenTotalVar n b ≤ evenTailPos n d b) :
    M_n ≤ boxEvenLP n d ((2 / η) * M_n) := by
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (M_n - boxEvenLP n d ((2 / η) * M_n)) / 2
  have hε : 0 < ε := by unfold ε; linarith
  have hB : 0 ≤ (2 / η) * M_n := mul_nonneg (div_nonneg (by norm_num) hη.le) hM
  obtain ⟨b, hb, hdual⟩ := boxEvenLP_strong_duality hd hB hε
  have hbound : dualPoly n b 0 + (2 / η) * M_n * evenTailPos n d b < M_n := by unfold ε at hdual; linarith
  have htail_nonneg : 0 ≤ evenTailPos n d b := by
    unfold evenTailPos
    refine Finset.sum_nonneg fun i _ => mul_nonneg (binomWeight_nonneg n i) (le_max_right _ _)
  have hg1_lt : dualPoly n b 0 < M_n := by
    have : 0 ≤ (2 / η) * M_n * evenTailPos n d b := mul_nonneg hB htail_nonneg
    linarith
  have h1 : η * evenTotalVar n b ≤ evenTailPos n d b := hleak b hb hg1_lt
  have h2 : (1 : ℝ) / 2 ≤ evenTotalVar n b := evenTotalVar_ge_half hb
  have h3 : M_n ≤ (2 / η) * M_n * evenTailPos n d b := by
    calc
      M_n = (2 / η) * M_n * (η * (1 / 2)) := by field_simp [hη.ne']
      _ ≤ (2 / η) * M_n * (η * evenTotalVar n b) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hη.le) hB
      _ ≤ (2 / η) * M_n * evenTailPos n d b := mul_le_mul_of_nonneg_left h1 hB
  have hg1_nonneg : 0 ≤ dualPoly n b 0 := by
    rw [dualPoly_zero]
    have : 0 ≤ ∑ j : Fin n, b j := Finset.sum_nonneg fun j _ => hb j
    linarith
  linarith

/-- Singleton convex-combination transfer: if `boxEvenLP n d (C * M_n) ≥ M_n` and `1 ≤ M ≤ M_n`,
then there is an even-support primal-feasible distribution `A` of total mass `M` satisfying the
uniform binomial caps `A_i ≤ C * M * ν_i` for all `1 ≤ i ≤ n`. -/
theorem capped_even_primal_of_boxEvenLP {n d : ℕ} {C M_n M : ℝ}
    (hC : 0 ≤ C) (hM1 : 1 ≤ M) (hMM : M ≤ M_n)
    (hbox : M_n ≤ boxEvenLP n d (C * M_n)) :
    ∃ A : Fin (n + 1) → ℝ,
      IsPrimalFeasible n d A ∧
      (∀ i : Fin (n + 1), 1 ≤ i.1 → (i.1 < d ∨ Odd i.1) → A i = 0) ∧
      ∑ i : Fin (n + 1), A i = M ∧
      (∀ i : Fin (n + 1), 1 ≤ i.1 → A i ≤ C * M * binomWeight n i.1) := by
  have hMn_pos : 0 < M_n := by linarith
  have hB : 0 ≤ C * M_n := mul_nonneg hC hMn_pos.le
  obtain ⟨Astar, hAstar, hsum_star⟩ := boxEvenLP_attained (n := n) (d := d) hB
  set Mstar : ℝ := boxEvenLP n d (C * M_n)
  by_cases hM_eq : M = 1
  · subst hM_eq
    refine ⟨singletonDist n, singletonDist_isPrimalFeasible n d, ?_, ?_, ?_⟩
    · intro i hi _
      have hne : i ≠ 0 := by intro h; subst h; simp at hi
      simp [singletonDist, hne]
    · rw [Finset.sum_eq_single 0]
      · simp [singletonDist]
      · intro i _ hi0; simp [singletonDist, hi0]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    · intro i hi
      have hne : i ≠ 0 := by intro h; subst h; simp at hi
      simp only [singletonDist, hne, ↓reduceIte, mul_one]
      exact mul_nonneg hC (binomWeight_nonneg n i.1)
  · have hM_gt : 1 < M := lt_of_le_of_ne hM1 (Ne.symm hM_eq)
    have hMstar_gt : 1 < Mstar := by linarith
    set θ : ℝ := (M - 1) / (Mstar - 1)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have h1θ : 0 ≤ 1 - θ := by linarith
    let A : Fin (n + 1) → ℝ := fun i => (1 - θ) * singletonDist n i + θ * Astar i
    have hsum_e0 : ∑ i : Fin (n + 1), singletonDist n i = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [singletonDist]
      · intro i _ hi0; simp [singletonDist, hi0]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    refine ⟨A, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp [A, singletonDist, hAstar.1]
      · intro i hi hid
        have hne : i ≠ 0 := by intro h; subst h; simp at hi
        simp [A, singletonDist, hne, hAstar.2.1 i hi (Or.inl hid)]
      · intro i
        exact add_nonneg (mul_nonneg h1θ ((singletonDist_isPrimalFeasible n d).2.2.1 i))
          (mul_nonneg hθ0 (hAstar.2.2.1 i))
      · intro j hj
        have hlin : ∑ i : Fin (n + 1), A i * normKrawtchouk n j.1 i.1 =
            (1 - θ) * ∑ i : Fin (n + 1), singletonDist n i * normKrawtchouk n j.1 i.1 +
            θ * ∑ i : Fin (n + 1), Astar i * normKrawtchouk n j.1 i.1 := by
          simp_rw [A, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hlin]
        exact add_nonneg
          (mul_nonneg h1θ ((singletonDist_isPrimalFeasible n d).2.2.2 j hj))
          (mul_nonneg hθ0 (hAstar.2.2.2.2 j hj))
    · intro i hi hcond
      have hne : i ≠ 0 := by intro h; subst h; simp at hi
      simp [A, singletonDist, hne, hAstar.2.1 i hi hcond]
    · calc
        ∑ i : Fin (n + 1), A i =
            (1 - θ) * ∑ i : Fin (n + 1), singletonDist n i +
            θ * ∑ i : Fin (n + 1), Astar i := by
          simp_rw [A, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (1 - θ) * 1 + θ * Mstar := by rw [hsum_e0, hsum_star]
        _ = 1 + θ * (Mstar - 1) := by ring
        _ = 1 + (M - 1) := by
          unfold θ
          rw [div_mul_cancel₀ _ (by linarith)]
        _ = M := by ring
    · intro i hi
      have hne : i ≠ 0 := by intro h; subst h; simp at hi
      have hAi : A i = θ * Astar i := by simp [A, singletonDist, hne]
      rw [hAi]
      have hθ_le : θ ≤ M / Mstar := by
        unfold θ
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      calc
        θ * Astar i ≤ θ * (C * M_n * binomWeight n i.1) :=
          mul_le_mul_of_nonneg_left (hAstar.2.2.2.1 i hi) hθ0
        _ ≤ (M / Mstar) * (C * M_n * binomWeight n i.1) :=
          mul_le_mul_of_nonneg_right hθ_le (mul_nonneg hB (binomWeight_nonneg n i.1))
        _ = C * M * (M_n / Mstar) * binomWeight n i.1 := by ring
        _ ≤ C * M * 1 * binomWeight n i.1 := by
          have hrat : M_n / Mstar ≤ 1 := by
            rw [div_le_one (by linarith)]
            exact hbox
          have hCM : 0 ≤ C * M := mul_nonneg hC (by linarith)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat hCM)
            (binomWeight_nonneg n i.1)
        _ = C * M * binomWeight n i.1 := by ring

end InfoTheory.PaperProofs.DelsarteLpAirySecondOrder
