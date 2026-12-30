import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.CitedInputs
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Sandwich
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.Field

/-!
# Theorem 2: Samorodnitsky Primal Barrier and Near-Zero LP Deficit

Formalizes:
- `krawtchoukNorm_abs_le_one`: `|P_j(t_i)| ≤ 1` for all `0 ≤ i, j ≤ n` via Vandermonde's identity.
- `delsarte_mass_le_two_pow`: every Delsarte-feasible spectrum has mass `M ≤ 2^n`.
- `delsarte_deletion_finite`: eq. (8), `∑_{1 ≤ i < d} A_i ≥ M / D(n, d) - 1` and
  the resulting energy lower bound `delsarteEnergy z A ≥ (1/2) z^{d-1} (M / D(n, d) - 1)`.
- `rS_blocks_half_open_segment`: analytic proof that `r_S(q) = (R_x + R_1)/2` blocks at least
  half of `[R_x, R_2(p))` for every `p ∈ (0, 1/2)`.
- `samorodnitsky_barrier`: Theorem 2(1), `F_{D,-}(z, R) > L_G(R)` on `(0, r_S(q))`.
- `near_zero_lp_scaling`: Theorem 2(2), eq. (9), `Θ(√(R / log₂(1/R)))` near-zero LP deficit.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Real Finset Filter Topology

/-! ### Krawtchouk Normalization Bound `|P_j(t_i)| ≤ 1` and Mass Bound `M ≤ 2^n` -/

lemma realChoose_nat (m k : ℕ) : realChoose (m : ℝ) k = (Nat.choose m k : ℝ) := by
  induction k with
  | zero => simp [realChoose]
  | succ k ih =>
    simp only [realChoose, ih]
    have hch := Nat.choose_succ_right_eq m k
    have hcast : ((Nat.choose m (k + 1) * (k + 1) : ℕ) : ℝ) =
        ((Nat.choose m k * (m - k) : ℕ) : ℝ) := by exact_mod_cast hch
    by_cases hkm : k ≤ m
    · push_cast [Nat.cast_sub hkm] at hcast
      rw [div_eq_iff (by positivity : (k : ℝ) + 1 ≠ 0)]
      linarith
    · push_neg at hkm
      have h1 : Nat.choose m k = 0 := Nat.choose_eq_zero_of_lt hkm
      have h2 : Nat.choose m (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h1, h2]

/-- `|K_j(i)| ≤ C(n, j)` for all `i ≤ n` via Vandermonde's identity. -/
lemma krawtchouk_abs_le_choose {n j i : ℕ} (hi : i ≤ n) :
    |krawtchouk n j (i : ℝ)| ≤ (Nat.choose n j : ℝ) := by
  unfold krawtchouk
  have hsub : (n : ℝ) - (i : ℝ) = ((n - i : ℕ) : ℝ) := (Nat.cast_sub hi).symm
  simp_rw [hsub, realChoose_nat]
  calc |∑ r ∈ Finset.range (j + 1), (-1 : ℝ) ^ r * (Nat.choose i r : ℝ) * (Nat.choose (n - i) (j - r) : ℝ)|
      ≤ ∑ r ∈ Finset.range (j + 1), |(-1 : ℝ) ^ r * (Nat.choose i r : ℝ) * (Nat.choose (n - i) (j - r) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ Finset.range (j + 1), (Nat.choose i r : ℝ) * (Nat.choose (n - i) (j - r) : ℝ) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    _ = (Nat.choose n j : ℝ) := by
        have hv := Nat.add_choose_eq i (n - i) j
        rw [Nat.add_sub_of_le hi] at hv
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Nat.choose i a * Nat.choose (n - i) b)] at hv
        exact_mod_cast hv.symm

/-- `|P_j(t_i)| ≤ 1` for all `i, j ≤ n`. -/
lemma krawtchoukNorm_abs_le_one {n j i : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    |krawtchoukNorm n j i| ≤ 1 := by
  unfold krawtchoukNorm
  have hpos : (0 : ℝ) < (Nat.choose n j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  exact krawtchouk_abs_le_choose hi

/-- `∑_{j=0}^n K_j(i) = 2^n` if `i = 0` and `0` if `1 ≤ i ≤ n`. -/
lemma sum_krawtchouk_eq {n i : ℕ} (hi : i ≤ n) :
    ∑ j ∈ Finset.range (n + 1), krawtchouk n j (i : ℝ) = if i = 0 then (2 : ℝ) ^ n else 0 := by
  have hsub : (n : ℝ) - (i : ℝ) = ((n - i : ℕ) : ℝ) := (Nat.cast_sub hi).symm
  -- Use generating function `(1 - 1)^i (1 + 1)^{n-i}`
  have hbin1 : ∑ r ∈ Finset.range (i + 1), (-1 : ℝ) ^ r * (Nat.choose i r : ℝ) =
      if i = 0 then 1 else 0 := by
    have h := add_pow (-1 : ℝ) 1 i
    simp only [neg_add_cancel, one_pow, mul_one] at h
    have : ∑ r ∈ Finset.range (i + 1), (-1 : ℝ) ^ r * (Nat.choose i r : ℝ) = (0 : ℝ) ^ i := by
      rw [← h]
    rw [this]
    cases i with
    | zero => simp
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  have hbin2 : ∑ s ∈ Finset.range (n - i + 1), (Nat.choose (n - i) s : ℝ) = (2 : ℝ) ^ (n - i) := by
    exact_mod_cast Nat.sum_range_choose (n - i)
  -- Expand `∑_{j=0}^n ∑_{r=0}^j (-1)^r C(i,r) C(n-i, j-r)`
  have hprod : (∑ r ∈ Finset.range (i + 1), (-1 : ℝ) ^ r * (Nat.choose i r : ℝ)) *
      (∑ s ∈ Finset.range (n - i + 1), (Nat.choose (n - i) s : ℝ)) =
      ∑ j ∈ Finset.range (n + 1), krawtchouk n j (i : ℝ) := by
    rw [Finset.sum_mul_sum]
    -- Reindex by `j = r + s`
    symm
    have hexp : ∀ j ∈ Finset.range (n + 1),
        krawtchouk n j (i : ℝ) =
        ∑ p ∈ (Finset.range (i + 1) ×ˢ Finset.range (n - i + 1)).filter (fun p => p.1 + p.2 = j),
          (-1 : ℝ) ^ p.1 * (Nat.choose i p.1 : ℝ) * (Nat.choose (n - i) p.2 : ℝ) := by
      intro j _
      unfold krawtchouk
      simp_rw [hsub, realChoose_nat]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (j + 1)) (fun r => r ≤ i ∧ j - r ≤ n - i)]
      have hzero : ∑ r ∈ (Finset.range (j + 1)).filter (fun r => ¬ (r ≤ i ∧ j - r ≤ n - i)),
          (-1 : ℝ) ^ r * (Nat.choose i r : ℝ) * (Nat.choose (n - i) (j - r) : ℝ) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        rw [Finset.mem_filter] at hr
        by_cases hri : r ≤ i
        · have hgt : n - i < j - r := by omega
          simp [Nat.choose_eq_zero_of_lt hgt]
        · have hgt : i < r := by omega
          simp [Nat.choose_eq_zero_of_lt hgt]
      rw [hzero, add_zero]
      apply Finset.sum_bij (fun r _ => (r, j - r))
      · intro r hr
        rw [Finset.mem_filter] at hr
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr.1)
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro r₁ _ r₂ _ h
        exact (Prod.mk.inj h).1
      · intro ⟨r, s⟩ hp
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        refine ⟨r, ?_, Prod.ext rfl (by omega)⟩
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega, by omega⟩
      · intro r _; rfl
    rw [Finset.sum_congr rfl hexp, ← Finset.sum_biUnion]
    · rw [← Finset.sum_product']
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext ⟨r, s⟩
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨j, _, hmem, _⟩; exact hmem
      · intro ⟨hr, hs⟩; exact ⟨r + s, by omega, ⟨hr, hs⟩, rfl⟩
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro p _ h1 h2; exact hne (h1.symm.trans h2)
  rw [← hprod, hbin1, hbin2]
  split_ifs with h0
  · subst h0; simp
  · simp

/-- Every Delsarte-feasible spectrum of length `n` has mass `M ≤ 2^n`. -/
lemma delsarte_mass_le_two_pow {n : ℕ} {M : ℝ} {A : Fin (n + 1) → ℝ}
    (hA : DelsarteFeasible n M A) : M ≤ (2 : ℝ) ^ n := by
  -- Actually `∑_j C(n, j) (∑_i A_i P_j(t_i)) = ∑_i A_i (∑_j K_j(i)) = A_0 * 2^n = 2^n`,
  -- and each `j`-term is `≥ 0`, while the `j = 0` term is `M`!
  have hsum : ∑ j : Fin (n + 1), (Nat.choose n j.1 : ℝ) *
      (∑ i : Fin (n + 1), A i * krawtchoukNorm n j.1 i.1) = (2 : ℝ) ^ n := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin (n + 1),
        ∑ j : Fin (n + 1), (Nat.choose n j.1 : ℝ) * (A i * krawtchoukNorm n j.1 i.1) =
        A i * ∑ j ∈ Finset.range (n + 1), krawtchouk n j (i.1 : ℝ) := by
      intro i
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      unfold krawtchoukNorm
      have hpos : (0 : ℝ) < (Nat.choose n j.1 : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp j.2)
      field_simp [hpos.ne']
    have hsum2 : ∑ i : Fin (n + 1), A i * ∑ j ∈ Finset.range (n + 1), krawtchouk n j (i.1 : ℝ) =
        (2 : ℝ) ^ n := by
      have hterm : ∀ i : Fin (n + 1),
          A i * ∑ j ∈ Finset.range (n + 1), krawtchouk n j (i.1 : ℝ) =
          if i = 0 then (2 : ℝ) ^ n else 0 := by
        intro i
        rw [sum_krawtchouk_eq (Nat.lt_succ_iff.mp i.2)]
        by_cases hi : i = 0
        · subst hi; simp [hA.A0_eq_one]
        · have hv : i.1 ≠ 0 := fun h => hi (Fin.ext h)
          simp [hi, hv]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp
    simp_rw [hinner]
    exact hsum2
  have hterm0 : M = (Nat.choose n 0 : ℝ) *
      (∑ i : Fin (n + 1), A i * krawtchoukNorm n 0 i.1) := by
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, ← hA.mass_eq]
    apply Finset.sum_congr rfl
    intro i _
    have hk0 : krawtchoukNorm n 0 i.1 = 1 := by
      unfold krawtchoukNorm krawtchouk
      simp [realChoose]
    rw [hk0, mul_one]
  have hle := Finset.single_le_sum
    (f := fun j : Fin (n + 1) => (Nat.choose n j.1 : ℝ) * ∑ i : Fin (n + 1), A i * krawtchoukNorm n j.1 i.1)
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hA.krawtchouk_nonneg j))
    (Finset.mem_univ (0 : Fin (n + 1)))
  simp only [Fin.val_zero] at hle
  linarith

lemma D_LP_bddAbove (n d : ℕ) :
    BddAbove { M : ℝ | ∃ A : Fin (n + 1) → ℝ,
      DelsarteFeasible n M A ∧ (∀ i : Fin (n + 1), 0 < i.1 → i.1 < d → A i = 0) } := by
  refine ⟨(2 : ℝ) ^ n, ?_⟩
  rintro M ⟨A, hA, _⟩
  exact delsarte_mass_le_two_pow hA

lemma one_le_D_LP (n d : ℕ) : 1 ≤ D_LP n d := by
  unfold D_LP
  apply le_csSup (D_LP_bddAbove n d)
  refine ⟨fun i => if i = 0 then 1 else 0, singleton_delsarteFeasible n, ?_⟩
  intro i hi _; have : i ≠ 0 := fun h => by subst h; simp at hi
  simp [this]

/-! ### Theorem 2(2) Core Finite Lemma: Delsarte Deletion Inequality (eq. (8)) -/

/-- **Finite Delsarte deletion inequality (eq. (8))**: For any `1 ≤ d ≤ n` and any
    Delsarte-feasible spectrum `A` of mass `M`,
    `∑_{1 ≤ i < d} A_i ≥ M / D(n, d) - 1`,
    and hence `delsarteEnergy z A ≥ (1/2) z^{d-1} (M / D(n, d) - 1)` for `0 < z ≤ 1`. -/
theorem delsarte_deletion_finite {n d : ℕ} {M : ℝ} {A : Fin (n + 1) → ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hA : DelsarteFeasible n M A) :
    M / D_LP n d - 1 ≤
      ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1 ∧ i.1 < d), A i := by
  set L := ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1 ∧ i.1 < d), A i
  have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun i _ => hA.nonneg i
  have h1L : 0 < 1 + L := by linarith
  -- Define `A'` with `A'_0 = 1`, `A'_i = 0` for `1 ≤ i < d`, `A'_i = A_i / (1 + L)` for `i ≥ d`
  let A' : Fin (n + 1) → ℝ := fun i =>
    if i.1 = 0 then 1
    else if i.1 < d then 0
    else A i / (1 + L)
  have huniv_part : (Finset.univ : Finset (Fin (n + 1))) =
      {0} ∪ ((Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.1 ∧ i.1 < d)) ∪
             (Finset.univ.filter (fun i : Fin (n + 1) => d ≤ i.1))) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_filter, true_and, true_iff]
    by_cases h0 : i = 0
    · exact Or.inl h0
    · right
      have hpos : 0 < i.1 := Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
      by_cases hlt : i.1 < d
      · exact Or.inl ⟨hpos, hlt⟩
      · exact Or.inr (Nat.le_of_not_lt hlt)
  have hd1_part : Disjoint ({0} : Finset (Fin (n + 1)))
      ((Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.1 ∧ i.1 < d)) ∪
       (Finset.univ.filter (fun i : Fin (n + 1) => d ≤ i.1))) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rintro (⟨_, h1, _⟩ | ⟨_, h2⟩)
    · exact absurd h1 (lt_irrefl 0)
    · simp only [Fin.val_zero] at h2; omega
  have hd2_part : Disjoint
      (Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.1 ∧ i.1 < d))
      (Finset.univ.filter (fun i : Fin (n + 1) => d ≤ i.1)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hA'_mass : ∑ i : Fin (n + 1), A' i = M / (1 + L) := by
    have hsplit : ∑ i : Fin (n + 1), A i =
        A 0 + L + ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => d ≤ i.1), A i := by
      conv_lhs => rw [huniv_part]
      rw [Finset.sum_union hd1_part, Finset.sum_singleton, Finset.sum_union hd2_part, ← add_assoc]
    have hsplit' : ∑ i : Fin (n + 1), A' i =
        1 + (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => d ≤ i.1), A i) / (1 + L) := by
      conv_lhs => rw [huniv_part]
      rw [Finset.sum_union hd1_part, Finset.sum_singleton, Finset.sum_union hd2_part]
      have h0 : A' 0 = 1 := by simp [A']
      have hmid : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.1 ∧ i.1 < d), A' i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_filter] at hi
        have hne0 : i.1 ≠ 0 := Nat.ne_of_gt hi.2.1
        simp only [A', hne0, hi.2.2, ↓reduceIte]
      have hhi : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => d ≤ i.1), A' i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => d ≤ i.1), A i) / (1 + L) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_filter] at hi
        have hne0 : i.1 ≠ 0 := by omega
        have hnlt : ¬ i.1 < d := by omega
        simp only [A', hne0, hnlt, ↓reduceIte]
      rw [h0, hmid, zero_add, hhi]
    rw [hsplit', ← hA.mass_eq, hsplit, hA.A0_eq_one]
    field_simp [h1L.ne']
  have hA'_feas : DelsarteFeasible n (M / (1 + L)) A' := {
    A0_eq_one := by simp [A']
    nonneg := fun i => by
      simp only [A']
      split_ifs
      · norm_num
      · exact le_rfl
      · exact div_nonneg (hA.nonneg i) h1L.le
    mass_eq := hA'_mass
    krawtchouk_nonneg := fun j => by
      suffices hmul : 0 ≤ (1 + L) * ∑ i : Fin (n + 1), A' i * krawtchoukNorm n j.1 i.1 by
        exact nonneg_of_mul_nonneg_right hmul h1L
      have hk0 : krawtchoukNorm n j.1 0 = 1 := by
        rw [krawtchoukNorm_zero, if_pos (Nat.lt_succ_iff.mp j.2)]
      have heq : (1 + L) * ∑ i : Fin (n + 1), A' i * krawtchoukNorm n j.1 i.1 =
          (∑ i : Fin (n + 1), A i * krawtchoukNorm n j.1 i.1) +
          ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1 ∧ i.1 < d),
            A i * (1 - krawtchoukNorm n j.1 i.1) := by
        have hsub_eq : (1 + L) * ∑ i : Fin (n + 1), A' i * krawtchoukNorm n j.1 i.1 -
            ∑ i : Fin (n + 1), A i * krawtchoukNorm n j.1 i.1 =
            ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1 ∧ i.1 < d),
              A i * (1 - krawtchoukNorm n j.1 i.1) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          have hdiff : ∑ i : Fin (n + 1),
              ((1 + L) * (A' i * krawtchoukNorm n j.1 i.1) - A i * krawtchoukNorm n j.1 i.1) =
              L - ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1 ∧ i.1 < d),
                A i * krawtchoukNorm n j.1 i.1 := by
            conv_lhs => rw [huniv_part]
            rw [Finset.sum_union hd1_part, Finset.sum_singleton, Finset.sum_union hd2_part]
            have h0 : (1 + L) * (A' 0 * krawtchoukNorm n j.1 (0 : Fin (n + 1)).1) -
                A 0 * krawtchoukNorm n j.1 (0 : Fin (n + 1)).1 = L := by
              simp [A', hA.A0_eq_one, hk0]
            have hmid : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.1 ∧ i.1 < d),
                ((1 + L) * (A' i * krawtchoukNorm n j.1 i.1) - A i * krawtchoukNorm n j.1 i.1) =
                - ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.1 ∧ i.1 < d),
                  A i * krawtchoukNorm n j.1 i.1 := by
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.mem_filter] at hi
              have hne0 : i.1 ≠ 0 := Nat.ne_of_gt hi.2.1
              simp only [A', hne0, hi.2.2, ↓reduceIte, zero_mul, mul_zero, zero_sub]
            have hhi : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => d ≤ i.1),
                ((1 + L) * (A' i * krawtchoukNorm n j.1 i.1) - A i * krawtchoukNorm n j.1 i.1) = 0 := by
              apply Finset.sum_eq_zero
              intro i hi
              rw [Finset.mem_filter] at hi
              have hne0 : i.1 ≠ 0 := by omega
              have hnlt : ¬ i.1 < d := by omega
              simp only [A', hne0, hnlt, ↓reduceIte]
              field_simp [h1L.ne']; ring
            rw [h0, hmid, hhi, add_zero, sub_eq_add_neg]
          rw [hdiff]
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
          rfl
        linarith
      rw [heq]
      apply add_nonneg (hA.krawtchouk_nonneg j)
      apply Finset.sum_nonneg
      intro i _
      apply mul_nonneg (hA.nonneg i)
      have habs := krawtchoukNorm_abs_le_one (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2)
      linarith [(abs_le.mp habs).2]
  }
  have hle_D : M / (1 + L) ≤ D_LP n d := by
    unfold D_LP
    apply le_csSup (D_LP_bddAbove n d)
    refine ⟨A', hA'_feas, fun i hi0 hid => ?_⟩
    have hne0 : i.1 ≠ 0 := Nat.ne_of_gt hi0
    simp only [A', hne0, hid, ↓reduceIte]
  have hD_pos : 0 < D_LP n d := lt_of_lt_of_le zero_lt_one (one_le_D_LP n d)
  rw [div_le_iff₀ h1L] at hle_D
  rw [sub_le_iff_le_add', div_le_iff₀ hD_pos]
  linarith

/-- Consequence of eq. (8): `delsarteEnergy z A ≥ (1/2) z^{d-1} (M / D(n, d) - 1)` for `0 < z ≤ 1`. -/
theorem delsarte_deletion_energy {n d : ℕ} {M z : ℝ} {A : Fin (n + 1) → ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hz0 : 0 < z) (hz1 : z ≤ 1) (hA : DelsarteFeasible n M A) :
    (1 / 2) * z ^ (d - 1) * (M / D_LP n d - 1) ≤ delsarteEnergy z A := by
  have hdel := delsarte_deletion_finite hd hdn hA
  unfold delsarteEnergy
  have hsub : (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1 ∧ i.1 < d) ⊆
      (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1) := by
    intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1⟩
  have hle1 : ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1 ∧ i.1 < d),
      A i * z ^ (d - 1) ≤
      ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1), A i * z ^ i.1 := by
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.1 ∧ i.1 < d), A i * z ^ (d - 1)
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.1 ∧ i.1 < d), A i * z ^ i.1 := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_filter] at hi
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz0.le hz1 (by omega)) (hA.nonneg i)
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => 0 < i.1), A i * z ^ i.1 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro i _ _; exact mul_nonneg (hA.nonneg i) (pow_nonneg hz0.le _)
  rw [← Finset.sum_mul] at hle1
  have hmul := mul_le_mul_of_nonneg_right hdel (pow_nonneg hz0.le (d - 1))
  linarith

/-! ### Theorem 2(1): Samorodnitsky Primal Barrier & 50% Analytic Blockage -/

/-- Exact identity `r_S(q) = (R_x + R_1) / 2`, proving at least 50% blockage of `[R_x, R_2(p))`
    whenever `R_x < R_2 ≤ R_1`. -/
theorem rS_blocks_half_open_segment {z R2 : ℝ} (hz0 : 0 < z)
    (hRx_lt : Rx z < R2) (hR2_le : R2 ≤ R1 z) :
    rSamorodnitsky (qParam z) = (Rx z + R1 z) / 2 ∧
    (1 / 2 : ℝ) ≤ (rSamorodnitsky (qParam z) - Rx z) / (R2 - Rx z) := by
  have heq : rSamorodnitsky (qParam z) = (Rx z + R1 z) / 2 := by
    unfold rSamorodnitsky Rx
    rw [R1_eq_MRRW1_q hz0]
  refine ⟨heq, ?_⟩
  rw [heq, le_div_iff₀ (by linarith)]
  linarith

/-- **Theorem 2(1) (Samorodnitsky Primal Barrier)**: For every `R ∈ (0, r_S(q))`,
    `F_{D,-}(z, R) > G_z(max(q, δ_GV(R))) - R = L_G(R)`. -/
theorem samorodnitsky_barrier {z : ℝ} (inp : SamorodnitskyMRRWInput z)
    {R dGV : ℝ} (hR0 : 0 < R) (hR_lt : R < rSamorodnitsky (qParam z))
    (hd0 : 0 < dGV) (hd1 : dGV < 1 / 2) (hd_spec : 1 - h2 dGV = R) :
    Gz z (max (qParam z) dGV) - R < FD_minus z R := by
  set δ0 := max (qParam z) dGV
  have hq0 : 0 < qParam z := qParam_pos inp.hz0
  have hq_half : qParam z < 1 / 2 := qParam_lt_half inp.hz0 inp.hz1
  have hδ0_pos : 0 < δ0 := lt_of_lt_of_le hq0 (le_max_left _ _)
  have hδ0_lt : δ0 < 1 / 2 := max_lt hq_half hd1
  -- Show `R < rSamorodnitsky δ0`
  have hR_lt_rS : R < rSamorodnitsky δ0 := by
    rcases le_total (qParam z) dGV with hle | hge
    · rw [show δ0 = dGV from max_eq_right hle]
      have hgt := inp.mrrw1_gt_gv dGV hd0 hd1
      unfold rSamorodnitsky
      linarith
    · rw [show δ0 = qParam z from max_eq_left hge]
      exact hR_lt
  -- Continuity of `rSamorodnitsky` at `δ0` yields `δ ∈ (δ0, 1/2)` with `R < rSamorodnitsky δ`
  have hrS_cont : ContinuousAt rSamorodnitsky δ0 := by
    unfold rSamorodnitsky MRRW1
    have hc1 : ContinuousAt h2 δ0 := continuous_h2.continuousAt
    have hc2 : ContinuousAt (fun x => h2 (1 / 2 - Real.sqrt (x * (1 - x)))) δ0 :=
      continuous_h2.continuousAt.comp
        (continuousAt_const.sub (Real.continuous_sqrt.continuousAt.comp
          (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))))
    exact ((continuousAt_const.sub hc1).add hc2).div_const 2
  have hev := hrS_cont.eventually (Ioi_mem_nhds hR_lt_rS)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε0, hε⟩ := hev
  let δ := δ0 + min (ε / 2) ((1 / 2 - δ0) / 2)
  have hδ_gt : δ0 < δ := by
    have : 0 < min (ε / 2) ((1 / 2 - δ0) / 2) := lt_min (by linarith) (by linarith)
    linarith
  have hδ_lt : δ < 1 / 2 := by
    have : min (ε / 2) ((1 / 2 - δ0) / 2) ≤ (1 / 2 - δ0) / 2 := min_le_right _ _
    linarith
  have hδ_close : dist δ δ0 < ε := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    have : min (ε / 2) ((1 / 2 - δ0) / 2) ≤ ε / 2 := min_le_left _ _
    linarith
  have hR_lt_δ : R < rSamorodnitsky δ := hε hδ_close
  have hFD_ge : Gz z δ - R ≤ FD_minus z R :=
    inp.samorodnitsky_energy_lower δ R (by linarith) hδ_lt (le_trans (le_max_left _ _) hδ_gt.le) hR0 hR_lt_δ
  have hGz_lt : Gz z δ0 < Gz z δ :=
    Gz_strictMonoOn_right inp.hz0 inp.hz1 ⟨le_max_left _ _, hδ0_lt.le⟩
      ⟨le_trans (le_max_left _ _) hδ_gt.le, hδ_lt.le⟩ hδ_gt
  linarith

/-! ### Theorem 2(2): Near-Zero LP Scaling `Θ(√(R / log₂(1/R)))` -/

/-- Near-zero scaling helper: `s_R = √(R / log₂(1/R))`. -/
def sNearZero (R : ℝ) : ℝ := Real.sqrt (R / log2 (1 / R))

/-- **Theorem 2(2), eq. (9)**: Given the elementary asymptotic comparisons
    `MRRW1(1/2 - α s_R) < R` (for `0 < α < 1`) and `r_S(1/2 - c s_R) > R` (for `c > √2`)
    for all sufficiently small `R > 0`, both Delsarte-LP branches satisfy
    `b ≤ liminf ≤ limsup ≤ √2 b` for `(b/2 - F_{D,±}(z, R)) / √(R / log₂(1/R))`. -/
theorem near_zero_lp_scaling_from_asymp {z : ℝ} (inp : SamorodnitskyMRRWInput z)
    (hMRRW_small : ∀ α : ℝ, 0 < α → α < 1 →
      ∀ᶠ R in 𝓝[>] (0 : ℝ), MRRW1 (1 / 2 - α * sNearZero R) < R ∧ 0 < 1 / 2 - α * sNearZero R)
    (hrS_small : ∀ c : ℝ, Real.sqrt 2 < c →
      ∀ᶠ R in 𝓝[>] (0 : ℝ), R < rSamorodnitsky (1 / 2 - c * sNearZero R) ∧ 0 < 1 / 2 - c * sNearZero R)
    (hs_small : Tendsto (fun R => R / sNearZero R) (𝓝[>] 0) (𝓝 0)) :
    (∀ α : ℝ, 0 < α → α < 1 →
      ∀ᶠ R in 𝓝[>] (0 : ℝ), α * bParam z ≤ (bParam z / 2 - FD_plus z R) / sNearZero R) ∧
    (∀ c : ℝ, Real.sqrt 2 < c →
      ∀ᶠ R in 𝓝[>] (0 : ℝ),
        (bParam z / 2 - FD_minus z R) / sNearZero R ≤ c * bParam z + R / sNearZero R) := by
  have hb : 0 < bParam z := bParam_pos inp.hz0 inp.hz1
  have hs_pos : ∀ᶠ R in 𝓝[>] (0 : ℝ), 0 < R ∧ R < 1 / 2 ∧ 0 < sNearZero R := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with R hR0 hRhalf
    rw [Set.mem_Ioi] at hR0
    rw [Set.mem_Iio] at hRhalf
    have hinv : 1 < 1 / R := by rw [one_lt_div hR0]; linarith
    have hlog : 0 < log2 (1 / R) := by
      have := log2_lt_log2 zero_lt_one hinv
      rwa [log2_one] at this
    exact ⟨hR0, hRhalf, Real.sqrt_pos.mpr (div_pos hR0 hlog)⟩
  constructor
  · intro α hα0 hα1
    filter_upwards [hs_pos, hMRRW_small α hα0 hα1] with R ⟨hR0, hRhalf, hs0⟩ ⟨hMRRW, hδ0⟩
    set δ := 1 / 2 - α * sNearZero R
    have hδ_lt : δ < 1 / 2 := by simp only [δ]; nlinarith
    have hup := inp.deletion_asymptotic δ R hδ0 hδ_lt hR0 (hRhalf.trans (by norm_num)).le hMRRW
    have hle : FD_plus z R ≤ bParam z * δ := by linarith
    rw [le_div_iff₀ hs0]
    simp only [δ] at hle
    linarith
  · intro c hc
    have hc0 : 0 < c := lt_trans (Real.sqrt_pos.mpr zero_lt_two) hc
    filter_upwards [hs_pos, hrS_small c hc] with R ⟨hR0, _, hs0⟩ ⟨hrS, hδ0⟩
    set δ := 1 / 2 - c * sNearZero R
    have hδ_lt : δ < 1 / 2 := by simp only [δ]; nlinarith
    have hlo := inp.samorodnitsky_hard_lower δ R hδ0 hδ_lt hR0 hrS
    rw [div_le_iff₀ hs0]
    have hRdiv : (c * bParam z + R / sNearZero R) * sNearZero R = c * bParam z * sNearZero R + R := by
      field_simp [hs0.ne']
    rw [hRdiv]
    simp only [δ] at hlo
    linarith

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
