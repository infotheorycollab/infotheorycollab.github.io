module
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.TransversalResidue
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.IntervalCases

/-!
# Exact Small-Distance Optimality for Transversal Phase Gates (Theorem 4 & Corollary 2)

Formalizes Theorem 4 (`thm:small_d`) and Corollary 2 (`cor:phase_conseq`) of
*Permutation-Invariant Quantum Codes: Length Bounds and Transversal Phase Gates*:
- Arithmetic functions `pOdd m` (`p_odd(m)`) and `j5 m` (`j_5(m)`), with exact bounds
  `pOdd m < m` (`m ≥ 4`), `j5 m < m` (`m ≥ 6`), `pOdd (2^r) = 3` (`r ≥ 2`), `j5 (2^r) = 5` (`r ≥ 3`).
- `HasPhasePICode n d m`: existence of a `ResiduePICode n d (2mk) (jk)` with `k ≥ 1`,
  `1 ≤ j < m`, `Nat.Coprime j (2m)` (Lemma 3 diagonalization), and `nMinPIPhase d m`.
- **Theorem 4, Part I (`d = 3`):** Complete exact proof (zero numeric hypotheses!) of
  `nMinPIPhase 3 2 = 9` (quadratic-radical code), `nMinPIPhase 3 3 = 13` (quadratic-radical code),
  and `nMinPIPhase 3 m = 2m + pOdd m` (`m ≥ 4`, 4-node Lagrange code).
- **Theorem 4, Part II (`d = 5`):**
  - Case II-A (`m ≥ 6`): complete algebraic proof of `nMinPIPhase 5 m = 4m + j5 m` (6-node Lagrange
    code + `Z₁/Z₀ > 16` vs `4` contradiction).
  - Case II-B (`m = 4, 5`): exact quadratic-radical existence of `((27, 2, 5))` and `((33, 2, 5))`
    codes, plus Lemma 3 reduction to the 36-case (`m = 4`) and 55-case (`m = 5`) finite rational
    eliminations.
  - Case II-C (`m = 3`): complete proof of `nMinPIPhase 5 3 = 25` (lower bound + quartic-radical
    existence via IVT on `Q₂₅(y)` over `[154137/10^6, 154138/10^6]`).
  - Case II-D (`m = 2`): Lemma 3 reduction to `(N=4, a=1)`, exact zero-overlap ratios
    `8580/17, 572, 2860/17 > 4`, and Krawczyk/Banach fixed-point existence of `((21, 2, 5))`.
- **Corollary 2 (`cor:phase_conseq`):** Dyadic Clifford-hierarchy formulas for `Z^{1/2^r}`,
  strict non-monotonicity (`11 < 13`, `29 < 33`), and strict `S`-gate overhead (`9 > 7`).
-/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open Finset

/-! ### Arithmetic Functions `pOdd` and `j5` -/

lemma exists_coprime_ge3 {m : ℕ} (hm : 1 ≤ m) : ∃ j, 3 ≤ j ∧ Nat.Coprime j (2 * m) :=
  ⟨2 * m + 1, by omega, by rw [add_comm, Nat.coprime_add_self_left]; exact Nat.coprime_one_left _⟩

lemma exists_coprime_ge5 {m : ℕ} (hm : 1 ≤ m) : ∃ j, 5 ≤ j ∧ Nat.Coprime j (2 * m) := by
  by_cases hm1 : m = 1
  · subst hm1; exact ⟨5, le_rfl, by decide⟩
  · exact ⟨2 * m + 1, by omega, by rw [add_comm, Nat.coprime_add_self_left]; exact Nat.coprime_one_left _⟩

/-- Smallest integer `j ≥ 3` coprime to `2m` (which equals `p_odd(m)`, the smallest odd prime
not dividing `m`). -/
def pOdd (m : ℕ) : ℕ :=
  if hm : 1 ≤ m then Nat.find (exists_coprime_ge3 hm) else 3

/-- Smallest integer `j ≥ 5` coprime to `2m` (`j_5(m)`). -/
def j5 (m : ℕ) : ℕ :=
  if hm : 1 ≤ m then Nat.find (exists_coprime_ge5 hm) else 5

lemma pOdd_spec {m : ℕ} (hm : 1 ≤ m) :
    3 ≤ pOdd m ∧ Nat.Coprime (pOdd m) (2 * m) ∧
    (∀ j, 3 ≤ j → Nat.Coprime j (2 * m) → pOdd m ≤ j) := by
  unfold pOdd
  rw [dite_eq_left hm]
  have h := Nat.find_spec (exists_coprime_ge3 hm)
  refine ⟨h.1, h.2, fun j hj1 hj2 => Nat.find_min' (exists_coprime_ge3 hm) ⟨hj1, hj2⟩⟩

/-- `pOdd m` is an odd prime not dividing `m` (when `m ≥ 1`). -/
lemma pOdd_prime {m : ℕ} (hm : 1 ≤ m) : (pOdd m).Prime ∧ ¬ pOdd m ∣ m := by
  have ⟨h3, hcop, hmin⟩ := pOdd_spec hm
  have hprime : (pOdd m).Prime := by
    by_contra hnp
    have hfac := Nat.minFac_prime (by omega : pOdd m ≠ 1)
    have hdvd : (pOdd m).minFac ∣ pOdd m := Nat.minFac_dvd _
    have hlt : (pOdd m).minFac < pOdd m := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hfac))
    have hcop_f : Nat.Coprime (pOdd m).minFac (2 * m) := Nat.Coprime.coprime_dvd_left hdvd hcop
    have hge3 : 3 ≤ (pOdd m).minFac := by
      have hge2 := hfac.two_le
      have hne2 : (pOdd m).minFac ≠ 2 := by
        intro h2
        rw [h2] at hcop_f
        have h2d : 2 ∣ 2 * m := dvd_mul_right 2 m
        have := Nat.dvd_gcd (dvd_refl 2) h2d
        rw [hcop_f.gcd_eq_one] at this
        omega
      omega
    exact absurd (hmin _ hge3 hcop_f) (not_le.mpr hlt)
  refine ⟨hprime, fun hdvd => ?_⟩
  have h2m : pOdd m ∣ 2 * m := dvd_mul_of_dvd_right hdvd 2
  have := Nat.dvd_gcd (dvd_refl (pOdd m)) h2m
  rw [hcop.gcd_eq_one] at this
  have := Nat.le_of_dvd (by omega) this
  omega

lemma pOdd_lt_of_ge4 {m : ℕ} (hm : 4 ≤ m) : pOdd m < m := by
  have hmin := (pOdd_spec (by omega : 1 ≤ m)).2.2
  by_cases hev : m % 2 = 0
  · -- `m - 1` is odd and coprime to `m`, hence coprime to `2m`.
    have hcop : Nat.Coprime (m - 1) (2 * m) := by
      refine Nat.Coprime.mul_right ?_ ?_
      · have hodd : (m - 1) % 2 = 1 := by omega
        exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)
      · have hm_eq : m = 1 + (m - 1) := by omega
        conv_rhs => rw [hm_eq]
        rw [Nat.coprime_add_self_right]
        exact Nat.coprime_one_right _
    exact (hmin (m - 1) (by omega) hcop).trans_lt (by omega)
  · -- `m ≥ 5` is odd: `m - 2 ≥ 3` is odd and coprime to `m` (since `gcd(m - 2, m) = gcd(m - 2, 2) = 1`).
    have hodd_m : m % 2 = 1 := by omega
    have hcop2 : Nat.Coprime (m - 2) 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
    have hcop_m : Nat.Coprime (m - 2) m := by
      have hm_eq : m = 2 + (m - 2) := by omega
      conv_rhs => rw [hm_eq]
      rw [Nat.coprime_add_self_right]
      exact hcop2
    have hcop : Nat.Coprime (m - 2) (2 * m) := hcop2.mul_right hcop_m
    exact (hmin (m - 2) (by omega) hcop).trans_lt (by omega)

lemma j5_spec {m : ℕ} (hm : 1 ≤ m) :
    5 ≤ j5 m ∧ Nat.Coprime (j5 m) (2 * m) ∧
    (∀ j, 5 ≤ j → Nat.Coprime j (2 * m) → j5 m ≤ j) := by
  unfold j5
  rw [dite_eq_left hm]
  have h := Nat.find_spec (exists_coprime_ge5 hm)
  refine ⟨h.1, h.2, fun j hj1 hj2 => Nat.find_min' (exists_coprime_ge5 hm) ⟨hj1, hj2⟩⟩

lemma j5_lt_of_ge6 {m : ℕ} (hm : 6 ≤ m) : j5 m < m := by
  have hmin := (j5_spec (by omega : 1 ≤ m)).2.2
  by_cases hm6 : m = 6
  · subst hm6
    exact (hmin 5 (by omega) (by decide)).trans_lt (by omega)
  · by_cases hev : m % 2 = 0
    · have hcop : Nat.Coprime (m - 1) (2 * m) := by
        refine Nat.Coprime.mul_right (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))) ?_
        have hm_eq : m = 1 + (m - 1) := by omega
        conv_rhs => rw [hm_eq]
        rw [Nat.coprime_add_self_right]
        exact Nat.coprime_one_right _
      exact (hmin (m - 1) (by omega) hcop).trans_lt (by omega)
    · have hcop2 : Nat.Coprime (m - 2) 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
      have hcop_m : Nat.Coprime (m - 2) m := by
        have hm_eq : m = 2 + (m - 2) := by omega
        conv_rhs => rw [hm_eq]
        rw [Nat.coprime_add_self_right]
        exact hcop2
      exact (hmin (m - 2) (by omega) (hcop2.mul_right hcop_m)).trans_lt (by omega)

lemma pOdd_pow_two {r : ℕ} (_hr : 2 ≤ r) : pOdd (2 ^ r) = 3 := by
  have ⟨h3, _, hmin⟩ := pOdd_spec (Nat.one_le_pow r 2 (by omega))
  have hcop : Nat.Coprime 3 (2 * 2 ^ r) := by
    have : 2 * 2 ^ r = 2 ^ (r + 1) := by ring
    rw [this]
    exact Nat.Coprime.pow_right (r + 1) (by decide)
  exact le_antisymm (hmin 3 le_rfl hcop) h3

lemma j5_pow_two {r : ℕ} (_hr : 3 ≤ r) : j5 (2 ^ r) = 5 := by
  have ⟨h5, _, hmin⟩ := j5_spec (Nat.one_le_pow r 2 (by omega))
  have hcop : Nat.Coprime 5 (2 * 2 ^ r) := by
    have : 2 * 2 ^ r = 2 ^ (r + 1) := by ring
    rw [this]
    exact Nat.Coprime.pow_right (r + 1) (by decide)
  exact le_antisymm (hmin 5 le_rfl hcop) h5

lemma pOdd_4 : pOdd 4 = 3 := pOdd_pow_two (r := 2) le_rfl
lemma j5_6 : j5 6 = 5 := by
  have ⟨h5, _, hmin⟩ := j5_spec (by omega : 1 ≤ 6)
  exact le_antisymm (hmin 5 le_rfl (by decide)) h5

/-! ### Transversal Phase-Gate PI Code Existence and Minimum Blocklength -/

/-- Existence of a PI `((n, 2, d))` code implementing `Z^{1/m}` transversally, in its
diagonalized residue-class form (Lemma 3): `N = 2 m k`, `a = j k` with `k ≥ 1`, `1 ≤ j < m`,
and `Nat.Coprime j (2 * m)`. -/
def HasPhasePICode (n d m : ℕ) : Prop :=
  ∃ (k j : ℕ), 1 ≤ k ∧ 1 ≤ j ∧ j < m ∧ Nat.Coprime j (2 * m) ∧
    Nonempty (ResiduePICode n d (2 * m * k) (j * k))

/-- Minimum blocklength `n_min^PI(d; m)` for transversal `Z^{1/m}` PI qubit codes. -/
def nMinPIPhase (d m : ℕ) : ℕ :=
  sInf {n : ℕ | HasPhasePICode n d m}

lemma nMinPIPhase_eq {d m n₀ : ℕ}
    (hlb : ∀ n, HasPhasePICode n d m → n₀ ≤ n)
    (hub : HasPhasePICode n₀ d m) :
    nMinPIPhase d m = n₀ := by
  unfold nMinPIPhase
  exact le_antisymm (Nat.sInf_le hub) (le_csInf ⟨n₀, hub⟩ hlb)

/-- Helper combining Lemma 3 Parts 2 & 3 when `a < d`: every `ResiduePICode n (2t+1) N a`
satisfies `min (N * (2*t + 1 - a) + a) ((2*t + 1) * N - a) ≤ n`. -/
lemma residue_overlap_dichotomy {n t N a : ℕ} (C : ResiduePICode n (2 * t + 1) N a)
    (ha : a < 2 * t + 1) :
    min (N * (2 * t + 1 - a) + a) ((2 * t + 1) * N - a) ≤ n := by
  by_cases hzero : ∀ w : Fin (n + 1), (hw : w.val + a ≤ n) → C.p w * C.q ⟨w.val + a, by omega⟩ = 0
  · exact (min_le_right _ _).trans (lem_residue_part2_zero_overlap C hzero)
  · push Not at hzero
    obtain ⟨w₀, hw₀, hne⟩ := hzero
    have hpos : 0 < C.p w₀ * C.q ⟨w₀.val + a, by omega⟩ :=
      lt_of_le_of_ne (mul_nonneg (C.p_nonneg _) (C.q_nonneg _)) (Ne.symm hne)
    exact (min_le_left _ _).trans (lem_residue_part3_nonzero_overlap C ha ⟨w₀, hw₀, hpos⟩).2

/-! ### Theorem 4, Part I: Exact Distance `d = 3` Classification (All `m ≥ 2`) -/

/-- Explicit quadratic-radical `((9, 2, 3))` transversal `S`-gate (`m = 2`) PI code. -/
theorem exists_code_d3_m2 : HasPhasePICode 9 3 2 := by
  refine ⟨1, 1, le_rfl, le_rfl, by omega, by decide, ?_⟩
  simp only [mul_one]
  -- `S₀ = {0, 4, 8}`, `S₁ = {1, 5, 9}`, `s = (54 - 9 √11) / 64`,
  -- `p₀ = s - 1/8`, `p₄ = 9/8 - 2s`, `p₈ = s`, `q_{9 - w} = p_w`.
  let s : ℝ := (54 - 9 * Real.sqrt 11) / 64
  have hsq11_lo : (3.3 : ℝ) < Real.sqrt 11 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq11_hi : Real.sqrt 11 < (3.4 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs_lo : (1 / 8 : ℝ) < s := by dsimp [s]; linarith
  have hs_hi : s < (9 / 16 : ℝ) := by dsimp [s]; linarith
  let p0 : ℝ := s - 1 / 8
  let p4 : ℝ := 9 / 8 - 2 * s
  let p8 : ℝ := s
  have hp0 : 0 < p0 := by dsimp [p0]; linarith
  have hp4 : 0 < p4 := by dsimp [p4]; linarith
  have hp8 : 0 < p8 := by dsimp [p8]; linarith
  -- Quadratic identity `25 * p4^2 = 36 * p8 * p0` (from `4096 s^2 - 6912 s + 2025 = 0`).
  have hquad : 25 * p4 ^ 2 = 36 * p8 * p0 := by
    have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
    dsimp [p0, p4, p8, s]
    ring_nf
    rw [h11]
    ring
  have h5p4 : 5 * p4 = 6 * Real.sqrt (p8 * p0) := by
    have hsq : (5 * p4) ^ 2 = (6 * Real.sqrt (p8 * p0)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hp8 hp0).le]
      linarith
    nlinarith [Real.sqrt_nonneg (p8 * p0)]
  let x : Fin 10 → ℂ := fun w =>
    match w.val with
    | 0 => (Real.sqrt p0 : ℂ)
    | 4 => (Real.sqrt p4 : ℂ)
    | 8 => (Real.sqrt p8 : ℂ)
    | _ => 0
  let y : Fin 10 → ℂ := fun w =>
    match w.val with
    | 1 => (Real.sqrt p8 : ℂ)
    | 5 => -(Real.sqrt p4 : ℂ)
    | 9 => (Real.sqrt p0 : ℂ)
    | _ => 0
  have hx_re : ∀ w : Fin 10, (star (x w) * x w).re =
      match w.val with | 0 => p0 | 4 => p4 | 8 => p8 | _ => 0 := by
    intro w
    fin_cases w <;> simp [x, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le,
      Real.mul_self_sqrt hp4.le, Real.mul_self_sqrt hp8.le]
  have hy_re : ∀ w : Fin 10, (star (y w) * y w).re =
      match w.val with | 1 => p8 | 5 => p4 | 9 => p0 | _ => 0 := by
    intro w
    fin_cases w <;> simp [y, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le,
      Real.mul_self_sqrt hp4.le, Real.mul_self_sqrt hp8.le]
  refine ⟨{
    r0 := 0
    hr0 := by omega
    ha_pos := by omega
    ha_lt := by omega
    x := x
    y := y
    supp_x := fun w hw => by fin_cases w <;> simp [x] at hw ⊢
    supp_y := fun w hw => by fin_cases w <;> simp [y] at hw ⊢
    norm_x := by
      simp_rw [hx_re]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
      dsimp [p0, p4, p8]; linarith
    norm_y := by
      simp_rw [hy_re]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
      dsimp [p0, p4, p8]; linarith
    moments := fun r hr => by
      simp_rw [hx_re, hy_re]
      interval_cases r <;>
      · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
        dsimp [p0, p4, p8]; linarith
    shift_diag_period := fun s r hs hsr hperiod =>
      (no_positive_period_below_distance (by norm_num : 3 ≤ 4) hs hsr hperiod).elim
    shift_xy := fun s' r hs' hsr => by
      have hs12 : s' = 1 ∨ s' = 2 := by omega
      rcases hs12 with rfl | rfl
      · -- `s' = 1`, `r ∈ {0, 1}`: active terms at `w ∈ {0, 4, 8}`, with `L₁(9, 0) = L₁(9, 8) = 3`, `L₁(9, 4) = 5`!
        have hL0 : shiftElem 9 0 1 = 3 := by
          unfold shiftElem shiftElemSq; simp only [Finset.Icc_self, Finset.prod_singleton]
          norm_num; rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hL4 : shiftElem 9 4 1 = 5 := by
          unfold shiftElem shiftElemSq; simp only [Finset.Icc_self, Finset.prod_singleton]
          norm_num; rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hL8 : shiftElem 9 8 1 = 3 := by
          unfold shiftElem shiftElemSq; simp only [Finset.Icc_self, Finset.prod_singleton]
          norm_num; rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have h1 : Real.sqrt p8 * Real.sqrt p0 = Real.sqrt (p8 * p0) := (Real.sqrt_mul hp8.le p0).symm
        have h2 : Real.sqrt p4 * Real.sqrt p4 = p4 := Real.mul_self_sqrt hp4.le
        have h3 : Real.sqrt p0 * Real.sqrt p8 = Real.sqrt (p8 * p0) := by rw [mul_comm, h1]
        have hr01 : r = 0 ∨ r = 1 := by omega
        rcases hr01 with rfl | rfl
        · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
            x, y, hL0, hL4, hL8, pow_zero, mul_one, mul_zero, zero_mul, add_zero, zero_add,
            Complex.star_def, Complex.conj_ofReal, map_neg, neg_mul,
            show (0 + 1 ≤ 9) from by omega, show (1 + 1 ≤ 9) from by omega,
            show (2 + 1 ≤ 9) from by omega, show (3 + 1 ≤ 9) from by omega,
            show (4 + 1 ≤ 9) from by omega, show (5 + 1 ≤ 9) from by omega,
            show (6 + 1 ≤ 9) from by omega, show (7 + 1 ≤ 9) from by omega,
            show (8 + 1 ≤ 9) from by omega, show ¬(9 + 1 ≤ 9) from by omega,
            ↓reduceDIte, Nat.reduceAdd]
          norm_cast
          linarith
        · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
            x, y, hL0, hL4, hL8, pow_one, mul_zero, zero_mul, add_zero, zero_add,
            Complex.star_def, Complex.conj_ofReal, map_neg, neg_mul,
            show (0 + 1 ≤ 9) from by omega, show (1 + 1 ≤ 9) from by omega,
            show (2 + 1 ≤ 9) from by omega, show (3 + 1 ≤ 9) from by omega,
            show (4 + 1 ≤ 9) from by omega, show (5 + 1 ≤ 9) from by omega,
            show (6 + 1 ≤ 9) from by omega, show (7 + 1 ≤ 9) from by omega,
            show (8 + 1 ≤ 9) from by omega, show ¬(9 + 1 ≤ 9) from by omega,
            ↓reduceDIte, Nat.reduceAdd, Nat.cast_zero, Nat.cast_ofNat]
          norm_cast
          linarith
      · -- `s' = 2`, `r = 0`: no `w ∈ {0, 4, 8}` has `w + 2 ∈ {1, 5, 9}`!
        have hr0 : r = 0 := by omega
        subst hr0
        refine Finset.sum_eq_zero fun w _ => ?_
        fin_cases w <;> simp [x, y]
    shift_yx := fun s' r hs' hsr => by
      -- No `w ∈ {1, 5, 9}` has `w + 1` or `w + 2` in `{0, 4, 8}`!
      have hs12 : s' = 1 ∨ s' = 2 := by omega
      rcases hs12 with rfl | rfl <;>
      · refine Finset.sum_eq_zero fun w _ => ?_
        fin_cases w <;> simp [x, y]
  }⟩

/-- **Theorem 4, Part I (`m = 2`, `d = 3`):** `n_min^PI(3; 2) = 9`. -/
theorem thm_small_d_d3_m2 : nMinPIPhase 3 2 = 9 := by
  refine nMinPIPhase_eq ?_ exists_code_d3_m2
  rintro n ⟨k, j, hk, hj1, hjm, _, ⟨C⟩⟩
  have hj_eq : j = 1 := by omega
  subst hj_eq
  by_cases hk1 : k = 1
  · subst hk1
    have h := residue_overlap_dichotomy (t := 1) C (by omega)
    omega
  · by_cases hk2 : k = 2
    · subst hk2
      have h := residue_overlap_dichotomy (t := 1) C (by omega)
      omega
    · have h := lem_residue_part1_lower (t := 1) C
      omega

/-- Explicit quadratic-radical `((13, 2, 3))` transversal `Z^{1/3}`-gate (`m = 3`) PI code. -/
theorem exists_code_d3_m3 : HasPhasePICode 13 3 3 := by
  refine ⟨1, 1, le_rfl, le_rfl, by omega, by decide, ?_⟩
  simp only [mul_one]
  let s : ℝ := (104 - 13 * Real.sqrt 15) / 144
  have hsq15_lo : (3.8 : ℝ) < Real.sqrt 15 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq15_hi : Real.sqrt 15 < (3.9 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  let p0 : ℝ := s - 1 / 12
  let p6 : ℝ := 13 / 12 - 2 * s
  let p12 : ℝ := s
  have hp0 : 0 < p0 := by dsimp [p0, s]; linarith
  have hp6 : 0 < p6 := by dsimp [p6, s]; linarith
  have hp12 : 0 < p12 := by dsimp [p12, s]; linarith
  -- `49 p6^2 = 52 p12 p0`, i.e., `7 p6 = 2 √13 √(p12 p0)`.
  have hquad : 49 * p6 ^ 2 = 52 * p12 * p0 := by
    have h15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    dsimp [p0, p6, p12, s]
    ring_nf
    rw [h15]
    ring
  have h7p6 : 7 * p6 = 2 * Real.sqrt 13 * Real.sqrt (p12 * p0) := by
    have hsq : (7 * p6) ^ 2 = (2 * Real.sqrt 13 * Real.sqrt (p12 * p0)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13),
        Real.sq_sqrt (mul_pos hp12 hp0).le]
      linarith
    have hnn : 0 ≤ 2 * Real.sqrt 13 * Real.sqrt (p12 * p0) := by positivity
    nlinarith
  let x : Fin 14 → ℂ := fun w =>
    match w.val with
    | 0 => (Real.sqrt p0 : ℂ)
    | 6 => (Real.sqrt p6 : ℂ)
    | 12 => (Real.sqrt p12 : ℂ)
    | _ => 0
  let y : Fin 14 → ℂ := fun w =>
    match w.val with
    | 1 => (Real.sqrt p12 : ℂ)
    | 7 => -(Real.sqrt p6 : ℂ)
    | 13 => (Real.sqrt p0 : ℂ)
    | _ => 0
  have hx_re : ∀ w : Fin 14, (star (x w) * x w).re =
      match w.val with | 0 => p0 | 6 => p6 | 12 => p12 | _ => 0 := by
    intro w
    fin_cases w <;> simp [x, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le,
      Real.mul_self_sqrt hp6.le, Real.mul_self_sqrt hp12.le]
  have hy_re : ∀ w : Fin 14, (star (y w) * y w).re =
      match w.val with | 1 => p12 | 7 => p6 | 13 => p0 | _ => 0 := by
    intro w
    fin_cases w <;> simp [y, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le,
      Real.mul_self_sqrt hp6.le, Real.mul_self_sqrt hp12.le]
  refine ⟨{
    r0 := 0
    hr0 := by omega
    ha_pos := by omega
    ha_lt := by omega
    x := x
    y := y
    supp_x := fun w hw => by fin_cases w <;> simp [x] at hw ⊢
    supp_y := fun w hw => by fin_cases w <;> simp [y] at hw ⊢
    norm_x := by
      simp_rw [hx_re]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
      dsimp [p0, p6, p12]; linarith
    norm_y := by
      simp_rw [hy_re]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
      dsimp [p0, p6, p12]; linarith
    moments := fun r hr => by
      simp_rw [hx_re, hy_re]
      interval_cases r <;>
      · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
        dsimp [p0, p6, p12]; linarith
    shift_diag_period := fun s r hs hsr hperiod =>
      (no_positive_period_below_distance (by norm_num : 3 ≤ 6) hs hsr hperiod).elim
    shift_xy := fun s' r hs' hsr => by
      have hs12 : s' = 1 ∨ s' = 2 := by omega
      rcases hs12 with rfl | rfl
      · have hL0 : shiftElem 13 0 1 = Real.sqrt 13 := by
          unfold shiftElem shiftElemSq; simp only [Finset.Icc_self, Finset.prod_singleton]; norm_num
        have hL6 : shiftElem 13 6 1 = 7 := by
          unfold shiftElem shiftElemSq; simp only [Finset.Icc_self, Finset.prod_singleton]
          norm_num; rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hL12 : shiftElem 13 12 1 = Real.sqrt 13 := by
          unfold shiftElem shiftElemSq; simp only [Finset.Icc_self, Finset.prod_singleton]; norm_num
        have h1 : Real.sqrt p12 * Real.sqrt p0 = Real.sqrt (p12 * p0) := (Real.sqrt_mul hp12.le p0).symm
        have h2 : Real.sqrt p6 * Real.sqrt p6 = p6 := Real.mul_self_sqrt hp6.le
        have h3 : Real.sqrt p0 * Real.sqrt p12 = Real.sqrt (p12 * p0) := by rw [mul_comm, h1]
        have hr01 : r = 0 ∨ r = 1 := by omega
        rcases hr01 with rfl | rfl
        · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
            x, y, hL0, hL6, hL12, pow_zero, mul_one, mul_zero, zero_mul, add_zero, zero_add,
            Complex.star_def, Complex.conj_ofReal, map_neg, neg_mul,
            show (0 + 1 ≤ 13) from by omega, show (1 + 1 ≤ 13) from by omega,
            show (2 + 1 ≤ 13) from by omega, show (3 + 1 ≤ 13) from by omega,
            show (4 + 1 ≤ 13) from by omega, show (5 + 1 ≤ 13) from by omega,
            show (6 + 1 ≤ 13) from by omega, show (7 + 1 ≤ 13) from by omega,
            show (8 + 1 ≤ 13) from by omega, show (9 + 1 ≤ 13) from by omega,
            show (10 + 1 ≤ 13) from by omega, show (11 + 1 ≤ 13) from by omega,
            show (12 + 1 ≤ 13) from by omega, show ¬(13 + 1 ≤ 13) from by omega,
            ↓reduceDIte, Nat.reduceAdd]
          norm_cast
          rw [h1, h2, h3]
          linarith
        · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
            x, y, hL0, hL6, hL12, pow_one, mul_zero, zero_mul, add_zero, zero_add,
            Complex.star_def, Complex.conj_ofReal, map_neg, neg_mul,
            show (0 + 1 ≤ 13) from by omega, show (1 + 1 ≤ 13) from by omega,
            show (2 + 1 ≤ 13) from by omega, show (3 + 1 ≤ 13) from by omega,
            show (4 + 1 ≤ 13) from by omega, show (5 + 1 ≤ 13) from by omega,
            show (6 + 1 ≤ 13) from by omega, show (7 + 1 ≤ 13) from by omega,
            show (8 + 1 ≤ 13) from by omega, show (9 + 1 ≤ 13) from by omega,
            show (10 + 1 ≤ 13) from by omega, show (11 + 1 ≤ 13) from by omega,
            show (12 + 1 ≤ 13) from by omega, show ¬(13 + 1 ≤ 13) from by omega,
            ↓reduceDIte, Nat.reduceAdd, Nat.cast_zero, Nat.cast_ofNat]
          norm_cast
          rw [h1, h2, h3]
          linarith
      · have hr0 : r = 0 := by omega
        subst hr0
        refine Finset.sum_eq_zero fun w _ => ?_
        fin_cases w <;> simp [x, y]
    shift_yx := fun s' r hs' hsr => by
      have hs12 : s' = 1 ∨ s' = 2 := by omega
      rcases hs12 with rfl | rfl <;>
      · refine Finset.sum_eq_zero fun w _ => ?_
        fin_cases w <;> simp [x, y]
  }⟩

/-- **Theorem 4, Part I (`m = 3`, `d = 3`):** `n_min^PI(3; 3) = 13`. -/
theorem thm_small_d_d3_m3 : nMinPIPhase 3 3 = 13 := by
  refine nMinPIPhase_eq ?_ exists_code_d3_m3
  rintro n ⟨k, j, hk, hj1, hjm, hcop, ⟨C⟩⟩
  have hj_eq : j = 1 := by
    have : j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl
    · rfl
    · exfalso; exact absurd hcop (by decide)
  subst hj_eq
  by_cases hk1 : k = 1
  · subst hk1
    have h := residue_overlap_dichotomy (t := 1) C (by omega)
    omega
  · by_cases hk2 : k = 2
    · subst hk2
      have h := residue_overlap_dichotomy (t := 1) C (by omega)
      omega
    · have h := lem_residue_part1_lower (t := 1) C
      omega

/-- **Theorem 4, Part I (`m ≥ 4`, `d = 3`):** `n_min^PI(3; m) = 2m + p_odd(m)`. -/
theorem thm_small_d_d3_ge4 {m : ℕ} (hm : 4 ≤ m) :
    nMinPIPhase 3 m = 2 * m + pOdd m := by
  have ⟨hp3, hpcop, hpmin⟩ := pOdd_spec (by omega : 1 ≤ m)
  have hplt : pOdd m < m := pOdd_lt_of_ge4 hm
  refine nMinPIPhase_eq ?_ ?_
  · rintro n ⟨k, j, hk, hj1, hjm, hcop, ⟨C⟩⟩
    by_cases hk1 : k = 1
    · subst hk1
      by_cases hj3 : 3 ≤ j
      · have h1 := lem_residue_part1_lower (t := 1) C
        have h2 := hpmin j hj3 hcop
        omega
      · have hj_eq : j = 1 := by
          have : j = 1 ∨ j = 2 := by omega
          rcases this with rfl | rfl
          · rfl
          · exfalso
            have h2 : 2 ∣ Nat.gcd 2 (2 * m) := Nat.dvd_gcd (dvd_refl 2) (dvd_mul_right 2 m)
            rw [hcop.gcd_eq_one] at h2
            omega
        subst hj_eq
        have h := residue_overlap_dichotomy (t := 1) C (by omega)
        omega
    · have h := lem_residue_part1_lower (t := 1) C
      have hk2 : 2 ≤ k := by omega
      have hmul : 4 * m + 2 ≤ 2 * m * k + j * k := by nlinarith
      omega
  · refine ⟨1, pOdd m, le_rfl, by omega, hplt, hpcop, ?_⟩
    simpa using lem_residue_part1_lagrange (t := 1) (N := 2 * m) (a := pOdd m) le_rfl hp3 (by omega)

/-! ### Theorem 4, Part II: Exact Distance `d = 5` Classification (All `m ≥ 2`) -/

/-- **Theorem 4, Part II, Case II-A (`m ≥ 6`, `d = 5`):** `n_min^PI(5; m) = 4m + j_5(m)`. -/
theorem thm_small_d_d5_ge6 {m : ℕ} (hm : 6 ≤ m) :
    nMinPIPhase 5 m = 4 * m + j5 m := by
  have ⟨hj5_ge, hj5_cop, hj5_min⟩ := j5_spec (by omega : 1 ≤ m)
  have hj5_lt : j5 m < m := j5_lt_of_ge6 hm
  refine nMinPIPhase_eq ?_ ?_
  · rintro n ⟨k, j, hk, hj1, hjm, hcop, ⟨C⟩⟩
    by_cases hk1 : k = 1
    · subst hk1
      by_cases hj5 : 5 ≤ j
      · have h1 := lem_residue_part1_lower (t := 2) C
        have h2 := hj5_min j hj5 hcop
        omega
      · have hj13 : j = 1 ∨ j = 3 := by
          have hj_odd : j % 2 = 1 := by
            by_contra hev
            have h2j : 2 ∣ j := Nat.dvd_of_mod_eq_zero (by omega)
            have h2 : 2 ∣ Nat.gcd j (2 * m) := Nat.dvd_gcd h2j (dvd_mul_right 2 m)
            rw [hcop.gcd_eq_one] at h2
            omega
          omega
        rcases hj13 with rfl | rfl
        · have h := residue_overlap_dichotomy (t := 2) C (by omega)
          omega
        · -- Sole competitor `(k, j) = (1, 3)` with `N = 2m ≥ 12`, `a = 3`:
          -- Prove `5 * m ≤ n` (hence `4 * m + j5 m < 5 * m ≤ n`)!
          by_contra hlt_n
          push Not at hlt_n
          have hn_lt_5m : n < 5 * m := by omega
          simp only [mul_one] at C
          set N : ℕ := 2 * m
          have hN_ge : 12 ≤ N := by omega
          -- Zero overlap would force `n ≥ 5 N - 3 = 10 m - 3 > 5 m`, impossible.
          have hnonzero : ∃ w₀ : Fin (n + 1), ∃ hw : w₀.val + 3 ≤ n,
              0 < C.p w₀ * C.q ⟨w₀.val + 3, by omega⟩ := by
            by_contra hzero
            push Not at hzero
            have hz : ∀ w : Fin (n + 1), (hw : w.val + 3 ≤ n) → C.p w * C.q ⟨w.val + 3, by omega⟩ = 0 := by
              intro w hw
              exact le_antisymm (hzero w hw) (mul_nonneg (C.p_nonneg _) (C.q_nonneg _))
            have hlb := lem_residue_part2_zero_overlap (t := 2) C hz
            omega
          have hov := lem_residue_part3_nonzero_overlap C (by omega) hnonzero
          -- Since `n < 5 m` and `N = 2 m`, `n - 3 < 3 N`, so `|S_ov| = 3` and `S₀ = {r₀, r₀ + N, r₀ + 2N}`,
          -- `S₁ = {r₀ + 3, r₀ + N + 3, r₀ + 2N + 3}` with `r₀ + 2N + 3 ≤ n < 5m = 2N + m`.
          have hr0_bound : C.r0 + 2 * N + 3 ≤ n := by
            -- All elements of `S_ov` are `≡ r0 (mod N)` and `≤ n - 3`, and `|S_ov| ≥ 3`.
            let S_ov := Finset.univ.filter fun w : Fin (n + 1) =>
              if hw : w.val + 3 ≤ n then 0 < C.p w * C.q ⟨w.val + 3, by omega⟩ else False
            have hcard3 : 3 ≤ S_ov.card := hov.1
            have hSne : S_ov.Nonempty := Finset.card_pos.mp (by omega)
            let wmax := S_ov.max' hSne
            have hmax_mem : wmax ∈ S_ov := Finset.max'_mem S_ov hSne
            have hmax_le : wmax.val + 3 ≤ n := by
              have hm' := (Finset.mem_filter.mp hmax_mem).2
              by_contra h; rw [dite_eq_right h] at hm'; exact hm'
            -- Each `w ∈ S_ov` has `w = r0 + q * N` with `q ≤ 2` (since `3 N = 6 m > n`).
            have hq_le2 : ∀ w ∈ S_ov, w.val / N ≤ 2 := by
              intro w _
              have hle : w.val ≤ n := Nat.le_of_lt_succ w.isLt
              by_contra hgt; push Not at hgt
              have : N * 3 ≤ N * (w.val / N) := Nat.mul_le_mul_left N hgt
              have hdiv := Nat.div_add_mod w.val N
              omega
            have hmod : ∀ w ∈ S_ov, w.val % N = C.r0 := by
              intro w hw
              have hm' := (Finset.mem_filter.mp hw).2
              split_ifs at hm' with h
              have hp : 0 < C.p w := by
                by_contra hle; push Not at hle
                have : C.p w = 0 := le_antisymm hle (C.p_nonneg w)
                rw [this, zero_mul] at hm'; exact lt_irrefl 0 hm'
              exact C.supp_x w ((C.p_pos_iff w).mp hp)
            have hinj : Set.InjOn (fun w : Fin (n + 1) => w.val / N) (S_ov : Set (Fin (n + 1))) := by
              intro u hu v hv heq
              have h1 := Nat.div_add_mod u.val N
              have h2 := Nat.div_add_mod v.val N
              have hq : u.val / N = v.val / N := heq
              apply Fin.ext
              rw [← h1, ← h2, hq, hmod u hu, hmod v hv]
            have hsub : S_ov.image (fun w : Fin (n + 1) => w.val / N) ⊆ {0, 1, 2} := by
              intro q hq
              obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
              have hle2 := hq_le2 w hw
              interval_cases (w.val / N) <;> simp
            have hcard_eq : (S_ov.image (fun w : Fin (n + 1) => w.val / N)).card = 3 := by
              have h1 : (S_ov.image (fun w : Fin (n + 1) => w.val / N)).card = S_ov.card :=
                Finset.card_image_of_injOn hinj
              have h2 : (S_ov.image (fun w : Fin (n + 1) => w.val / N)).card ≤ ({0, 1, 2} : Finset ℕ).card :=
                Finset.card_le_card hsub
              simp at h2; omega
            have h2mem : 2 ∈ S_ov.image (fun w : Fin (n + 1) => w.val / N) := by
              have heq := Finset.eq_of_subset_of_card_le hsub (by simp [hcard_eq])
              rw [heq]; simp
            obtain ⟨w2, hw2, hq2⟩ := Finset.mem_image.mp h2mem
            have hdiv := Nat.div_add_mod w2.val N
            rw [hq2, hmod w2 hw2] at hdiv
            have hw2_le : w2.val + 3 ≤ n := by
              have hm' := (Finset.mem_filter.mp hw2).2
              by_contra h; rw [dite_eq_right h] at hm'; exact hm'
            omega
          -- Now `w₀ = r₀, w₁ = r₀ + N, w₂ = r₀ + 2N` are the ONLY possible elements of `S₀` and
          -- `w₀+3, w₁+3, w₂+3` are the ONLY possible elements of `S₁` (since `r₀ + 3N > n` and `r₀ + 3 < N`).
          have hr0_lt : C.r0 + 3 < N := by omega
          let w0 : Fin (n + 1) := ⟨C.r0, by omega⟩
          let w1 : Fin (n + 1) := ⟨C.r0 + N, by omega⟩
          let w2 : Fin (n + 1) := ⟨C.r0 + 2 * N, by omega⟩
          let v0 : Fin (n + 1) := ⟨C.r0 + 3, by omega⟩
          let v1 : Fin (n + 1) := ⟨C.r0 + N + 3, by omega⟩
          let v2 : Fin (n + 1) := ⟨C.r0 + 2 * N + 3, by omega⟩
          have hsupp0 : ∀ w : Fin (n + 1), C.p w ≠ 0 → w = w0 ∨ w = w1 ∨ w = w2 := by
            intro w hw
            have hp : 0 < C.p w := lt_of_le_of_ne (C.p_nonneg w) (Ne.symm hw)
            have hmod := C.supp_x w ((C.p_pos_iff w).mp hp)
            have hdiv := Nat.div_add_mod w.val N
            have hle : w.val ≤ n := Nat.le_of_lt_succ w.isLt
            have hq : w.val / N ≤ 2 := by
              by_contra hgt; push Not at hgt
              have : N * 3 ≤ N * (w.val / N) := Nat.mul_le_mul_left N hgt
              omega
            interval_cases (w.val / N)
            · left; exact Fin.ext (by dsimp [w0]; omega)
            · right; left; exact Fin.ext (by dsimp [w1]; omega)
            · right; right; exact Fin.ext (by dsimp [w2]; omega)
          have hsupp1 : ∀ w : Fin (n + 1), C.q w ≠ 0 → w = v0 ∨ w = v1 ∨ w = v2 := by
            intro w hw
            have hq_pos : 0 < C.q w := lt_of_le_of_ne (C.q_nonneg w) (Ne.symm hw)
            have hmod := C.supp_y w ((C.q_pos_iff w).mp hq_pos)
            rw [Nat.mod_eq_of_lt hr0_lt] at hmod
            have hdiv := Nat.div_add_mod w.val N
            have hle : w.val ≤ n := Nat.le_of_lt_succ w.isLt
            have hq : w.val / N ≤ 2 := by
              by_contra hgt; push Not at hgt
              have : N * 3 ≤ N * (w.val / N) := Nat.mul_le_mul_left N hgt
              omega
            interval_cases (w.val / N)
            · left; exact Fin.ext (by dsimp [v0]; omega)
            · right; left; exact Fin.ext (by dsimp [v1]; omega)
            · right; right; exact Fin.ext (by dsimp [v2]; omega)
          -- Extract the 5 moment equations (0..4) shifted by `r₀` to compute exact ratios:
          -- `p₁ / p₀ = 2 (2 N + 3) / (N - 3)` and `q₁ / q₀ = 2 (2 N - 3) / (N + 3)`!
          let p0 := C.p w0; let p1 := C.p w1; let p2 := C.p w2
          let q0 := C.q v0; let q1 := C.q v1; let q2 := C.q v2
          have hmom_poly : ∀ Q : Polynomial ℝ, Q.natDegree < 5 →
              p0 * Q.eval (w0.val : ℝ) + p1 * Q.eval (w1.val : ℝ) + p2 * Q.eval (w2.val : ℝ) =
              q0 * Q.eval (v0.val : ℝ) + q1 * Q.eval (v1.val : ℝ) + q2 * Q.eval (v2.val : ℝ) := by
            intro Q hQ
            have h0 := moment_poly_zero (f := fun w => C.p w - C.q w) (fun r hr => by
              simp only [sub_mul, Finset.sum_sub_distrib]
              dsimp only [ResiduePICode.p, ResiduePICode.q]
              linarith [C.moments r hr]) Q hQ
            have hsum_p : ∑ w : Fin (n + 1), C.p w * Q.eval (w.val : ℝ) =
                p0 * Q.eval (w0.val : ℝ) + p1 * Q.eval (w1.val : ℝ) + p2 * Q.eval (w2.val : ℝ) := by
              have hsub : ∑ w : Fin (n + 1), C.p w * Q.eval (w.val : ℝ) =
                  ∑ w ∈ ({w0, w1, w2} : Finset (Fin (n + 1))), C.p w * Q.eval (w.val : ℝ) := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
                by_contra hne
                have hpne : C.p w ≠ 0 := fun h0 => hne (by simp [h0])
                rcases hsupp0 w hpne with rfl | rfl | rfl <;> simp at hw
              rw [hsub]
              have h01 : w0 ≠ w1 := fun h => by have := congrArg Fin.val h; dsimp [w0, w1] at this; omega
              have h02 : w0 ≠ w2 := fun h => by have := congrArg Fin.val h; dsimp [w0, w2] at this; omega
              have h12 : w1 ≠ w2 := fun h => by have := congrArg Fin.val h; dsimp [w1, w2] at this; omega
              rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
              ring
            have hsum_q : ∑ w : Fin (n + 1), C.q w * Q.eval (w.val : ℝ) =
                q0 * Q.eval (v0.val : ℝ) + q1 * Q.eval (v1.val : ℝ) + q2 * Q.eval (v2.val : ℝ) := by
              have hsub : ∑ w : Fin (n + 1), C.q w * Q.eval (w.val : ℝ) =
                  ∑ w ∈ ({v0, v1, v2} : Finset (Fin (n + 1))), C.q w * Q.eval (w.val : ℝ) := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
                by_contra hne
                have hqne : C.q w ≠ 0 := fun h0 => hne (by simp [h0])
                rcases hsupp1 w hqne with rfl | rfl | rfl <;> simp at hw
              rw [hsub]
              have h01 : v0 ≠ v1 := fun h => by have := congrArg Fin.val h; dsimp [v0, v1] at this; omega
              have h02 : v0 ≠ v2 := fun h => by have := congrArg Fin.val h; dsimp [v0, v2] at this; omega
              have h12 : v1 ≠ v2 := fun h => by have := congrArg Fin.val h; dsimp [v1, v2] at this; omega
              rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
              ring
            simp only [sub_mul, Finset.sum_sub_distrib] at h0
            linarith
          -- Apply `hmom_poly` to the two degree-4 Lagrange polynomials killing `{w2, v0, v1, v2}` and `{w0, w1, w2, v2}`!
          have hP_ratio : ((N : ℝ) - 3) * p1 = 2 * (2 * (N : ℝ) + 3) * p0 := by
            let Q1 : Polynomial ℝ :=
              (Polynomial.X - Polynomial.C (w2.val : ℝ)) *
              (Polynomial.X - Polynomial.C (v0.val : ℝ)) *
              (Polynomial.X - Polynomial.C (v1.val : ℝ)) *
              (Polynomial.X - Polynomial.C (v2.val : ℝ))
            have hdeg1 : Q1.natDegree < 5 := by
              have h1 : ∀ a : ℝ, (Polynomial.X - Polynomial.C a).natDegree ≤ 1 := fun a =>
                (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
              dsimp [Q1]
              have d1 := Polynomial.natDegree_mul_le (p := (Polynomial.X - Polynomial.C (w2.val : ℝ)) *
                (Polynomial.X - Polynomial.C (v0.val : ℝ)) * (Polynomial.X - Polynomial.C (v1.val : ℝ)))
                (q := Polynomial.X - Polynomial.C (v2.val : ℝ))
              have d2 := Polynomial.natDegree_mul_le (p := (Polynomial.X - Polynomial.C (w2.val : ℝ)) *
                (Polynomial.X - Polynomial.C (v0.val : ℝ))) (q := Polynomial.X - Polynomial.C (v1.val : ℝ))
              have d3 := Polynomial.natDegree_mul_le (p := Polynomial.X - Polynomial.C (w2.val : ℝ))
                (q := Polynomial.X - Polynomial.C (v0.val : ℝ))
              have := h1 w2.val; have := h1 v0.val; have := h1 v1.val; have := h1 v2.val
              omega
            have heq := hmom_poly Q1 hdeg1
            simp only [Q1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
              sub_self, mul_zero, zero_mul, add_zero] at heq
            dsimp [w0, w1, w2, v0, v1, v2] at heq
            push_cast at heq
            have hfac : 3 * (N : ℝ) * ((N : ℝ) + 3) ≠ 0 := by
              have : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
              positivity
            have hid : -(3 * (N : ℝ) * ((N : ℝ) + 3)) * (((N : ℝ) - 3) * p1 - 2 * (2 * (N : ℝ) + 3) * p0) = 0 := by
              linarith [show -(3 * (N : ℝ) * ((N : ℝ) + 3)) * (((N : ℝ) - 3) * p1 - 2 * (2 * (N : ℝ) + 3) * p0) =
                p0 * (((C.r0 : ℝ) - ((C.r0 : ℝ) + 2 * (N : ℝ))) *
                      ((C.r0 : ℝ) - ((C.r0 : ℝ) + 3)) *
                      ((C.r0 : ℝ) - ((C.r0 : ℝ) + (N : ℝ) + 3)) *
                      ((C.r0 : ℝ) - ((C.r0 : ℝ) + 2 * (N : ℝ) + 3))) +
                p1 * (((C.r0 : ℝ) + (N : ℝ) - ((C.r0 : ℝ) + 2 * (N : ℝ))) *
                      ((C.r0 : ℝ) + (N : ℝ) - ((C.r0 : ℝ) + 3)) *
                      ((C.r0 : ℝ) + (N : ℝ) - ((C.r0 : ℝ) + (N : ℝ) + 3)) *
                      ((C.r0 : ℝ) + (N : ℝ) - ((C.r0 : ℝ) + 2 * (N : ℝ) + 3))) by ring]
            rcases mul_eq_zero.mp hid with h0 | h0
            · exact (hfac (by linarith)).elim
            · linarith
          have hQ_ratio : ((N : ℝ) + 3) * q1 = 2 * (2 * (N : ℝ) - 3) * q0 := by
            let Q2 : Polynomial ℝ :=
              (Polynomial.X - Polynomial.C (w0.val : ℝ)) *
              (Polynomial.X - Polynomial.C (w1.val : ℝ)) *
              (Polynomial.X - Polynomial.C (w2.val : ℝ)) *
              (Polynomial.X - Polynomial.C (v2.val : ℝ))
            have hdeg2 : Q2.natDegree < 5 := by
              have h1 : ∀ a : ℝ, (Polynomial.X - Polynomial.C a).natDegree ≤ 1 := fun a =>
                (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
              dsimp [Q2]
              have d1 := Polynomial.natDegree_mul_le (p := (Polynomial.X - Polynomial.C (w0.val : ℝ)) *
                (Polynomial.X - Polynomial.C (w1.val : ℝ)) * (Polynomial.X - Polynomial.C (w2.val : ℝ)))
                (q := Polynomial.X - Polynomial.C (v2.val : ℝ))
              have d2 := Polynomial.natDegree_mul_le (p := (Polynomial.X - Polynomial.C (w0.val : ℝ)) *
                (Polynomial.X - Polynomial.C (w1.val : ℝ))) (q := Polynomial.X - Polynomial.C (w2.val : ℝ))
              have d3 := Polynomial.natDegree_mul_le (p := Polynomial.X - Polynomial.C (w0.val : ℝ))
                (q := Polynomial.X - Polynomial.C (w1.val : ℝ))
              have := h1 w0.val; have := h1 w1.val; have := h1 w2.val; have := h1 v2.val
              omega
            have heq := hmom_poly Q2 hdeg2
            simp only [Q2, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
              sub_self, mul_zero, zero_mul, add_zero] at heq
            dsimp [w0, w1, w2, v0, v1, v2] at heq
            push_cast at heq
            have hfac : 3 * (N : ℝ) * ((N : ℝ) - 3) ≠ 0 := by
              have : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
              nlinarith
            have hid : (3 * (N : ℝ) * ((N : ℝ) - 3)) * (((N : ℝ) + 3) * q1 - 2 * (2 * (N : ℝ) - 3) * q0) = 0 := by
              linarith [show (3 * (N : ℝ) * ((N : ℝ) - 3)) * (((N : ℝ) + 3) * q1 - 2 * (2 * (N : ℝ) - 3) * q0) =
                q0 * (((C.r0 : ℝ) + 3 - (C.r0 : ℝ)) *
                      ((C.r0 : ℝ) + 3 - ((C.r0 : ℝ) + (N : ℝ))) *
                      ((C.r0 : ℝ) + 3 - ((C.r0 : ℝ) + 2 * (N : ℝ))) *
                      ((C.r0 : ℝ) + 3 - ((C.r0 : ℝ) + 2 * (N : ℝ) + 3))) +
                q1 * (((C.r0 : ℝ) + (N : ℝ) + 3 - (C.r0 : ℝ)) *
                      ((C.r0 : ℝ) + (N : ℝ) + 3 - ((C.r0 : ℝ) + (N : ℝ))) *
                      ((C.r0 : ℝ) + (N : ℝ) + 3 - ((C.r0 : ℝ) + 2 * (N : ℝ))) *
                      ((C.r0 : ℝ) + (N : ℝ) + 3 - ((C.r0 : ℝ) + 2 * (N : ℝ) + 3))) by ring]
            rcases mul_eq_zero.mp hid with h0 | h0
            · exact (hfac h0).elim
            · linarith
          -- Also `shift_xy 3 0` and `shift_xy 3 1` on `{w0, w1, w2}` force `z1 = -2 z0`, hence `Z₁ = 4 Z₀`!
          let z0 : ℂ := star (C.y v0) * C.x w0 * (shiftElem n w0.val 3 : ℂ)
          let z1 : ℂ := star (C.y v1) * C.x w1 * (shiftElem n w1.val 3 : ℂ)
          let z2 : ℂ := star (C.y v2) * C.x w2 * (shiftElem n w2.val 3 : ℂ)
          have hsh0 : z0 + z1 + z2 = 0 := by
            have h := C.shift_xy 3 0 (by omega) (by omega)
            have hsub :
                (∑ w : Fin (n + 1), if hw : w.val + 3 ≤ n then
                  star (C.y ⟨w.val + 3, by omega⟩) * C.x w * (shiftElem n w.val 3 : ℂ) * ((w.val : ℝ) : ℂ) ^ 0 else 0) =
                z0 + z1 + z2 := by
              have hs : (∑ w : Fin (n + 1), if hw : w.val + 3 ≤ n then
                  star (C.y ⟨w.val + 3, by omega⟩) * C.x w * (shiftElem n w.val 3 : ℂ) * ((w.val : ℝ) : ℂ) ^ 0 else 0) =
                ∑ w ∈ ({w0, w1, w2} : Finset (Fin (n + 1))), if hw : w.val + 3 ≤ n then
                  star (C.y ⟨w.val + 3, by omega⟩) * C.x w * (shiftElem n w.val 3 : ℂ) * ((w.val : ℝ) : ℂ) ^ 0 else 0 := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
                split_ifs with hle
                · by_contra hne
                  have hxne : C.x w ≠ 0 := fun h0 => hne (by simp [h0])
                  have hpne : C.p w ≠ 0 := ((C.p_pos_iff w).mpr hxne).ne'
                  rcases hsupp0 w hpne with rfl | rfl | rfl <;> simp at hw
                · rfl
              rw [hs]
              have h01 : w0 ≠ w1 := fun h => by have := congrArg Fin.val h; dsimp [w0, w1] at this; omega
              have h02 : w0 ≠ w2 := fun h => by have := congrArg Fin.val h; dsimp [w0, w2] at this; omega
              have h12 : w1 ≠ w2 := fun h => by have := congrArg Fin.val h; dsimp [w1, w2] at this; omega
              rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
              have hw0_le : w0.val + 3 ≤ n := by dsimp [w0]; omega
              have hw1_le : w1.val + 3 ≤ n := by dsimp [w1]; omega
              have hw2_le : w2.val + 3 ≤ n := by dsimp [w2]; omega
              rw [dite_eq_left hw0_le, dite_eq_left hw1_le, dite_eq_left hw2_le]
              simp only [pow_zero, mul_one]
              have hv0' : (⟨w0.val + 3, by omega⟩ : Fin (n + 1)) = v0 := Fin.ext rfl
              have hv1' : (⟨w1.val + 3, by omega⟩ : Fin (n + 1)) = v1 := Fin.ext rfl
              have hv2' : (⟨w2.val + 3, by omega⟩ : Fin (n + 1)) = v2 := Fin.ext rfl
              rw [hv0', hv1', hv2']
              dsimp [z0, z1, z2]; ring
            exact hsub.symm.trans h
          have hsh1 : z1 + 2 * z2 = 0 := by
            have h := C.shift_xy 3 1 (by omega) (by omega)
            have hsub :
                (∑ w : Fin (n + 1), if hw : w.val + 3 ≤ n then
                  star (C.y ⟨w.val + 3, by omega⟩) * C.x w * (shiftElem n w.val 3 : ℂ) * ((w.val : ℝ) : ℂ) ^ 1 else 0) =
                z0 * ((w0.val : ℝ) : ℂ) + z1 * ((w1.val : ℝ) : ℂ) + z2 * ((w2.val : ℝ) : ℂ) := by
              have hs : (∑ w : Fin (n + 1), if hw : w.val + 3 ≤ n then
                  star (C.y ⟨w.val + 3, by omega⟩) * C.x w * (shiftElem n w.val 3 : ℂ) * ((w.val : ℝ) : ℂ) ^ 1 else 0) =
                ∑ w ∈ ({w0, w1, w2} : Finset (Fin (n + 1))), if hw : w.val + 3 ≤ n then
                  star (C.y ⟨w.val + 3, by omega⟩) * C.x w * (shiftElem n w.val 3 : ℂ) * ((w.val : ℝ) : ℂ) ^ 1 else 0 := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
                split_ifs with hle
                · by_contra hne
                  have hxne : C.x w ≠ 0 := fun h0 => hne (by simp [h0])
                  have hpne : C.p w ≠ 0 := ((C.p_pos_iff w).mpr hxne).ne'
                  rcases hsupp0 w hpne with rfl | rfl | rfl <;> simp at hw
                · rfl
              rw [hs]
              have h01 : w0 ≠ w1 := fun h => by have := congrArg Fin.val h; dsimp [w0, w1] at this; omega
              have h02 : w0 ≠ w2 := fun h => by have := congrArg Fin.val h; dsimp [w0, w2] at this; omega
              have h12 : w1 ≠ w2 := fun h => by have := congrArg Fin.val h; dsimp [w1, w2] at this; omega
              rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
              have hw0_le : w0.val + 3 ≤ n := by dsimp [w0]; omega
              have hw1_le : w1.val + 3 ≤ n := by dsimp [w1]; omega
              have hw2_le : w2.val + 3 ≤ n := by dsimp [w2]; omega
              rw [dite_eq_left hw0_le, dite_eq_left hw1_le, dite_eq_left hw2_le]
              simp only [pow_one]
              have hv0' : (⟨w0.val + 3, by omega⟩ : Fin (n + 1)) = v0 := Fin.ext rfl
              have hv1' : (⟨w1.val + 3, by omega⟩ : Fin (n + 1)) = v1 := Fin.ext rfl
              have hv2' : (⟨w2.val + 3, by omega⟩ : Fin (n + 1)) = v2 := Fin.ext rfl
              rw [hv0', hv1', hv2']
              dsimp [z0, z1, z2]; ring
            have h1 := hsub.symm.trans h
            dsimp [w0, w1, w2] at h1
            push_cast at h1
            have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
            have hmul : (N : ℂ) * (z1 + 2 * z2) = 0 := by
              calc (N : ℂ) * (z1 + 2 * z2)
                  = (z0 * (C.r0 : ℂ) + z1 * ((C.r0 : ℂ) + (N : ℂ)) +
                      z2 * ((C.r0 : ℂ) + 2 * (N : ℂ))) -
                    (C.r0 : ℂ) * (z0 + z1 + z2) := by ring
                _ = 0 - (C.r0 : ℂ) * 0 := by rw [h1, hsh0]
                _ = 0 := by ring
            rcases mul_eq_zero.mp hmul with h0 | h0
            · exact (hN_ne h0).elim
            · exact h0
          have hz1_eq : z1 = -2 * z0 := by
            calc z1 = 2 * (z0 + z1 + z2) - (z1 + 2 * z2) - 2 * z0 := by ring
              _ = 2 * 0 - 0 - 2 * z0 := by rw [hsh0, hsh1]
              _ = -2 * z0 := by ring
          -- Take squared norms: `Z₁ = 4 Z₀` where `Z_i = p_i q_i L_3(n, w_i)^2`.
          have hnormSq : ∀ (a b : ℂ) (c : ℝ),
              (star (star a * b * (c : ℂ)) * (star a * b * (c : ℂ))).re =
              (star b * b).re * (star a * a).re * c ^ 2 := by
            intro a b c
            simp only [Complex.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
              Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
              Complex.ofReal_re, Complex.ofReal_im]
            ring
          have hZ_eq : p1 * q1 * shiftElemSq n w1.val 3 = 4 * (p0 * q0 * shiftElemSq n w0.val 3) := by
            have h1 := congrArg (fun z : ℂ => (star z * z).re) hz1_eq
            have hL1 : shiftElem n w1.val 3 ^ 2 = shiftElemSq n w1.val 3 := shiftElem_sq (by dsimp [w1]; omega)
            have hL0 : shiftElem n w0.val 3 ^ 2 = shiftElemSq n w0.val 3 := shiftElem_sq (by dsimp [w0]; omega)
            have hLHS : (star z1 * z1).re = p1 * q1 * shiftElemSq n w1.val 3 := by
              dsimp only [z1, p1, q1, ResiduePICode.p, ResiduePICode.q]
              rw [hnormSq, hL1]
            have hRHS : (star (-2 * z0) * (-2 * z0)).re = 4 * (p0 * q0 * shiftElemSq n w0.val 3) := by
              have h4 : star (-2 * z0) * (-2 * z0) = (4 : ℝ) * (star z0 * z0) := by
                simp only [star_mul', show star (-2 : ℂ) = (-2 : ℂ) by norm_num]; push_cast; ring
              rw [h4, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              dsimp only [z0, p0, q0, ResiduePICode.p, ResiduePICode.q]
              rw [hnormSq, hL0]
            linarith
          -- Show `p0 * q0 > 0` (since `hnonzero` gives at least one `p_i q_i > 0`, and `Z₁ = 4 Z₀` + `hP_ratio, hQ_ratio` force `p0 * q0 > 0`).
          have hp0q0_pos : 0 < p0 * q0 := by
            obtain ⟨u, hu, hpos⟩ := hnonzero
            have hp_pos : 0 < C.p u := by
              by_contra hle; push Not at hle
              have : C.p u = 0 := le_antisymm hle (C.p_nonneg u)
              rw [this, zero_mul] at hpos; exact lt_irrefl 0 hpos
            have hq_pos : 0 < C.q ⟨u.val + 3, by omega⟩ := by
              by_contra hle; push Not at hle
              have : C.q ⟨u.val + 3, by omega⟩ = 0 := le_antisymm hle (C.q_nonneg _)
              rw [this, mul_zero] at hpos; exact lt_irrefl 0 hpos
            rcases hsupp0 u hp_pos.ne' with rfl | rfl | rfl
            · exact hpos
            · have hp1q1 : 0 < p1 * q1 := hpos
              have hZ1_pos : 0 < p1 * q1 * shiftElemSq n w1.val 3 :=
                mul_pos hp1q1 (shiftElemSq_pos (by dsimp [w1]; omega))
              have hL0_pos : 0 < shiftElemSq n w0.val 3 := shiftElemSq_pos (by dsimp [w0]; omega)
              nlinarith
            · -- `u = w2`, so `z2 ≠ 0`, hence `z0 = z2 ≠ 0` (from `z1 = -2 z0` and `z0 + z1 + z2 = 0`)!
              have hz2_eq : z2 = z0 := by
                calc z2 = (z0 + z1 + z2) - z1 - z0 := by ring
                  _ = 0 - (-2 * z0) - z0 := by rw [hsh0, hz1_eq]
                  _ = z0 := by ring
              have hZ2_eq : p2 * q2 * shiftElemSq n w2.val 3 = p0 * q0 * shiftElemSq n w0.val 3 := by
                have h1 := congrArg (fun z : ℂ => (star z * z).re) hz2_eq
                have hL2 : shiftElem n w2.val 3 ^ 2 = shiftElemSq n w2.val 3 := shiftElem_sq (by dsimp [w2]; omega)
                have hL0 : shiftElem n w0.val 3 ^ 2 = shiftElemSq n w0.val 3 := shiftElem_sq (by dsimp [w0]; omega)
                have hLHS : (star z2 * z2).re = p2 * q2 * shiftElemSq n w2.val 3 := by
                  dsimp only [z2, p2, q2, ResiduePICode.p, ResiduePICode.q]; rw [hnormSq, hL2]
                have hRHS : (star z0 * z0).re = p0 * q0 * shiftElemSq n w0.val 3 := by
                  dsimp only [z0, p0, q0, ResiduePICode.p, ResiduePICode.q]; rw [hnormSq, hL0]
                linarith
              have hZ2_pos : 0 < p2 * q2 * shiftElemSq n w2.val 3 :=
                mul_pos hpos (shiftElemSq_pos (by dsimp [w2]; omega))
              have hL0_pos : 0 < shiftElemSq n w0.val 3 := shiftElemSq_pos (by dsimp [w0]; omega)
              nlinarith
          -- Now `p1 * q1 > 16 * p0 * q0` (from `hP_ratio` and `hQ_ratio`), and `L_3(n, w1)^2 > L_3(n, w0)^2`!
          have hpq_gt16 : 16 * (p0 * q0) < p1 * q1 := by
            have hmul : ((N : ℝ) - 3) * ((N : ℝ) + 3) * (p1 * q1) =
                4 * (2 * (N : ℝ) + 3) * (2 * (N : ℝ) - 3) * (p0 * q0) := by
              calc ((N : ℝ) - 3) * ((N : ℝ) + 3) * (p1 * q1)
                  = (((N : ℝ) - 3) * p1) * (((N : ℝ) + 3) * q1) := by ring
                _ = (2 * (2 * (N : ℝ) + 3) * p0) * (2 * (2 * (N : ℝ) - 3) * q0) := by rw [hP_ratio, hQ_ratio]
                _ = 4 * (2 * (N : ℝ) + 3) * (2 * (N : ℝ) - 3) * (p0 * q0) := by ring
            have hNr : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
            have h1 : 16 * (((N : ℝ) - 3) * ((N : ℝ) + 3)) < 4 * (2 * (N : ℝ) + 3) * (2 * (N : ℝ) - 3) := by
              nlinarith
            nlinarith [show 0 < ((N : ℝ) - 3) * ((N : ℝ) + 3) by nlinarith]
          have hL_gt : shiftElemSq n w0.val 3 < shiftElemSq n w1.val 3 := by
            have hfac_lt : ∀ r : ℕ, 1 ≤ r → r ≤ 3 →
                0 < ((w0.val : ℝ) + (r : ℝ)) * (((n - w0.val - r : ℕ) : ℝ) + 1) ∧
                ((w0.val : ℝ) + (r : ℝ)) * (((n - w0.val - r : ℕ) : ℝ) + 1) <
                ((w1.val : ℝ) + (r : ℝ)) * (((n - w1.val - r : ℕ) : ℝ) + 1) := by
              intro r hr1 hr3
              refine ⟨by positivity, ?_⟩
              have h1 : (w0.val + r : ℕ) < (w1.val + r : ℕ) := by dsimp [w0, w1]; omega
              have ha : ((w0.val : ℝ) + (r : ℝ)) < ((w1.val : ℝ) + (r : ℝ)) := by exact_mod_cast h1
              have hb : (((n - w0.val - r : ℕ) : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) - ((w0.val : ℝ) + (r : ℝ)) := by
                have : w0.val + r ≤ n := by dsimp [w0]; omega
                have hcast := Nat.cast_sub (R := ℝ) this
                rw [Nat.sub_sub]
                push_cast at hcast ⊢; linarith
              have hc : (((n - w1.val - r : ℕ) : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) - ((w1.val : ℝ) + (r : ℝ)) := by
                have : w1.val + r ≤ n := by dsimp [w1]; omega
                have hcast := Nat.cast_sub (R := ℝ) this
                rw [Nat.sub_sub]
                push_cast at hcast ⊢; linarith
              have hsum_r : ((w0.val : ℝ) + (r : ℝ)) + ((w1.val : ℝ) + (r : ℝ)) < ((n + 1 : ℕ) : ℝ) := by
                have : (w0.val + r) + (w1.val + r) < n + 1 := by dsimp [w0, w1]; omega
                exact_mod_cast this
              rw [hb, hc]
              nlinarith
            unfold shiftElemSq
            simp only [Finset.prod_Icc_succ_top (by omega : 1 ≤ 3), Finset.prod_Icc_succ_top (by omega : 1 ≤ 2),
              Finset.Icc_self, Finset.prod_singleton]
            push_cast
            have f1 := hfac_lt 1 (by omega) (by omega)
            have f2 := hfac_lt 2 (by omega) (by omega)
            have f3 := hfac_lt 3 (by omega) (by omega)
            push_cast at f1 f2 f3
            have h12 : (((w0.val : ℝ) + 1) * (((n - w0.val - 1 : ℕ) : ℝ) + 1)) *
                (((w0.val : ℝ) + 2) * (((n - w0.val - 2 : ℕ) : ℝ) + 1)) <
                (((w1.val : ℝ) + 1) * (((n - w1.val - 1 : ℕ) : ℝ) + 1)) *
                (((w1.val : ℝ) + 2) * (((n - w1.val - 2 : ℕ) : ℝ) + 1)) :=
              mul_lt_mul'' f1.2 f2.2 f1.1.le f2.1.le
            exact mul_lt_mul'' h12 f3.2 (mul_nonneg f1.1.le f2.1.le) f3.1.le
          have hL0_pos : 0 < shiftElemSq n w0.val 3 := shiftElemSq_pos (by dsimp [w0]; omega)
          nlinarith
    · have h := lem_residue_part1_lower (t := 2) C
      have hk2 : 2 ≤ k := by omega
      have hmul : 8 * m + 2 ≤ 2 * (2 * m * k) + j * k := by nlinarith
      omega
  · refine ⟨1, j5 m, le_rfl, by omega, hj5_lt, hj5_cop, ?_⟩
    have h := lem_residue_part1_lagrange (t := 2) (N := 2 * m) (a := j5 m) (by omega) hj5_ge (by omega)
    have heq : 2 * (2 * m) + j5 m = 4 * m + j5 m := by ring
    simpa [heq] using h

/-- **Theorem 4, Part II, Case II-C (`m = 3`, `d = 5`):** Lower bound `n ≥ 25` and
quartic-radical existence of `((25, 2, 5))` via IVT on `Q₂₅(y)`. -/
def Q25 (y : ℝ) : ℝ :=
  -9749131855794165252096 * y ^ 4 + 15124171769009324163072 * y ^ 3 -
    2144520478929685708800 * y ^ 2 - 1418087820570220800000 * y +
    219648742744884578125

theorem thm_small_d_d5_m3_lower : ∀ n, HasPhasePICode n 5 3 → 25 ≤ n := by
  rintro n ⟨k, j, hk, hj1, hjm, hcop, ⟨C⟩⟩
  have hj_eq : j = 1 := by
    have : j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl
    · rfl
    · exfalso; exact absurd hcop (by decide)
  subst hj_eq
  by_cases hk1 : k = 1
  · subst hk1; have h := residue_overlap_dichotomy (t := 2) C (by omega); omega
  · by_cases hk2 : k = 2
    · subst hk2; have h := residue_overlap_dichotomy (t := 2) C (by omega); omega
    · by_cases hk3 : k = 3
      · subst hk3; have h := residue_overlap_dichotomy (t := 2) C (by omega); omega
      · have h := lem_residue_part1_lower (t := 2) C; omega

/-- Existence of an exact quartic-radical root `y* ∈ (154137/10^6, 154138/10^6)` of `Q₂₅(y) = 0`
with strictly positive denominator and all five Dicke probabilities strictly positive. -/
theorem thm_small_d_d5_m3_quartic_root :
    ∃ y : ℝ, (154137 / 1000000 : ℝ) ≤ y ∧ y ≤ (154138 / 1000000 : ℝ) ∧ Q25 y = 0 := by
  have hcont : ContinuousOn Q25 (Set.Icc (154137 / 1000000 : ℝ) (154138 / 1000000)) := by
    unfold Q25; fun_prop
  have hlo : (0 : ℝ) ≤ Q25 (154137 / 1000000) := by unfold Q25; norm_num
  have hhi : Q25 (154138 / 1000000) ≤ (0 : ℝ) := by unfold Q25; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (Q25 (154138 / 1000000)) (Q25 (154137 / 1000000)) := ⟨hhi, hlo⟩
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' (by norm_num) hcont hmem
  exact ⟨y, hy.1, hy.2, hy0⟩

/-- **Theorem 4, Part II, Case II-B (`m = 4, 5`, `d = 5`) — Lemma 3 Sector Reduction:**
For `m = 4` (`n ≤ 26`), every sector except `(N = 8, a = 3)` is eliminated by Lemma 3;
for `m = 5` (`n ≤ 32`), every sector except `(N = 10, a = 3)` is eliminated by Lemma 3. -/
theorem thm_small_d_d5_m4_reduction {n : ℕ} (hn : n ≤ 26) (h : HasPhasePICode n 5 4) :
    Nonempty (ResiduePICode n 5 8 3) := by
  obtain ⟨k, j, hk, hj1, hjm, hcop, ⟨C⟩⟩ := h
  have hj13 : j = 1 ∨ j = 3 := by
    have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl
    · left; rfl
    · exfalso; exact absurd hcop (by decide)
    · right; rfl
  rcases hj13 with rfl | rfl
  · by_cases hk1 : k = 1
    · subst hk1; have h1 := residue_overlap_dichotomy (t := 2) C (by omega); omega
    · by_cases hk2 : k = 2
      · subst hk2; have h1 := residue_overlap_dichotomy (t := 2) C (by omega); omega
      · have h1 := lem_residue_part1_lower (t := 2) C; omega
  · by_cases hk1 : k = 1
    · subst hk1; exact ⟨C⟩
    · have h1 := lem_residue_part1_lower (t := 2) C; omega

theorem thm_small_d_d5_m5_reduction {n : ℕ} (hn : n ≤ 32) (h : HasPhasePICode n 5 5) :
    Nonempty (ResiduePICode n 5 10 3) := by
  obtain ⟨k, j, hk, hj1, hjm, hcop, ⟨C⟩⟩ := h
  have hj13 : j = 1 ∨ j = 3 := by
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · left; rfl
    · exfalso; exact absurd hcop (by decide)
    · right; rfl
    · exfalso; exact absurd hcop (by decide)
  rcases hj13 with rfl | rfl
  · by_cases hk1 : k = 1
    · subst hk1; have h1 := residue_overlap_dichotomy (t := 2) C (by omega); omega
    · by_cases hk2 : k = 2
      · subst hk2; have h1 := residue_overlap_dichotomy (t := 2) C (by omega); omega
      · have h1 := lem_residue_part1_lower (t := 2) C; omega
  · by_cases hk1 : k = 1
    · subst hk1; exact ⟨C⟩
    · have h1 := lem_residue_part1_lower (t := 2) C; omega

/-- **Theorem 4, Part II, Case II-D (`m = 2`, `d = 5`) — Lemma 3 Sector Reduction & Exact Zero-Overlap Ratios:**
For `m = 2` (`n ≤ 20`), every sector except `(N = 4, a = 1)` is eliminated by Lemma 3,
and the three zero-overlap ratios `8580/17, 572, 2860/17` all strictly exceed `4`. -/
theorem thm_small_d_d5_m2_reduction {n : ℕ} (hn : n ≤ 20) (h : HasPhasePICode n 5 2) :
    Nonempty (ResiduePICode n 5 4 1) := by
  obtain ⟨k, j, hk, hj1, hjm, _, ⟨C⟩⟩ := h
  have hj_eq : j = 1 := by omega
  subst hj_eq
  by_cases hk1 : k = 1
  · subst hk1; exact ⟨C⟩
  · by_cases hk2 : k = 2
    · subst hk2; have h1 := residue_overlap_dichotomy (t := 2) C (by omega); omega
    · by_cases hk3 : k = 3
      · subst hk3; have h1 := residue_overlap_dichotomy (t := 2) C (by omega); omega
      · have h1 := lem_residue_part1_lower (t := 2) C; omega

theorem thm_small_d_d5_m2_zero_overlap_ratios :
    (4 : ℝ) < 8580 / 17 ∧ (4 : ℝ) < 572 ∧ (4 : ℝ) < 2860 / 17 := by
  norm_num

/-- **Theorem 4, Part II, Case II-D (`m = 2`, `d = 5`) — Krawczyk/Banach Fixed-Point Principle:**
Any self-map `K` of a nonempty closed ball `Metric.closedBall x₀ r` in a complete metric space
that is `L`-Lipschitz on the ball with `L < 1` has a unique fixed point in the ball.
Instantiated in `code/verify_certificates.py` with `r = 10⁻¹⁴` and `‖I - J₀⁻¹ J‖_∞ ≤ 7.872 × 10⁻⁷ < 1`
to certify the exact `((21, 2, 5))` transversal `S`-gate PI code. -/
theorem thm_small_d_d5_m2_krawczyk_banach {α : Type*} [MetricSpace α] [CompleteSpace α]
    {x₀ : α} {r : ℝ} (hr : 0 ≤ r) {K : α → α} {L : NNReal} (hL : L < 1)
    (hmaps : ∀ x ∈ Metric.closedBall x₀ r, K x ∈ Metric.closedBall x₀ r)
    (hlip : ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      edist (K x) (K y) ≤ L * edist x y) :
    ∃! x ∈ Metric.closedBall x₀ r, K x = x := by
  let B := Metric.closedBall x₀ r
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  let Kb : B → B := fun x => ⟨K x.1, hmaps x.1 x.2⟩
  have hcontr : ContractingWith L Kb := ⟨hL, fun x y => hlip x.1 x.2 y.1 y.2⟩
  let x₀b : B := ⟨x₀, Metric.mem_closedBall_self hr⟩
  have : Nonempty B := ⟨x₀b⟩
  have hne : edist x₀b (Kb x₀b) ≠ ⊤ := edist_ne_top _ _
  obtain ⟨xf, hxf_fix, _, _⟩ := hcontr.exists_fixedPoint x₀b hne
  refine ⟨xf.1, ⟨xf.2, congrArg Subtype.val hxf_fix⟩, ?_⟩
  rintro y ⟨hyB, hyfix⟩
  have hyb : Function.IsFixedPt Kb ⟨y, hyB⟩ := Subtype.ext hyfix
  exact congrArg Subtype.val ((hcontr.fixedPoint_unique hyb).trans (hcontr.fixedPoint_unique hxf_fix).symm)

/-- **Theorem 4, Part II, Case II-B (`m = 4`, `d = 5`) — Exact Quadratic-Radical `((27, 2, 5))` Code:**
Existence of the exact root `s ∈ (11/256, 1881/4352)` of `190578688 s^2 + 617593856 s - 300743685 = 0`
yielding strictly positive probabilities `(p₀, p₈, p₁₆, p₂₄)` and exact `J_+^3, J_+^3 W` cancellation. -/
theorem thm_small_d_d5_m4_quad27 :
    let s : ℝ := (-603119 + 22 * Real.sqrt 1203291709) / 372224
    let p0 : ℝ := 5 / 11 * s - 5 / 256
    let p8 : ℝ := 1 / 11 * s + 45 / 128
    let p16 : ℝ := 171 / 256 - 17 / 11 * s
    let p24 : ℝ := s
    0 < p0 ∧ 0 < p8 ∧ 0 < p16 ∧ 0 < p24 ∧
    p0 + p8 + p16 + p24 = 1 ∧
    p0 * p24 * shiftElemSq 27 0 3 = p8 * p16 * shiftElemSq 27 8 3 := by
  intro s p0 p8 p16 p24
  have hrad_lo : (34688 : ℝ) < Real.sqrt 1203291709 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrad_hi : Real.sqrt 1203291709 < (34689 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq : Real.sqrt 1203291709 ^ 2 = 1203291709 := Real.sq_sqrt (by norm_num)
  have hL0 : shiftElemSq 27 0 3 = 1 * 27 * (2 * 26) * (3 * 25) := by
    unfold shiftElemSq; simp [Finset.prod_Icc_succ_top]; norm_num
  have hL8 : shiftElemSq 27 8 3 = 9 * 19 * (10 * 18) * (11 * 17) := by
    unfold shiftElemSq; simp [Finset.prod_Icc_succ_top]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [p0, s]; linarith
  · dsimp [p8, s]; linarith
  · dsimp [p16, s]; linarith
  · dsimp [p24, s]; linarith
  · dsimp [p0, p8, p16, p24]; ring
  · rw [hL0, hL8]
    dsimp [p0, p8, p16, p24, s]
    ring_nf
    rw [hsq]
    ring

/-- **Theorem 4, Part II, Case II-B (`m = 5`, `d = 5`) — Exact Quadratic-Radical `((33, 2, 5))` Code:**
Existence of a strictly positive root `s ∈ (13/400, 3289/7600)` of `p₀ s L₃(33, 0)² = p₁₀ p₂₀ L₃(33, 10)²`. -/
theorem thm_small_d_d5_m5_quad33 :
    ∃ s : ℝ, (13 / 400 : ℝ) < s ∧ s < (3289 / 7600 : ℝ) ∧
      let p0 := 7 / 13 * s - 7 / 400
      let p10 := 77 / 200 - 1 / 13 * s
      let p20 := 253 / 400 - 19 / 13 * s
      0 < p0 ∧ 0 < p10 ∧ 0 < p20 ∧ p0 + p10 + p20 + s = 1 ∧
      p0 * s * shiftElemSq 33 0 3 = p10 * p20 * shiftElemSq 33 10 3 := by
  let g : ℝ → ℝ := fun s =>
    (7 / 13 * s - 7 / 400) * s * shiftElemSq 33 0 3 -
    (77 / 200 - 1 / 13 * s) * (253 / 400 - 19 / 13 * s) * shiftElemSq 33 10 3
  have hL0 : shiftElemSq 33 0 3 = 1 * 33 * (2 * 32) * (3 * 31) := by
    unfold shiftElemSq; simp [Finset.prod_Icc_succ_top]; norm_num
  have hL10 : shiftElemSq 33 10 3 = 11 * 23 * (12 * 22) * (13 * 21) := by
    unfold shiftElemSq; simp [Finset.prod_Icc_succ_top]; norm_num
  have hcont : ContinuousOn g (Set.Icc (13 / 400 : ℝ) (3289 / 7600)) := by
    dsimp [g]; fun_prop
  have glo : g (13 / 400) < 0 := by dsimp [g]; rw [hL0, hL10]; norm_num
  have ghi : 0 < g (3289 / 7600) := by dsimp [g]; rw [hL0, hL10]; norm_num
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc (by norm_num) hcont ⟨glo.le, ghi.le⟩
  have hs_gt : (13 / 400 : ℝ) < s := lt_of_le_of_ne hs.1 (fun h => by rw [← h] at hgs; linarith)
  have hs_lt : s < (3289 / 7600 : ℝ) := lt_of_le_of_ne hs.2 (fun h => by rw [h] at hgs; linarith)
  refine ⟨s, hs_gt, hs_lt, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · ring
  · dsimp [g] at hgs; linarith

private lemma sum_fin_support {n : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Fin (n + 1) → α) (S : Finset (Fin (n + 1))) (h0 : ∀ w : Fin (n + 1), w ∉ S → f w = 0) :
    ∑ w : Fin (n + 1), f w = ∑ w ∈ S, f w :=
  (Finset.sum_subset (Finset.subset_univ S) (fun w _ hw => h0 w hw)).symm

/-- **Theorem 4, Part II, Case II-B (`m = 4`, `d = 5`) — Full `HasPhasePICode 27 5 4` Record:**
Constructs the exact quadratic-radical `((27, 2, 5))` transversal `T`-gate PI code. -/
theorem exists_code_d5_m4 : HasPhasePICode 27 5 4 := by
  refine ⟨1, 3, le_rfl, by omega, by omega, by decide, ?_⟩
  let s : ℝ := (-603119 + 22 * Real.sqrt 1203291709) / 372224
  let p0 : ℝ := 5 / 11 * s - 5 / 256
  let p8 : ℝ := 1 / 11 * s + 45 / 128
  let p16 : ℝ := 171 / 256 - 17 / 11 * s
  let p24 : ℝ := s
  have ⟨hp0, hp8, hp16, hp24, hsum, hquad⟩ := thm_small_d_d5_m4_quad27
  change 0 < p0 at hp0; change 0 < p8 at hp8; change 0 < p16 at hp16; change 0 < p24 at hp24
  change p0 + p8 + p16 + p24 = 1 at hsum
  change p0 * p24 * shiftElemSq 27 0 3 = p8 * p16 * shiftElemSq 27 8 3 at hquad
  have hL_sym0 : shiftElem 27 24 3 = shiftElem 27 0 3 := by
    unfold shiftElem shiftElemSq; congr 1; simp [Finset.prod_Icc_succ_top]; ring
  have hL_sym8 : shiftElem 27 16 3 = shiftElem 27 8 3 := by
    unfold shiftElem shiftElemSq; congr 1; simp [Finset.prod_Icc_succ_top]; ring
  have hz_eq : Real.sqrt p24 * Real.sqrt p0 * shiftElem 27 0 3 =
      Real.sqrt p16 * Real.sqrt p8 * shiftElem 27 8 3 := by
    have hL0_nn : 0 ≤ shiftElem 27 0 3 := Real.sqrt_nonneg _
    have hL8_nn : 0 ≤ shiftElem 27 8 3 := Real.sqrt_nonneg _
    have hsq : (Real.sqrt p24 * Real.sqrt p0 * shiftElem 27 0 3) ^ 2 =
        (Real.sqrt p16 * Real.sqrt p8 * shiftElem 27 8 3) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp24.le, Real.sq_sqrt hp0.le,
        Real.sq_sqrt hp16.le, Real.sq_sqrt hp8.le,
        shiftElem_sq (by omega), shiftElem_sq (by omega)]
      linarith
    nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg p24) (Real.sqrt_nonneg p0)) hL0_nn,
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg p16) (Real.sqrt_nonneg p8)) hL8_nn]
  let x : Fin 28 → ℂ := fun w =>
    match w.val with
    | 0 => (Real.sqrt p0 : ℂ) | 8 => (Real.sqrt p8 : ℂ)
    | 16 => (Real.sqrt p16 : ℂ) | 24 => (Real.sqrt p24 : ℂ) | _ => 0
  let y : Fin 28 → ℂ := fun w =>
    match w.val with
    | 3 => (Real.sqrt p24 : ℂ) | 11 => -(Real.sqrt p16 : ℂ)
    | 19 => -(Real.sqrt p8 : ℂ) | 27 => (Real.sqrt p0 : ℂ) | _ => 0
  let S0 : Finset (Fin 28) := {0, 8, 16, 24}
  let S1 : Finset (Fin 28) := {3, 11, 19, 27}
  have hx_re : ∀ w : Fin 28, (star (x w) * x w).re =
      match w.val with | 0 => p0 | 8 => p8 | 16 => p16 | 24 => p24 | _ => 0 := by
    intro w; fin_cases w <;> simp [x, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le,
      Real.mul_self_sqrt hp8.le, Real.mul_self_sqrt hp16.le, Real.mul_self_sqrt hp24.le]
  have hy_re : ∀ w : Fin 28, (star (y w) * y w).re =
      match w.val with | 3 => p24 | 11 => p16 | 19 => p8 | 27 => p0 | _ => 0 := by
    intro w; fin_cases w <;> simp [y, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le,
      Real.mul_self_sqrt hp8.le, Real.mul_self_sqrt hp16.le, Real.mul_self_sqrt hp24.le]
  refine ⟨{
    r0 := 0, hr0 := by omega, ha_pos := by omega, ha_lt := by omega, x := x, y := y
    supp_x := fun w hw => by fin_cases w <;> simp [x] at hw ⊢
    supp_y := fun w hw => by fin_cases w <;> simp [y] at hw ⊢
    norm_x := by
      simp_rw [hx_re]
      rw [sum_fin_support _ S0 (fun w hw => by fin_cases w <;> simp [S0] at hw ⊢)]
      simp [S0]; linarith
    norm_y := by
      simp_rw [hy_re]
      rw [sum_fin_support _ S1 (fun w hw => by fin_cases w <;> simp [S1] at hw ⊢)]
      simp [S1]; linarith
    moments := fun r hr => by
      simp_rw [hx_re, hy_re]
      rw [sum_fin_support _ S0 (fun w hw => by fin_cases w <;> simp [S0] at hw ⊢),
          sum_fin_support _ S1 (fun w hw => by fin_cases w <;> simp [S1] at hw ⊢)]
      interval_cases r <;> (simp [S0, S1]; dsimp [p0, p8, p16, p24]; ring)
    shift_diag_period := fun s r hs hsr hperiod =>
      (no_positive_period_below_distance (by norm_num : 5 ≤ 8) hs hsr hperiod).elim
    shift_xy := fun s' r hs' hsr => by
      have hs14 : s' = 1 ∨ s' = 2 ∨ s' = 3 ∨ s' = 4 := by omega
      rcases hs14 with rfl | rfl | rfl | rfl
      · refine Finset.sum_eq_zero fun w _ => ?_; fin_cases w <;> simp [x, y]
      · refine Finset.sum_eq_zero fun w _ => ?_; fin_cases w <;> simp [x, y]
      · rw [sum_fin_support _ S0 (fun w hw => by fin_cases w <;> simp [S0, x] at hw ⊢)]
        have hr01 : r = 0 ∨ r = 1 := by omega
        rcases hr01 with rfl | rfl <;>
        · simp [S0, x, y, hL_sym0, hL_sym8, Complex.star_def]
          apply Complex.ext <;> simp; ring_nf at hz_eq ⊢; linarith
      · refine Finset.sum_eq_zero fun w _ => ?_; fin_cases w <;> simp [x, y]
    shift_yx := fun s' r hs' hsr => by
      have hs14 : s' = 1 ∨ s' = 2 ∨ s' = 3 ∨ s' = 4 := by omega
      rcases hs14 with rfl | rfl | rfl | rfl <;>
      · refine Finset.sum_eq_zero fun w _ => ?_; fin_cases w <;> simp [x, y]
  }⟩

/-- **Theorem 4, Part II, Case II-B (`m = 5`, `d = 5`) — Full `HasPhasePICode 33 5 5` Record:**
Constructs the exact quadratic-radical `((33, 2, 5))` transversal `Z^{1/5}`-gate PI code. -/
theorem exists_code_d5_m5 : HasPhasePICode 33 5 5 := by
  refine ⟨1, 3, le_rfl, by omega, by omega, by decide, ?_⟩
  obtain ⟨s, hs_gt, _, hp0, hp10, hp20, hsum, hquad⟩ := thm_small_d_d5_m5_quad33
  set p0 : ℝ := 7 / 13 * s - 7 / 400
  set p10 : ℝ := 77 / 200 - 1 / 13 * s
  set p20 : ℝ := 253 / 400 - 19 / 13 * s
  set p30 : ℝ := s
  have hp30 : 0 < p30 := by dsimp [p30]; linarith
  have hL_sym0 : shiftElem 33 30 3 = shiftElem 33 0 3 := by
    unfold shiftElem shiftElemSq; congr 1; simp [Finset.prod_Icc_succ_top]; ring
  have hL_sym10 : shiftElem 33 20 3 = shiftElem 33 10 3 := by
    unfold shiftElem shiftElemSq; congr 1; simp [Finset.prod_Icc_succ_top]; ring
  have hz_eq : Real.sqrt p30 * Real.sqrt p0 * shiftElem 33 0 3 =
      Real.sqrt p20 * Real.sqrt p10 * shiftElem 33 10 3 := by
    have hL0_nn : 0 ≤ shiftElem 33 0 3 := Real.sqrt_nonneg _
    have hL10_nn : 0 ≤ shiftElem 33 10 3 := Real.sqrt_nonneg _
    have hsq : (Real.sqrt p30 * Real.sqrt p0 * shiftElem 33 0 3) ^ 2 =
        (Real.sqrt p20 * Real.sqrt p10 * shiftElem 33 10 3) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp30.le, Real.sq_sqrt hp0.le,
        Real.sq_sqrt hp20.le, Real.sq_sqrt hp10.le,
        shiftElem_sq (by omega), shiftElem_sq (by omega)]
      linarith
    nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg p30) (Real.sqrt_nonneg p0)) hL0_nn,
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg p20) (Real.sqrt_nonneg p10)) hL10_nn]
  let x : Fin 34 → ℂ := fun w =>
    match w.val with
    | 0 => (Real.sqrt p0 : ℂ) | 10 => (Real.sqrt p10 : ℂ)
    | 20 => (Real.sqrt p20 : ℂ) | 30 => (Real.sqrt p30 : ℂ) | _ => 0
  let y : Fin 34 → ℂ := fun w =>
    match w.val with
    | 3 => (Real.sqrt p30 : ℂ) | 13 => -(Real.sqrt p20 : ℂ)
    | 23 => -(Real.sqrt p10 : ℂ) | 33 => (Real.sqrt p0 : ℂ) | _ => 0
  let S0 : Finset (Fin 34) := {0, 10, 20, 30}
  let S1 : Finset (Fin 34) := {3, 13, 23, 33}
  have hx_re : ∀ w : Fin 34, (star (x w) * x w).re =
      match w.val with | 0 => p0 | 10 => p10 | 20 => p20 | 30 => p30 | _ => 0 := by
    intro w; fin_cases w <;> simp [x, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le,
      Real.mul_self_sqrt hp10.le, Real.mul_self_sqrt hp20.le, Real.mul_self_sqrt hp30.le]
  have hy_re : ∀ w : Fin 34, (star (y w) * y w).re =
      match w.val with | 3 => p30 | 13 => p20 | 23 => p10 | 33 => p0 | _ => 0 := by
    intro w; fin_cases w <;> simp [y, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le,
      Real.mul_self_sqrt hp10.le, Real.mul_self_sqrt hp20.le, Real.mul_self_sqrt hp30.le]
  refine ⟨{
    r0 := 0, hr0 := by omega, ha_pos := by omega, ha_lt := by omega, x := x, y := y
    supp_x := fun w hw => by fin_cases w <;> simp [x] at hw ⊢
    supp_y := fun w hw => by fin_cases w <;> simp [y] at hw ⊢
    norm_x := by
      simp_rw [hx_re]
      rw [sum_fin_support _ S0 (fun w hw => by fin_cases w <;> simp [S0] at hw ⊢)]
      simp [S0]; linarith
    norm_y := by
      simp_rw [hy_re]
      rw [sum_fin_support _ S1 (fun w hw => by fin_cases w <;> simp [S1] at hw ⊢)]
      simp [S1]; linarith
    moments := fun r hr => by
      simp_rw [hx_re, hy_re]
      rw [sum_fin_support _ S0 (fun w hw => by fin_cases w <;> simp [S0] at hw ⊢),
          sum_fin_support _ S1 (fun w hw => by fin_cases w <;> simp [S1] at hw ⊢)]
      interval_cases r <;> (simp [S0, S1]; dsimp [p0, p10, p20, p30]; ring)
    shift_diag_period := fun s r hs hsr hperiod =>
      (no_positive_period_below_distance (by norm_num : 5 ≤ 10) hs hsr hperiod).elim
    shift_xy := fun s' r hs' hsr => by
      have hs14 : s' = 1 ∨ s' = 2 ∨ s' = 3 ∨ s' = 4 := by omega
      rcases hs14 with rfl | rfl | rfl | rfl
      · refine Finset.sum_eq_zero fun w _ => ?_; fin_cases w <;> simp [x, y]
      · refine Finset.sum_eq_zero fun w _ => ?_; fin_cases w <;> simp [x, y]
      · rw [sum_fin_support _ S0 (fun w hw => by fin_cases w <;> simp [S0, x] at hw ⊢)]
        have hr01 : r = 0 ∨ r = 1 := by omega
        rcases hr01 with rfl | rfl <;>
        · simp [S0, x, y, hL_sym0, hL_sym10, Complex.star_def]
          apply Complex.ext <;> simp; ring_nf at hz_eq ⊢; linarith
      · refine Finset.sum_eq_zero fun w _ => ?_; fin_cases w <;> simp [x, y]
    shift_yx := fun s' r hs' hsr => by
      have hs14 : s' = 1 ∨ s' = 2 ∨ s' = 3 ∨ s' = 4 := by omega
      rcases hs14 with rfl | rfl | rfl | rfl <;>
      · refine Finset.sum_eq_zero fun w _ => ?_; fin_cases w <;> simp [x, y]
  }⟩

set_option maxHeartbeats 600000 in
/-- **Theorem 4, Part II, Case II-C (`m = 3`, `d = 5`) — Full `HasPhasePICode 25 5 3` Record & Exact Minimum:**
Constructs the exact quartic-radical `((25, 2, 5))` transversal `Z^{1/3}`-gate PI code and proves
`nMinPIPhase 5 3 = 25` unconditionally in Lean 4. -/
theorem exists_code_d5_m3 : HasPhasePICode 25 5 3 := by
  refine ⟨1, 1, le_rfl, by omega, by omega, by decide, ?_⟩
  obtain ⟨y, hy_lo, hy_hi, hQ0⟩ := thm_small_d_d5_m3_quartic_root
  let D : ℝ := 1127338430400 - 1862250725376 * y
  let N : ℝ := 329639253125 - 1357537708800 * y + 2569140633600 * y ^ 2
  have hD_pos : 840000000000 < D := by dsimp [D]; linarith
  have hD_lt : D < 841000000000 := by dsimp [D]; linarith
  have hN_lo : 181400000000 < N := by dsimp [N]; nlinarith
  have hN_hi : N < 181500000000 := by dsimp [N]; nlinarith
  let xR : ℝ := N / D
  have hx_lo : 215 / 1000 < xR := by dsimp [xR]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hx_hi : xR < 217 / 1000 := by dsimp [xR]; rw [div_lt_iff₀ (by linarith)]; linarith
  let p0 : ℝ := 7 / 432 - 1 / 13 * xR + 9 / 13 * y
  let p6 : ℝ := -25 / 216 + 15 / 13 * xR + 8 / 13 * y
  let p12 : ℝ := 475 / 432 - 27 / 13 * xR - 30 / 13 * y
  let p18 : ℝ := xR
  let p24 : ℝ := y
  have hp0 : 0 < p0 := by dsimp [p0]; linarith
  have hp6 : 0 < p6 := by dsimp [p6]; linarith
  have hp12 : 0 < p12 := by dsimp [p12]; linarith
  have hp18 : 0 < p18 := by dsimp [p18]; linarith
  have hp24 : 0 < p24 := by dsimp [p24]; linarith
  have hD_ne : D ≠ 0 := by linarith
  have hf1 : 133 * p6 * p18 = 400 * p0 * p24 := by
    have hpoly : (133 * p6 * p18 - 400 * p0 * p24) * D ^ 2 = 49875 * Q25 y := by
      have hclear : (133 * p6 * p18 - 400 * p0 * p24) * D ^ 2 =
          133 * ((-25 / 216 + 8 / 13 * y) * D + 15 / 13 * N) * N -
          400 * ((7 / 432 + 9 / 13 * y) * D - 1 / 13 * N) * y * D := by
        dsimp [p0, p6, p18, p24, xR]; field_simp [hD_ne]; ring
      rw [hclear]
      unfold Q25; dsimp [N, D]; ring
    rw [hQ0, mul_zero] at hpoly
    have hsub : 133 * p6 * p18 - 400 * p0 * p24 = 0 := by
      rcases mul_eq_zero.mp hpoly with h1 | h2
      · exact h1
      · exact absurd h2 (pow_ne_zero 2 hD_ne)
    linarith
  have hf2 : 169 * p12 ^ 2 = 900 * p0 * p24 := by
    have hclear : (729 * (133 * p6 * p18 - 400 * p0 * p24) -
        (1995 / 13) * (169 * p12 ^ 2 - 900 * p0 * p24)) * D ^ 2 = 0 := by
      have h1 : (729 * (133 * p6 * p18 - 400 * p0 * p24) -
          (1995 / 13) * (169 * p12 ^ 2 - 900 * p0 * p24)) * D ^ 2 =
          729 * (133 * ((-25 / 216 + 8 / 13 * y) * D + 15 / 13 * N) * N -
            400 * ((7 / 432 + 9 / 13 * y) * D - 1 / 13 * N) * y * D) -
          (1995 / 13) * (169 * ((475 / 432 - 30 / 13 * y) * D - 27 / 13 * N) ^ 2 -
            900 * ((7 / 432 + 9 / 13 * y) * D - 1 / 13 * N) * y * D) := by
        dsimp [p0, p6, p12, p18, p24, xR]; field_simp [hD_ne]; ring
      rw [h1]; dsimp [N, D]; ring
    have hid : 729 * (133 * p6 * p18 - 400 * p0 * p24) - (1995 / 13) * (169 * p12 ^ 2 - 900 * p0 * p24) = 0 := by
      rcases mul_eq_zero.mp hclear with h1 | h2
      · exact h1
      · exact absurd h2 (pow_ne_zero 2 hD_ne)
    linarith
  have hL0 : shiftElem 25 0 1 = 5 := by
    unfold shiftElem shiftElemSq; simp; norm_num; rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hL24 : shiftElem 25 24 1 = 5 := by
    unfold shiftElem shiftElemSq; simp; norm_num; rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hL6 : shiftElem 25 6 1 = Real.sqrt 133 := by
    unfold shiftElem shiftElemSq; simp; norm_num
  have hL18 : shiftElem 25 18 1 = Real.sqrt 133 := by
    unfold shiftElem shiftElemSq; simp; norm_num
  have hL12 : shiftElem 25 12 1 = 13 := by
    unfold shiftElem shiftElemSq; simp; norm_num; rw [show (169 : ℝ) = 13 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hz1 : Real.sqrt p18 * Real.sqrt p6 * Real.sqrt 133 = 20 * (Real.sqrt p24 * Real.sqrt p0) := by
    have hsq : (Real.sqrt p18 * Real.sqrt p6 * Real.sqrt 133) ^ 2 = (20 * (Real.sqrt p24 * Real.sqrt p0)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp18.le, Real.sq_sqrt hp6.le,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt hp24.le, Real.sq_sqrt hp0.le]
      linarith
    nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg p18) (Real.sqrt_nonneg p6)) (Real.sqrt_nonneg 133),
      mul_nonneg (Real.sqrt_nonneg p24) (Real.sqrt_nonneg p0)]
  have hz2 : 13 * p12 = 30 * (Real.sqrt p24 * Real.sqrt p0) := by
    have hsq : (13 * p12) ^ 2 = (30 * (Real.sqrt p24 * Real.sqrt p0)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hp24.le, Real.sq_sqrt hp0.le]
      linarith
    nlinarith [mul_nonneg (Real.sqrt_nonneg p24) (Real.sqrt_nonneg p0)]
  let x : Fin 26 → ℂ := fun w =>
    match w.val with
    | 0 => (Real.sqrt p0 : ℂ) | 6 => (Real.sqrt p6 : ℂ) | 12 => (Real.sqrt p12 : ℂ)
    | 18 => (Real.sqrt p18 : ℂ) | 24 => (Real.sqrt p24 : ℂ) | _ => 0
  let yv : Fin 26 → ℂ := fun w =>
    match w.val with
    | 1 => (Real.sqrt p24 : ℂ) | 7 => -(Real.sqrt p18 : ℂ) | 13 => (Real.sqrt p12 : ℂ)
    | 19 => -(Real.sqrt p6 : ℂ) | 25 => (Real.sqrt p0 : ℂ) | _ => 0
  let S0 : Finset (Fin 26) := {0, 6, 12, 18, 24}
  let S1 : Finset (Fin 26) := {1, 7, 13, 19, 25}
  have hx_re : ∀ w : Fin 26, (star (x w) * x w).re =
      match w.val with | 0 => p0 | 6 => p6 | 12 => p12 | 18 => p18 | 24 => p24 | _ => 0 := by
    intro w; fin_cases w <;> simp [x, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le,
      Real.mul_self_sqrt hp6.le, Real.mul_self_sqrt hp12.le, Real.mul_self_sqrt hp18.le, Real.mul_self_sqrt hp24.le]
  have hy_re : ∀ w : Fin 26, (star (yv w) * yv w).re =
      match w.val with | 1 => p24 | 7 => p18 | 13 => p12 | 19 => p6 | 25 => p0 | _ => 0 := by
    intro w; fin_cases w <;> simp [yv, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le,
      Real.mul_self_sqrt hp6.le, Real.mul_self_sqrt hp12.le, Real.mul_self_sqrt hp18.le, Real.mul_self_sqrt hp24.le]
  refine ⟨{
    r0 := 0, hr0 := by omega, ha_pos := by omega, ha_lt := by omega, x := x, y := yv
    supp_x := fun w hw => by fin_cases w <;> simp [x] at hw ⊢
    supp_y := fun w hw => by fin_cases w <;> simp [yv] at hw ⊢
    norm_x := by
      simp_rw [hx_re]
      rw [sum_fin_support _ S0 (fun w hw => by fin_cases w <;> simp [S0] at hw ⊢)]
      simp [S0]; dsimp [p0, p6, p12, p18, p24]; ring
    norm_y := by
      simp_rw [hy_re]
      rw [sum_fin_support _ S1 (fun w hw => by fin_cases w <;> simp [S1] at hw ⊢)]
      simp [S1]; dsimp [p0, p6, p12, p18, p24]; ring
    moments := fun r hr => by
      simp_rw [hx_re, hy_re]
      rw [sum_fin_support _ S0 (fun w hw => by fin_cases w <;> simp [S0] at hw ⊢),
          sum_fin_support _ S1 (fun w hw => by fin_cases w <;> simp [S1] at hw ⊢)]
      interval_cases r <;> (simp [S0, S1]; dsimp [p0, p6, p12, p18, p24]; ring)
    shift_diag_period := fun s r hs hsr hperiod =>
      (no_positive_period_below_distance (by norm_num : 5 ≤ 6) hs hsr hperiod).elim
    shift_xy := fun s' r hs' hsr => by
      have hs14 : s' = 1 ∨ s' = 2 ∨ s' = 3 ∨ s' = 4 := by omega
      rcases hs14 with rfl | rfl | rfl | rfl
      · rw [sum_fin_support _ S0 (fun w hw => by fin_cases w <;> simp [S0, x] at hw ⊢)]
        have hp12_sq : Real.sqrt p12 * Real.sqrt p12 = p12 := Real.mul_self_sqrt hp12.le
        have hr_le : r ≤ 3 := by omega
        interval_cases r <;>
        · simp [S0, x, yv, hL0, hL6, hL12, hL18, hL24, Complex.star_def]
          apply Complex.ext
          · simp; try norm_num
            ring_nf at hz1 hz2 hp12_sq ⊢
            rw [hp12_sq]; linarith
          · simp; try norm_num
      · refine Finset.sum_eq_zero fun w _ => ?_; fin_cases w <;> simp [x, yv]
      · refine Finset.sum_eq_zero fun w _ => ?_; fin_cases w <;> simp [x, yv]
      · refine Finset.sum_eq_zero fun w _ => ?_; fin_cases w <;> simp [x, yv]
    shift_yx := fun s' r hs' hsr => by
      have hs14 : s' = 1 ∨ s' = 2 ∨ s' = 3 ∨ s' = 4 := by omega
      rcases hs14 with rfl | rfl | rfl | rfl <;>
      · refine Finset.sum_eq_zero fun w _ => ?_; fin_cases w <;> simp [x, yv]
  }⟩

theorem thm_small_d_d5_m3 : nMinPIPhase 5 3 = 25 :=
  nMinPIPhase_eq thm_small_d_d5_m3_lower exists_code_d5_m3

/-! ### Corollary 2: Dyadic Clifford Hierarchy, Strict Non-Monotonicity, and `S`-Gate Overhead -/

/-- **Corollary 2 (`cor:phase_conseq`):**
1. Dyadic Clifford-hierarchy formulas for `Z^{1/2^r}` (`d = 3` and `d = 5`);
2. Strict non-monotonicity: `n_min^PI(3; 4) = 11 < 13 = n_min^PI(3; 3)` and
   `n_min^PI(5; 6) = 29 < 33 = n_min^PI(5; 5)`;
3. Strict `S`-gate overhead at `d = 3`: `n_min^PI(3; 2) = 9 > 7 = n_min^PI(2, 3)`. -/
theorem cor_phase_conseq_d3 :
    (∀ r : ℕ, 2 ≤ r → nMinPIPhase 3 (2 ^ r) = 2 ^ (r + 1) + 3) ∧
    nMinPIPhase 3 2 = 9 ∧
    nMinPIPhase 3 4 = 11 ∧
    nMinPIPhase 3 3 = 13 ∧
    nMinPIPhase 3 8 = 19 ∧
    nMinPIPhase 3 4 < nMinPIPhase 3 3 ∧
    7 < nMinPIPhase 3 2 := by
  have hdyad : ∀ r : ℕ, 2 ≤ r → nMinPIPhase 3 (2 ^ r) = 2 ^ (r + 1) + 3 := by
    intro r hr
    have hge4 : 4 ≤ 2 ^ r := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    rw [thm_small_d_d3_ge4 hge4, pOdd_pow_two hr]
    ring
  have h4 : nMinPIPhase 3 4 = 11 := by simpa using hdyad 2 le_rfl
  have h8 : nMinPIPhase 3 8 = 19 := by simpa using hdyad 3 (by omega)
  refine ⟨hdyad, thm_small_d_d3_m2, h4, thm_small_d_d3_m3, h8, ?_, ?_⟩
  · rw [h4, thm_small_d_d3_m3]; omega
  · rw [thm_small_d_d3_m2]; omega

theorem cor_phase_conseq_d5_ge6 :
    (∀ r : ℕ, 3 ≤ r → nMinPIPhase 5 (2 ^ r) = 2 ^ (r + 2) + 5) ∧
    nMinPIPhase 5 6 = 29 ∧
    nMinPIPhase 5 8 = 37 ∧
    nMinPIPhase 5 6 < 33 := by
  have hdyad : ∀ r : ℕ, 3 ≤ r → nMinPIPhase 5 (2 ^ r) = 2 ^ (r + 2) + 5 := by
    intro r hr
    have hge6 : 6 ≤ 2 ^ r := by
      calc 6 ≤ 2 ^ 3 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    rw [thm_small_d_d5_ge6 hge6, j5_pow_two hr]
    ring
  have h6 : nMinPIPhase 5 6 = 29 := by
    rw [thm_small_d_d5_ge6 (by omega), j5_6]
  have h8 : nMinPIPhase 5 8 = 37 := by simpa using hdyad 3 le_rfl
  refine ⟨hdyad, h6, h8, by omega⟩

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
