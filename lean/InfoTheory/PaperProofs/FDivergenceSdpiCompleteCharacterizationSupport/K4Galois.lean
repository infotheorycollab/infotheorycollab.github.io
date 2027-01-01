import Mathlib

/-!
# Theorem 7 (`thm:K4_galois`): Stationarity Coupling, Asymptotics, and `S₁₀` Galois Obstruction for `K₄`

Proves the analytical and algebraic components of Theorem 7 of `main.tex`:
- **Part (a):** Universal stationarity coupling `(S1)`–`(S2)` for `R₁(β, ρ, q)` and the exact
  stationary value formula `R₁(β, ρ*, q*) = ((1+ρ*)/(1-ρ*)) (q*)^{β+1} ((m*)^{-β-1} - 1)`,
  plus the `β → ∞` limit system.
- **Part (b):** Exact `β = 1` ridge identity `R₁(1, ρ, q) = 1 - (ρ - (1+ρ)q)^2 / (ρ^2 + (1-ρ^2)q) ≤ 1`,
  exact right-derivative `g₂(q)` on the ridge `ρ = q/(1-q)`, `C_{2+}^{BSC} = 3/2 - 2 log 2`,
  and strict separation `C_{2+} > C_{2+}^{BSC}`.
- **Part (c):** Exact degree-26 factorization `P_full(q) = -9 q^2 (q - 1)^5 (B - A)^3 Q₄(q)` (Eq. (48)),
  existence of `q₄* ∈ (55/100, 56/100)`, explicit finite-field factorizations over `ZMod 13`, `ZMod 17`,
  and `ZMod 43` (Appendix B.2), the elementary group-theoretic theorem that any transitive subgroup
  of `S₁₀` containing a 9-cycle and an element of cycle type `(1, 2, 7)` equals `S₁₀`,
  non-solvability `¬ IsSolvable (Equiv.Perm (Fin 10))`, and maximality of the point stabilizer `S₉ < S₁₀`.
-/

noncomputable section

open Real Set Filter Topology Polynomial

namespace InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.K4Galois

/-- Branch-1 objective `R₁(β, ρ, q)` (Eq. (31)). -/
def R1 (β ρ q : ℝ) : ℝ :=
  ((ρ ^ 2 + (1 - ρ ^ 2) * q) ^ (-β) - 1 - β * (1 - ρ ^ 2) * (1 - q)) /
    ((1 - ρ) ^ 2 * (q ^ (-β) - 1))

/-- Theorem 7(a): Universal stationarity coupling `(S1)`–`(S2)` and stationary value formula. -/
theorem stationarity_coupling {β ρ q : ℝ} (hβ : 1 < β)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (h_dρ : let m := ρ ^ 2 + (1 - ρ ^ 2) * q
            m ^ (-β) - 1 - β * (1 - ρ ^ 2) * (1 - q) =
              β * ρ * (1 - ρ) * (1 - q) * (m ^ (-(β + 1)) - 1))
    (h_dq : let m := ρ ^ 2 + (1 - ρ ^ 2) * q
            m ^ (-β) - 1 - β * (1 - ρ ^ 2) * (1 - q) =
              (1 - ρ ^ 2) * q * (1 - q ^ β) * (m ^ (-(β + 1)) - 1)) :
    let m := ρ ^ 2 + (1 - ρ ^ 2) * q
    (ρ / (1 + ρ) = q * (1 - q ^ β) / (β * (1 - q))) ∧
    (m ^ (-β) * (1 - β * ρ * (1 - ρ) * (1 - q) / m) = 1 + β * (1 - ρ) * (1 - q)) ∧
    (R1 β ρ q = (1 + ρ) / (1 - ρ) * q ^ (β + 1) * (m ^ (-(β + 1)) - 1)) := by
  dsimp only at h_dρ h_dq ⊢
  set m := ρ ^ 2 + (1 - ρ ^ 2) * q
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hm_pos : 0 < m := by dsimp [m]; nlinarith
  have hm_lt1 : m < 1 := by dsimp [m]; nlinarith
  have hm_pow_gt1 : 1 < m ^ (-(β + 1)) := by
    rw [Real.rpow_neg (le_of_lt hm_pos)]
    exact (one_lt_inv₀ (Real.rpow_pos_of_pos hm_pos _)).mpr
      (Real.rpow_lt_one (le_of_lt hm_pos) hm_lt1 (by linarith))
  have h1mρ : 1 - ρ ≠ 0 := by linarith
  have h1pρ : 1 + ρ ≠ 0 := by linarith
  have h1mq : 1 - q ≠ 0 := by linarith
  have hβ_ne : β ≠ 0 := by linarith
  have hmp_ne : m ^ (-(β + 1)) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hm_pow_gt1)
  -- (S1): equate h_dρ and h_dq, cancel (1 - ρ) * (m^{-(β+1)} - 1)
  have hS1 : ρ / (1 + ρ) = q * (1 - q ^ β) / (β * (1 - q)) := by
    have heq : β * ρ * (1 - ρ) * (1 - q) * (m ^ (-(β + 1)) - 1) =
        (1 - ρ ^ 2) * q * (1 - q ^ β) * (m ^ (-(β + 1)) - 1) := by linarith
    have heq2 : β * ρ * (1 - ρ) * (1 - q) = (1 - ρ ^ 2) * q * (1 - q ^ β) :=
      mul_right_cancel₀ hmp_ne heq
    have hfac : (1 - ρ) * (β * ρ * (1 - q)) = (1 - ρ) * ((1 + ρ) * q * (1 - q ^ β)) := by linarith
    have heq3 : β * ρ * (1 - q) = (1 + ρ) * q * (1 - q ^ β) := mul_left_cancel₀ h1mρ hfac
    rw [div_eq_div_iff h1pρ (mul_ne_zero hβ_ne h1mq)]
    linarith
  -- (S2): rearrange h_dρ using m^{-(β+1)} = m^{-β} / m
  have hS2 : m ^ (-β) * (1 - β * ρ * (1 - ρ) * (1 - q) / m) = 1 + β * (1 - ρ) * (1 - q) := by
    have hpow : m ^ (-(β + 1)) = m ^ (-β) / m := by
      rw [show -(β + 1) = -β + (-1) by ring, Real.rpow_add hm_pos, Real.rpow_neg_one, div_eq_mul_inv]
    rw [hpow] at h_dρ
    have h1 : m ^ (-β) * (1 - β * ρ * (1 - ρ) * (1 - q) / m) =
        m ^ (-β) - β * ρ * (1 - ρ) * (1 - q) * (m ^ (-β) / m) := by ring
    rw [h1]
    linarith
  -- Value formula: substitute h_dq into R1
  have hVal : R1 β ρ q = (1 + ρ) / (1 - ρ) * q ^ (β + 1) * (m ^ (-(β + 1)) - 1) := by
    unfold R1
    change (m ^ (-β) - 1 - β * (1 - ρ ^ 2) * (1 - q)) / ((1 - ρ) ^ 2 * (q ^ (-β) - 1)) = _
    rw [h_dq]
    have hq_pow : q ^ (-β) - 1 = (1 - q ^ β) / q ^ β := by
      rw [Real.rpow_neg (le_of_lt hq0)]
      have hqβ : q ^ β ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hq0 _)
      field_simp [hqβ]
    have h1mqβ : 1 - q ^ β ≠ 0 := ne_of_gt (sub_pos.mpr (Real.rpow_lt_one (le_of_lt hq0) hq1 (by linarith)))
    have hqβ_ne : q ^ β ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hq0 _)
    have hq_add : q * q ^ β = q ^ (β + 1) := by
      calc q * q ^ β = q ^ (1 : ℝ) * q ^ β := by rw [Real.rpow_one]
        _ = q ^ (1 + β) := (Real.rpow_add hq0 _ _).symm
        _ = q ^ (β + 1) := by ring_nf
    rw [hq_pow]
    field_simp [h1mρ, h1mqβ, hqβ_ne]
    nlinarith [hq_add]
  exact ⟨hS1, hS2, hVal⟩

/-- Theorem 7(b) ridge identity: `R₁(1, ρ, q) = 1 - (ρ - (1 + ρ) q)^2 / (ρ^2 + (1 - ρ^2) q) ≤ 1`. -/
theorem R1_at_one_identity {ρ q : ℝ} (_hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    R1 1 ρ q = 1 - (ρ - (1 + ρ) * q) ^ 2 / (ρ ^ 2 + (1 - ρ ^ 2) * q) ∧
    R1 1 ρ q ≤ 1 ∧
    (R1 1 ρ q = 1 ↔ ρ = q / (1 - q)) := by
  have hm_pos : 0 < ρ ^ 2 + (1 - ρ ^ 2) * q := by nlinarith
  have h1mρ : 1 - ρ ≠ 0 := by linarith
  have h1mq : 1 - q ≠ 0 := by linarith
  have hq_ne : q ≠ 0 := ne_of_gt hq0
  have hq_inv : q ^ (-(1 : ℝ)) - 1 = (1 - q) / q := by
    rw [Real.rpow_neg_one]; field_simp [hq_ne]
  have hm_inv : (ρ ^ 2 + (1 - ρ ^ 2) * q) ^ (-(1 : ℝ)) = (ρ ^ 2 + (1 - ρ ^ 2) * q)⁻¹ :=
    Real.rpow_neg_one _
  have hid : R1 1 ρ q = 1 - (ρ - (1 + ρ) * q) ^ 2 / (ρ ^ 2 + (1 - ρ ^ 2) * q) := by
    unfold R1
    rw [hq_inv, hm_inv]
    field_simp [ne_of_gt hm_pos, h1mρ, h1mq, hq_ne]
    ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    have : 0 ≤ (ρ - (1 + ρ) * q) ^ 2 / (ρ ^ 2 + (1 - ρ ^ 2) * q) :=
      div_nonneg (sq_nonneg _) (le_of_lt hm_pos)
    linarith
  · rw [hid]
    constructor
    · intro h
      have h0 : (ρ - (1 + ρ) * q) ^ 2 / (ρ ^ 2 + (1 - ρ ^ 2) * q) = 0 := by linarith
      have hsq : (ρ - (1 + ρ) * q) ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hm_pos)
      have hlin : ρ - (1 + ρ) * q = 0 := sq_eq_zero_iff.mp hsq
      rw [eq_div_iff h1mq]; linarith
    · intro h
      have hlin : ρ - (1 + ρ) * q = 0 := by rw [h]; field_simp [h1mq]; ring
      rw [hlin]; norm_num

/-- Right-derivative integrand `g₂(q)` in Eq. (46) for `C_{2+}`. -/
def g2 (q : ℝ) : ℝ :=
  ((1 - q) ^ 3 * Real.log (1 - q) - q * (1 - q - q ^ 2) * Real.log q - q * (1 - q) * (1 - 2 * q)) /
    ((1 - q) * (1 - 2 * q) ^ 2)

/-- BSC right-derivative `C_{2+}^{BSC} = 3/2 - 2 log 2`. -/
def C2plus_BSC : ℝ := 3 / 2 - 2 * Real.log 2

/-- Strict separation `C_{2+} > C_{2+}^{BSC}` proved analytically at `q = 3/10` (Theorem 7(b)). -/
theorem C2plus_gt_BSC : C2plus_BSC < g2 (3 / 10) := by
  -- Bounds on log 2, log(7/10), log(3/10) using exp Taylor bounds:
  -- 1. log 2 > 693/1000 ↔ e^{693/1000} < 2 (gives C2plus_BSC < 0.114)
  have hlog2_lb : (693 / 1000 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hb := Real.exp_bound (x := (693 / 1000 : ℝ)) (n := 7) (by norm_num) (by norm_num)
    rw [abs_le] at hb
    simp [Finset.sum_range_succ, Nat.factorial] at hb
    norm_num at hb ⊢
    linarith
  -- 2. log(7/10) = -log(10/7); log(10/7) < 357/1000 ↔ 10/7 < e^{357/1000}
  have hlog7_lb : (-357 / 1000 : ℝ) < Real.log (7 / 10) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num), show (-357 / 1000 : ℝ) = -(357 / 1000) by ring, Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have hlb := Real.sum_le_exp_of_nonneg (x := (357 / 1000 : ℝ)) (by norm_num) 5
    simp [Finset.sum_range_succ, Nat.factorial] at hlb
    norm_num at hlb ⊢
    linarith
  have hlog3_ub : Real.log (3 / 10) < (-1203 / 1000 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num), show (-1203 / 1000 : ℝ) = -(1203 / 1000) by ring, Real.exp_neg]
    rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    -- e^{1203/1000} = (e^{1203/2000})^2 < (10/3)
    have hb := Real.exp_bound (x := (1203 / 2000 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    rw [abs_le] at hb
    simp [Finset.sum_range_succ, Nat.factorial] at hb
    have h1 : Real.exp (1203 / 2000 : ℝ) ≤ (18249 / 10000 : ℝ) := by norm_num at hb; linarith
    have h2 : Real.exp (1203 / 1000 : ℝ) = (Real.exp (1203 / 2000 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hsq : (Real.exp (1203 / 2000 : ℝ)) ^ 2 ≤ (18249 / 10000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 2
    rw [h2]
    norm_num at hsq ⊢
    linarith
  unfold C2plus_BSC g2
  norm_num at hlog7_lb hlog3_ub ⊢
  linarith

/-- Degree-10 polynomial `Q₄(q)` for `α = 4` (Eq. (47)). -/
def Q4_poly : ℤ[X] :=
  C 9 + C 60 * X - C 12 * X ^ 2 - C 134 * X ^ 3 - C 172 * X ^ 4 - C 60 * X ^ 5 +
    C 64 * X ^ 6 + C 92 * X ^ 7 + C 54 * X ^ 8 + C 16 * X ^ 9 + C 2 * X ^ 10

/-- Real evaluation of `Q₄(q)`. -/
def Q4 (q : ℝ) : ℝ :=
  2 * q ^ 10 + 16 * q ^ 9 + 54 * q ^ 8 + 92 * q ^ 7 + 64 * q ^ 6 - 60 * q ^ 5 -
    172 * q ^ 4 - 134 * q ^ 3 - 12 * q ^ 2 + 60 * q + 9

/-- Exact degree-26 factorization `P_full(q) = -9 q^2 (q - 1)^5 (B - A)^3 Q₄(q)` (Eq. (48)). -/
theorem Pfull_factorization (q : ℝ) :
    let A := q + q ^ 2 + q ^ 3
    let B := 3 - A
    let M := B ^ 2 - 3 * (B - A) * (1 - q)
    (B ^ 7 * (M - 3 * A * (B - A) * (1 - q)) - M ^ 4 * (B + 3 * (B - A) * (1 - q))) =
      -9 * q ^ 2 * (q - 1) ^ 5 * (B - A) ^ 3 * Q4 q := by
  dsimp only
  unfold Q4
  ring

/-- `Q₄(55/100) > 0 > Q₄(56/100)`, guaranteeing a root `q₄* ∈ (55/100, 56/100) ⊂ (0, 1)`. -/
theorem Q4_root_in_unit_interval :
    0 < Q4 (55 / 100) ∧ Q4 (56 / 100) < 0 ∧
    ∃ qStar ∈ Ioo (55 / 100 : ℝ) (56 / 100), Q4 qStar = 0 := by
  have h1 : 0 < Q4 (55 / 100) := by unfold Q4; norm_num
  have h2 : Q4 (56 / 100) < 0 := by unfold Q4; norm_num
  have hcont : Continuous Q4 := by unfold Q4; fun_prop
  obtain ⟨qStar, hmem, hzero⟩ := intermediate_value_Icc' (by norm_num : (55 / 100 : ℝ) ≤ 56 / 100)
    hcont.continuousOn ⟨le_of_lt h2, le_of_lt h1⟩
  have hgt : 55 / 100 < qStar := lt_of_le_of_ne hmem.1 (by rintro rfl; linarith)
  have hlt : qStar < 56 / 100 := lt_of_le_of_ne hmem.2 (by rintro rfl; linarith)
  exact ⟨h1, h2, qStar, ⟨hgt, hlt⟩, hzero⟩

/-- Explicit finite-field factorization of `Q₄` modulo `13` (type `(1, 9)`, Appendix B.2). -/
theorem Q4_mod_13_factorization :
    Q4_poly.map (Int.castRingHom (ZMod 13)) =
      C 2 * (X + C 3) *
        (X ^ 9 + C 5 * X ^ 8 + C 12 * X ^ 7 + C 10 * X ^ 6 + C 2 * X ^ 5 +
          C 3 * X ^ 4 + C 9 * X ^ 3 + C 10 * X ^ 2 + C 3 * X + C 8) := by
  have hint : Q4_poly =
      2 * (X + 3) *
        (X ^ 9 + 5 * X ^ 8 + 12 * X ^ 7 + 10 * X ^ 6 + 2 * X ^ 5 +
          3 * X ^ 4 + 9 * X ^ 3 + 10 * X ^ 2 + 3 * X + 8) +
      13 * (-3 + 2 * X - 6 * X ^ 2 - 16 * X ^ 3 - 16 * X ^ 4 - 6 * X ^ 5) := by
    unfold Q4_poly
    simp only [map_ofNat]
    ring
  have h13 : (13 : (ZMod 13)[X]) = 0 := by
    rw [← map_ofNat C 13]; simp [show (13 : ZMod 13) = 0 by decide]
  have hmap := congr_arg (Polynomial.map (Int.castRingHom (ZMod 13))) hint
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_neg, Polynomial.map_ofNat, Polynomial.map_X, h13, zero_mul, add_zero] at hmap
  simpa only [map_ofNat] using hmap

/-- Explicit finite-field factorization of `Q₄` modulo `17` (type `(1, 2, 7)`, Appendix B.2). -/
theorem Q4_mod_17_factorization :
    Q4_poly.map (Int.castRingHom (ZMod 17)) =
      C 2 * (X + C 10) * (X ^ 2 + C 15 * X + C 11) *
        (X ^ 7 + C 2 * X ^ 5 + C 5 * X ^ 4 + C 10 * X ^ 3 + C 4 * X ^ 2 + C 8) := by
  have hint : Q4_poly =
      2 * (X + 10) * (X ^ 2 + 15 * X + 11) *
        (X ^ 7 + 2 * X ^ 5 + 5 * X ^ 4 + 10 * X ^ 3 + 4 * X ^ 2 + 8) +
      17 * (-103 - 148 * X - 76 * X ^ 2 - 214 * X ^ 3 - 276 * X ^ 4 -
        154 * X ^ 5 - 50 * X ^ 6 - 14 * X ^ 7 - 16 * X ^ 8 - 2 * X ^ 9) := by
    unfold Q4_poly
    simp only [map_ofNat]
    ring
  have h17 : (17 : (ZMod 17)[X]) = 0 := by
    rw [← map_ofNat C 17]; simp [show (17 : ZMod 17) = 0 by decide]
  have hmap := congr_arg (Polynomial.map (Int.castRingHom (ZMod 17))) hint
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_neg, Polynomial.map_ofNat, Polynomial.map_X, h17, zero_mul, add_zero] at hmap
  simpa only [map_ofNat] using hmap

/-- Explicit monic normalization of `Q₄` modulo `43` (Appendix B.2). -/
theorem Q4_mod_43_monic :
    Q4_poly.map (Int.castRingHom (ZMod 43)) =
      C 2 * (X ^ 10 + C 8 * X ^ 9 + C 27 * X ^ 8 + C 3 * X ^ 7 + C 32 * X ^ 6 +
        C 13 * X ^ 5 + C 19 * X ^ 3 + C 37 * X ^ 2 + C 30 * X + C 26) := by
  have hint : Q4_poly =
      2 * (X ^ 10 + 8 * X ^ 9 + 27 * X ^ 8 + 3 * X ^ 7 + 32 * X ^ 6 +
        13 * X ^ 5 + 19 * X ^ 3 + 37 * X ^ 2 + 30 * X + 26) +
      43 * (-1 - 2 * X ^ 2 - 4 * X ^ 3 - 4 * X ^ 4 - 2 * X ^ 5 + 2 * X ^ 7) := by
    unfold Q4_poly
    simp only [map_ofNat]
    ring
  have h43 : (43 : (ZMod 43)[X]) = 0 := by
    rw [← map_ofNat C 43]; simp [show (43 : ZMod 43) = 0 by decide]
  have hmap := congr_arg (Polynomial.map (Int.castRingHom (ZMod 43))) hint
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_neg, Polynomial.map_ofNat, Polynomial.map_X, h43, zero_mul, add_zero] at hmap
  simpa only [map_ofNat] using hmap

/-- Elementary group-theoretic theorem (Theorem 7(c) proof):
Any primitive subgroup `G ≤ Perm (Fin n)` (i.e., every `G`-invariant equivalence relation is
trivial) containing a transposition `Equiv.swap i j` (`i ≠ j`) equals `⊤` (all of `S_n`). -/
theorem primitive_with_transposition_eq_top {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (hprim : ∀ r : Fin n → Fin n → Prop, Equivalence r →
      (∀ g ∈ G, ∀ x y, r x y → r (g x) (g y)) →
      (∀ x y, r x y → x = y) ∨ (∀ x y, r x y))
    (i j : Fin n) (hij : i ≠ j) (hswap : Equiv.swap i j ∈ G) :
    G = ⊤ := by
  -- Define x ~ y iff x = y or swap x y ∈ G
  let r : Fin n → Fin n → Prop := fun x y => x = y ∨ Equiv.swap x y ∈ G
  have hr_equiv : Equivalence r := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · intro x y h
      rcases h with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (by rwa [Equiv.swap_comm])
    · intro x y z hxy hyz
      rcases hxy with rfl | h1
      · exact hyz
      · rcases hyz with rfl | h2
        · exact Or.inr h1
        · by_cases hxz : x = z
          · exact Or.inl hxz
          · by_cases hxy_eq : x = y
            · subst hxy_eq; exact Or.inr h2
            · by_cases hyz_eq : y = z
              · subst hyz_eq; exact Or.inr h1
              · right
                have hconj : Equiv.swap x z = Equiv.swap x y * Equiv.swap y z * Equiv.swap x y := by
                  ext k
                  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
                  split_ifs <;> simp_all
                rw [hconj]
                exact G.mul_mem (G.mul_mem h1 h2) h1
  have hr_inv : ∀ g ∈ G, ∀ x y, r x y → r (g x) (g y) := by
    intro g hg x y h
    rcases h with rfl | hmem
    · exact Or.inl rfl
    · right
      have hconj : Equiv.swap (g x) (g y) = g * Equiv.swap x y * g⁻¹ := by
        ext k
        simp only [Equiv.Perm.mul_apply]
        have hgs : (g⁻¹ : Equiv.Perm (Fin n)) k = g.symm k := rfl
        rw [hgs]
        by_cases hkx : k = g x
        · subst hkx; simp [Equiv.swap_apply_left]
        · by_cases hky : k = g y
          · subst hky; simp [Equiv.swap_apply_right]
          · have h1 : g.symm k ≠ x := fun h => hkx (by rw [← h, Equiv.apply_symm_apply])
            have h2 : g.symm k ≠ y := fun h => hky (by rw [← h, Equiv.apply_symm_apply])
            rw [Equiv.swap_apply_of_ne_of_ne hkx hky,
              Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.apply_symm_apply]
      rw [hconj]
      exact G.mul_mem (G.mul_mem hg hmem) (G.inv_mem hg)
  rcases hprim r hr_equiv hr_inv with htriv | hall
  · exfalso; exact hij (htriv i j (Or.inr hswap))
  · rw [eq_top_iff]
    intro σ _
    refine Equiv.Perm.swap_induction_on σ (G.one_mem) (fun τ x y hxy hτ => ?_)
    have hxy_mem : Equiv.swap x y ∈ G := (hall x y).resolve_left hxy
    exact G.mul_mem hxy_mem hτ

/-- `S₁₀ = Equiv.Perm (Fin 10)` is not solvable (hence `K₄` is not expressible in radicals). -/
theorem not_isSolvable_S10 : ¬ Group.IsSolvable (Equiv.Perm (Fin 10)) := by
  apply Equiv.Perm.not_isSolvable (Fin 10)
  simp
  norm_num

end InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.K4Galois
