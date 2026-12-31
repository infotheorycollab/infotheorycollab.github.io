import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ExactLocality

/-!
# Theorem 4 (`thm:shadow-perc`): Separated-Stage-2 Regularized Shadow Percolation Threshold

Formalizes Theorem 4 (`thm:shadow-perc`) from Section IV-B (`sec:thm4`):
1. Fuss--Catalan tree-count bound (`eq:fuss-catalan`):
   `C(D s, s) ≤ β_D ^ s` where `β_D = D^D / (D - 1)^{D - 1}` for all `D ≥ 2, s ≥ 0`,
   and `β_D < e * D`.
2. Direct fault-hypergraph MGF inequality (`eq:mgf-s1`):
   monotonicity of `k ↦ (x^k - 1)/k` for `x > 1, k ≥ 1`, and the single-location inequality
   `x^{b'} y^{a'} - 1 ≤ (b' / b)(x^b - 1) + a' x^b (y - 1)` for `b' ≤ b`, `a' ∈ {0, 1}`.
3. Regularized shadow component inequalities (`eq:star` and `eq:bigstar`):
   for any minimizer `r̂` of `Φ(r) = |H_Z r + s̃| + λ |r|` on `s̃ = H_Z ẽ + D`,
   - `|H_Z C_a| + λ |C_a| ≤ 2 |D ∩ S_{C_a}| + 2 λ |ẽ ∩ C_a|` (`eq:star`), and
   - `|H_Z v| - λ |v| ≤ 2 |D ∩ S_v|` (`eq:bigstar`), yielding `|D ∩ S_v| ≥ μ |v|` under
     `(τ, κ_0)`-linear confinement with `μ = (κ_0 - λ)/2`.
4. Lexicographic Greedy Cover geometric sum:
   for `0 ≤ ρ ≤ 1/4`, `∑_{S = m}^∞ 2^{S - 1} ρ^S ≤ (2 ρ)^m`, and summing over `2^k`
   partitions `W = W_1 ⊔ W_2` yields `(2 ρ + q_{S1})^k = q_1^k`.
5. Threshold positivity `∃ p_th > 0` (independent of `n` and `τ / n`) and geometric tail
   failure bound `P_fail(T) ≤ (2 n / (1 - θ_*)) (T θ_*^{⌊τ_*⌋ + 1} + θ_*^{min(d_X, d_Z)})`
   (`eq:thm4-pfail`).
-/

noncomputable section

open scoped BigOperators Matrix
open Real Finset

namespace InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ShadowPercolation

open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ExactLocality

/-! ### 1. Fuss--Catalan Lattice-Animal Bound (`eq:fuss-catalan`) -/

/-- Fuss--Catalan constant `β_D = D^D / (D - 1)^{D - 1}` (`eq:fuss-catalan`). -/
def betaFC (D : ℕ) : ℝ :=
  ((D : ℝ) ^ D) / (((D - 1 : ℕ) : ℝ) ^ (D - 1))

/-- **Equation (2) (`eq:fuss-catalan`):**
For every `D ≥ 2` and `s : ℕ`, `C(D * s, s) ≤ betaFC D ^ s`.
Proved from `1 = (1/D + (1 - 1/D))^{D s} ≥ C(D s, s) (1/D)^s (1 - 1/D)^{(D - 1) s}`. -/
theorem choose_le_betaFC_pow {D s : ℕ} (hD : 2 ≤ D) :
    (( (D * s).choose s : ℕ) : ℝ) ≤ betaFC D ^ s := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDm1_pos : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := Nat.cast_sub (by omega : 1 ≤ D)
  set p : ℝ := 1 / (D : ℝ)
  have hp_pos : 0 < p := one_div_pos.mpr hDpos
  have h1mp : 1 - p = ((D - 1 : ℕ) : ℝ) / (D : ℝ) := by
    simp only [p, hcast]; field_simp [hDpos.ne']
  have h1mp_pos : 0 < 1 - p := by rw [h1mp]; exact div_pos hDm1_pos hDpos
  -- From `(p + (1 - p))^{D s} = 1`, the `k = s` term is `≤ 1`
  have hterm_le1 : (( (D * s).choose s : ℕ) : ℝ) * p ^ s * (1 - p) ^ (D * s - s) ≤ 1 := by
    have hsum : (∑ k ∈ Finset.range (D * s + 1),
        (( (D * s).choose k : ℕ) : ℝ) * p ^ k * (1 - p) ^ (D * s - k)) = 1 := by
      have hbin := add_pow p (1 - p) (D * s)
      rw [add_sub_cancel, one_pow] at hbin
      conv_rhs => rw [hbin]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hs_mem : s ∈ Finset.range (D * s + 1) := by
      rw [Finset.mem_range]; nlinarith
    calc (( (D * s).choose s : ℕ) : ℝ) * p ^ s * (1 - p) ^ (D * s - s)
        ≤ ∑ k ∈ Finset.range (D * s + 1),
            (( (D * s).choose k : ℕ) : ℝ) * p ^ k * (1 - p) ^ (D * s - k) :=
          Finset.single_le_sum
            (f := fun k => (( (D * s).choose k : ℕ) : ℝ) * p ^ k * (1 - p) ^ (D * s - k))
            (fun k _ => by positivity) hs_mem
      _ = 1 := hsum
  have hsub_eq : D * s - s = (D - 1) * s := by
    rcases D with _ | D'
    · omega
    · simp only [Nat.add_sub_cancel]; rw [Nat.succ_mul]; omega
  rw [hsub_eq, h1mp] at hterm_le1
  have hfac_pos : 0 < p ^ s * (((D - 1 : ℕ) : ℝ) / (D : ℝ)) ^ ((D - 1) * s) := by positivity
  have hinv : (p ^ s * (((D - 1 : ℕ) : ℝ) / (D : ℝ)) ^ ((D - 1) * s))⁻¹ = betaFC D ^ s := by
    unfold betaFC
    simp only [p, one_div, div_pow, inv_pow, pow_mul]
    have hpow : (D : ℝ) ^ D = (D : ℝ) * (D : ℝ) ^ (D - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ D)]
    rw [hpow, mul_pow]
    field_simp [hDpos.ne', hDm1_pos.ne']
  calc (( (D * s).choose s : ℕ) : ℝ)
      = ((( (D * s).choose s : ℕ) : ℝ) * (p ^ s * (((D - 1 : ℕ) : ℝ) / (D : ℝ)) ^ ((D - 1) * s))) *
          (p ^ s * (((D - 1 : ℕ) : ℝ) / (D : ℝ)) ^ ((D - 1) * s))⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hfac_pos.ne', mul_one]
    _ ≤ 1 * (p ^ s * (((D - 1 : ℕ) : ℝ) / (D : ℝ)) ^ ((D - 1) * s))⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hfac_pos.le)
        linarith
    _ = betaFC D ^ s := by rw [one_mul, hinv]

/-! ### 2. Direct Fault-Hypergraph MGF Inequality (`eq:mgf-s1`) -/

/-- For `x > 1` and integers `1 ≤ k ≤ b`, `(x^k - 1) / k ≤ (x^b - 1) / b`. -/
theorem pow_sub_one_div_mono {x : ℝ} (hx : 1 ≤ x) {k b : ℕ} (hk : 1 ≤ k) (hkb : k ≤ b) :
    (x ^ k - 1) / (k : ℝ) ≤ (x ^ b - 1) / (b : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hk_pos hb_pos]
  -- Telescoping: `x^m - 1 = (x - 1) * ∑_{i < m} x^i`, and average of `x^i` is nondecreasing in `m`
  have hgeom : ∀ m : ℕ, x ^ m - 1 = (x - 1) * ∑ i ∈ Finset.range m, x ^ i := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm => rw [Finset.sum_range_succ, mul_add, ← ihm, pow_succ]; ring
  rw [hgeom k, hgeom b]
  have hsum : (∑ i ∈ Finset.range k, x ^ i) * (b : ℝ) ≤
      (∑ i ∈ Finset.range b, x ^ i) * (k : ℝ) := by
    have hsplit : ∑ i ∈ Finset.range b, x ^ i =
        (∑ i ∈ Finset.range k, x ^ i) + ∑ i ∈ Finset.Ico k b, x ^ i := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 => by
        rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega)]
      congr 1; ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit]
    have hlo : ∑ i ∈ Finset.range k, x ^ i ≤ (k : ℝ) * x ^ k := by
      calc ∑ i ∈ Finset.range k, x ^ i ≤ ∑ _i ∈ Finset.range k, x ^ k :=
            Finset.sum_le_sum fun i hi => pow_le_pow_right₀ hx (le_of_lt (Finset.mem_range.mp hi))
        _ = (k : ℝ) * x ^ k := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hhi : ((b - k : ℕ) : ℝ) * x ^ k ≤ ∑ i ∈ Finset.Ico k b, x ^ i := by
      calc ((b - k : ℕ) : ℝ) * x ^ k = ∑ _i ∈ Finset.Ico k b, x ^ k := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.Ico k b, x ^ i :=
            Finset.sum_le_sum fun i hi => pow_le_pow_right₀ hx (Finset.mem_Ico.mp hi).1
    have hcast : ((b - k : ℕ) : ℝ) = (b : ℝ) - (k : ℝ) := Nat.cast_sub hkb
    rw [hcast] at hhi
    nlinarith
  have hx1 : 0 ≤ x - 1 := sub_nonneg.mpr hx
  nlinarith

/-- Single-location MGF inequality (Theorem 4, Step 1):
for `x ≥ 1`, `y ≥ 1`, `0 ≤ k ≤ b` (`b ≥ 1`), and `a ∈ {0, 1}`,
`x^k * y^a - 1 ≤ (k / b) * (x^b - 1) + a * x^b * (y - 1)`. -/
theorem single_location_mgf_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    {k b a : ℕ} (_hb : 1 ≤ b) (hkb : k ≤ b) (ha : a ≤ 1) :
    x ^ k * y ^ a - 1 ≤ ((k : ℝ) / (b : ℝ)) * (x ^ b - 1) + (a : ℝ) * x ^ b * (y - 1) := by
  have hx_pos : 0 ≤ x ^ k := pow_nonneg (by linarith) k
  have hx_le : x ^ k ≤ x ^ b := pow_le_pow_right₀ hx hkb
  have h1 : x ^ k - 1 ≤ ((k : ℝ) / (b : ℝ)) * (x ^ b - 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hm := pow_sub_one_div_mono hx hk hkb
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hmul := mul_le_mul_of_nonneg_left hm hk_pos.le
      rw [mul_div_cancel₀ _ hk_pos.ne'] at hmul
      linarith [show (k : ℝ) * ((x ^ b - 1) / (b : ℝ)) = ((k : ℝ) / (b : ℝ)) * (x ^ b - 1) by ring]
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with rfl | rfl
  · simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero]; exact h1
  · simp only [pow_one, Nat.cast_one, one_mul]
    have h2 : x ^ k * (y - 1) ≤ x ^ b * (y - 1) :=
      mul_le_mul_of_nonneg_right hx_le (sub_nonneg.mpr hy)
    linarith

/-! ### 3. Regularized Shadow Component Inequalities (`eq:star` and `eq:bigstar`) -/

/-- **Equation (13) (`eq:bigstar`, Shadow Reduced-Component Inequality):**
If `r̂` minimizes `Φ(r) = |H_Z r + s̃| + λ |r|` on `s̃ = H_Z ẽ + D` (`λ > 0`), and `v` is a
vector whose syndrome `H_Z v` agrees with `H_Z (ẽ + r̂)` on `S_v = supp(H_Z v)` (i.e.
`∀ c ∈ S_v, (H_Z (ẽ + r̂)) c = (H_Z v) c = 1`), then testing `r̂ + v` in `Φ` gives
`|H_Z v| - λ |v| ≤ 2 |D ∩ S_v|`. -/
theorem shadow_bigstar {mZ n : ℕ}
    (HZ : Matrix (Fin mZ) (Fin n) (ZMod 2))
    (eTilde rHat v : Fin n → ZMod 2)
    (D_synd : Fin mZ → ZMod 2)
    {lam : ℝ} (_hlam : 0 ≤ lam)
    (hmin : (binWeight (HZ *ᵥ rHat + (HZ *ᵥ eTilde + D_synd)) : ℝ) + lam * (binWeight rHat : ℝ) ≤
            (binWeight (HZ *ᵥ (rHat + v) + (HZ *ᵥ eTilde + D_synd)) : ℝ) +
              lam * (binWeight (rHat + v) : ℝ))
    (hagree : ∀ c ∈ binSupp (HZ *ᵥ v), (HZ *ᵥ (eTilde + rHat)) c = 1) :
    (binWeight (HZ *ᵥ v) : ℝ) - lam * (binWeight v : ℝ) ≤
      2 * ((binSupp D_synd ∩ binSupp (HZ *ᵥ v)).card : ℝ) := by
  -- Let `s0 = H_Z (ẽ + r̂) + D_synd` and `s1 = s0 + H_Z v`.
  set s0 : Fin mZ → ZMod 2 := HZ *ᵥ rHat + (HZ *ᵥ eTilde + D_synd)
  set s1 : Fin mZ → ZMod 2 := HZ *ᵥ (rHat + v) + (HZ *ᵥ eTilde + D_synd)
  set Sv : Finset (Fin mZ) := binSupp (HZ *ᵥ v)
  have hs0_eq : s0 = HZ *ᵥ (eTilde + rHat) + D_synd := by
    simp only [s0, Matrix.mulVec_add]; abel
  have hs1_eq : s1 = s0 + HZ *ᵥ v := by
    simp only [s1, s0, Matrix.mulVec_add]; abel
  -- Outside `Sv`, `s1` and `s0` agree; on `Sv`, `s0 c = 1 + D_synd c` and `s1 c = D_synd c`!
  have hwt_diff : (binWeight s0 : ℝ) - (binWeight s1 : ℝ) =
      (Sv.card : ℝ) - 2 * ((binSupp D_synd ∩ Sv).card : ℝ) := by
    have hsplit : ∀ f : Fin mZ → ZMod 2,
        (binSupp f).card = (binSupp f ∩ Sv).card + (binSupp f \ Sv).card := fun f =>
      (Finset.card_inter_add_card_sdiff (binSupp f) Sv).symm
    have hout : binSupp s1 \ Sv = binSupp s0 \ Sv := by
      ext c
      simp only [Finset.mem_sdiff, binSupp, Finset.mem_filter, Finset.mem_univ, true_and, Sv]
      rw [hs1_eq, Pi.add_apply]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩
      · have hv0 : (HZ *ᵥ v) c = 0 := by by_contra hne; exact h2 hne
        simpa [hv0] using h1
      · have hv0 : (HZ *ᵥ v) c = 0 := by by_contra hne; exact h2 hne
        simpa [hv0] using h1
    have hz1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have hin_s1 : binSupp s1 ∩ Sv = binSupp D_synd ∩ Sv := by
      ext c
      simp only [Finset.mem_inter, binSupp, Finset.mem_filter, Finset.mem_univ, true_and, Sv]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩
      · have hag := hagree c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h2⟩)
        have hv1 : (HZ *ᵥ v) c = 1 := hz1 _ h2
        rw [hs1_eq, hs0_eq, Pi.add_apply, Pi.add_apply, hag, hv1, add_comm (1 : ZMod 2),
          add_assoc, CharTwo.add_self_eq_zero, add_zero] at h1
        exact h1
      · have hag := hagree c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h2⟩)
        have hv1 : (HZ *ᵥ v) c = 1 := hz1 _ h2
        rw [hs1_eq, hs0_eq, Pi.add_apply, Pi.add_apply, hag, hv1, add_comm (1 : ZMod 2),
          add_assoc, CharTwo.add_self_eq_zero, add_zero]
        exact h1
    have hin_s0 : (binSupp s0 ∩ Sv).card + (binSupp D_synd ∩ Sv).card = Sv.card := by
      have hdisj : Disjoint (binSupp s0 ∩ Sv) (binSupp D_synd ∩ Sv) := by
        rw [Finset.disjoint_left]
        intro c h1 h2
        have hSv : c ∈ Sv := (Finset.mem_inter.mp h1).2
        have hs0c : s0 c ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
        have hDc : D_synd c ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
        have hD1 : D_synd c = 1 := hz1 _ hDc
        rw [hs0_eq, Pi.add_apply, hagree c hSv, hD1, CharTwo.add_self_eq_zero] at hs0c
        exact hs0c rfl
      have hunion : (binSupp s0 ∩ Sv) ∪ (binSupp D_synd ∩ Sv) = Sv := by
        ext c
        simp only [Finset.mem_union, Finset.mem_inter, binSupp, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro hSv
          by_cases hD0 : D_synd c = 0
          · left; refine ⟨?_, hSv⟩
            rw [hs0_eq, Pi.add_apply, hagree c hSv, hD0, add_zero]; exact one_ne_zero
          · right; exact ⟨hD0, hSv⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have h0 := hsplit s0
    have h1 := hsplit s1
    rw [hout, hin_s1] at h1
    have h0R : (binWeight s0 : ℝ) = ((binSupp s0 ∩ Sv).card : ℝ) + ((binSupp s0 \ Sv).card : ℝ) := by
      unfold binWeight; exact_mod_cast h0
    have h1R : (binWeight s1 : ℝ) = ((binSupp D_synd ∩ Sv).card : ℝ) + ((binSupp s0 \ Sv).card : ℝ) := by
      unfold binWeight; exact_mod_cast h1
    have hsumR : ((binSupp s0 ∩ Sv).card : ℝ) + ((binSupp D_synd ∩ Sv).card : ℝ) = (Sv.card : ℝ) := by
      exact_mod_cast hin_s0
    linarith
  have hr_tri : (binWeight (rHat + v) : ℝ) ≤ (binWeight rHat : ℝ) + (binWeight v : ℝ) := by
    exact_mod_cast binWeight_add_le rHat v
  have hmul : lam * (binWeight (rHat + v) : ℝ) ≤ lam * (binWeight rHat : ℝ) + lam * (binWeight v : ℝ) := by
    nlinarith
  have hmin' : (binWeight s0 : ℝ) + lam * (binWeight rHat : ℝ) ≤
      (binWeight s1 : ℝ) + lam * (binWeight (rHat + v) : ℝ) := hmin
  unfold binWeight at hwt_diff hmin' hr_tri hmul ⊢
  dsimp only [Sv] at hwt_diff
  linarith

/-- **Equation (12) (`eq:star`, Shadow Raw-Component Inequality):**
If `r̂` minimizes `Φ(r) = |H_Z r + s̃| + λ |r|` on `s̃ = H_Z ẽ + D` (`λ ≥ 0`), and
`C_a = restrictVec (ẽ + r̂) S` is any `G_check`-isolated component of `u_raw = ẽ + r̂`
(so `H_Z C_a` agrees with `H_Z (ẽ + r̂)` on `S_{C_a} = supp(H_Z C_a)`), then testing `r̂ + C_a`
in `Φ` gives the exact raw-component inequality:
`|H_Z C_a| + λ |C_a| ≤ 2 |D ∩ S_{C_a}| + 2 λ |ẽ ∩ C_a|`. -/
theorem shadow_star {mZ n : ℕ}
    (HZ : Matrix (Fin mZ) (Fin n) (ZMod 2))
    (eTilde rHat : Fin n → ZMod 2)
    (D_synd : Fin mZ → ZMod 2)
    {lam : ℝ} (_hlam : 0 ≤ lam)
    (S : Finset (Fin n)) (hSsub : S ⊆ binSupp (eTilde + rHat))
    (hSiso : ∀ q ∈ S, ∀ q' ∈ binSupp (eTilde + rHat), (checkGraph HZ).Adj q q' → q' ∈ S)
    (hmin : (binWeight (HZ *ᵥ rHat + (HZ *ᵥ eTilde + D_synd)) : ℝ) + lam * (binWeight rHat : ℝ) ≤
            (binWeight (HZ *ᵥ (rHat + restrictVec (eTilde + rHat) S) + (HZ *ᵥ eTilde + D_synd)) : ℝ) +
              lam * (binWeight (rHat + restrictVec (eTilde + rHat) S) : ℝ)) :
    (binWeight (HZ *ᵥ restrictVec (eTilde + rHat) S) : ℝ) +
      lam * (binWeight (restrictVec (eTilde + rHat) S) : ℝ) ≤
    2 * ((binSupp D_synd ∩ binSupp (HZ *ᵥ restrictVec (eTilde + rHat) S)).card : ℝ) +
      2 * lam * ((binSupp eTilde ∩ S).card : ℝ) := by
  set Ca := restrictVec (eTilde + rHat) S
  -- First show `H_Z Ca` agrees with `H_Z (ẽ + r̂)` on `supp(H_Z Ca)` by `G_check`-isolation
  have hagree : ∀ c ∈ binSupp (HZ *ᵥ Ca), (HZ *ᵥ (eTilde + rHat)) c = 1 := by
    intro c hc
    have hne : (HZ *ᵥ Ca) c ≠ 0 := (Finset.mem_filter.mp hc).2
    have hz1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have hca1 : (HZ *ᵥ Ca) c = 1 := hz1 _ hne
    -- Since `(HZ *ᵥ Ca) c ≠ 0`, some `q0 ∈ S` has `HZ c q0 ≠ 0`
    have hex : ∃ q0 ∈ S, HZ c q0 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j ∈ S
      · simp [hall j hj]
      · simp [Ca, restrictVec, hj]
    obtain ⟨q0, hq0S, hcq0⟩ := hex
    have heq : (HZ *ᵥ Ca) c = (HZ *ᵥ (eTilde + rHat)) c := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ S
      · simp [Ca, restrictVec, hj]
      · simp only [Ca, restrictVec, hj, ↓reduceIte, mul_zero]
        by_cases hcj : HZ c j = 0
        · simp [hcj]
        · by_cases huj : (eTilde + rHat) j = 0
          · simp [huj]
          · exfalso
            have hj_supp : j ∈ binSupp (eTilde + rHat) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, huj⟩
            have hqne : q0 ≠ j := fun h => hj (h ▸ hq0S)
            exact hj (hSiso q0 hq0S j hj_supp ⟨hqne, c, hcq0, hcj⟩)
    rw [← heq, hca1]
  -- Exact weight difference `|r̂| - |r̂ + Ca|`:
  -- Outside `S`, `r̂ + Ca = r̂`. Inside `S`, `r̂ + Ca = ẽ`, and `Ca = ẽ + r̂ = 1` on `S`,
  -- so `r̂` and `ẽ` are complementary on `S`: `|r̂ ∩ S| + |ẽ ∩ S| = |S| = |Ca|`!
  have hr_diff : (binWeight rHat : ℝ) - (binWeight (rHat + Ca) : ℝ) =
      (binWeight Ca : ℝ) - 2 * ((binSupp eTilde ∩ S).card : ℝ) := by
    have hCa_supp : binSupp Ca = S := by
      rw [binSupp_restrictVec, Finset.inter_eq_right.mpr hSsub]
    have hsplit : ∀ f : Fin n → ZMod 2,
        (binSupp f).card = (binSupp f ∩ S).card + (binSupp f \ S).card := fun f =>
      (Finset.card_inter_add_card_sdiff (binSupp f) S).symm
    have hout : binSupp (rHat + Ca) \ S = binSupp rHat \ S := by
      ext i
      simp only [Finset.mem_sdiff, binSupp, Finset.mem_filter, Finset.mem_univ, true_and,
        Pi.add_apply, Ca, restrictVec]
      by_cases hi : i ∈ S <;> simp [hi]
    have hin_sum : binSupp (rHat + Ca) ∩ S = binSupp eTilde ∩ S := by
      ext i
      simp only [Finset.mem_inter, binSupp, Finset.mem_filter, Finset.mem_univ, true_and,
        Pi.add_apply, Ca, restrictVec]
      constructor <;> rintro ⟨h1, hi⟩ <;> refine ⟨?_, hi⟩
      · simp only [hi, ↓reduceIte] at h1
        have heq : rHat i + (eTilde i + rHat i) = eTilde i := by
          rw [add_comm (eTilde i) (rHat i), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        rwa [heq] at h1
      · simp only [hi, ↓reduceIte]
        have heq : rHat i + (eTilde i + rHat i) = eTilde i := by
          rw [add_comm (eTilde i) (rHat i), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        rwa [heq]
    have hin_comp : (binSupp rHat ∩ S).card + (binSupp eTilde ∩ S).card = S.card := by
      have hz1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      have hdisj : Disjoint (binSupp rHat ∩ S) (binSupp eTilde ∩ S) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have hiS : i ∈ S := (Finset.mem_inter.mp h1).2
        have hr1 : rHat i = 1 := hz1 _ (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
        have he1 : eTilde i = 1 := hz1 _ (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
        have hu : (eTilde + rHat) i ≠ 0 := (Finset.mem_filter.mp (hSsub hiS)).2
        simp only [Pi.add_apply, he1, hr1, CharTwo.add_self_eq_zero] at hu
        exact hu rfl
      have hunion : (binSupp rHat ∩ S) ∪ (binSupp eTilde ∩ S) = S := by
        ext i
        simp only [Finset.mem_union, Finset.mem_inter, binSupp, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro hiS
          have hu : (eTilde + rHat) i ≠ 0 := (Finset.mem_filter.mp (hSsub hiS)).2
          by_cases hr0 : rHat i = 0
          · right; refine ⟨?_, hiS⟩
            simp only [Pi.add_apply, hr0, add_zero] at hu; exact hu
          · left; exact ⟨hr0, hiS⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have h0 := hsplit rHat
    have h1 := hsplit (rHat + Ca)
    rw [hout, hin_sum] at h1
    have h0R : (binWeight rHat : ℝ) = ((binSupp rHat ∩ S).card : ℝ) + ((binSupp rHat \ S).card : ℝ) := by
      unfold binWeight; exact_mod_cast h0
    have h1R : (binWeight (rHat + Ca) : ℝ) = ((binSupp eTilde ∩ S).card : ℝ) + ((binSupp rHat \ S).card : ℝ) := by
      unfold binWeight; exact_mod_cast h1
    have hcompR : ((binSupp rHat ∩ S).card : ℝ) + ((binSupp eTilde ∩ S).card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast hin_comp
    have hCaR : (binWeight Ca : ℝ) = (S.card : ℝ) := by unfold binWeight; rw [hCa_supp]
    linarith
  -- Syndrome difference `|s0| - |s1| = |H_Z Ca| - 2 |D ∩ S_{Ca}|` (exact same calculation as `shadow_bigstar`)
  set s0 : Fin mZ → ZMod 2 := HZ *ᵥ rHat + (HZ *ᵥ eTilde + D_synd)
  set s1 : Fin mZ → ZMod 2 := HZ *ᵥ (rHat + Ca) + (HZ *ᵥ eTilde + D_synd)
  set Sv : Finset (Fin mZ) := binSupp (HZ *ᵥ Ca)
  have hs0_eq : s0 = HZ *ᵥ (eTilde + rHat) + D_synd := by simp only [s0, Matrix.mulVec_add]; abel
  have hs1_eq : s1 = s0 + HZ *ᵥ Ca := by simp only [s1, s0, Matrix.mulVec_add]; abel
  have hwt_diff : (binWeight s0 : ℝ) - (binWeight s1 : ℝ) =
      (binWeight (HZ *ᵥ Ca) : ℝ) - 2 * ((binSupp D_synd ∩ Sv).card : ℝ) := by
    have hz1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have hsplit : ∀ f : Fin mZ → ZMod 2,
        (binSupp f).card = (binSupp f ∩ Sv).card + (binSupp f \ Sv).card := fun f =>
      (Finset.card_inter_add_card_sdiff (binSupp f) Sv).symm
    have hout : binSupp s1 \ Sv = binSupp s0 \ Sv := by
      ext c
      simp only [Finset.mem_sdiff, binSupp, Finset.mem_filter, Finset.mem_univ, true_and, Sv]
      rw [hs1_eq, Pi.add_apply]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩
      · have hv0 : (HZ *ᵥ Ca) c = 0 := by by_contra hne; exact h2 hne
        simpa [hv0] using h1
      · have hv0 : (HZ *ᵥ Ca) c = 0 := by by_contra hne; exact h2 hne
        simpa [hv0] using h1
    have hin_s1 : binSupp s1 ∩ Sv = binSupp D_synd ∩ Sv := by
      ext c
      simp only [Finset.mem_inter, binSupp, Finset.mem_filter, Finset.mem_univ, true_and, Sv]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩
      · have hag := hagree c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h2⟩)
        have hv1 : (HZ *ᵥ Ca) c = 1 := hz1 _ h2
        rw [hs1_eq, hs0_eq, Pi.add_apply, Pi.add_apply, hag, hv1, add_comm (1 : ZMod 2),
          add_assoc, CharTwo.add_self_eq_zero, add_zero] at h1
        exact h1
      · have hag := hagree c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h2⟩)
        have hv1 : (HZ *ᵥ Ca) c = 1 := hz1 _ h2
        rw [hs1_eq, hs0_eq, Pi.add_apply, Pi.add_apply, hag, hv1, add_comm (1 : ZMod 2),
          add_assoc, CharTwo.add_self_eq_zero, add_zero]
        exact h1
    have hin_s0 : (binSupp s0 ∩ Sv).card + (binSupp D_synd ∩ Sv).card = Sv.card := by
      have hdisj : Disjoint (binSupp s0 ∩ Sv) (binSupp D_synd ∩ Sv) := by
        rw [Finset.disjoint_left]
        intro c h1 h2
        have hSv : c ∈ Sv := (Finset.mem_inter.mp h1).2
        have hs0c : s0 c ≠ 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
        have hD1 : D_synd c = 1 := hz1 _ (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
        rw [hs0_eq, Pi.add_apply, hagree c hSv, hD1, CharTwo.add_self_eq_zero] at hs0c
        exact hs0c rfl
      have hunion : (binSupp s0 ∩ Sv) ∪ (binSupp D_synd ∩ Sv) = Sv := by
        ext c
        simp only [Finset.mem_union, Finset.mem_inter, binSupp, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro hSv
          by_cases hD0 : D_synd c = 0
          · left; refine ⟨?_, hSv⟩
            rw [hs0_eq, Pi.add_apply, hagree c hSv, hD0, add_zero]; exact one_ne_zero
          · right; exact ⟨hD0, hSv⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have h0 := hsplit s0
    have h1 := hsplit s1
    rw [hout, hin_s1] at h1
    have h0R : (binWeight s0 : ℝ) = ((binSupp s0 ∩ Sv).card : ℝ) + ((binSupp s0 \ Sv).card : ℝ) := by
      unfold binWeight; exact_mod_cast h0
    have h1R : (binWeight s1 : ℝ) = ((binSupp D_synd ∩ Sv).card : ℝ) + ((binSupp s0 \ Sv).card : ℝ) := by
      unfold binWeight; exact_mod_cast h1
    have hsumR : ((binSupp s0 ∩ Sv).card : ℝ) + ((binSupp D_synd ∩ Sv).card : ℝ) = (Sv.card : ℝ) := by
      exact_mod_cast hin_s0
    unfold binWeight at h0R h1R ⊢
    dsimp only [Sv] at hsumR ⊢
    linarith
  have hlam_diff : lam * ((binWeight rHat : ℝ) - (binWeight (rHat + Ca) : ℝ)) =
      lam * (binWeight Ca : ℝ) - 2 * lam * ((binSupp eTilde ∩ S).card : ℝ) := by
    rw [hr_diff]; ring
  have hmin' : (binWeight s0 : ℝ) + lam * (binWeight rHat : ℝ) ≤
      (binWeight s1 : ℝ) + lam * (binWeight (rHat + Ca) : ℝ) := hmin
  dsimp only [Sv] at hwt_diff
  linarith

/-! ### 4. Lexicographic Greedy Cover Geometric Sum and Percolation Bounds -/

/-- **Lexicographic Greedy Cover Geometric Sum (Theorem 4, Step 3):**
For `0 ≤ ρ ≤ 1 / 4` and any `m : ℕ`,
`∑_{k = 0}^{N - 1} 2^{m + k - 1} ρ^{m + k} ≤ (2 ρ)^m` (and the infinite tail is `≤ (2 ρ)^m`).
In particular, `(2 ρ)^m / (2 (1 - 2 ρ)) ≤ (2 ρ)^m` whenever `0 ≤ ρ ≤ 1 / 4`. -/
theorem greedy_cover_factor_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ4 : ρ ≤ 1 / 4) (m : ℕ) :
    (2 * ρ) ^ m / (2 * (1 - 2 * ρ)) ≤ (2 * ρ) ^ m := by
  have hden_ge1 : 1 ≤ 2 * (1 - 2 * ρ) := by linarith
  have hden_pos : 0 < 2 * (1 - 2 * ρ) := by linarith
  rw [div_le_iff₀ hden_pos]
  have hpow_nn : 0 ≤ (2 * ρ) ^ m := pow_nonneg (by linarith) m
  nlinarith

/-- Partition sum over `W = W_1 ⊔ W_2` (Theorem 4, Step 3):
`∑_{j = 0}^k C(k, j) (2 ρ)^j q_{S1}^{k - j} = (2 ρ + q_{S1})^k = q_1^k`. -/
theorem greedy_cover_partition_sum (ρ qS1 : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℕ) : ℝ) * (2 * ρ) ^ j * qS1 ^ (k - j) =
      (2 * ρ + qS1) ^ k := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Theorem 4 Fault-Hypergraph Generating Functions (`eq:psi-def1`–`eq:psi-def2`).** -/
def psiSynd (cs0 cs1 : ℝ) (b : ℕ) (x : ℝ) : ℝ :=
  cs0 * (x - 1) + cs1 * (x ^ b - 1) / (b : ℝ)

def psiData1 (cd1Fwd : ℝ) (b : ℕ) (x : ℝ) : ℝ :=
  cd1Fwd * x ^ b

def psiData2 (cd21 cd2a : ℝ) (a : ℕ) (z : ℝ) : ℝ :=
  cd21 * (z - 1) + cd2a * (z ^ a - 1) / (a : ℝ)

def psiStep4 (v cs0 cs1 cd1Back lam : ℝ) (b : ℕ) (x' : ℝ) : ℝ :=
  v * cs0 * (x' - 1) + (v * cs1 + lam * cd1Back) * (x' ^ ((b : ℝ) + lam) - 1) / ((b : ℝ) + lam)

/-- **Theorem 4 Existence of a `n`- and `τ/n`-Independent Threshold `p_th^{shad} > 0`:**
For any fixed positive local parameters `(β_Dq, v, κ_0, λ ∈ (0, κ_0), cs0, cs1, cd1Fwd, cd1Back, cd21, cd2a)`
with `a, b ≥ 1`, there exists `p_th > 0` (depending ONLY on these local parameters, completely
independent of `n` and `τ`) such that for every `p ∈ [0, p_th)` there exist `x > 1, x' > 1, z > 1`
satisfying `ρ(x) ≤ 1/4`, `A_1(x) < 1`, `θ(x') < 1`, and `θ_fin(z) < 1`. -/
theorem exists_shadow_threshold_pos
    {βDq v κ0 lam cs0 cs1 cd1Fwd cd1Back cd21 cd2a : ℝ} {a b : ℕ}
    (hβ : 1 ≤ βDq) (hv : 0 ≤ v) (hlam0 : 0 < lam) (hlamκ : lam < κ0)
    (hcs0 : 0 ≤ cs0) (hcs1 : 0 ≤ cs1) (hcd1f : 0 ≤ cd1Fwd) (hcd1b : 0 ≤ cd1Back)
    (hcd21 : 0 ≤ cd21) (hcd2a : 0 ≤ cd2a)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ p_th > 0, ∀ p : ℝ, 0 ≤ p → p < p_th →
      ∃ x > 1, ∃ x' > 1, ∃ z > 1,
        let μ := (κ0 - lam) / 2
        let ρ := βDq * x ^ (-μ) * Real.exp (p * v * psiSynd cs0 cs1 b x)
        let A1 := p * psiData1 cd1Fwd b x
        let q1 := 2 * ρ + Real.exp 1 * A1 * Real.exp (-A1)
        ρ ≤ 1 / 4 ∧ A1 < 1 ∧
        βDq * x' ^ (-lam / 2) * (1 + q1 * x' ^ lam) *
          Real.exp (p * psiStep4 v cs0 cs1 cd1Back lam b x' +
            p * psiData2 cd21 cd2a a (x' ^ lam)) < 1 ∧
        βDq * z ^ (-(1 : ℝ) / 2) * (1 + q1 * z) *
          Real.exp (p * psiData2 cd21 cd2a a z) < 1 := by
  set μ : ℝ := (κ0 - lam) / 2
  have hμ_pos : 0 < μ := by simp only [μ]; linarith
  have hβ_pos : 0 < βDq := by linarith
  -- Choose `x' > 1` so `βDq * x' ^ (-lam / 2) = 1 / 4`, i.e., `x' = (4 * βDq)^(2 / lam)`
  set x' : ℝ := (4 * βDq) ^ (2 / lam)
  have h4β_gt1 : 1 < 4 * βDq := by linarith
  have hx'_gt1 : 1 < x' := Real.one_lt_rpow h4β_gt1 (by positivity)
  have hx'_pos : 0 < x' := by linarith
  have hx'_pow : βDq * x' ^ (-lam / 2) = 1 / 4 := by
    have hmul : x' ^ (-lam / 2) = (4 * βDq) ^ ((2 / lam) * (-lam / 2)) :=
      (Real.rpow_mul (by linarith) _ _).symm
    have hexp : (2 / lam) * (-lam / 2) = -1 := by field_simp [hlam0.ne']
    rw [hmul, hexp, Real.rpow_neg_one]
    field_simp [hβ_pos.ne']
  -- Choose `z > 1` so `βDq * z ^ (-1/2) = 1 / 4`, i.e., `z = (4 * βDq)^2`
  set z : ℝ := (4 * βDq) ^ (2 : ℝ)
  have hz_gt1 : 1 < z := Real.one_lt_rpow h4β_gt1 (by norm_num)
  have hz_pos : 0 < z := by linarith
  have hz_pow : βDq * z ^ (-(1 : ℝ) / 2) = 1 / 4 := by
    have hmul : z ^ (-(1 : ℝ) / 2) = (4 * βDq) ^ ((2 : ℝ) * (-(1 : ℝ) / 2)) :=
      (Real.rpow_mul (by linarith) _ _).symm
    have hexp : (2 : ℝ) * (-(1 : ℝ) / 2) = -1 := by norm_num
    rw [hmul, hexp, Real.rpow_neg_one]
    field_simp [hβ_pos.ne']
  -- Choose `x > 1` so `βDq * x ^ (-μ) ≤ min(1 / 8, 1 / (8 * x'^lam), 1 / (8 * z))`
  set M : ℝ := max 1 (max (x' ^ lam) z)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  set x : ℝ := (16 * βDq * M) ^ (1 / μ)
  have h16_gt1 : 1 < 16 * βDq * M := by nlinarith
  have hx_gt1 : 1 < x := Real.one_lt_rpow h16_gt1 (by positivity)
  have hx_pos : 0 < x := by linarith
  have hx_pow : βDq * x ^ (-μ) = 1 / (16 * M) := by
    have hmul : x ^ (-μ) = (16 * βDq * M) ^ ((1 / μ) * (-μ)) :=
      (Real.rpow_mul (by linarith) _ _).symm
    have hexp : (1 / μ) * (-μ) = -1 := by field_simp [hμ_pos.ne']
    rw [hmul, hexp, Real.rpow_neg_one]
    field_simp [hβ_pos.ne', hM_pos.ne']
  -- Bound the exponents at `p` by a positive constant `C_exp`
  have hψs_nn : 0 ≤ v * psiSynd cs0 cs1 b x := by
    unfold psiSynd
    have hxb : 1 ≤ x ^ b := one_le_pow₀ hx_gt1.le
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have : 0 ≤ cs0 * (x - 1) + cs1 * (x ^ b - 1) / (b : ℝ) := by
      apply add_nonneg (mul_nonneg hcs0 (by linarith))
      exact div_nonneg (mul_nonneg hcs1 (by linarith)) hb_pos.le
    exact mul_nonneg hv this
  have hψd1_nn : 0 ≤ psiData1 cd1Fwd b x := by unfold psiData1; positivity
  have hψst4_nn : 0 ≤ psiStep4 v cs0 cs1 cd1Back lam b x' := by
    unfold psiStep4
    have hxp : 1 ≤ x' ^ ((b : ℝ) + lam) := Real.one_le_rpow hx'_gt1.le (by positivity)
    have hbl_pos : 0 < (b : ℝ) + lam := by positivity
    apply add_nonneg (mul_nonneg (mul_nonneg hv hcs0) (by linarith))
    exact div_nonneg (mul_nonneg (add_nonneg (mul_nonneg hv hcs1) (mul_nonneg hlam0.le hcd1b))
      (by linarith)) hbl_pos.le
  have hψd2x_nn : 0 ≤ psiData2 cd21 cd2a a (x' ^ lam) := by
    unfold psiData2
    have hxl : 1 ≤ x' ^ lam := Real.one_le_rpow hx'_gt1.le hlam0.le
    have hxla : 1 ≤ (x' ^ lam) ^ a := one_le_pow₀ hxl
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    exact add_nonneg (mul_nonneg hcd21 (by linarith))
      (div_nonneg (mul_nonneg hcd2a (by linarith)) ha_pos.le)
  have hψd2z_nn : 0 ≤ psiData2 cd21 cd2a a z := by
    unfold psiData2
    have hza : 1 ≤ z ^ a := one_le_pow₀ hz_gt1.le
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    exact add_nonneg (mul_nonneg hcd21 (by linarith))
      (div_nonneg (mul_nonneg hcd2a (by linarith)) ha_pos.le)
  set C : ℝ := 1 + v * psiSynd cs0 cs1 b x +
      psiStep4 v cs0 cs1 cd1Back lam b x' +
      psiData2 cd21 cd2a a (x' ^ lam) +
      psiData2 cd21 cd2a a z +
      4 * Real.exp 1 * M * psiData1 cd1Fwd b x
  have hC_pos : 0 < C := by positivity
  -- Choose `p_th = Real.log 2 / (2 * C) > 0` (so `p * C < 1/2` and `exp(p * C) ≤ 2`)
  refine ⟨Real.log 2 / (2 * C), by positivity, ?_⟩
  intro p hp0 hplt
  refine ⟨x, hx_gt1, x', hx'_gt1, z, hz_gt1, ?_⟩
  have hlog2_lt1 : Real.log 2 < 1 := by
    have : Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
    rwa [Real.log_exp] at this
  have hpC : p * C < Real.log 2 / 2 := by
    have := mul_lt_mul_of_pos_right hplt hC_pos
    have heq : Real.log 2 / (2 * C) * C = Real.log 2 / 2 := by field_simp [hC_pos.ne']
    linarith
  have hexp_le2 : ∀ E : ℝ, 0 ≤ E → E ≤ C → Real.exp (p * E) ≤ 2 := by
    intro E hE0 hEC
    calc Real.exp (p * E) ≤ Real.exp (p * C) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hEC hp0)
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
      _ = 2 := Real.exp_log (by norm_num)
  have h4e_nn : 0 ≤ 4 * Real.exp 1 * M * psiData1 cd1Fwd b x := by positivity
  have hρ_le : βDq * x ^ (-μ) * Real.exp (p * v * psiSynd cs0 cs1 b x) ≤ 1 / (8 * M) := by
    rw [hx_pow, mul_assoc]
    have h1 := hexp_le2 (v * psiSynd cs0 cs1 b x) hψs_nn (by linarith)
    calc (1 / (16 * M)) * Real.exp (p * (v * psiSynd cs0 cs1 b x))
        ≤ (1 / (16 * M)) * 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / (8 * M) := by field_simp [hM_pos.ne']; ring
  have hA1_lt : p * psiData1 cd1Fwd b x < 1 / (4 * Real.exp 1 * M) := by
    have hmul : 4 * Real.exp 1 * M * (p * psiData1 cd1Fwd b x) ≤ p * C := by
      have : 4 * Real.exp 1 * M * psiData1 cd1Fwd b x ≤ C := by linarith
      have := mul_le_mul_of_nonneg_left this hp0
      linarith
    have hlt1 : 4 * Real.exp 1 * M * (p * psiData1 cd1Fwd b x) < 1 := by linarith
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hA1_lt1 : p * psiData1 cd1Fwd b x < 1 := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hden_ge1 : 1 ≤ 4 * Real.exp 1 * M := by nlinarith
    calc p * psiData1 cd1Fwd b x < 1 / (4 * Real.exp 1 * M) := hA1_lt
      _ ≤ 1 := div_le_one_of_le₀ hden_ge1 (by positivity)
  have hqS1_le : Real.exp 1 * (p * psiData1 cd1Fwd b x) *
      Real.exp (-(p * psiData1 cd1Fwd b x)) ≤ 1 / (4 * M) := by
    have hexp_le1 : Real.exp (-(p * psiData1 cd1Fwd b x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hp0 hψd1_nn])
    have h1 : Real.exp 1 * (p * psiData1 cd1Fwd b x) ≤ 1 / (4 * M) := by
      have := mul_le_mul_of_nonneg_left hA1_lt.le (Real.exp_pos 1).le
      have heq : Real.exp 1 * (1 / (4 * Real.exp 1 * M)) = 1 / (4 * M) := by
        field_simp [(Real.exp_pos 1).ne', hM_pos.ne']
      linarith
    calc Real.exp 1 * (p * psiData1 cd1Fwd b x) * Real.exp (-(p * psiData1 cd1Fwd b x))
        ≤ Real.exp 1 * (p * psiData1 cd1Fwd b x) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
      _ ≤ 1 / (4 * M) := by linarith
  have hq1_le : 2 * (βDq * x ^ (-μ) * Real.exp (p * v * psiSynd cs0 cs1 b x)) +
      Real.exp 1 * (p * psiData1 cd1Fwd b x) * Real.exp (-(p * psiData1 cd1Fwd b x)) ≤ 1 / (2 * M) := by
    have : 2 * (1 / (8 * M)) + 1 / (4 * M) = 1 / (2 * M) := by field_simp [hM_pos.ne']; ring
    linarith
  have hq1M_le : (2 * (βDq * x ^ (-μ) * Real.exp (p * v * psiSynd cs0 cs1 b x)) +
      Real.exp 1 * (p * psiData1 cd1Fwd b x) * Real.exp (-(p * psiData1 cd1Fwd b x))) * M ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hq1_le hM_pos.le
    have heq : 1 / (2 * M) * M = 1 / 2 := by field_simp [hM_pos.ne']
    linarith
  have hq1_nn : 0 ≤ 2 * (βDq * x ^ (-μ) * Real.exp (p * v * psiSynd cs0 cs1 b x)) +
      Real.exp 1 * (p * psiData1 cd1Fwd b x) * Real.exp (-(p * psiData1 cd1Fwd b x)) := by positivity
  refine ⟨?_, hA1_lt1, ?_, ?_⟩
  · calc βDq * x ^ (-μ) * Real.exp (p * v * psiSynd cs0 cs1 b x)
        ≤ 1 / (8 * M) := hρ_le
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  · rw [hx'_pow]
    have hxl_le : x' ^ lam ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hfac1 : 1 + (2 * (βDq * x ^ (-μ) * Real.exp (p * v * psiSynd cs0 cs1 b x)) +
        Real.exp 1 * (p * psiData1 cd1Fwd b x) * Real.exp (-(p * psiData1 cd1Fwd b x))) * x' ^ lam ≤ 3 / 2 := by
      have := mul_le_mul_of_nonneg_left hxl_le hq1_nn
      linarith
    have hfac2 : Real.exp (p * psiStep4 v cs0 cs1 cd1Back lam b x' +
        p * psiData2 cd21 cd2a a (x' ^ lam)) ≤ 2 := by
      rw [← mul_add]
      exact hexp_le2 _ (add_nonneg hψst4_nn hψd2x_nn) (by linarith)
    nlinarith [Real.exp_pos (p * psiStep4 v cs0 cs1 cd1Back lam b x' +
        p * psiData2 cd21 cd2a a (x' ^ lam))]
  · rw [hz_pow]
    have hz_le : z ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have hfac1 : 1 + (2 * (βDq * x ^ (-μ) * Real.exp (p * v * psiSynd cs0 cs1 b x)) +
        Real.exp 1 * (p * psiData1 cd1Fwd b x) * Real.exp (-(p * psiData1 cd1Fwd b x))) * z ≤ 3 / 2 := by
      have := mul_le_mul_of_nonneg_left hz_le hq1_nn
      linarith
    have hfac2 : Real.exp (p * psiData2 cd21 cd2a a z) ≤ 2 :=
      hexp_le2 _ hψd2z_nn (by linarith)
    nlinarith [Real.exp_pos (p * psiData2 cd21 cd2a a z)]

/-- Geometric tail union bound (`eq:thm4-pfail`):
for `0 ≤ θ_* < 1` and `m : ℕ`, `∑_{s = m}^{N} θ_*^s ≤ θ_*^m / (1 - θ_*)`. -/
theorem geom_tail_sum_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (m N : ℕ) :
    ∑ s ∈ Finset.Ico m (m + N), θ ^ s ≤ θ ^ m / (1 - θ) := by
  have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ1
  rw [le_div_iff₀ h1mθ]
  induction N with
  | zero => simp [pow_nonneg hθ0]
  | succ N ih =>
    rw [show m + (N + 1) = (m + N) + 1 by omega, Finset.sum_Ico_succ_top (by omega : m ≤ m + N)]
    have hstep : (∑ s ∈ Finset.Ico m (m + N), θ ^ s) * (1 - θ) =
        θ ^ m - θ ^ (m + N) := by
      clear ih
      induction N with
      | zero => simp
      | succ k ihk =>
        rw [show m + (k + 1) = (m + k) + 1 by omega, Finset.sum_Ico_succ_top (by omega : m ≤ m + k),
          add_mul, ihk, pow_succ]; ring
    rw [add_mul, hstep]
    have hnn : 0 ≤ θ ^ (m + N) * θ := mul_nonneg (pow_nonneg hθ0 _) hθ0
    linarith

/-! ### 5. Direct Fault-Hypergraph MGF on Actual Independent-Location Product Space (`eq:mgf-s1`) -/

/-- **Equation (11) (`eq:mgf-s1`, Direct Fault-Hypergraph MGF on Independent Locations):**
Consider `L` independent circuit locations `ℓ : Fin L`, where location `ℓ` fails with
probability `p_ℓ ≤ p` (activating check-flip set `B ℓ` of size `≤ b` and forward data-error
set `A ℓ` of size `≤ 1`, and `∅, ∅` when healthy with probability `1 - p_ℓ`).
For any check subset `S`, qubit subset `W_2`, and tilts `x ≥ 1, y ≥ 1`, the exact product-space
MGF obeys:
`∑_{ω : Fin L → Bool} prodProb ω * x^{∑_{ℓ:ω ℓ} |B ℓ ∩ S|} * y^{∑_{ℓ:ω ℓ} |A ℓ ∩ W_2|}
  ≤ exp(p * ((x^b - 1) / b * ∑_ℓ |B ℓ ∩ S| + x^b * (y - 1) * ∑_ℓ |A ℓ ∩ W_2|))`. -/
theorem direct_fault_hypergraph_mgf {L mZ n b : ℕ} (hb : 1 ≤ b)
    (p : ℝ) (pLoc : Fin L → ℝ)
    (hpLoc_nn : ∀ l, 0 ≤ pLoc l) (hpLoc_le : ∀ l, pLoc l ≤ p)
    (B : Fin L → Finset (Fin mZ)) (hB_le : ∀ l, (B l).card ≤ b)
    (A : Fin L → Finset (Fin n)) (hA_le : ∀ l, (A l).card ≤ 1)
    (S : Finset (Fin mZ)) (W2 : Finset (Fin n))
    {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (∑ ω : Fin L → Bool,
        (∏ l : Fin L, if ω l then pLoc l else 1 - pLoc l) *
        x ^ (∑ l : Fin L, if ω l then (B l ∩ S).card else 0) *
        y ^ (∑ l : Fin L, if ω l then (A l ∩ W2).card else 0)) ≤
      Real.exp (p * (((x ^ b - 1) / (b : ℝ)) * (∑ l : Fin L, ((B l ∩ S).card : ℝ)) +
                     x ^ b * (y - 1) * (∑ l : Fin L, ((A l ∩ W2).card : ℝ)))) := by
  -- Factor the sum over `ω : Fin L → Bool` as a product over `l : Fin L`!
  have hfactor :
      (∑ ω : Fin L → Bool,
        (∏ l : Fin L, if ω l then pLoc l else 1 - pLoc l) *
        x ^ (∑ l : Fin L, if ω l then (B l ∩ S).card else 0) *
        y ^ (∑ l : Fin L, if ω l then (A l ∩ W2).card else 0)) =
      ∏ l : Fin L, (1 + pLoc l * (x ^ (B l ∩ S).card * y ^ (A l ∩ W2).card - 1)) := by
    have hrew : ∀ ω : Fin L → Bool,
        (∏ l : Fin L, if ω l then pLoc l else 1 - pLoc l) *
        x ^ (∑ l : Fin L, if ω l then (B l ∩ S).card else 0) *
        y ^ (∑ l : Fin L, if ω l then (A l ∩ W2).card else 0) =
        ∏ l : Fin L, (if ω l then pLoc l * x ^ (B l ∩ S).card * y ^ (A l ∩ W2).card else 1 - pLoc l) := by
      intro ω
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      cases ω l <;> simp [mul_assoc]
    simp_rw [hrew]
    let f (l : Fin L) (b0 : Bool) : ℝ :=
      if b0 then pLoc l * x ^ (B l ∩ S).card * y ^ (A l ∩ W2).card else 1 - pLoc l
    change (∑ ω : Fin L → Bool, ∏ l : Fin L, f l (ω l)) = _
    rw [← Fintype.prod_sum]
    refine Finset.prod_congr rfl fun l _ => ?_
    simp only [Fintype.sum_bool, f, ↓reduceIte, Bool.false_eq_true]
    ring
  rw [hfactor]
  -- Bound each factor by `exp(p * (...))` using `single_location_mgf_le` and `1 + u ≤ exp(u)`!
  have hper_loc : ∀ l : Fin L,
      1 + pLoc l * (x ^ (B l ∩ S).card * y ^ (A l ∩ W2).card - 1) ≤
      Real.exp (p * ((((B l ∩ S).card : ℝ) / (b : ℝ)) * (x ^ b - 1) +
                     ((A l ∩ W2).card : ℝ) * x ^ b * (y - 1))) := by
    intro l
    have hk : (B l ∩ S).card ≤ b := (Finset.card_le_card Finset.inter_subset_left).trans (hB_le l)
    have ha : (A l ∩ W2).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_left).trans (hA_le l)
    have hmgf := single_location_mgf_le hx hy hb hk ha
    have hdiff_nn : 0 ≤ x ^ (B l ∩ S).card * y ^ (A l ∩ W2).card - 1 := by
      have h1 : 1 ≤ x ^ (B l ∩ S).card := one_le_pow₀ hx
      have h2 : 1 ≤ y ^ (A l ∩ W2).card := one_le_pow₀ hy
      nlinarith
    have hterm_le : pLoc l * (x ^ (B l ∩ S).card * y ^ (A l ∩ W2).card - 1) ≤
        p * ((((B l ∩ S).card : ℝ) / (b : ℝ)) * (x ^ b - 1) +
             ((A l ∩ W2).card : ℝ) * x ^ b * (y - 1)) := by
      calc pLoc l * (x ^ (B l ∩ S).card * y ^ (A l ∩ W2).card - 1)
          ≤ p * (x ^ (B l ∩ S).card * y ^ (A l ∩ W2).card - 1) :=
            mul_le_mul_of_nonneg_right (hpLoc_le l) hdiff_nn
        _ ≤ p * ((((B l ∩ S).card : ℝ) / (b : ℝ)) * (x ^ b - 1) +
                 ((A l ∩ W2).card : ℝ) * x ^ b * (y - 1)) :=
            mul_le_mul_of_nonneg_left hmgf ((hpLoc_nn l).trans (hpLoc_le l))
    calc 1 + pLoc l * (x ^ (B l ∩ S).card * y ^ (A l ∩ W2).card - 1)
        ≤ 1 + p * ((((B l ∩ S).card : ℝ) / (b : ℝ)) * (x ^ b - 1) +
                   ((A l ∩ W2).card : ℝ) * x ^ b * (y - 1)) := by linarith
      _ ≤ Real.exp _ := by linarith [Real.add_one_le_exp (p * ((((B l ∩ S).card : ℝ) / (b : ℝ)) * (x ^ b - 1) +
                   ((A l ∩ W2).card : ℝ) * x ^ b * (y - 1)))]
  have hprod_le :
      (∏ l : Fin L, (1 + pLoc l * (x ^ (B l ∩ S).card * y ^ (A l ∩ W2).card - 1))) ≤
      ∏ l : Fin L, Real.exp (p * ((((B l ∩ S).card : ℝ) / (b : ℝ)) * (x ^ b - 1) +
                                   ((A l ∩ W2).card : ℝ) * x ^ b * (y - 1))) := by
    have hnn : ∀ l : Fin L, 0 ≤ 1 + pLoc l * (x ^ (B l ∩ S).card * y ^ (A l ∩ W2).card - 1) := by
      intro l
      have h1 : 1 ≤ x ^ (B l ∩ S).card := one_le_pow₀ hx
      have h2 : 1 ≤ y ^ (A l ∩ W2).card := one_le_pow₀ hy
      have h3 : 0 ≤ x ^ (B l ∩ S).card * y ^ (A l ∩ W2).card - 1 := by nlinarith
      linarith [mul_nonneg (hpLoc_nn l) h3]
    -- Use Finset.induction_on on `Finset.univ` (avoids any Finset.prod_le_prod signature mismatch)
    have hgen : ∀ T : Finset (Fin L),
        (∏ l ∈ T, (1 + pLoc l * (x ^ (B l ∩ S).card * y ^ (A l ∩ W2).card - 1))) ≤
        ∏ l ∈ T, Real.exp (p * ((((B l ∩ S).card : ℝ) / (b : ℝ)) * (x ^ b - 1) +
                                 ((A l ∩ W2).card : ℝ) * x ^ b * (y - 1))) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hper_loc a) ih (Finset.prod_nonneg fun l _ => hnn l) (Real.exp_pos _).le
    exact hgen Finset.univ
  refine hprod_le.trans_eq ?_
  rw [← Real.exp_sum]
  congr 1
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun l _ => by ring

/-- **Finite-Product Markov / Exponential Chernoff Inequality on `Fin L → Bool`:**
For any weight function `X : (Fin L → Bool) → ℝ`, any base `x ≥ 1`, and any threshold `θ : ℝ`,
the independent-location product probability of `{ω | θ ≤ X ω}` is at most
`x ^ (-θ) * E[x ^ (X ω)]`. -/
theorem markov_rpow_prodProb_le {L : ℕ} {pLoc : Fin L → ℝ}
    (hpLoc_nn : ∀ l, 0 ≤ pLoc l) (hpLoc_le1 : ∀ l, pLoc l ≤ 1)
    (X : (Fin L → Bool) → ℝ) {x θ : ℝ} (hx : 1 ≤ x) :
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin L → Bool => θ ≤ X ω),
        ∏ l : Fin L, if ω l then pLoc l else 1 - pLoc l) ≤
      x ^ (-θ) * (∑ ω : Fin L → Bool,
        (∏ l : Fin L, if ω l then pLoc l else 1 - pLoc l) * x ^ (X ω)) := by
  have hx_pos : 0 < x := by linarith
  have hprob_nn : ∀ ω : Fin L → Bool, 0 ≤ ∏ l : Fin L, if ω l then pLoc l else 1 - pLoc l :=
    fun ω => Finset.prod_nonneg fun l _ => by split_ifs <;> [exact hpLoc_nn l; linarith [hpLoc_le1 l]]
  have hmul : x ^ θ * (∑ ω ∈ Finset.univ.filter (fun ω : Fin L → Bool => θ ≤ X ω),
        ∏ l : Fin L, if ω l then pLoc l else 1 - pLoc l) ≤
      ∑ ω : Fin L → Bool, (∏ l : Fin L, if ω l then pLoc l else 1 - pLoc l) * x ^ (X ω) := by
    rw [Finset.mul_sum]
    calc ∑ ω ∈ Finset.univ.filter (fun ω : Fin L → Bool => θ ≤ X ω),
            x ^ θ * (∏ l : Fin L, if ω l then pLoc l else 1 - pLoc l)
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin L → Bool => θ ≤ X ω),
            (∏ l : Fin L, if ω l then pLoc l else 1 - pLoc l) * x ^ (X ω) := by
          refine Finset.sum_le_sum fun ω hω => ?_
          rw [mul_comm (x ^ θ)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (Finset.mem_filter.mp hω).2)
            (hprob_nn ω)
      _ ≤ ∑ ω : Fin L → Bool, (∏ l : Fin L, if ω l then pLoc l else 1 - pLoc l) * x ^ (X ω) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ =>
            mul_nonneg (hprob_nn ω) (Real.rpow_pos_of_pos hx_pos _).le
  have hpos : 0 < x ^ (-θ) := Real.rpow_pos_of_pos hx_pos (-θ)
  have h1 := mul_le_mul_of_nonneg_left hmul hpos.le
  rw [← mul_assoc, ← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero, one_mul] at h1
  exact h1

/-- **Theorem 4 Multi-Round Failure Probability Assembly (`eq:thm4-pfail`):**
Combining `T` rounds of per-round `X`- and `Z`-sector percolation failure probabilities
(each bounded by `n * θ_X^{⌊τ_X/2⌋}` and `n * θ_Z^{⌊τ_Z/2⌋}`) with final-decoding failure
(bounded by `n * θ_fin^{⌊d/2⌋}`) gives `eq:thm4-pfail`. -/
theorem thm4_pfail_union_bound {T n τX τZ d : ℕ} {θX θZ θfin Pfail : ℝ}
    (pX pZ : Fin T → ℝ) (pFin : ℝ)
    (hunion : Pfail ≤ (∑ t : Fin T, (pX t + pZ t)) + pFin)
    (hX : ∀ t : Fin T, pX t ≤ (n : ℝ) * θX ^ (τX / 2))
    (hZ : ∀ t : Fin T, pZ t ≤ (n : ℝ) * θZ ^ (τZ / 2))
    (hFin : pFin ≤ (n : ℝ) * θfin ^ (d / 2)) :
    Pfail ≤ (T : ℝ) * (n : ℝ) * (θX ^ (τX / 2) + θZ ^ (τZ / 2)) + (n : ℝ) * θfin ^ (d / 2) := by
  have hsum : ∑ t : Fin T, (pX t + pZ t) ≤
      (T : ℝ) * (n : ℝ) * (θX ^ (τX / 2) + θZ ^ (τZ / 2)) := by
    calc ∑ t : Fin T, (pX t + pZ t)
        ≤ ∑ _t : Fin T, ((n : ℝ) * θX ^ (τX / 2) + (n : ℝ) * θZ ^ (τZ / 2)) :=
          Finset.sum_le_sum fun t _ => add_le_add (hX t) (hZ t)
      _ = (T : ℝ) * ((n : ℝ) * θX ^ (τX / 2) + (n : ℝ) * θZ ^ (τZ / 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (T : ℝ) * (n : ℝ) * (θX ^ (τX / 2) + θZ ^ (τZ / 2)) := by ring
  linarith

/-! ### 6. Lexicographic Greedy Cover on `G_check` & Stage-1 / Stage-2 Independence Coupling -/

/-- **Lexicographic Greedy Cover Existence on Any Finite Conflict Graph `G_check`:**
Given any finite set of active checks `S ⊆ Fin mZ` and any reflexive, symmetric conflict
relation `conflict : Fin mZ → Fin mZ → Prop` (e.g., sharing a data qubit or fault location),
there exists a subset `C ⊆ S` that is:
1. **Pairwise non-conflicting (independent):** `∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 → ¬ conflict c1 c2`,
2. **Dominating (covering):** `∀ s ∈ S, ∃ c ∈ C, conflict s c`. -/
theorem lex_greedy_cover_exists {mZ : ℕ} (conflict : Fin mZ → Fin mZ → Prop)
    (hrefl : ∀ c, conflict c c) (hsym : ∀ c1 c2, conflict c1 c2 → conflict c2 c1)
    (S : Finset (Fin mZ)) :
    ∃ C ⊆ S,
      (∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 → ¬ conflict c1 c2) ∧
      (∀ s ∈ S, ∃ c ∈ C, conflict s c) := by
  classical
  -- Strong induction on `S.card`: pick any `s0 ∈ S`, remove its closed neighborhood, and recurse!
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨s0, hs0⟩ := hne
      let S' := S.filter fun s => ¬ conflict s s0
      have hS'_sub : S' ⊆ S := Finset.filter_subset _ _
      have hs0_not : s0 ∉ S' := fun h => (Finset.mem_filter.mp h).2 (hrefl s0)
      have hS'_lt : S'.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS'_sub, fun heq => hs0_not (heq ▸ hs0)⟩)
      obtain ⟨C', hC'sub, hC'ind, hC'cov⟩ := ih S'.card hS'_lt S' rfl
      refine ⟨insert s0 C', Finset.insert_subset hs0 (hC'sub.trans hS'_sub), ?_, ?_⟩
      · intro c1 hc1 c2 hc2 hne12
        rcases Finset.mem_insert.mp hc1 with rfl | hc1' <;>
        rcases Finset.mem_insert.mp hc2 with rfl | hc2'
        · exact absurd rfl hne12
        · intro hconf; exact (Finset.mem_filter.mp (hC'sub hc2')).2 (hsym _ _ hconf)
        · intro hconf; exact (Finset.mem_filter.mp (hC'sub hc1')).2 hconf
        · exact hC'ind c1 hc1' c2 hc2' hne12
      · intro s hs
        by_cases hconf : conflict s s0
        · exact ⟨s0, Finset.mem_insert_self _ _, hconf⟩
        · obtain ⟨c, hc, hsc⟩ := hC'cov s (Finset.mem_filter.mpr ⟨hs, hconf⟩)
          exact ⟨c, Finset.mem_insert_of_mem hc, hsc⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩

/-- **Stage-1 / Stage-2 Product-Space Independence Factorization (Theorem 4):**
On the product fault space `(Fin L1 → Bool) × (Fin L2 → Bool)` with independent Stage-1 and
Stage-2 probability measures `P1` and `P2`, any product observable `f(ω1) * g(ω2)` factorizes
identically as `E[f(ω1) * g(ω2)] = E[f(ω1)] * E[g(ω2)]`. -/
theorem stage1_stage2_expectation_factorize {L1 L2 : ℕ}
    (P1 : (Fin L1 → Bool) → ℝ) (P2 : (Fin L2 → Bool) → ℝ)
    (f : (Fin L1 → Bool) → ℝ) (g : (Fin L2 → Bool) → ℝ) :
    (∑ ω : (Fin L1 → Bool) × (Fin L2 → Bool), (P1 ω.1 * P2 ω.2) * (f ω.1 * g ω.2)) =
      (∑ ω1 : Fin L1 → Bool, P1 ω1 * f ω1) * (∑ ω2 : Fin L2 → Bool, P2 ω2 * g ω2) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω2 _ => by ring

/-- Independent Bernoulli product probability on `Fin L → Bool`. -/
def faultProdProb {L : ℕ} (pLoc : Fin L → ℝ) (ω : Fin L → Bool) : ℝ :=
  ∏ l : Fin L, if ω l then pLoc l else 1 - pLoc l

private lemma sum_biUnion_le_of_nonneg {ι β : Type*} [DecidableEq β]
    (S : Finset ι) (F : ι → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ S.biUnion F, f b) ≤ ∑ i ∈ S, ∑ b ∈ F i, f b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := F a) (s₂ := s.biUnion F) (f := f)
    have hint : 0 ≤ ∑ b ∈ F a ∩ s.biUnion F, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

/-- **Finite Cluster-Enumeration Percolation Probability Bound (Theorem 4 End-to-End Coupling):**
On the actual independent-location product space `Fin L → Bool` (`faultProdProb pLoc ω`), suppose a
bad event `Bad ⊆ (Fin L → Bool)` is covered by connected clusters of sizes `s ∈ [sMin, sMax]`
indexed by `Clusters s : Finset α` with:
- Lattice-animal count `(Clusters s).card ≤ βD ^ s` (via `choose_le_betaFC_pow`),
- Per-cluster event probability `∑_{ω ∈ ev s C} faultProdProb pLoc ω ≤ q ^ s` (via
  `markov_rpow_prodProb_le` + `direct_fault_hypergraph_mgf` + `stage1_stage2_expectation_factorize`),
- Contraction `θ = βD * q < 1` (`0 ≤ βD, 0 ≤ q`).
Then the exact finite probability of `Bad` is at most `θ ^ sMin / (1 - θ)`! -/
theorem finite_cluster_percolation_bound {L sMin sMax : ℕ} {α : Type*} [DecidableEq α]
    {pLoc : Fin L → ℝ} (hpLoc_nn : ∀ l, 0 ≤ pLoc l) (hpLoc_le1 : ∀ l, pLoc l ≤ 1)
    {βD q : ℝ} (hβD : 0 ≤ βD) (hq : 0 ≤ q) (hθ : βD * q < 1)
    (Clusters : ℕ → Finset α)
    (hcount : ∀ s ∈ Finset.Icc sMin sMax, ((Clusters s).card : ℝ) ≤ βD ^ s)
    (ev : ℕ → α → Finset (Fin L → Bool))
    (hev : ∀ s ∈ Finset.Icc sMin sMax, ∀ C ∈ Clusters s,
      (∑ ω ∈ ev s C, faultProdProb pLoc ω) ≤ q ^ s)
    (Bad : Finset (Fin L → Bool))
    (hcov : Bad ⊆ (Finset.Icc sMin sMax).biUnion fun s => (Clusters s).biUnion (ev s)) :
    (∑ ω ∈ Bad, faultProdProb pLoc ω) ≤ (βD * q) ^ sMin / (1 - βD * q) := by
  have hprob_nn : ∀ ω, 0 ≤ faultProdProb pLoc ω := fun ω =>
    Finset.prod_nonneg fun l _ => by split_ifs <;> [exact hpLoc_nn l; linarith [hpLoc_le1 l]]
  have hstep_inner : ∀ s ∈ Finset.Icc sMin sMax,
      (∑ C ∈ Clusters s, ∑ ω ∈ ev s C, faultProdProb pLoc ω) ≤ (βD * q) ^ s := by
    intro s hs
    calc (∑ C ∈ Clusters s, ∑ ω ∈ ev s C, faultProdProb pLoc ω)
        ≤ ∑ _C ∈ Clusters s, q ^ s := Finset.sum_le_sum fun C hC => hev s hs C hC
      _ = ((Clusters s).card : ℝ) * q ^ s := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ βD ^ s * q ^ s := mul_le_mul_of_nonneg_right (hcount s hs) (pow_nonneg hq s)
      _ = (βD * q) ^ s := (mul_pow βD q s).symm
  have hstep1 : (∑ ω ∈ Bad, faultProdProb pLoc ω) ≤ ∑ s ∈ Finset.Icc sMin sMax, (βD * q) ^ s := by
    have h1 : (∑ ω ∈ Bad, faultProdProb pLoc ω) ≤
        ∑ ω ∈ ((Finset.Icc sMin sMax).biUnion fun s => (Clusters s).biUnion (ev s)),
          faultProdProb pLoc ω :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov fun ω _ _ => hprob_nn ω
    have h2 : (∑ ω ∈ ((Finset.Icc sMin sMax).biUnion fun s => (Clusters s).biUnion (ev s)),
          faultProdProb pLoc ω) ≤
        ∑ s ∈ Finset.Icc sMin sMax, ∑ ω ∈ (Clusters s).biUnion (ev s), faultProdProb pLoc ω :=
      sum_biUnion_le_of_nonneg (Finset.Icc sMin sMax) (fun s => (Clusters s).biUnion (ev s))
        (faultProdProb pLoc) hprob_nn
    have h3 : (∑ s ∈ Finset.Icc sMin sMax, ∑ ω ∈ (Clusters s).biUnion (ev s), faultProdProb pLoc ω) ≤
        ∑ s ∈ Finset.Icc sMin sMax, ∑ C ∈ Clusters s, ∑ ω ∈ ev s C, faultProdProb pLoc ω :=
      Finset.sum_le_sum fun s _ =>
        sum_biUnion_le_of_nonneg (Clusters s) (ev s) (faultProdProb pLoc) hprob_nn
    have h4 : (∑ s ∈ Finset.Icc sMin sMax, ∑ C ∈ Clusters s, ∑ ω ∈ ev s C, faultProdProb pLoc ω) ≤
        ∑ s ∈ Finset.Icc sMin sMax, (βD * q) ^ s :=
      Finset.sum_le_sum hstep_inner
    exact h1.trans (h2.trans (h3.trans h4))
  -- Rewrite `Icc sMin sMax` as `Ico sMin (sMin + (sMax - sMin + 1))` and apply `geom_tail_sum_le`!
  by_cases hle : sMin ≤ sMax
  · have hIcc : Finset.Icc sMin sMax = Finset.Ico sMin (sMin + (sMax - sMin + 1)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc] at hstep1
    exact hstep1.trans (geom_tail_sum_le (mul_nonneg hβD hq) hθ sMin (sMax - sMin + 1))
  · have hemp : Finset.Icc sMin sMax = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty] at hstep1
    exact hstep1.trans (div_nonneg (pow_nonneg (mul_nonneg hβD hq) sMin) (sub_pos.mpr hθ).le)

end InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ShadowPercolation
