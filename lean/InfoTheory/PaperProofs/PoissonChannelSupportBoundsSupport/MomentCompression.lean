/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Proposition 1: Localized Moment Compression for ε-Capacity-Achieving Inputs

Formalizes Proposition 1 (`prop:moment-compression`) of
`paper/poisson-channel-support-bounds/main.tex`:
1. Exact Poisson χ² Gram identity:
   `∑' y, p_u(y) p_v(y) / p_c(y) = exp((u - c)(v - c) / c)` for `c > 0`, `u, v ≥ 0`.
2. Moment-matching χ² tail bound:
   if two finite priors on `[a, c]` (`0 ≤ a ≤ c`, `c > 0`, `(c - a)^2 / c ≤ (S / J)^2`)
   match moments `0, ..., m - 1`, then `∑' y, (Q'(y) - Q(y))^2 / p_c(y) ≤ 4 θ^m / (1 - θ)`.
3. Elementary Carathéodory moment-matching convex decomposition onto `≤ m`-sparse laws
   (proved by strong induction on support cardinality via finite-dimensional kernel).
4. Tilted-mixture KL bound `(1 - η) D(Q_T ‖ R) ≤ D(R_T ‖ R) + h_2(η)` and global
   cell-compression bound `I(P; W) - I(P'; W) ≤ 8 η (1 + log(1/η))` with `≤ m J` atoms
   preserving the mean.
5. Explicit `O(S √(log(1/ε)) + log(1/ε))` ε-capacity-achieving support size upper bound.
-/

open scoped BigOperators Topology
open Filter Real Set Finset

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

/-! ### Part 1: Exact Poisson χ² Gram identity -/

/-- Exact Poisson χ² Gram identity:
    `∑' y, p_u(y) p_v(y) / p_c(y) = exp((u - c)(v - c) / c)` for `c > 0`, `u, v ≥ 0`. -/
theorem hasSum_poissonPmf_chi2_gram {c u v : ℝ} (hc : 0 < c) :
    HasSum (fun y : ℕ => poissonPmf u y * poissonPmf v y / poissonPmf c y)
      (Real.exp ((u - c) * (v - c) / c)) := by
  have hterm : ∀ y : ℕ,
      poissonPmf u y * poissonPmf v y / poissonPmf c y =
        Real.exp (c - u - v) * ((u * v / c) ^ y / (y.factorial : ℝ)) := by
    intro y
    unfold poissonPmf
    have hfac : (y.factorial : ℝ) ≠ 0 := by positivity
    have hexp_c : Real.exp (-c) ≠ 0 := (Real.exp_pos _).ne'
    have hc_pow : c ^ y ≠ 0 := (pow_pos hc y).ne'
    have hexp : Real.exp (-u) * Real.exp (-v) / Real.exp (-c) = Real.exp (c - u - v) := by
      rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
    rw [div_pow, mul_pow]
    calc Real.exp (-u) * u ^ y / (y.factorial : ℝ) *
          (Real.exp (-v) * v ^ y / (y.factorial : ℝ)) /
          (Real.exp (-c) * c ^ y / (y.factorial : ℝ))
        = (Real.exp (-u) * Real.exp (-v) / Real.exp (-c)) *
          (u ^ y * v ^ y / c ^ y / (y.factorial : ℝ)) := by field_simp
      _ = Real.exp (c - u - v) * (u ^ y * v ^ y / c ^ y / (y.factorial : ℝ)) := by rw [hexp]
  simp_rw [hterm]
  have h1 := (NormedSpace.expSeries_div_hasSum_exp (u * v / c)).mul_left (Real.exp (c - u - v))
  have hval : Real.exp (c - u - v) * NormedSpace.exp (u * v / c) =
      Real.exp ((u - c) * (v - c) / c) := by
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rwa [hval] at h1

theorem tsum_poissonPmf_chi2_gram {c u v : ℝ} (hc : 0 < c) :
    ∑' y : ℕ, poissonPmf u y * poissonPmf v y / poissonPmf c y =
      Real.exp ((u - c) * (v - c) / c) :=
  (hasSum_poissonPmf_chi2_gram hc).tsum_eq

/-! ### Part 2: Moment-matching χ² tail bound -/

/-- Elementary factorial lower bound: `(k / e)^k ≤ k!`, i.e., `k^k / k! ≤ e^k`. -/
lemma pow_div_factorial_le_exp_pow (k : ℕ) :
    ((k : ℝ) ^ k) / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
  rw [← Real.exp_nat_mul, mul_one]
  exact Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k

/-- For `k ≥ m ≥ 1`, `1 / k! ≤ (e / m)^k`. -/
lemma inv_factorial_le_exp_div_pow {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    ((k.factorial : ℝ))⁻¹ ≤ (Real.exp 1 / (m : ℝ)) ^ k := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have h1 := pow_div_factorial_le_exp_pow k
  have h2 : ((m : ℝ) ^ k) ≤ ((k : ℝ) ^ k) :=
    pow_le_pow_left₀ hm'.le (by exact_mod_cast hmk) k
  rw [div_pow, inv_eq_one_div, div_le_div_iff₀ hfac (pow_pos hm' k), one_mul]
  rw [div_le_iff₀ hfac] at h1
  exact h2.trans h1

/-- Moment-matching χ² bound (eq. (19)):
    If two finite signed weights `p, p'` on `u : Fin n → ℝ` (`a ≤ u i ≤ c`, `0 ≤ a ≤ c`, `c > 0`,
    `(c - a)^2 / c ≤ D^2`) satisfy `∑ |p' i - p i| ≤ 2` and match moments `0, ..., m - 1`,
    with `θ = e D^2 / m < 1` and `m ≥ 1`, then
    `∑' y, (Q'(y) - Q(y))^2 / p_c(y) ≤ 4 θ^m / (1 - θ)`. -/
theorem moment_matching_chi2_le {n m : ℕ} (hm : 1 ≤ m)
    {a c D : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hac : a ≤ c) (hD : 0 ≤ D)
    (hcell : (c - a) ^ 2 / c ≤ D ^ 2)
    (u p p' : Fin n → ℝ) (hu : ∀ i, a ≤ u i ∧ u i ≤ c)
    (htv : ∑ i : Fin n, |p' i - p i| ≤ 2)
    (hmom : ∀ r < m, ∑ i : Fin n, (p' i - p i) * (u i - c) ^ r = 0)
    (hθ : Real.exp 1 * D ^ 2 / (m : ℝ) < 1) :
    let θ := Real.exp 1 * D ^ 2 / (m : ℝ)
    ∑' y : ℕ, (∑ i : Fin n, (p' i - p i) * poissonPmf (u i) y) ^ 2 / poissonPmf c y ≤
      4 * θ ^ m / (1 - θ) := by
  intro θ
  let Δ : Fin n → ℝ := fun i => p' i - p i
  -- Step 1: Expand the y-sum using the exact Poisson χ² Gram identity
  have hgram : ∑' y : ℕ, (∑ i : Fin n, Δ i * poissonPmf (u i) y) ^ 2 / poissonPmf c y =
      ∑ i : Fin n, ∑ j : Fin n, Δ i * Δ j * Real.exp ((u i - c) * (u j - c) / c) := by
    have hpt : ∀ y : ℕ, (∑ i : Fin n, Δ i * poissonPmf (u i) y) ^ 2 / poissonPmf c y =
        ∑ i : Fin n, ∑ j : Fin n,
          (Δ i * Δ j) * (poissonPmf (u i) y * poissonPmf (u j) y / poissonPmf c y) := by
      intro y
      rw [sq, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [hpt]
    have hs : HasSum (fun y : ℕ => ∑ i : Fin n, ∑ j : Fin n,
        (Δ i * Δ j) * (poissonPmf (u i) y * poissonPmf (u j) y / poissonPmf c y))
        (∑ i : Fin n, ∑ j : Fin n, (Δ i * Δ j) * Real.exp ((u i - c) * (u j - c) / c)) :=
      hasSum_sum fun i _ => hasSum_sum fun j _ =>
        (hasSum_poissonPmf_chi2_gram hc).mul_left (Δ i * Δ j)
    exact hs.tsum_eq
  rw [hgram]
  -- Step 2: Expand exp((u_i - c)(u_j - c)/c) as a power series and swap sums
  have hexp_series : HasSum (fun k : ℕ =>
      (∑ i : Fin n, Δ i * (u i - c) ^ k) ^ 2 / (c ^ k * (k.factorial : ℝ)))
      (∑ i : Fin n, ∑ j : Fin n, Δ i * Δ j * Real.exp ((u i - c) * (u j - c) / c)) := by
    have hpair : ∀ i j : Fin n,
        HasSum (fun k : ℕ => Δ i * Δ j *
            (((u i - c) * (u j - c) / c) ^ k / (k.factorial : ℝ)))
          (Δ i * Δ j * Real.exp ((u i - c) * (u j - c) / c)) := fun i j => by
      simpa [Real.exp_eq_exp_ℝ] using
        (NormedSpace.expSeries_div_hasSum_exp ((u i - c) * (u j - c) / c)).mul_left (Δ i * Δ j)
    have hsum := hasSum_sum (s := Finset.univ) fun i _ =>
      hasSum_sum (s := Finset.univ) fun j _ => hpair i j
    refine hsum.congr_fun fun k => ?_
    rw [sq, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow, mul_pow]
    have hc_pow : c ^ k ≠ 0 := (pow_pos hc k).ne'
    have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [← hexp_series.tsum_eq]
  -- Step 3: Terms k < m vanish; bound k ≥ m by 4 * θ^k
  have hθ_nn : 0 ≤ θ := by positivity
  have hgeom : HasSum (fun k : ℕ => if m ≤ k then 4 * θ ^ k else 0) (4 * θ ^ m / (1 - θ)) := by
    have h1 := hasSum_geometric_of_lt_one hθ_nn hθ
    have h2 := (h1.mul_left (4 * θ ^ m))
    have hval : 4 * θ ^ m * (1 - θ)⁻¹ = 4 * θ ^ m / (1 - θ) := by rw [div_eq_mul_inv]
    rw [hval] at h2
    have hshift : HasSum (fun k : ℕ => if m ≤ k then 4 * θ ^ k else 0) (4 * θ ^ m / (1 - θ)) := by
      rw [← hasSum_nat_add_iff' m]
      have hpre : ∑ k ∈ Finset.range m, (if m ≤ k then 4 * θ ^ k else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have : ¬ (m ≤ k) := by have := Finset.mem_range.mp hk; omega
        simp [this]
      rw [hpre, sub_zero]
      refine h2.congr_fun fun k => ?_
      have hge : m ≤ k + m := Nat.le_add_left m k
      simp only [hge, ↓reduceIte, pow_add]
      ring
    exact hshift
  rw [← hgeom.tsum_eq]
  refine hexp_series.summable.tsum_le_tsum ?_ hgeom.summable
  intro k
  by_cases hmk : m ≤ k
  · simp only [hmk, ↓reduceIte]
    have hmom_le : |∑ i : Fin n, Δ i * (u i - c) ^ k| ≤ 2 * (c - a) ^ k := by
      calc |∑ i : Fin n, Δ i * (u i - c) ^ k|
          ≤ ∑ i : Fin n, |Δ i * (u i - c) ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin n, |Δ i| * |u i - c| ^ k := by
            refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_pow]
        _ ≤ ∑ i : Fin n, |Δ i| * (c - a) ^ k := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
            rw [abs_le]
            exact ⟨by linarith [(hu i).1], by linarith [(hu i).2, hac]⟩
        _ = (∑ i : Fin n, |Δ i|) * (c - a) ^ k := by rw [Finset.sum_mul]
        _ ≤ 2 * (c - a) ^ k := mul_le_mul_of_nonneg_right htv (pow_nonneg (by linarith) k)
    have hsq : (∑ i : Fin n, Δ i * (u i - c) ^ k) ^ 2 ≤ 4 * ((c - a) ^ 2) ^ k := by
      rw [← sq_abs]
      calc |∑ i : Fin n, Δ i * (u i - c) ^ k| ^ 2
          ≤ (2 * (c - a) ^ k) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hmom_le 2
        _ = 4 * ((c - a) ^ 2) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]; ring
    have hfac_le := inv_factorial_le_exp_div_pow hm hmk
    have hca_le : ((c - a) ^ 2 / c) ^ k ≤ (D ^ 2) ^ k :=
      pow_le_pow_left₀ (by positivity) hcell k
    calc (∑ i : Fin n, Δ i * (u i - c) ^ k) ^ 2 / (c ^ k * (k.factorial : ℝ))
        ≤ (4 * ((c - a) ^ 2) ^ k) / (c ^ k * (k.factorial : ℝ)) :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ = 4 * (((c - a) ^ 2 / c) ^ k) * ((k.factorial : ℝ))⁻¹ := by
          rw [div_pow, inv_eq_one_div]
          have hc_pow : c ^ k ≠ 0 := (pow_pos hc k).ne'
          have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ 4 * (D ^ 2) ^ k * (Real.exp 1 / (m : ℝ)) ^ k := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hca_le (by norm_num)) hfac_le
            (by positivity) (by positivity)
      _ = 4 * θ ^ k := by
          rw [mul_assoc, ← mul_pow]
          congr 2
          simp only [θ]
          ring
  · simp only [hmk, ↓reduceIte]
    have hlt : k < m := Nat.lt_of_not_ge hmk
    rw [hmom k hlt, zero_pow two_ne_zero, zero_div]

/-! ### Part 3: Elementary Carathéodory moment-matching convex decomposition -/

/-- A discrete probability weight vector `p : Fin n → ℝ` on atoms `u : Fin n → ℝ` is a finite
    convex combination of probability weight vectors on the same atoms, each supported on at most
    `m` indices and matching all moments `0, ..., m - 1`. -/
theorem exists_sparse_moment_matching_convex_decomp {n m : ℕ} (hm : 1 ≤ m)
    (u p : Fin n → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin n, p i = 1) :
    ∃ (K : ℕ) (lam : Fin K → ℝ) (q : Fin K → Fin n → ℝ),
      (∀ t, 0 ≤ lam t) ∧
      (∑ t : Fin K, lam t = 1) ∧
      (∀ t i, 0 ≤ q t i) ∧
      (∀ t, ∑ i : Fin n, q t i = 1) ∧
      (∀ t, (Finset.univ.filter (fun i => q t i ≠ 0)).card ≤ m) ∧
      (∀ t, ∀ r < m, ∑ i : Fin n, q t i * u i ^ r = ∑ i : Fin n, p i * u i ^ r) ∧
      (∀ i : Fin n, ∑ t : Fin K, lam t * q t i = p i) := by
  -- Strong induction on the support cardinality `s = #{i | p i ≠ 0}`
  suffices hstrong : ∀ s : ℕ, ∀ (p : Fin n → ℝ),
      (∀ i, 0 ≤ p i) → (∑ i : Fin n, p i = 1) →
      (Finset.univ.filter (fun i => p i ≠ 0)).card ≤ s →
      ∃ (K : ℕ) (lam : Fin K → ℝ) (q : Fin K → Fin n → ℝ),
        (∀ t, 0 ≤ lam t) ∧ (∑ t : Fin K, lam t = 1) ∧
        (∀ t i, 0 ≤ q t i) ∧ (∀ t, ∑ i : Fin n, q t i = 1) ∧
        (∀ t, (Finset.univ.filter (fun i => q t i ≠ 0)).card ≤ m) ∧
        (∀ t, ∀ r < m, ∑ i : Fin n, q t i * u i ^ r = ∑ i : Fin n, p i * u i ^ r) ∧
        (∀ i : Fin n, ∑ t : Fin K, lam t * q t i = p i) by
    exact hstrong n p hp_nn hp_sum (Finset.card_filter_le _ _ |>.trans (by simp))
  intro s
  induction s with
  | zero =>
    intro p hp_nn hp_sum hcard
    have hzero : ∀ i, p i = 0 := by
      intro i
      by_contra hne
      have hmem : i ∈ Finset.univ.filter (fun i => p i ≠ 0) := by simp [hne]
      have hpos : 0 < (Finset.univ.filter (fun i => p i ≠ 0)).card := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    have : ∑ i : Fin n, p i = 0 := Finset.sum_eq_zero (fun i _ => hzero i)
    linarith
  | succ s ih =>
    intro p hp_nn hp_sum hcard
    let S := Finset.univ.filter (fun i : Fin n => p i ≠ 0)
    by_cases hle : S.card ≤ m
    · -- Already ≤ m-sparse: trivial 1-term convex combination
      refine ⟨1, fun _ => 1, fun _ => p, fun _ => zero_le_one, by simp,
        fun _ i => hp_nn i, fun _ => hp_sum, fun _ => hle, fun _ _ _ => rfl, fun i => by simp⟩
    · -- S.card > m: find nonzero direction `d` supported on S in the kernel of the m moment maps
      have hgt : m < S.card := Nat.lt_of_not_ge hle
      let L : (S → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
        { toFun := fun v r => ∑ i : S, v i * u i.1 ^ r.1
          map_add' := fun v w => by ext r; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c v => by ext r; simp [mul_assoc, Finset.mul_sum] }
      have hfinrank : Module.finrank ℝ (Fin m → ℝ) < Module.finrank ℝ (S → ℝ) := by
        simp only [Module.finrank_pi, Module.finrank_self, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, Fintype.card_coe]
        exact hgt
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
        have hadd := LinearMap.finrank_range_add_finrank_ker L
        have hrange : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Fin m → ℝ) :=
          Submodule.finrank_le (LinearMap.range L)
        omega
      have hker_ne : LinearMap.ker L ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hker_pos
        omega
      obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      -- Extend v by 0 outside S
      let d : Fin n → ℝ := fun i => if hi : i ∈ S then v ⟨i, hi⟩ else 0
      have hd_mom : ∀ r < m, ∑ i : Fin n, d i * u i ^ r = 0 := by
        intro r hr
        have hker := congr_fun (LinearMap.mem_ker.mp hv_ker) ⟨r, hr⟩
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hker
        rw [← hker]
        have hsum_eq : ∑ i : Fin n, d i * u i ^ r = ∑ i ∈ S, d i * u i ^ r := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
          simp [d, hi]
        rw [hsum_eq, ← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [d, i.2]
      have hd_sum : ∑ i : Fin n, d i = 0 := by
        simpa using hd_mom 0 (by omega)
      -- Since v ≠ 0 and ∑ d i = 0, d has both a strictly positive and a strictly negative entry on S
      have hex_ne : ∃ i ∈ S, d i ≠ 0 := by
        by_contra hall
        push_neg at hall
        apply hv_ne
        ext ⟨i, hi⟩
        have := hall i hi
        simpa [d, hi] using this
      have hex_pos : ∃ i ∈ S, 0 < d i := by
        by_contra hall
        push_neg at hall
        have hle0 : ∀ i : Fin n, d i ≤ 0 := fun i => by
          by_cases hi : i ∈ S
          · exact hall i hi
          · simp [d, hi]
        obtain ⟨i₀, hi₀, hne⟩ := hex_ne
        have hlt0 : d i₀ < 0 := lt_of_le_of_ne (hle0 i₀) hne
        have hsum_neg : ∑ i : Fin n, d i < 0 := by
          have := Finset.sum_lt_sum (s := Finset.univ) (f := d) (g := fun _ => (0 : ℝ))
            (fun i _ => hle0 i) ⟨i₀, Finset.mem_univ i₀, hlt0⟩
          simpa using this
        linarith
      have hex_neg : ∃ i ∈ S, d i < 0 := by
        by_contra hall
        push_neg at hall
        have hge0 : ∀ i : Fin n, 0 ≤ d i := fun i => by
          by_cases hi : i ∈ S
          · exact hall i hi
          · simp [d, hi]
        obtain ⟨i₀, hi₀, hne⟩ := hex_ne
        have hgt0 : 0 < d i₀ := lt_of_le_of_ne (hge0 i₀) hne.symm
        have hsum_pos : 0 < ∑ i : Fin n, d i :=
          Finset.sum_pos' (fun i _ => hge0 i) ⟨i₀, Finset.mem_univ i₀, hgt0⟩
        linarith
      -- Maximal positive step t_pos = min_{d i < 0} (p i / (-d i)) > 0
      let Sneg := S.filter (fun i => d i < 0)
      have hSneg_ne : Sneg.Nonempty := by
        obtain ⟨i, hi, hdi⟩ := hex_neg
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hdi⟩⟩
      obtain ⟨i_neg, hi_neg, hmin_neg⟩ :=
        Finset.exists_min_image Sneg (fun i => p i / (-d i)) hSneg_ne
      let t₁ : ℝ := p i_neg / (-d i_neg)
      have ht₁_pos : 0 < t₁ := by
        have h1 : i_neg ∈ S := (Finset.mem_filter.mp hi_neg).1
        have h2 : d i_neg < 0 := (Finset.mem_filter.mp hi_neg).2
        have h3 : 0 < p i_neg := lt_of_le_of_ne (hp_nn i_neg) (Ne.symm (Finset.mem_filter.mp h1).2)
        exact div_pos h3 (by linarith)
      -- Maximal negative step t₂ = min_{d i > 0} (p i / d i) > 0
      let Spos := S.filter (fun i => 0 < d i)
      have hSpos_ne : Spos.Nonempty := by
        obtain ⟨i, hi, hdi⟩ := hex_pos
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hdi⟩⟩
      obtain ⟨i_pos, hi_pos, hmin_pos⟩ :=
        Finset.exists_min_image Spos (fun i => p i / d i) hSpos_ne
      let t₂ : ℝ := p i_pos / d i_pos
      have ht₂_pos : 0 < t₂ := by
        have h1 : i_pos ∈ S := (Finset.mem_filter.mp hi_pos).1
        have h2 : 0 < d i_pos := (Finset.mem_filter.mp hi_pos).2
        have h3 : 0 < p i_pos := lt_of_le_of_ne (hp_nn i_pos) (Ne.symm (Finset.mem_filter.mp h1).2)
        exact div_pos h3 h2
      -- Define two boundary probability distributions p₁ = p + t₁ d, p₂ = p - t₂ d
      let p₁ : Fin n → ℝ := fun i => p i + t₁ * d i
      let p₂ : Fin n → ℝ := fun i => p i - t₂ * d i
      have hp₁_nn : ∀ i, 0 ≤ p₁ i := by
        intro i
        by_cases hi : i ∈ S
        · by_cases hdi : d i < 0
          · have hle_t := hmin_neg i (Finset.mem_filter.mpr ⟨hi, hdi⟩)
            have hmul := (le_div_iff₀ (show 0 < -d i by linarith)).mp hle_t
            dsimp [p₁, t₁]; linarith
          · push_neg at hdi
            dsimp [p₁]; nlinarith [hp_nn i]
        · have hpi : p i = 0 := by
            by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp [p₁, d, hi, hpi]
      have hp₂_nn : ∀ i, 0 ≤ p₂ i := by
        intro i
        by_cases hi : i ∈ S
        · by_cases hdi : 0 < d i
          · have hle_t := hmin_pos i (Finset.mem_filter.mpr ⟨hi, hdi⟩)
            have hmul := (le_div_iff₀ hdi).mp hle_t
            dsimp [p₂, t₂]; linarith
          · push_neg at hdi
            dsimp [p₂]; nlinarith [hp_nn i]
        · have hpi : p i = 0 := by
            by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp [p₂, d, hi, hpi]
      have hp₁_sum : ∑ i : Fin n, p₁ i = 1 := by
        simp only [p₁, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, hd_sum, mul_zero, add_zero]
      have hp₂_sum : ∑ i : Fin n, p₂ i = 1 := by
        simp only [p₂, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, hd_sum, mul_zero, sub_zero]
      have hp₁_mom : ∀ r < m, ∑ i : Fin n, p₁ i * u i ^ r = ∑ i : Fin n, p i * u i ^ r := by
        intro r hr
        simp only [p₁, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
          hd_mom r hr, mul_zero, add_zero]
      have hp₂_mom : ∀ r < m, ∑ i : Fin n, p₂ i * u i ^ r = ∑ i : Fin n, p i * u i ^ r := by
        intro r hr
        simp only [p₂, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
          hd_mom r hr, mul_zero, sub_zero]
      -- Strictly smaller support: p₁ i_neg = 0 and supp(p₁) ⊆ S \ {i_neg}, similarly for p₂
      have hp₁_zero : p₁ i_neg = 0 := by
        have h2 : d i_neg < 0 := (Finset.mem_filter.mp hi_neg).2
        have hne : -d i_neg ≠ 0 := by linarith
        dsimp [p₁, t₁]
        rw [div_mul_eq_mul_div, show p i_neg + p i_neg * d i_neg / -d i_neg =
          p i_neg + -(p i_neg * (-d i_neg) / (-d i_neg)) by ring,
          mul_div_cancel_right₀ _ hne, add_neg_cancel]
      have hp₂_zero : p₂ i_pos = 0 := by
        have h2 : 0 < d i_pos := (Finset.mem_filter.mp hi_pos).2
        dsimp [p₂, t₂]
        rw [div_mul_cancel₀ _ h2.ne', sub_self]
      have hp₁_card : (Finset.univ.filter (fun i => p₁ i ≠ 0)).card ≤ s := by
        have hsub : Finset.univ.filter (fun i => p₁ i ≠ 0) ⊆ S.erase i_neg := by
          intro i hi
          have hne : p₁ i ≠ 0 := (Finset.mem_filter.mp hi).2
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro heq; subst heq; exact hne hp₁_zero
          · by_contra hnotS
            have hpi : p i = 0 := by
              by_contra hne'; exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩)
            exact hne (by simp [p₁, d, hnotS, hpi])
        have hmem : i_neg ∈ S := (Finset.mem_filter.mp hi_neg).1
        have h1 := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hmem)
        have hScard : S.card ≤ s + 1 := hcard
        have hSpos' : 1 ≤ S.card := Finset.card_pos.mpr ⟨i_neg, hmem⟩
        omega
      have hp₂_card : (Finset.univ.filter (fun i => p₂ i ≠ 0)).card ≤ s := by
        have hsub : Finset.univ.filter (fun i => p₂ i ≠ 0) ⊆ S.erase i_pos := by
          intro i hi
          have hne : p₂ i ≠ 0 := (Finset.mem_filter.mp hi).2
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro heq; subst heq; exact hne hp₂_zero
          · by_contra hnotS
            have hpi : p i = 0 := by
              by_contra hne'; exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩)
            exact hne (by simp [p₂, d, hnotS, hpi])
        have hmem : i_pos ∈ S := (Finset.mem_filter.mp hi_pos).1
        have h1 := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hmem)
        have hScard : S.card ≤ s + 1 := hcard
        have hSpos' : 1 ≤ S.card := Finset.card_pos.mpr ⟨i_pos, hmem⟩
        omega
      -- Apply IH to p₁ and p₂ and combine with weights α = t₂ / (t₁ + t₂), 1 - α = t₁ / (t₁ + t₂)
      obtain ⟨K₁, lam₁, q₁, hlam₁_nn, hlam₁_sum, hq₁_nn, hq₁_sum, hq₁_card, hq₁_mom, hq₁_rec⟩ :=
        ih p₁ hp₁_nn hp₁_sum hp₁_card
      obtain ⟨K₂, lam₂, q₂, hlam₂_nn, hlam₂_sum, hq₂_nn, hq₂_sum, hq₂_card, hq₂_mom, hq₂_rec⟩ :=
        ih p₂ hp₂_nn hp₂_sum hp₂_card
      let α : ℝ := t₂ / (t₁ + t₂)
      let β : ℝ := t₁ / (t₁ + t₂)
      have hα_nn : 0 ≤ α := div_nonneg ht₂_pos.le (by linarith)
      have hβ_nn : 0 ≤ β := div_nonneg ht₁_pos.le (by linarith)
      have hαβ : α + β = 1 := by
        simp only [α, β]; field_simp; ring
      let lam : Fin (K₁ + K₂) → ℝ :=
        Fin.addCases (fun t => α * lam₁ t) (fun t => β * lam₂ t)
      let q : Fin (K₁ + K₂) → Fin n → ℝ :=
        Fin.addCases q₁ q₂
      refine ⟨K₁ + K₂, lam, q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t
        refine Fin.addCases (motive := fun t => 0 ≤ lam t)
          (fun t₁' => by simpa [lam] using mul_nonneg hα_nn (hlam₁_nn t₁'))
          (fun t₂' => by simpa [lam] using mul_nonneg hβ_nn (hlam₂_nn t₂')) t
      · rw [Fin.sum_univ_add]
        simp only [lam, Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum,
          hlam₁_sum, hlam₂_sum, mul_one, hαβ]
      · intro t i
        refine Fin.addCases (motive := fun t => 0 ≤ q t i)
          (fun t₁' => by simpa [q] using hq₁_nn t₁' i)
          (fun t₂' => by simpa [q] using hq₂_nn t₂' i) t
      · intro t
        refine Fin.addCases (motive := fun t => ∑ i : Fin n, q t i = 1)
          (fun t₁' => by simpa [q] using hq₁_sum t₁')
          (fun t₂' => by simpa [q] using hq₂_sum t₂') t
      · intro t
        refine Fin.addCases (motive := fun t => (Finset.univ.filter (fun i => q t i ≠ 0)).card ≤ m)
          (fun t₁' => by simpa [q] using hq₁_card t₁')
          (fun t₂' => by simpa [q] using hq₂_card t₂') t
      · intro t r hr
        refine Fin.addCases (motive := fun t => ∑ i : Fin n, q t i * u i ^ r = ∑ i : Fin n, p i * u i ^ r)
          (fun t₁' => by simpa [q] using (hq₁_mom t₁' r hr).trans (hp₁_mom r hr))
          (fun t₂' => by simpa [q] using (hq₂_mom t₂' r hr).trans (hp₂_mom r hr)) t
      · intro i
        rw [Fin.sum_univ_add]
        simp only [lam, q, Fin.addCases_left, Fin.addCases_right, mul_assoc, ← Finset.mul_sum,
          hq₁_rec i, hq₂_rec i]
        dsimp [α, β, p₁, p₂]
        have hpos : t₁ + t₂ ≠ 0 := by linarith
        field_simp
        ring

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
