import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.Sdpi

/-!
# Multi-Layer Convergence and Exact Peeling Barriers (Theorem 9)

Formalizes **Theorem 9** (`thm:barriers`) of the manuscript:
1. **Part (1):** Exponential convergence `Q_L(δ)^2 → 0` of the `L`-layer `MAJ_3` tree amplitude
   recurrence for every `δ ∈ (1/6, 1/2)`, plus the Cauchy–Schwarz realization when `Q_L ≤ 1`.
2. **Part (2):** The one-layer `MAJ_3` KL-SDPI barrier
   `∑_A |A| α_A ≥ (9/4) ρ^2 + (3/4) ρ^6`, together with its exact value `259/243 > 1` at `δ = 1/6`
   and `> 1.000998 > 1` at `δ = 0.1759`.
3. **Part (3):**
   - (a) Output-noise-only barrier `∑_A |A| α_A ≥ K η` for every `K`-input gate depending
     nontrivially on all `K` coordinates.
   - (b) `f_25` `1`-fresh weak-input barrier `≥ 3 η` and `L`-gate `f_25` weak-input skip-chain
     barrier `≥ 2 η ∑_{t=0}^{L-1} η^t + η^L` (identically `1` at `η = 1/3`).
   - (c) Gate-dependent split invariance forcing `η (w_B(u_0) + w_B(u_1) + w_B(z)) ≤ w_B(v)` and
     `3 η ≤ 1`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-! ## Part (1): `L`-Layer `MAJ_3` Tree Recurrence and Exponential Convergence -/

/-- Total bias amplitude `S_L(δ)` of a depth-`L` noisy `MAJ_3` tree. -/
noncomputable def maj3TreeS (δ : ℝ) : ℕ → ℝ
  | 0 => 1 - 2 * δ
  | L + 1 => (1 - 2 * δ) * ((3 / 2) * maj3TreeS δ L - (1 / 2) * (maj3TreeS δ L) ^ 3)

/-- 3-fold discrete convolution of a sequence supported on `{0, ..., N}`. -/
def conv3 (N : ℕ) (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
    if i + j ≤ k ∧ k - i - j ≤ N then p i * p j * p (k - i - j) else 0

/-- Root-layer leaf-subset amplitude distribution `p_root^{(L)}` (before root noise) and
post-root distribution `p^{(L)} = ρ p_root^{(L)}`. -/
noncomputable def maj3TreeAmp (δ : ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 1 then 1 - 2 * δ else 0
  | L + 1, k =>
      let ρ := 1 - 2 * δ
      let S := maj3TreeS δ L
      let p := maj3TreeAmp δ L
      ρ * ((3 / 2) * (1 - S ^ 2) * p k + conv3 (3 ^ L) p k)

/-- Un-noised root amplitude `p_root^{(L)}` for `L ≥ 1`. -/
noncomputable def maj3TreeRootAmp (δ : ℝ) (L : ℕ) (k : ℕ) : ℝ :=
  match L with
  | 0 => if k = 1 then 1 else 0
  | L' + 1 =>
      let S := maj3TreeS δ L'
      let p := maj3TreeAmp δ L'
      (3 / 2) * (1 - S ^ 2) * p k + conv3 (3 ^ L') p k

/-- Cauchy–Schwarz KL-SDPI quantity `Q_L(δ) = ∑_{k=0}^{3^L} p_root^{(L)}_k √k`. -/
noncomputable def maj3TreeQ (δ : ℝ) (L : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (3 ^ L + 1), maj3TreeRootAmp δ L k * Real.sqrt k

/-- Scaled quantity `Q̃_L(δ) = ∑_{k=0}^{3^L} p^{(L)}_k √k = ρ Q_L(δ)`. -/
noncomputable def maj3TreeQTilde (δ : ℝ) (L : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (3 ^ L + 1), maj3TreeAmp δ L k * Real.sqrt k

lemma maj3TreeS_bounds {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    ∀ L, 0 < maj3TreeS δ L ∧ maj3TreeS δ L ≤ 1 - 2 * δ := by
  intro L
  have hρ_pos : 0 < 1 - 2 * δ := by linarith
  have hρ_le1 : 1 - 2 * δ ≤ 1 := by linarith
  induction L with
  | zero => exact ⟨hρ_pos, le_rfl⟩
  | succ L ih =>
    obtain ⟨hpos, hle⟩ := ih
    have hs_le1 : maj3TreeS δ L ≤ 1 := hle.trans hρ_le1
    simp only [maj3TreeS]
    constructor
    · have hpoly : 0 < (3 / 2 : ℝ) * maj3TreeS δ L - (1 / 2) * (maj3TreeS δ L) ^ 3 := by
        have : (3 / 2 : ℝ) * maj3TreeS δ L - (1 / 2) * (maj3TreeS δ L) ^ 3 =
            (1 / 2) * maj3TreeS δ L * (3 - (maj3TreeS δ L) ^ 2) := by ring
        rw [this]
        have hsq : (maj3TreeS δ L) ^ 2 ≤ 1 := by nlinarith
        nlinarith
      exact mul_pos hρ_pos hpoly
    · have hpoly : (3 / 2 : ℝ) * maj3TreeS δ L - (1 / 2) * (maj3TreeS δ L) ^ 3 ≤ 1 := by
        have : 1 - ((3 / 2 : ℝ) * maj3TreeS δ L - (1 / 2) * (maj3TreeS δ L) ^ 3) =
            (1 / 2) * (1 - maj3TreeS δ L) ^ 2 * (maj3TreeS δ L + 2) := by ring
        have hnn : 0 ≤ (1 / 2 : ℝ) * (1 - maj3TreeS δ L) ^ 2 * (maj3TreeS δ L + 2) := by positivity
        linarith
      nlinarith

lemma maj3TreeS_le_geom {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    ∀ L, maj3TreeS δ L ≤ ((3 / 2) * (1 - 2 * δ)) ^ L * (1 - 2 * δ) := by
  intro L
  have hρ_pos : 0 < 1 - 2 * δ := by linarith
  induction L with
  | zero => simp [maj3TreeS]
  | succ L ih =>
    have ⟨hpos, _⟩ := maj3TreeS_bounds hδ0 hδ1 L
    simp only [maj3TreeS, pow_succ]
    have hcube : 0 ≤ (1 / 2 : ℝ) * (maj3TreeS δ L) ^ 3 := by positivity
    have h1 : (1 - 2 * δ) * ((3 / 2) * maj3TreeS δ L - (1 / 2) * (maj3TreeS δ L) ^ 3) ≤
        ((3 / 2) * (1 - 2 * δ)) * maj3TreeS δ L := by nlinarith
    have h2 : ((3 / 2) * (1 - 2 * δ)) * maj3TreeS δ L ≤
        ((3 / 2) * (1 - 2 * δ)) * (((3 / 2) * (1 - 2 * δ)) ^ L * (1 - 2 * δ)) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    linarith

lemma maj3TreeAmp_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    ∀ L k, 0 ≤ maj3TreeAmp δ L k := by
  intro L
  have hρ_pos : 0 < 1 - 2 * δ := by linarith
  induction L with
  | zero =>
    intro k; simp only [maj3TreeAmp]; split_ifs <;> linarith
  | succ L ih =>
    intro k
    have ⟨_, hSle⟩ := maj3TreeS_bounds hδ0 hδ1 L
    have hS1 : maj3TreeS δ L ≤ 1 := hSle.trans (by linarith)
    have h1S : 0 ≤ 1 - (maj3TreeS δ L) ^ 2 := by nlinarith [(maj3TreeS_bounds hδ0 hδ1 L).1]
    simp only [maj3TreeAmp]
    have hc : 0 ≤ conv3 (3 ^ L) (maj3TreeAmp δ L) k := by
      unfold conv3
      apply Finset.sum_nonneg; intro i _
      apply Finset.sum_nonneg; intro j _
      split_ifs
      · exact mul_nonneg (mul_nonneg (ih i) (ih j)) (ih _)
      · exact le_rfl
    exact mul_nonneg hρ_pos.le (add_nonneg (mul_nonneg (by positivity) (ih k)) hc)

lemma maj3TreeAmp_support {δ : ℝ} :
    ∀ L k, 3 ^ L < k → maj3TreeAmp δ L k = 0 := by
  intro L
  induction L with
  | zero =>
    intro k hk; simp only [maj3TreeAmp]
    have : k ≠ 1 := by omega
    simp [this]
  | succ L ih =>
    intro k hk
    simp only [maj3TreeAmp]
    have hk1 : 3 ^ L < k := by
      have : 3 ^ L ≤ 3 ^ (L + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ L)
      omega
    have hconv : conv3 (3 ^ L) (maj3TreeAmp δ L) k = 0 := by
      unfold conv3
      apply Finset.sum_eq_zero; intro i hi
      apply Finset.sum_eq_zero; intro j hj
      rw [Finset.mem_range] at hi hj
      have hpow : 3 ^ (L + 1) = 3 * 3 ^ L := by ring
      have hnot : ¬ (i + j ≤ k ∧ k - i - j ≤ 3 ^ L) := by omega
      exact if_neg hnot
    rw [ih k hk1, hconv]; ring

/-- Convolution sum identity: summing `conv3 N p k * f k` over `k ≤ 3N` equals the triple sum. -/
lemma sum_conv3_eq' {N : ℕ} (p : ℕ → ℝ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (3 * N + 1), conv3 N p k * f k =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        p i * p j * p m * f (i + j + m) := by
  unfold conv3
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j hj
  rw [Finset.mem_range] at hi hj
  have h1 : ∀ k ∈ Finset.range (3 * N + 1),
      (if i + j ≤ k ∧ k - i - j ≤ N then p i * p j * p (k - i - j) else 0) * f k =
      ∑ m ∈ Finset.range (N + 1), if k = i + j + m then p i * p j * p m * f (i + j + m) else 0 := by
    intro k _
    by_cases h : i + j ≤ k ∧ k - i - j ≤ N
    · rw [if_pos h]
      rw [Finset.sum_eq_single (k - i - j)]
      · have hk : k = i + j + (k - i - j) := by omega
        rw [if_pos hk, ← hk]
      · intro m _ hne; rw [if_neg]; omega
      · intro hmem; exfalso; apply hmem; rw [Finset.mem_range]; omega
    · rw [if_neg h, zero_mul]
      symm; apply Finset.sum_eq_zero; intro m hm
      rw [Finset.mem_range] at hm
      rw [if_neg]; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m hm
  rw [Finset.mem_range] at hm
  rw [Finset.sum_eq_single (i + j + m)]
  · simp
  · intro k _ hne; simp [hne]
  · intro hmem; exfalso; apply hmem; rw [Finset.mem_range]; omega

lemma maj3TreeAmp_sum_eq_S {δ : ℝ} :
    ∀ L, ∑ k ∈ Finset.range (3 ^ L + 1), maj3TreeAmp δ L k = maj3TreeS δ L := by
  intro L
  induction L with
  | zero =>
    simp [maj3TreeAmp, maj3TreeS, Finset.sum_range_succ]
  | succ L ih =>
    have hpow : 3 ^ (L + 1) = 3 * 3 ^ L := by ring
    rw [hpow]
    have hstep : ∑ k ∈ Finset.range (3 * 3 ^ L + 1), maj3TreeAmp δ (L + 1) k =
        (1 - 2 * δ) * ((3 / 2) * (1 - (maj3TreeS δ L) ^ 2) *
          (∑ k ∈ Finset.range (3 * 3 ^ L + 1), maj3TreeAmp δ L k) +
          ∑ k ∈ Finset.range (3 * 3 ^ L + 1), conv3 (3 ^ L) (maj3TreeAmp δ L) k * 1) := by
      simp only [maj3TreeAmp, mul_one, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hstep]
    have htrunc : ∑ k ∈ Finset.range (3 * 3 ^ L + 1), maj3TreeAmp δ L k =
        ∑ k ∈ Finset.range (3 ^ L + 1), maj3TreeAmp δ L k := by
      symm; apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k _ hk
      rw [Finset.mem_range] at hk
      exact maj3TreeAmp_support L k (by omega)
    rw [htrunc, ih, sum_conv3_eq']
    have hcube : ∑ i ∈ Finset.range (3 ^ L + 1), ∑ j ∈ Finset.range (3 ^ L + 1),
        ∑ m ∈ Finset.range (3 ^ L + 1),
          maj3TreeAmp δ L i * maj3TreeAmp δ L j * maj3TreeAmp δ L m * 1 =
        (maj3TreeS δ L) ^ 3 := by
      have h1 : ∀ i j, ∑ m ∈ Finset.range (3 ^ L + 1),
          maj3TreeAmp δ L i * maj3TreeAmp δ L j * maj3TreeAmp δ L m * 1 =
          maj3TreeAmp δ L i * maj3TreeAmp δ L j * maj3TreeS δ L := fun i j => by
        simp_rw [mul_one, ← Finset.mul_sum, ih]
      simp_rw [h1]
      have h2 : ∀ i, ∑ j ∈ Finset.range (3 ^ L + 1),
          maj3TreeAmp δ L i * maj3TreeAmp δ L j * maj3TreeS δ L =
          maj3TreeAmp δ L i * maj3TreeS δ L * maj3TreeS δ L := fun i => by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ih]
      simp_rw [h2, ← Finset.sum_mul, ih]; ring
    rw [hcube]
    simp only [maj3TreeS]; ring

lemma maj3TreeQTilde_eq_mul_Q (δ : ℝ) (L : ℕ) :
    maj3TreeQTilde δ L = (1 - 2 * δ) * maj3TreeQ δ L := by
  unfold maj3TreeQTilde maj3TreeQ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  cases L with
  | zero => simp only [maj3TreeAmp, maj3TreeRootAmp]; split_ifs <;> ring
  | succ L => simp only [maj3TreeAmp, maj3TreeRootAmp]; ring

lemma maj3TreeQTilde_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (L : ℕ) :
    0 ≤ maj3TreeQTilde δ L :=
  Finset.sum_nonneg (fun k _ => mul_nonneg (maj3TreeAmp_nonneg hδ0 hδ1 L k) (Real.sqrt_nonneg _))

lemma sqrt_add_three_le (i j m : ℕ) :
    Real.sqrt ((i + j + m : ℕ) : ℝ) ≤ Real.sqrt i + Real.sqrt j + Real.sqrt m := by
  have hi : 0 ≤ Real.sqrt i := Real.sqrt_nonneg _
  have hj : 0 ≤ Real.sqrt j := Real.sqrt_nonneg _
  have hm : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have hsum : 0 ≤ Real.sqrt i + Real.sqrt j + Real.sqrt m := by linarith
  rw [← Real.sqrt_sq hsum]
  apply Real.sqrt_le_sqrt
  have h1 : (Real.sqrt i) ^ 2 = i := Real.sq_sqrt (Nat.cast_nonneg i)
  have h2 : (Real.sqrt j) ^ 2 = j := Real.sq_sqrt (Nat.cast_nonneg j)
  have h3 : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
  push_cast
  nlinarith

lemma maj3TreeQTilde_step {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (L : ℕ) :
    maj3TreeQTilde δ (L + 1) ≤
      (3 / 2) * (1 - 2 * δ) * (1 + (maj3TreeS δ L) ^ 2) * maj3TreeQTilde δ L := by
  have hρ_pos : 0 < 1 - 2 * δ := by linarith
  have hpow : 3 ^ (L + 1) = 3 * 3 ^ L := by ring
  unfold maj3TreeQTilde
  rw [hpow]
  have hdecomp : ∑ k ∈ Finset.range (3 * 3 ^ L + 1), maj3TreeAmp δ (L + 1) k * Real.sqrt k =
      (1 - 2 * δ) * ((3 / 2) * (1 - (maj3TreeS δ L) ^ 2) *
        (∑ k ∈ Finset.range (3 * 3 ^ L + 1), maj3TreeAmp δ L k * Real.sqrt k) +
        ∑ k ∈ Finset.range (3 * 3 ^ L + 1), conv3 (3 ^ L) (maj3TreeAmp δ L) k * Real.sqrt k) := by
    simp only [maj3TreeAmp, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hdecomp]
  have htrunc : ∑ k ∈ Finset.range (3 * 3 ^ L + 1), maj3TreeAmp δ L k * Real.sqrt k =
      maj3TreeQTilde δ L := by
    unfold maj3TreeQTilde; symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk; rw [Finset.mem_range] at hk
    rw [maj3TreeAmp_support L k (by omega), zero_mul]
  rw [htrunc, sum_conv3_eq']
  have hconv_le : ∑ i ∈ Finset.range (3 ^ L + 1), ∑ j ∈ Finset.range (3 ^ L + 1),
      ∑ m ∈ Finset.range (3 ^ L + 1),
        maj3TreeAmp δ L i * maj3TreeAmp δ L j * maj3TreeAmp δ L m * Real.sqrt ((i + j + m : ℕ) : ℝ) ≤
      3 * (maj3TreeS δ L) ^ 2 * maj3TreeQTilde δ L := by
    calc
      _ ≤ ∑ i ∈ Finset.range (3 ^ L + 1), ∑ j ∈ Finset.range (3 ^ L + 1),
          ∑ m ∈ Finset.range (3 ^ L + 1),
            maj3TreeAmp δ L i * maj3TreeAmp δ L j * maj3TreeAmp δ L m *
              (Real.sqrt i + Real.sqrt j + Real.sqrt m) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        apply Finset.sum_le_sum; intro m _
        exact mul_le_mul_of_nonneg_left (sqrt_add_three_le i j m)
          (mul_nonneg (mul_nonneg (maj3TreeAmp_nonneg hδ0 hδ1 L i) (maj3TreeAmp_nonneg hδ0 hδ1 L j))
            (maj3TreeAmp_nonneg hδ0 hδ1 L m))
      _ = 3 * (maj3TreeS δ L) ^ 2 * maj3TreeQTilde δ L := by
        have hS := maj3TreeAmp_sum_eq_S (δ := δ) L
        have hQ : ∑ k ∈ Finset.range (3 ^ L + 1), maj3TreeAmp δ L k * Real.sqrt k =
            maj3TreeQTilde δ L := rfl
        have hsplit : ∀ i j m,
            maj3TreeAmp δ L i * maj3TreeAmp δ L j * maj3TreeAmp δ L m *
              (Real.sqrt i + Real.sqrt j + Real.sqrt m) =
            (maj3TreeAmp δ L i * Real.sqrt i) * maj3TreeAmp δ L j * maj3TreeAmp δ L m +
            maj3TreeAmp δ L i * (maj3TreeAmp δ L j * Real.sqrt j) * maj3TreeAmp δ L m +
            maj3TreeAmp δ L i * maj3TreeAmp δ L j * (maj3TreeAmp δ L m * Real.sqrt m) := by
          intro i j m; ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        have t1 : ∑ i ∈ Finset.range (3 ^ L + 1), ∑ j ∈ Finset.range (3 ^ L + 1),
            ∑ m ∈ Finset.range (3 ^ L + 1),
              (maj3TreeAmp δ L i * Real.sqrt i) * maj3TreeAmp δ L j * maj3TreeAmp δ L m =
            maj3TreeQTilde δ L * maj3TreeS δ L * maj3TreeS δ L := by
          have ha : ∀ i j, ∑ m ∈ Finset.range (3 ^ L + 1),
              (maj3TreeAmp δ L i * Real.sqrt i) * maj3TreeAmp δ L j * maj3TreeAmp δ L m =
              (maj3TreeAmp δ L i * Real.sqrt i) * maj3TreeAmp δ L j * maj3TreeS δ L := fun i j => by
            rw [← Finset.mul_sum, hS]
          simp_rw [ha]
          have hb : ∀ i, ∑ j ∈ Finset.range (3 ^ L + 1),
              (maj3TreeAmp δ L i * Real.sqrt i) * maj3TreeAmp δ L j * maj3TreeS δ L =
              (maj3TreeAmp δ L i * Real.sqrt i) * maj3TreeS δ L * maj3TreeS δ L := fun i => by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hS]
          simp_rw [hb, ← Finset.sum_mul, hQ]
        have t2 : ∑ i ∈ Finset.range (3 ^ L + 1), ∑ j ∈ Finset.range (3 ^ L + 1),
            ∑ m ∈ Finset.range (3 ^ L + 1),
              maj3TreeAmp δ L i * (maj3TreeAmp δ L j * Real.sqrt j) * maj3TreeAmp δ L m =
            maj3TreeS δ L * maj3TreeQTilde δ L * maj3TreeS δ L := by
          have ha : ∀ i j, ∑ m ∈ Finset.range (3 ^ L + 1),
              maj3TreeAmp δ L i * (maj3TreeAmp δ L j * Real.sqrt j) * maj3TreeAmp δ L m =
              maj3TreeAmp δ L i * (maj3TreeAmp δ L j * Real.sqrt j) * maj3TreeS δ L := fun i j => by
            rw [← Finset.mul_sum, hS]
          simp_rw [ha]
          have hb : ∀ i, ∑ j ∈ Finset.range (3 ^ L + 1),
              maj3TreeAmp δ L i * (maj3TreeAmp δ L j * Real.sqrt j) * maj3TreeS δ L =
              maj3TreeAmp δ L i * maj3TreeQTilde δ L * maj3TreeS δ L := fun i => by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hQ]
          simp_rw [hb, ← Finset.sum_mul, hS]
        have t3 : ∑ i ∈ Finset.range (3 ^ L + 1), ∑ j ∈ Finset.range (3 ^ L + 1),
            ∑ m ∈ Finset.range (3 ^ L + 1),
              maj3TreeAmp δ L i * maj3TreeAmp δ L j * (maj3TreeAmp δ L m * Real.sqrt m) =
            maj3TreeS δ L * maj3TreeS δ L * maj3TreeQTilde δ L := by
          have ha : ∀ i j, ∑ m ∈ Finset.range (3 ^ L + 1),
              maj3TreeAmp δ L i * maj3TreeAmp δ L j * (maj3TreeAmp δ L m * Real.sqrt m) =
              maj3TreeAmp δ L i * maj3TreeAmp δ L j * maj3TreeQTilde δ L := fun i j => by
            rw [← Finset.mul_sum, hQ]
          simp_rw [ha]
          have hb : ∀ i, ∑ j ∈ Finset.range (3 ^ L + 1),
              maj3TreeAmp δ L i * maj3TreeAmp δ L j * maj3TreeQTilde δ L =
              maj3TreeAmp δ L i * maj3TreeS δ L * maj3TreeQTilde δ L := fun i => by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hS]
          simp_rw [hb, ← Finset.sum_mul, hS]
        rw [t1, t2, t3]; ring
  have hfold : ∑ k ∈ Finset.range (3 ^ L + 1), maj3TreeAmp δ L k * Real.sqrt k = maj3TreeQTilde δ L := rfl
  rw [hfold]
  have hcomb : (1 - 2 * δ) * ((3 / 2) * (1 - (maj3TreeS δ L) ^ 2) * maj3TreeQTilde δ L +
      3 * (maj3TreeS δ L) ^ 2 * maj3TreeQTilde δ L) =
      (3 / 2) * (1 - 2 * δ) * (1 + (maj3TreeS δ L) ^ 2) * maj3TreeQTilde δ L := by ring
  nlinarith

/-- **Theorem 9 (Part 1: Exponential convergence of `L`-layer `MAJ_3` trees for `δ > 1/6`).**
For every `δ ∈ (1/6, 1/2)`, there exists `C > 0` such that
`Q_L(δ)^2 ≤ C * ((3/2)(1 - 2δ))^{2L}` for all `L`, and hence `Q_L(δ)^2 → 0` as `L → ∞`. -/
theorem maj3TreeQ_sq_exp_decay {δ : ℝ} (hδ_gt : 1 / 6 < δ) (hδ_lt : δ < 1 / 2) :
    ∃ C > 0, ∀ L : ℕ, (maj3TreeQ δ L) ^ 2 ≤ C * ((3 / 2) * (1 - 2 * δ)) ^ (2 * L) := by
  have hδ0 : 0 ≤ δ := by linarith
  have hρ_pos : 0 < 1 - 2 * δ := by linarith
  let r := (3 / 2 : ℝ) * (1 - 2 * δ)
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  -- Inductively bound `Q̃_L ≤ r^L * (1 - 2δ) * exp(∑_{t<L} S_t^2)`
  have hprod : ∀ L : ℕ, maj3TreeQTilde δ L ≤
      r ^ L * (1 - 2 * δ) * Real.exp (∑ t ∈ Finset.range L, (maj3TreeS δ t) ^ 2) := by
    intro L
    induction L with
    | zero =>
      simp [maj3TreeQTilde, maj3TreeAmp, Finset.sum_range_succ]
    | succ L ih =>
      have hstep := maj3TreeQTilde_step hδ0 hδ_lt L
      have hexp1 : 1 + (maj3TreeS δ L) ^ 2 ≤ Real.exp ((maj3TreeS δ L) ^ 2) := by
        linarith [Real.add_one_le_exp ((maj3TreeS δ L) ^ 2)]
      calc
        maj3TreeQTilde δ (L + 1)
            ≤ r * (1 + (maj3TreeS δ L) ^ 2) * maj3TreeQTilde δ L := hstep
        _ ≤ r * Real.exp ((maj3TreeS δ L) ^ 2) *
              (r ^ L * (1 - 2 * δ) * Real.exp (∑ t ∈ Finset.range L, (maj3TreeS δ t) ^ 2)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hexp1 hr_pos.le
          · exact ih
          · exact maj3TreeQTilde_nonneg hδ0 hδ_lt L
          · positivity
        _ = r ^ (L + 1) * (1 - 2 * δ) *
              Real.exp (∑ t ∈ Finset.range (L + 1), (maj3TreeS δ t) ^ 2) := by
          rw [Finset.sum_range_succ, Real.exp_add, pow_succ]; ring
  have hsum_bound : ∀ L : ℕ,
      ∑ t ∈ Finset.range L, (maj3TreeS δ t) ^ 2 ≤ (1 - 2 * δ) ^ 2 / (1 - r ^ 2) := by
    intro L
    have hgeom : ∑ t ∈ Finset.range L, (r ^ 2) ^ t ≤ 1 / (1 - r ^ 2) := by
      have hr2_lt1 : r ^ 2 < 1 := by nlinarith
      rw [geom_sum_eq (ne_of_lt hr2_lt1)]
      have h1 : ((r ^ 2) ^ L - 1) / (r ^ 2 - 1) = (1 - (r ^ 2) ^ L) / (1 - r ^ 2) := by
        field_simp [h1mr2.ne', (show r ^ 2 - 1 ≠ 0 by linarith)]; ring
      rw [h1, div_le_div_iff_of_pos_right h1mr2]
      have : 0 ≤ (r ^ 2) ^ L := by positivity
      linarith
    calc
      ∑ t ∈ Finset.range L, (maj3TreeS δ t) ^ 2
          ≤ ∑ t ∈ Finset.range L, (r ^ t * (1 - 2 * δ)) ^ 2 := by
        apply Finset.sum_le_sum; intro t _
        have hSt := maj3TreeS_le_geom hδ0 hδ_lt t
        have hSpos := (maj3TreeS_bounds hδ0 hδ_lt t).1
        exact sq_le_sq' (by linarith) hSt
      _ = (1 - 2 * δ) ^ 2 * ∑ t ∈ Finset.range L, (r ^ 2) ^ t := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
      _ ≤ (1 - 2 * δ) ^ 2 * (1 / (1 - r ^ 2)) :=
        mul_le_mul_of_nonneg_left hgeom (sq_nonneg _)
      _ = (1 - 2 * δ) ^ 2 / (1 - r ^ 2) := by ring
  let M := Real.exp ((1 - 2 * δ) ^ 2 / (1 - r ^ 2))
  refine ⟨M ^ 2, by positivity, fun L => ?_⟩
  have hQ_nn : 0 ≤ maj3TreeQ δ L := by
    have h1 := maj3TreeQTilde_nonneg hδ0 hδ_lt L
    rw [maj3TreeQTilde_eq_mul_Q] at h1
    exact nonneg_of_mul_nonneg_right h1 hρ_pos
  have hQ_le : maj3TreeQ δ L ≤ M * r ^ L := by
    have h1 := hprod L
    rw [maj3TreeQTilde_eq_mul_Q] at h1
    have h2 : Real.exp (∑ t ∈ Finset.range L, (maj3TreeS δ t) ^ 2) ≤ M :=
      Real.exp_le_exp.mpr (hsum_bound L)
    have h3 : (1 - 2 * δ) * maj3TreeQ δ L ≤ (1 - 2 * δ) * (M * r ^ L) := by
      calc (1 - 2 * δ) * maj3TreeQ δ L
          ≤ r ^ L * (1 - 2 * δ) * Real.exp (∑ t ∈ Finset.range L, (maj3TreeS δ t) ^ 2) := h1
        _ ≤ r ^ L * (1 - 2 * δ) * M := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (1 - 2 * δ) * (M * r ^ L) := by ring
    exact le_of_mul_le_mul_left h3 hρ_pos
  calc
    (maj3TreeQ δ L) ^ 2 ≤ (M * r ^ L) ^ 2 := sq_le_sq' (by linarith) hQ_le
    _ = M ^ 2 * r ^ (2 * L) := by rw [mul_pow, ← pow_mul, mul_comm L 2]

/-- Corollary of `maj3TreeQ_sq_exp_decay`: `Q_L(δ)^2 → 0` as `L → ∞` for every `δ ∈ (1/6, 1/2)`. -/
theorem maj3TreeQ_sq_tendsto_zero {δ : ℝ} (hδ_gt : 1 / 6 < δ) (hδ_lt : δ < 1 / 2) :
    Filter.Tendsto (fun L => (maj3TreeQ δ L) ^ 2) Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hbound⟩ := maj3TreeQ_sq_exp_decay hδ_gt hδ_lt
  have hbase_nn : 0 ≤ ((3 / 2) * (1 - 2 * δ)) ^ 2 := sq_nonneg _
  have hbase_lt1 : ((3 / 2) * (1 - 2 * δ)) ^ 2 < 1 := by
    have h1 : 0 < (3 / 2 : ℝ) * (1 - 2 * δ) := by linarith
    have h2 : (3 / 2 : ℝ) * (1 - 2 * δ) < 1 := by linarith
    nlinarith
  have htend : Filter.Tendsto (fun L => C * (((3 / 2) * (1 - 2 * δ)) ^ 2) ^ L)
      Filter.atTop (nhds (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt1).const_mul C
  rw [mul_zero] at htend
  refine squeeze_zero (fun L => sq_nonneg _) (fun L => ?_) htend
  simpa [pow_mul] using hbound L

/-! ## Part (2): One-Layer `MAJ_3` Barrier -/

private lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    ∑ u : Fin 3 → Bool, f u =
      f (fun i => match i with | 0 => false | 1 => false | 2 => false) +
      f (fun i => match i with | 0 => false | 1 => false | 2 => true) +
      f (fun i => match i with | 0 => false | 1 => true | 2 => false) +
      f (fun i => match i with | 0 => false | 1 => true | 2 => true) +
      f (fun i => match i with | 0 => true | 1 => false | 2 => false) +
      f (fun i => match i with | 0 => true | 1 => false | 2 => true) +
      f (fun i => match i with | 0 => true | 1 => true | 2 => false) +
      f (fun i => match i with | 0 => true | 1 => true | 2 => true) := by
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun u => (u 0, u 1, u 2)
      invFun := fun t i => match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
      left_inv := fun u => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_symm_mk]
  ring

/-- Exact Walsh representation of the `3`-fresh `MAJ_3` channel `T_{MAJ_3, 0, δ}^{(3-fresh)}`. -/
lemma maj3_three_fresh_prob {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (u : Fin 3 → Bool) :
    (effectiveGateChannel maj3Fn Finset.univ 0 δ le_rfl (by norm_num) hδ0 hδ1 u).pmf true =
      1 / 2 + (1 / 4) * (1 - 2 * δ) *
        ((if u 0 then (1 : ℝ) else -1) + (if u 1 then 1 else -1) + (if u 2 then 1 else -1)) -
      (1 / 4) * (1 - 2 * δ) ^ 3 *
        ((if u 0 then (1 : ℝ) else -1) * (if u 1 then 1 else -1) * (if u 2 then 1 else -1)) := by
  unfold effectiveGateChannel ProbDist.bernoulli
  dsimp only
  simp only [Finset.mem_univ, ↓reduceIte, sub_zero]
  rw [sum_fin3_bool]
  simp only [Fin.prod_univ_three, maj3Fn]
  rcases Bool.eq_false_or_eq_true (u 0) with h0 | h0 <;>
  rcases Bool.eq_false_or_eq_true (u 1) with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (u 2) with h2 | h2 <;>
  simp [h0, h1, h2] <;> ring

/-- Uniform distribution on `{0,1}^K`. -/
noncomputable def uniformCubeDist (K : ℕ) : ProbDist (Fin K → Bool) where
  pmf := fun _ => (1 : ℝ) / (2 ^ K : ℝ)
  nonneg := fun _ => by positivity
  sum_one := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (0 : ℝ) < (2 ^ K : ℝ) := by positivity
    exact mul_one_div_cancel hpos.ne'

set_option maxHeartbeats 400000 in
/-- **Theorem 9 (Part 2: One-layer `MAJ_3` KL-SDPI barrier).**
For `T = T_{MAJ_3, 0, δ}^{(3-fresh)}` with `δ ∈ (0, 1/2)`, any universal subset-MI inequality
`I(X; T(U)) ≤ ∑_A α_A I(X; U_A)` with `α_A ≥ 0` forces
`∑_A |A| α_A ≥ (9/4)(1 - 2δ)^2 + (3/4)(1 - 2δ)^6`. -/
theorem one_layer_maj3_barrier {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (α : Finset (Fin 3) → ℝ) (hα : ∀ A, 0 ≤ α A)
    (hmi : ∀ (X : Type) [Fintype X] (P : ProbDist (X × (Fin 3 → Bool))),
      miNats (jointWithChannel P (effectiveGateChannel maj3Fn Finset.univ 0 δ le_rfl (by norm_num) hδ0.le (by linarith))) ≤
        ∑ A : Finset (Fin 3), α A *
          miNats (ProbDist.map (fun xu => (xu.1, restrictTuple A xu.2)) P)) :
    (9 / 4 : ℝ) * (1 - 2 * δ) ^ 2 + (3 / 4) * (1 - 2 * δ) ^ 6 ≤
      ∑ A : Finset (Fin 3), (A.card : ℝ) * α A := by
  let T := effectiveGateChannel maj3Fn Finset.univ 0 δ le_rfl (by norm_num) hδ0.le (by linarith)
  have hloc := local_fisher_of_global_mi T Finset.univ α hmi
  let q := uniformCubeDist 3
  let ρ := 1 - 2 * δ
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  let s : Fin 3 → (Fin 3 → Bool) → ℝ := fun j u => if u j then 1 else -1
  let s123 : (Fin 3 → Bool) → ℝ := fun u => s 0 u * s 1 u * s 2 u
  -- Marginals `λ_j = ∑_{A ∋ j} α A` and `λ_123 = α univ`.
  let lam : Fin 3 → ℝ := fun j => ∑ A : Finset (Fin 3), if j ∈ A then α A else 0
  let lam123 : ℝ := α Finset.univ
  -- Helper: compute `fisherQuad (applyChannel T q).pmf (pushVec T v)` for any `v` with `∑ v = 0`.
  have hTq_half : (applyChannel T q).pmf true = 1 / 2 ∧ (applyChannel T q).pmf false = 1 / 2 := by
    have ht : (applyChannel T q).pmf true = 1 / 2 := by
      simp only [applyChannel, q, uniformCubeDist]
      rw [sum_fin3_bool]
      simp only [T, maj3_three_fresh_prob hδ0.le (by linarith)]
      norm_num; ring
    have hf : (applyChannel T q).pmf false = 1 / 2 := by
      have h1 := (applyChannel T q).sum_one
      rw [Fintype.sum_bool] at h1; linarith
    exact ⟨ht, hf⟩
  have hLHS : ∀ v : (Fin 3 → Bool) → ℝ, ∑ u, v u = 0 →
      fisherQuad (applyChannel T q).pmf (pushVec T v) = 4 * (pushVec T v true) ^ 2 := by
    intro v hv
    have hp_f : ∀ u, (T u).pmf false = 1 - (T u).pmf true := fun u => by
      have := (T u).sum_one; rw [Fintype.sum_bool] at this; linarith
    have hvf : pushVec T v false = -pushVec T v true := by
      simp only [pushVec, hp_f]
      have : ∑ u, v u * (1 - (T u).pmf true) = (∑ u, v u) - ∑ u, v u * (T u).pmf true := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro u _; ring
      rw [this, hv, zero_sub]
    unfold fisherQuad; rw [Fintype.sum_bool, hTq_half.1, hTq_half.2, hvf]
    norm_num; ring
  -- Helper: for `v = ∑_j c_j s_j + c_3 s123` (times `1/8`), compute `pushVec T v true` and `RHS`.
  have hEval : ∀ (c0 c1 c2 c3 : ℝ),
      4 * ((ρ / 4) * (c0 + c1 + c2) - (ρ ^ 3 / 4) * c3) ^ 2 ≤
        lam 0 * c0 ^ 2 + lam 1 * c1 ^ 2 + lam 2 * c2 ^ 2 + lam123 * c3 ^ 2 := by
    intro c0 c1 c2 c3
    let v : (Fin 3 → Bool) → ℝ := fun u =>
      (1 / 8 : ℝ) * (c0 * s 0 u + c1 * s 1 u + c2 * s 2 u + c3 * s123 u)
    have hv_sum : ∑ u, v u = 0 := by
      rw [sum_fin3_bool]; simp [v, s, s123]; ring
    have hv_supp : ∀ u, q.pmf u = 0 → v u = 0 := fun u hu => by
      simp [q, uniformCubeDist] at hu
    have hloc_v := hloc q v hv_sum hv_supp
    rw [hLHS v hv_sum] at hloc_v
    have hpush : pushVec T v true = (ρ / 4) * (c0 + c1 + c2) - (ρ ^ 3 / 4) * c3 := by
      simp only [pushVec]
      rw [sum_fin3_bool]
      simp only [v, s, s123, T, maj3_three_fresh_prob]
      norm_num [ρ]; ring
    rw [hpush] at hloc_v
    -- Compute `fisherQuad` for each `A : Finset (Fin 3)`.
    have hfq : ∀ A : Finset (Fin 3),
        fisherQuad (ProbDist.map (restrictTuple A) q).pmf (margVec A v) =
          (if (0 : Fin 3) ∈ A then c0 ^ 2 else 0) +
          (if (1 : Fin 3) ∈ A then c1 ^ 2 else 0) +
          (if (2 : Fin 3) ∈ A then c2 ^ 2 else 0) +
          (if A = Finset.univ then c3 ^ 2 else 0) := by
      intro A
      -- Enumerate the 8 subsets `A ⊆ Fin 3` via indicator booleans `(0 ∈ A, 1 ∈ A, 2 ∈ A)`.
      -- Using `fisherQuad` directly on `A → Bool`, each fiber has size `2^(3 - |A|)` and mass `2^(-|A|)`.
      have hcard : ∀ y : A → Bool,
          (ProbDist.map (restrictTuple A) q).pmf y = (1 / 2 ^ A.card : ℝ) := by
        intro y
        simp only [ProbDist.map, q, uniformCubeDist]
        have hfib : (Finset.univ.filter (fun u : Fin 3 → Bool => restrictTuple A u = y)).card =
            2 ^ (3 - A.card) := by
          -- Count directly by `Finset.card_filter` / `decide` or bijection with `Aᶜ → Bool`.
          let e : { u : Fin 3 → Bool // restrictTuple A u = y } ≃ ({ i : Fin 3 // i ∉ A } → Bool) :=
            { toFun := fun u i => u.1 i.1
              invFun := fun f => ⟨fun i => if hi : i ∈ A then y ⟨i, hi⟩ else f ⟨i, hi⟩,
                by ext ⟨i, hi⟩; simp [restrictTuple, hi]⟩
              left_inv := fun ⟨u, hu⟩ => by
                ext i; by_cases hi : i ∈ A
                · simp only [hi, ↓reduceDIte]; exact (congrFun hu ⟨i, hi⟩).symm
                · simp [hi]
              right_inv := fun f => by ext ⟨i, hi⟩; simp [hi] }
          have hc1 : (Finset.univ.filter (fun u : Fin 3 → Bool => restrictTuple A u = y)).card =
              Fintype.card { u : Fin 3 → Bool // restrictTuple A u = y } := by
            rw [Fintype.card_subtype]
          rw [hc1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hfib]
        have hle : A.card ≤ 3 := by simpa using Finset.card_le_univ A
        have hpow : (2 : ℝ) ^ (3 - A.card) * (2 : ℝ) ^ A.card = (2 : ℝ) ^ 3 := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have h2a : (2 : ℝ) ^ A.card ≠ 0 := by positivity
        push_cast; field_simp [h2a]; linarith
      unfold fisherQuad
      have hpos : (0 : ℝ) < 1 / 2 ^ A.card := by positivity
      simp only [hcard, hpos, ↓reduceIte]
      -- Now `∑ y, (margVec A v y)^2 / (1 / 2^|A|) = 2^|A| * ∑ y, (margVec A v y)^2`.
      -- Even simpler: compute `margVec A v y` explicitly as `2^(-|A|) * (sum of active terms)`!
      have hmarg : ∀ y : A → Bool,
          margVec A v y = (1 / 2 ^ A.card : ℝ) *
            ((if h0 : (0 : Fin 3) ∈ A then c0 * (if y ⟨0, h0⟩ then 1 else -1) else 0) +
             (if h1 : (1 : Fin 3) ∈ A then c1 * (if y ⟨1, h1⟩ then 1 else -1) else 0) +
             (if h2 : (2 : Fin 3) ∈ A then c2 * (if y ⟨2, h2⟩ then 1 else -1) else 0) +
             (if h012 : (0 : Fin 3) ∈ A ∧ (1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A then
                c3 * (if y ⟨0, h012.1⟩ then 1 else -1) *
                     (if y ⟨1, h012.2.1⟩ then 1 else -1) *
                     (if y ⟨2, h012.2.2⟩ then 1 else -1)
              else 0)) := by
        intro y
        -- Check all 8 subsets by `by_cases` on `0 ∈ A`, `1 ∈ A`, `2 ∈ A`!
        have hA_card : A.card =
            (if (0 : Fin 3) ∈ A then 1 else 0) +
            (if (1 : Fin 3) ∈ A then 1 else 0) +
            (if (2 : Fin 3) ∈ A then 1 else 0) := by
          have : A.card = ∑ i : Fin 3, if i ∈ A then 1 else 0 := by
            rw [← Finset.card_filter]; congr 1; ext i; simp
          rw [this, Fin.sum_univ_three]
        simp only [margVec]
        rw [sum_fin3_bool]
        have hrest : ∀ u : Fin 3 → Bool,
            restrictTuple A u = y ↔
              (∀ h0 : (0 : Fin 3) ∈ A, u 0 = y ⟨0, h0⟩) ∧
              (∀ h1 : (1 : Fin 3) ∈ A, u 1 = y ⟨1, h1⟩) ∧
              (∀ h2 : (2 : Fin 3) ∈ A, u 2 = y ⟨2, h2⟩) := by
          intro u; constructor
          · intro h; refine ⟨fun h0 => congrFun h ⟨0, h0⟩, fun h1 => congrFun h ⟨1, h1⟩,
              fun h2 => congrFun h ⟨2, h2⟩⟩
          · intro ⟨h0, h1, h2⟩; ext ⟨i, hi⟩; fin_cases i
            · exact h0 hi
            · exact h1 hi
            · exact h2 hi
        simp_rw [hrest, hA_card]
        by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;> by_cases h2 : (2 : Fin 3) ∈ A
        · cases hy0 : y ⟨0, h0⟩ <;> cases hy1 : y ⟨1, h1⟩ <;> cases hy2 : y ⟨2, h2⟩ <;>
            simp [h0, h1, h2, hy0, hy1, hy2, v, s, s123] <;> norm_num <;> ring
        · cases hy0 : y ⟨0, h0⟩ <;> cases hy1 : y ⟨1, h1⟩ <;>
            simp [h0, h1, h2, hy0, hy1, v, s, s123] <;> norm_num <;> ring
        · cases hy0 : y ⟨0, h0⟩ <;> cases hy2 : y ⟨2, h2⟩ <;>
            simp [h0, h1, h2, hy0, hy2, v, s, s123] <;> norm_num <;> ring
        · cases hy0 : y ⟨0, h0⟩ <;> simp [h0, h1, h2, hy0, v, s, s123] <;> norm_num <;> ring
        · cases hy1 : y ⟨1, h1⟩ <;> cases hy2 : y ⟨2, h2⟩ <;>
            simp [h0, h1, h2, hy1, hy2, v, s, s123] <;> norm_num <;> ring
        · cases hy1 : y ⟨1, h1⟩ <;> simp [h0, h1, h2, hy1, v, s, s123] <;> norm_num <;> ring
        · cases hy2 : y ⟨2, h2⟩ <;> simp [h0, h1, h2, hy2, v, s, s123] <;> norm_num <;> ring
        · simp [h0, h1, h2, v, s, s123]; norm_num; ring
      -- Now sum `(margVec A v y)^2 / (1 / 2^|A|)` over `y : A → Bool` by averaging over `u : Fin 3 → Bool`!
      -- Even simpler: `∑ y, (1/2^|A|) * g(y)^2 = (1/8) * ∑ u, g(restrictTuple A u)^2`!
      have havg : ∑ y : A → Bool, margVec A v y ^ 2 / (1 / 2 ^ A.card) =
          (1 / 8 : ℝ) * ∑ u : Fin 3 → Bool,
            ((if (0 : Fin 3) ∈ A then c0 * s 0 u else 0) +
             (if (1 : Fin 3) ∈ A then c1 * s 1 u else 0) +
             (if (2 : Fin 3) ∈ A then c2 * s 2 u else 0) +
             (if (0 : Fin 3) ∈ A ∧ (1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A then c3 * s123 u else 0)) ^ 2 := by
        let G : (A → Bool) → ℝ := fun y =>
          (if h0 : (0 : Fin 3) ∈ A then c0 * (if y ⟨0, h0⟩ then 1 else -1) else 0) +
          (if h1 : (1 : Fin 3) ∈ A then c1 * (if y ⟨1, h1⟩ then 1 else -1) else 0) +
          (if h2 : (2 : Fin 3) ∈ A then c2 * (if y ⟨2, h2⟩ then 1 else -1) else 0) +
          (if h012 : (0 : Fin 3) ∈ A ∧ (1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A then
            c3 * (if y ⟨0, h012.1⟩ then 1 else -1) *
                 (if y ⟨1, h012.2.1⟩ then 1 else -1) *
                 (if y ⟨2, h012.2.2⟩ then 1 else -1)
          else 0)
        have hLHS_G : ∑ y : A → Bool, margVec A v y ^ 2 / (1 / 2 ^ A.card) =
            ∑ y : A → Bool, (1 / 2 ^ A.card : ℝ) * G y ^ 2 := by
          apply Finset.sum_congr rfl; intro y _
          rw [hmarg y]
          have h2a : (2 : ℝ) ^ A.card ≠ 0 := by positivity
          change ((1 / (2 : ℝ) ^ A.card) * G y) ^ 2 / (1 / (2 : ℝ) ^ A.card) = (1 / (2 : ℝ) ^ A.card) * G y ^ 2
          field_simp [h2a]
        rw [hLHS_G]
        have hfib_sum : ∑ u : Fin 3 → Bool, G (restrictTuple A u) ^ 2 =
            ∑ y : A → Bool, (2 ^ (3 - A.card) : ℝ) * G y ^ 2 := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := restrictTuple A) (fun _ _ => Finset.mem_univ _)]
          apply Finset.sum_congr rfl; intro y _
          have hcongr : ∑ u ∈ Finset.univ.filter (fun u : Fin 3 → Bool => restrictTuple A u = y),
              G (restrictTuple A u) ^ 2 =
              ∑ _u ∈ Finset.univ.filter (fun u : Fin 3 → Bool => restrictTuple A u = y), G y ^ 2 := by
            apply Finset.sum_congr rfl; intro u hu
            rw [Finset.mem_filter] at hu; rw [hu.2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          have hfib : (Finset.univ.filter (fun u : Fin 3 → Bool => restrictTuple A u = y)).card =
              2 ^ (3 - A.card) := by
            let e : { u : Fin 3 → Bool // restrictTuple A u = y } ≃ ({ i : Fin 3 // i ∉ A } → Bool) :=
              { toFun := fun u i => u.1 i.1
                invFun := fun f => ⟨fun i => if hi : i ∈ A then y ⟨i, hi⟩ else f ⟨i, hi⟩,
                  by ext ⟨i, hi⟩; simp [restrictTuple, hi]⟩
                left_inv := fun ⟨u, hu⟩ => by
                  ext i; by_cases hi : i ∈ A
                  · simp only [hi, ↓reduceDIte]; exact (congrFun hu ⟨i, hi⟩).symm
                  · simp [hi]
                right_inv := fun f => by ext ⟨i, hi⟩; simp [hi] }
            rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
          rw [hfib]; push_cast; rfl
        have hGu : ∀ u : Fin 3 → Bool, G (restrictTuple A u) =
            (if (0 : Fin 3) ∈ A then c0 * s 0 u else 0) +
            (if (1 : Fin 3) ∈ A then c1 * s 1 u else 0) +
            (if (2 : Fin 3) ∈ A then c2 * s 2 u else 0) +
            (if (0 : Fin 3) ∈ A ∧ (1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A then c3 * s123 u else 0) := by
          intro u; dsimp [G, restrictTuple, s, s123]
          by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;> by_cases h2 : (2 : Fin 3) ∈ A <;>
            simp only [h0, h1, h2, ↓reduceDIte, ↓reduceIte, and_self, and_false, false_and, add_zero, zero_add] <;>
            (rcases Bool.eq_false_or_eq_true (u 0) with hu0 | hu0 <;>
             rcases Bool.eq_false_or_eq_true (u 1) with hu1 | hu1 <;>
             rcases Bool.eq_false_or_eq_true (u 2) with hu2 | hu2 <;>
             simp [hu0, hu1, hu2] <;> ring)
        simp_rw [← hGu, hfib_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        have hle : A.card ≤ 3 := by simpa using Finset.card_le_univ A
        have hpow : (2 : ℝ) ^ (3 - A.card) * (2 : ℝ) ^ A.card = 8 := by
          rw [← pow_add, Nat.sub_add_cancel hle]; norm_num
        have h2a : (2 : ℝ) ^ A.card ≠ 0 := by positivity
        have hmul : (1 / (2 : ℝ) ^ A.card) = (1 / 8 : ℝ) * (2 : ℝ) ^ (3 - A.card) := by
          field_simp [h2a]; linarith
        rw [hmul]; ring
      rw [havg, sum_fin3_bool]
      have huniv : ((0 : Fin 3) ∈ A ∧ (1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A) ↔ A = Finset.univ := by
        constructor
        · intro ⟨h0, h1, h2⟩; ext i; fin_cases i <;> simp [h0, h1, h2]
        · intro h; subst h; simp
      by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;> by_cases h2 : (2 : Fin 3) ∈ A <;>
        simp [h0, h1, h2, huniv.mp, s, s123] <;>
        (try simp [show A ≠ Finset.univ by intro h; subst h; simp at *]) <;> ring
    have hRHS : ∑ A : Finset (Fin 3), α A *
        fisherQuad (ProbDist.map (restrictTuple A) q).pmf (margVec A v) =
        lam 0 * c0 ^ 2 + lam 1 * c1 ^ 2 + lam 2 * c2 ^ 2 + lam123 * c3 ^ 2 := by
      simp_rw [hfq]
      have h1 : ∑ A : Finset (Fin 3), α A *
          ((if (0 : Fin 3) ∈ A then c0 ^ 2 else 0) +
           (if (1 : Fin 3) ∈ A then c1 ^ 2 else 0) +
           (if (2 : Fin 3) ∈ A then c2 ^ 2 else 0) +
           (if A = Finset.univ then c3 ^ 2 else 0)) =
          (∑ A, if (0 : Fin 3) ∈ A then α A else 0) * c0 ^ 2 +
          (∑ A, if (1 : Fin 3) ∈ A then α A else 0) * c1 ^ 2 +
          (∑ A, if (2 : Fin 3) ∈ A then α A else 0) * c2 ^ 2 +
          (∑ A, if A = Finset.univ then α A else 0) * c3 ^ 2 := by
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro A _
        split_ifs <;> ring
      rw [h1]; simp [lam, lam123]
    rw [hRHS] at hloc_v
    exact hloc_v
  -- From `hEval`, deduce `lam j > 0` and `lam123 > 0`.
  have hlam0_pos : 0 < lam 0 := by
    have h := hEval 1 0 0 0; norm_num at h
    have : 0 < 4 * (ρ / 4) ^ 2 := by positivity
    linarith
  have hlam1_pos : 0 < lam 1 := by
    have h := hEval 0 1 0 0; norm_num at h
    have : 0 < 4 * (ρ / 4) ^ 2 := by positivity
    linarith
  have hlam2_pos : 0 < lam 2 := by
    have h := hEval 0 0 1 0; norm_num at h
    have : 0 < 4 * (ρ / 4) ^ 2 := by positivity
    linarith
  have hlam123_pos : 0 < lam123 := by
    have h := hEval 0 0 0 1; norm_num at h
    have : 0 < 4 * (ρ ^ 3 / 4) ^ 2 := by positivity
    linarith
  -- Plug in the optimal dual vector `(c0, c1, c2, c3) = (ρ/(4 λ_0), ρ/(4 λ_1), ρ/(4 λ_2), -ρ^3/(4 λ_123))`.
  have hopt := hEval (ρ / (4 * lam 0)) (ρ / (4 * lam 1)) (ρ / (4 * lam 2)) (-(ρ ^ 3 / (4 * lam123)))
  let S := ρ ^ 2 / (16 * lam 0) + ρ ^ 2 / (16 * lam 1) + ρ ^ 2 / (16 * lam 2) + ρ ^ 6 / (16 * lam123)
  have hS_pos : 0 < S := by dsimp [S]; positivity
  have hL_eq : 4 * ((ρ / 4) * (ρ / (4 * lam 0) + ρ / (4 * lam 1) + ρ / (4 * lam 2)) -
      (ρ ^ 3 / 4) * (-(ρ ^ 3 / (4 * lam123)))) ^ 2 = 4 * S ^ 2 := by
    dsimp [S]; field_simp [hlam0_pos.ne', hlam1_pos.ne', hlam2_pos.ne', hlam123_pos.ne']; ring
  have hR_eq : lam 0 * (ρ / (4 * lam 0)) ^ 2 + lam 1 * (ρ / (4 * lam 1)) ^ 2 +
      lam 2 * (ρ / (4 * lam 2)) ^ 2 + lam123 * (-(ρ ^ 3 / (4 * lam123))) ^ 2 = S := by
    dsimp [S]; field_simp [hlam0_pos.ne', hlam1_pos.ne', hlam2_pos.ne', hlam123_pos.ne']; ring
  rw [hL_eq, hR_eq] at hopt
  have h4S : 4 * S ≤ 1 := by nlinarith
  -- Now relate `C := ∑_A |A| α_A = lam 0 + lam 1 + lam 2` and `lam123 ≤ C / 3`.
  have hC_eq : ∑ A : Finset (Fin 3), (A.card : ℝ) * α A = lam 0 + lam 1 + lam 2 := by
    dsimp [lam]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro A _
    have hcard : (A.card : ℝ) =
        (if (0 : Fin 3) ∈ A then 1 else 0) +
        (if (1 : Fin 3) ∈ A then 1 else 0) +
        (if (2 : Fin 3) ∈ A then 1 else 0) := by
      have : A.card = ∑ i : Fin 3, if i ∈ A then 1 else 0 := by
        rw [← Finset.card_filter]; congr 1; ext i; simp
      rw [this, Fin.sum_univ_three]; push_cast; rfl
    rw [hcard]; split_ifs <;> ring
  rw [hC_eq]
  let C := lam 0 + lam 1 + lam 2
  have hC_pos : 0 < C := by dsimp [C]; linarith
  have hlam123_le : lam123 ≤ C / 3 := by
    have h0 : lam123 ≤ lam 0 := by
      have := Finset.single_le_sum (f := fun A : Finset (Fin 3) => if (0 : Fin 3) ∈ A then α A else 0)
        (fun A _ => by split_ifs; exact hα A; exact le_rfl) (Finset.mem_univ Finset.univ)
      simpa [lam123, lam] using this
    have h1 : lam123 ≤ lam 1 := by
      have := Finset.single_le_sum (f := fun A : Finset (Fin 3) => if (1 : Fin 3) ∈ A then α A else 0)
        (fun A _ => by split_ifs; exact hα A; exact le_rfl) (Finset.mem_univ Finset.univ)
      simpa [lam123, lam] using this
    have h2 : lam123 ≤ lam 2 := by
      have := Finset.single_le_sum (f := fun A : Finset (Fin 3) => if (2 : Fin 3) ∈ A then α A else 0)
        (fun A _ => by split_ifs; exact hα A; exact le_rfl) (Finset.mem_univ Finset.univ)
      simpa [lam123, lam] using this
    dsimp [C]; linarith
  -- Cauchy-Schwarz: `9 ≤ C * (1/λ_0 + 1/λ_1 + 1/λ_2)`.
  have hcs3 : 9 / C ≤ 1 / lam 0 + 1 / lam 1 + 1 / lam 2 := by
    rw [div_le_iff₀ hC_pos]
    have h1 : 0 ≤ (lam 0 - lam 1) ^ 2 / (lam 0 * lam 1) +
        (lam 0 - lam 2) ^ 2 / (lam 0 * lam 2) +
        (lam 1 - lam 2) ^ 2 / (lam 1 * lam 2) := by positivity
    have hid : (1 / lam 0 + 1 / lam 1 + 1 / lam 2) * C - 9 =
        (lam 0 - lam 1) ^ 2 / (lam 0 * lam 1) +
        (lam 0 - lam 2) ^ 2 / (lam 0 * lam 2) +
        (lam 1 - lam 2) ^ 2 / (lam 1 * lam 2) := by
      dsimp [C]; field_simp [hlam0_pos.ne', hlam1_pos.ne', hlam2_pos.ne']; ring
    linarith
  have hinv123 : 3 / C ≤ 1 / lam123 := by
    rw [div_le_div_iff₀ hC_pos hlam123_pos]; linarith
  have h4S_lb : ((9 / 4 : ℝ) * ρ ^ 2 + (3 / 4) * ρ ^ 6) / C ≤ 4 * S := by
    have h1 : 4 * S = (ρ ^ 2 / 4) * (1 / lam 0 + 1 / lam 1 + 1 / lam 2) + (ρ ^ 6 / 4) * (1 / lam123) := by
      dsimp [S]; field_simp [hlam0_pos.ne', hlam1_pos.ne', hlam2_pos.ne', hlam123_pos.ne']; ring
    rw [h1]
    have ha : (ρ ^ 2 / 4) * (9 / C) ≤ (ρ ^ 2 / 4) * (1 / lam 0 + 1 / lam 1 + 1 / lam 2) :=
      mul_le_mul_of_nonneg_left hcs3 (by positivity)
    have hb : (ρ ^ 6 / 4) * (3 / C) ≤ (ρ ^ 6 / 4) * (1 / lam123) :=
      mul_le_mul_of_nonneg_left hinv123 (by positivity)
    have hsum : ((9 / 4 : ℝ) * ρ ^ 2 + (3 / 4) * ρ ^ 6) / C =
        (ρ ^ 2 / 4) * (9 / C) + (ρ ^ 6 / 4) * (3 / C) := by ring
    linarith
  have hfinal : ((9 / 4 : ℝ) * ρ ^ 2 + (3 / 4) * ρ ^ 6) / C ≤ 1 := h4S_lb.trans h4S
  rw [div_le_one hC_pos] at hfinal
  exact hfinal

/-- Exact values of the one-layer `MAJ_3` barrier at `δ = 1/6` (`259/243 > 1`) and
`δ = 0.1759` (`> 1.000998 > 1`). -/
theorem one_layer_maj3_barrier_values :
    (9 / 4 : ℝ) * (1 - 2 * (1 / 6)) ^ 2 + (3 / 4) * (1 - 2 * (1 / 6)) ^ 6 = 259 / 243 ∧
    (1 : ℝ) < 259 / 243 ∧
    (1.000998 : ℝ) < (9 / 4 : ℝ) * (1 - 2 * (1759 / 10000)) ^ 2 +
      (3 / 4) * (1 - 2 * (1759 / 10000)) ^ 6 := by
  norm_num

/-! ## Part (3): Output-Noise-Only and `f_25` Peeling Obstructions -/

/-- General two-point local Fisher test: if two inputs `u₀, u₁ ∈ {0,1}^K` differ only at
coordinate `j`, and the binary-output channel `T` satisfies `(T u₀).pmf true = p₀`,
`(T u₁).pmf true = p₁` with `p₀ + p₁ = 1`, then any universal subset-MI inequality
`I(X; T(U)) ≤ ∑_A α_A I(X; U_A)` forces `∑_{A ∋ j} α_A ≥ (p₀ - p₁)^2`. -/
lemma two_point_coord_lower_bound {K : ℕ} (T : Channel (Fin K → Bool) Bool)
    (α : Finset (Fin K) → ℝ)
    (hmi : ∀ (X : Type) [Fintype X] (P : ProbDist (X × (Fin K → Bool))),
      miNats (jointWithChannel P T) ≤
        ∑ A : Finset (Fin K), α A *
          miNats (ProbDist.map (fun xu => (xu.1, restrictTuple A xu.2)) P))
    (j : Fin K) (u₀ u₁ : Fin K → Bool)
    (hne : u₀ j ≠ u₁ j) (hother : ∀ i : Fin K, i ≠ j → u₀ i = u₁ i)
    (hsum1 : (T u₀).pmf true + (T u₁).pmf true = 1) :
    ((T u₀).pmf true - (T u₁).pmf true) ^ 2 ≤
      ∑ A : Finset (Fin K), if j ∈ A then α A else 0 := by
  have hu_ne : u₀ ≠ u₁ := fun h => hne (by rw [h])
  have hloc := local_fisher_of_global_mi T Finset.univ α hmi
  let q : ProbDist (Fin K → Bool) :=
    { pmf := fun u => if u = u₀ then 1 / 2 else if u = u₁ then 1 / 2 else 0
      nonneg := fun u => by split_ifs <;> norm_num
      sum_one := by
        have h1 : ∀ u, (if u = u₀ then (1 / 2 : ℝ) else if u = u₁ then 1 / 2 else 0) =
            (if u = u₀ then 1 / 2 else 0) + (if u = u₁ then 1 / 2 else 0) := by
          intro u; by_cases h0 : u = u₀
          · subst h0; simp [hu_ne]
          · simp [h0]
        simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        norm_num }
  let v : (Fin K → Bool) → ℝ := fun u =>
    if u = u₀ then 1 / 2 else if u = u₁ then -(1 / 2) else 0
  have hv_sum : ∑ u, v u = 0 := by
    have h1 : ∀ u, v u = (if u = u₀ then (1 / 2 : ℝ) else 0) + (if u = u₁ then -(1 / 2) else 0) := by
      intro u; dsimp [v]; by_cases h0 : u = u₀
      · subst h0; simp [hu_ne]
      · simp [h0]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  have hv_supp : ∀ u, q.pmf u = 0 → v u = 0 := by
    intro u hq; dsimp [q] at hq; dsimp [v]
    by_cases h0 : u = u₀
    · simp [h0] at hq
    · by_cases h1 : u = u₁
      · simp [h0, h1] at hq
      · simp [h0, h1]
  have hloc_v := hloc q v hv_sum hv_supp
  -- Compute LHS: `(applyChannel T q).pmf true = 1/2`, `pushVec T v true = (p₀ - p₁)/2`.
  have hTq_t : (applyChannel T q).pmf true = 1 / 2 := by
    simp only [applyChannel, q]
    have h1 : ∀ u, (if u = u₀ then (1 / 2 : ℝ) else if u = u₁ then 1 / 2 else 0) * (T u).pmf true =
        (if u = u₀ then (1 / 2) * (T u₀).pmf true else 0) +
        (if u = u₁ then (1 / 2) * (T u₁).pmf true else 0) := by
      intro u; by_cases h0 : u = u₀
      · subst h0; simp [hu_ne]
      · by_cases h1 : u = u₁
        · subst h1; simp [h0]
        · simp [h0, h1]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hTq_f : (applyChannel T q).pmf false = 1 / 2 := by
    have := (applyChannel T q).sum_one; rw [Fintype.sum_bool] at this; linarith
  have hTv_t : pushVec T v true = ((T u₀).pmf true - (T u₁).pmf true) / 2 := by
    simp only [pushVec, v]
    have h1 : ∀ u, (if u = u₀ then (1 / 2 : ℝ) else if u = u₁ then -(1 / 2) else 0) * (T u).pmf true =
        (if u = u₀ then (1 / 2) * (T u₀).pmf true else 0) +
        (if u = u₁ then -(1 / 2) * (T u₁).pmf true else 0) := by
      intro u; by_cases h0 : u = u₀
      · subst h0; simp [hu_ne]
      · by_cases h1 : u = u₁
        · subst h1; simp [h0]
        · simp [h0, h1]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hTv_f : pushVec T v false = -pushVec T v true := by
    have hp_f : ∀ u, (T u).pmf false = 1 - (T u).pmf true := fun u => by
      have := (T u).sum_one; rw [Fintype.sum_bool] at this; linarith
    simp only [pushVec, hp_f]
    have : ∑ u, v u * (1 - (T u).pmf true) = (∑ u, v u) - ∑ u, v u * (T u).pmf true := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro u _; ring
    rw [this, hv_sum, zero_sub]
  have hLHS : fisherQuad (applyChannel T q).pmf (pushVec T v) =
      ((T u₀).pmf true - (T u₁).pmf true) ^ 2 := by
    unfold fisherQuad; rw [Fintype.sum_bool, hTq_t, hTq_f, hTv_f, hTv_t]; norm_num; ring
  -- Compute RHS: `fisherQuad` for `A` is `1` if `j ∈ A` and `0` if `j ∉ A`.
  have hRHS_term : ∀ A : Finset (Fin K),
      fisherQuad (ProbDist.map (restrictTuple A) q).pmf (margVec A v) =
        if j ∈ A then 1 else 0 := by
    intro A
    by_cases hj : j ∈ A
    · rw [if_pos hj]
      have hry_ne : restrictTuple A u₀ ≠ restrictTuple A u₁ := fun h =>
        hne (congrFun h ⟨j, hj⟩)
      have hmq : ∀ y, (ProbDist.map (restrictTuple A) q).pmf y =
          if y = restrictTuple A u₀ then 1 / 2 else if y = restrictTuple A u₁ then 1 / 2 else 0 := by
        intro y; simp only [ProbDist.map, q]
        have h1 : ∀ u, (if restrictTuple A u = y then
            (if u = u₀ then (1 / 2 : ℝ) else if u = u₁ then 1 / 2 else 0) else 0) =
            (if u = u₀ then (if y = restrictTuple A u₀ then 1 / 2 else 0) else 0) +
            (if u = u₁ then (if y = restrictTuple A u₁ then 1 / 2 else 0) else 0) := by
          intro u; by_cases h0 : u = u₀
          · subst h0; simp [hu_ne, eq_comm]
          · by_cases h1 : u = u₁
            · subst h1; simp [h0, eq_comm]
            · simp [h0, h1]
        simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hy0 : y = restrictTuple A u₀
        · subst hy0; simp [hry_ne]
        · simp [hy0]
      have hmv : ∀ y, margVec A v y =
          if y = restrictTuple A u₀ then 1 / 2 else if y = restrictTuple A u₁ then -(1 / 2) else 0 := by
        intro y; simp only [margVec, v]
        have h1 : ∀ u, (if restrictTuple A u = y then
            (if u = u₀ then (1 / 2 : ℝ) else if u = u₁ then -(1 / 2) else 0) else 0) =
            (if u = u₀ then (if y = restrictTuple A u₀ then 1 / 2 else 0) else 0) +
            (if u = u₁ then (if y = restrictTuple A u₁ then -(1 / 2) else 0) else 0) := by
          intro u; by_cases h0 : u = u₀
          · subst h0; simp [hu_ne, eq_comm]
          · by_cases h1 : u = u₁
            · subst h1; simp [h0, eq_comm]
            · simp [h0, h1]
        simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hy0 : y = restrictTuple A u₀
        · subst hy0; simp [hry_ne]
        · simp [hy0]
      unfold fisherQuad
      simp_rw [hmq, hmv]
      have hterm : ∀ y,
          (if (0 : ℝ) < (if y = restrictTuple A u₀ then 1 / 2 else if y = restrictTuple A u₁ then 1 / 2 else 0)
            then (if y = restrictTuple A u₀ then (1 / 2 : ℝ) else if y = restrictTuple A u₁ then -(1 / 2) else 0) ^ 2 /
              (if y = restrictTuple A u₀ then 1 / 2 else if y = restrictTuple A u₁ then 1 / 2 else 0)
            else 0) =
          (if y = restrictTuple A u₀ then (1 / 2 : ℝ) else 0) +
          (if y = restrictTuple A u₁ then 1 / 2 else 0) := by
        intro y; by_cases hy0 : y = restrictTuple A u₀
        · subst hy0; simp [hry_ne]; norm_num
        · by_cases hy1 : y = restrictTuple A u₁
          · subst hy1; simp [hy0]; norm_num
          · simp [hy0, hy1]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    · rw [if_neg hj]
      have hry_eq : restrictTuple A u₀ = restrictTuple A u₁ := by
        ext ⟨i, hi⟩; exact hother i (fun h => hj (h ▸ hi))
      have hmv0 : ∀ y, margVec A v y = 0 := by
        intro y; simp only [margVec, v]
        have h1 : ∀ u, (if restrictTuple A u = y then
            (if u = u₀ then (1 / 2 : ℝ) else if u = u₁ then -(1 / 2) else 0) else 0) =
            (if u = u₀ then (if restrictTuple A u₀ = y then 1 / 2 else 0) else 0) +
            (if u = u₁ then (if restrictTuple A u₁ = y then -(1 / 2) else 0) else 0) := by
          intro u; by_cases h0 : u = u₀
          · subst h0; simp [hu_ne]
          · by_cases h1 : u = u₁
            · subst h1; simp [h0]
            · simp [h0, h1]
        simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hry_eq]
        split_ifs <;> norm_num
      unfold fisherQuad
      apply Finset.sum_eq_zero; intro y _; simp [hmv0 y]
  rw [hLHS] at hloc_v
  have hRHS : ∑ A : Finset (Fin K), α A *
      fisherQuad (ProbDist.map (restrictTuple A) q).pmf (margVec A v) =
      ∑ A : Finset (Fin K), if j ∈ A then α A else 0 := by
    apply Finset.sum_congr rfl; intro A _; rw [hRHS_term A]; split_ifs <;> ring
  rw [hRHS] at hloc_v
  exact hloc_v

/-- **Theorem 9 (Part 3(a): Output-noise-only barrier).**
For any `K`-input gate `φ` depending nontrivially on every coordinate `j : Fin K`, any universal
subset-MI inequality for `φ(U) ⊕ Bern(δ)` forces `∑_A |A| α_A ≥ K (1 - 2δ)^2`. -/
theorem output_noise_only_barrier {K : ℕ} (φ : (Fin K → Bool) → Bool)
    (hdep : ∀ j : Fin K, ∃ u : Fin K → Bool, φ u ≠ φ (flipInput u j))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (α : Finset (Fin K) → ℝ)
    (hmi : ∀ (X : Type) [Fintype X] (P : ProbDist (X × (Fin K → Bool))),
      miNats (jointWithChannel P (effectiveGateChannel φ ∅ δ 0 hδ0 (by linarith) le_rfl (by norm_num))) ≤
        ∑ A : Finset (Fin K), α A *
          miNats (ProbDist.map (fun xu => (xu.1, restrictTuple A xu.2)) P)) :
    (K : ℝ) * (1 - 2 * δ) ^ 2 ≤ ∑ A : Finset (Fin K), (A.card : ℝ) * α A := by
  let T := effectiveGateChannel φ ∅ δ 0 hδ0 (by linarith) le_rfl (by norm_num)
  have hcoord : ∀ j : Fin K, (1 - 2 * δ) ^ 2 ≤ ∑ A : Finset (Fin K), if j ∈ A then α A else 0 := by
    intro j
    obtain ⟨u, hne⟩ := hdep j
    have hT : ∀ w : Fin K → Bool,
        (T w).pmf true = if φ w then 1 - δ else δ := by
      intro w
      unfold T effectiveGateChannel ProbDist.bernoulli
      dsimp only
      simp only [Finset.notMem_empty, ↓reduceIte]
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp
      · intro e _ he
        have hex : ∃ i, e i = true := by
          by_contra hall; push Not at hall
          apply he; ext i; cases hi : e i
          · rfl
          · exact absurd hi (hall i)
        obtain ⟨i, hi⟩ := hex
        have : ∏ i' : Fin K, (if e i' then (0 : ℝ) else 1) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        rw [this, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum1 : (T u).pmf true + (T (flipInput u j)).pmf true = 1 := by
      rw [hT u, hT (flipInput u j)]
      cases h1 : φ u <;> cases h2 : φ (flipInput u j) <;> simp_all <;> ring
    have hdiff : ((T u).pmf true - (T (flipInput u j)).pmf true) ^ 2 = (1 - 2 * δ) ^ 2 := by
      rw [hT u, hT (flipInput u j)]
      cases h1 : φ u <;> cases h2 : φ (flipInput u j) <;> simp_all <;> ring
    have hlb := two_point_coord_lower_bound T α hmi j
      u (flipInput u j) (by simp [flipInput]) (fun i hi => by simp [flipInput, hi]) hsum1
    rw [hdiff] at hlb
    exact hlb
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin K))) => hcoord j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc
    (K : ℝ) * (1 - 2 * δ) ^ 2 ≤ ∑ j : Fin K, ∑ A : Finset (Fin K), if j ∈ A then α A else 0 := hsum
    _ = ∑ A : Finset (Fin K), (A.card : ℝ) * α A := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro A _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1; simp [Finset.filter_mem_eq_inter]

/-- **Theorem 9 (Part 3(b), `L = 1`: `f_25` `1`-fresh weak-input barrier).**
For `f_25` with fresh `BSC(d_2)` only on its weak input `x_2`, any universal subset-MI inequality
forces weighted cost `∑_A α_A (1_{2 ∈ A} + η_2 |A \ {2}|) ≥ 3 η`. -/
theorem f25_one_fresh_weak_barrier {d₁ d₂ : ℝ} (hd1 : 0 ≤ d₁) (hd1' : d₁ ≤ 1)
    (hd2 : 0 ≤ d₂) (hd2' : d₂ ≤ 1)
    (α : Finset (Fin 3) → ℝ)
    (hmi : ∀ (X : Type) [Fintype X] (P : ProbDist (X × (Fin 3 → Bool))),
      miNats (jointWithChannel P (effectiveGateChannel f25Fn {2} d₁ d₂ hd1 hd1' hd2 hd2')) ≤
        ∑ A : Finset (Fin 3), α A *
          miNats (ProbDist.map (fun xu => (xu.1, restrictTuple A xu.2)) P)) :
    3 * ((1 - 2 * d₁) ^ 2 * (1 - 2 * d₂) ^ 2) ≤
      ∑ A : Finset (Fin 3), α A *
        ((if (2 : Fin 3) ∈ A then (1 : ℝ) else 0) +
          (1 - 2 * d₂) ^ 2 * ((A.erase 2).card : ℝ)) := by
  let T := effectiveGateChannel f25Fn {2} d₁ d₂ hd1 hd1' hd2 hd2'
  let η₁ := (1 - 2 * d₁) ^ 2
  let η₂ := (1 - 2 * d₂) ^ 2
  have hT_eval : ∀ u : Fin 3 → Bool,
      (T u).pmf true =
        (1 - d₂) * (if f25Fn u then 1 - d₁ else d₁) +
        d₂ * (if f25Fn (flipInput u 2) then 1 - d₁ else d₁) := by
    intro u
    unfold T effectiveGateChannel ProbDist.bernoulli
    dsimp only
    rw [sum_fin3_bool]
    simp only [Fin.prod_univ_three, Finset.mem_singleton]
    have h0 : (fun j : Fin 3 => xor (u j) (match j with | 0 => false | 1 => false | 2 => false)) = u := by
      ext j; fin_cases j <;> simp
    have h1 : (fun j : Fin 3 => xor (u j) (match j with | 0 => false | 1 => false | 2 => true)) = flipInput u 2 := by
      ext j; fin_cases j <;> simp [flipInput]
    simp only [h0, h1]
    norm_num
  -- Test coord 0: `u₀ = (0, 0, 0)` (`f25 = 1`), `u₁ = (1, 0, 0)` (`f25 = 0`); flip coord 2 gives `(0,0,1)` (`f25 = 1`) and `(1,0,1)` (`f25 = 0`).
  have h0 : η₁ ≤ ∑ A : Finset (Fin 3), if (0 : Fin 3) ∈ A then α A else 0 := by
    let u₀ : Fin 3 → Bool := fun _ => false
    let u₁ := flipInput u₀ 0
    have hsum1 : (T u₀).pmf true + (T u₁).pmf true = 1 := by
      rw [hT_eval u₀, hT_eval u₁]; simp [u₀, u₁, flipInput, f25Fn]; ring
    have hdiff : ((T u₀).pmf true - (T u₁).pmf true) ^ 2 = η₁ := by
      rw [hT_eval u₀, hT_eval u₁]; simp [u₀, u₁, flipInput, f25Fn, η₁]; ring
    have hlb := two_point_coord_lower_bound T α hmi 0 u₀ u₁
      (by simp [u₀, u₁, flipInput]) (fun i hi => by simp [u₀, u₁, flipInput, hi]) hsum1
    rw [hdiff] at hlb; exact hlb
  -- Test coord 1: `u₀ = (0, 0, 0)` (`f25 = 1`), `u₁ = (0, 1, 0)` (`f25 = 0`); same for `u_2 = 1`.
  have h1 : η₁ ≤ ∑ A : Finset (Fin 3), if (1 : Fin 3) ∈ A then α A else 0 := by
    let u₀ : Fin 3 → Bool := fun _ => false
    let u₁ := flipInput u₀ 1
    have hsum1 : (T u₀).pmf true + (T u₁).pmf true = 1 := by
      rw [hT_eval u₀, hT_eval u₁]; simp [u₀, u₁, flipInput, f25Fn]; ring
    have hdiff : ((T u₀).pmf true - (T u₁).pmf true) ^ 2 = η₁ := by
      rw [hT_eval u₀, hT_eval u₁]; simp [u₀, u₁, flipInput, f25Fn, η₁]; ring
    have hlb := two_point_coord_lower_bound T α hmi 1 u₀ u₁
      (by simp [u₀, u₁, flipInput]) (fun i hi => by simp [u₀, u₁, flipInput, hi]) hsum1
    rw [hdiff] at hlb; exact hlb
  -- Test coord 2: `u₀ = (1, 1, 0)` (`f25 = 1`), `u₁ = (1, 1, 1)` (`f25 = 0`).
  have h2 : η₁ * η₂ ≤ ∑ A : Finset (Fin 3), if (2 : Fin 3) ∈ A then α A else 0 := by
    let u₀ : Fin 3 → Bool := fun i => if i = 2 then false else true
    let u₁ := flipInput u₀ 2
    have hsum1 : (T u₀).pmf true + (T u₁).pmf true = 1 := by
      rw [hT_eval u₀, hT_eval u₁]; simp [u₀, u₁, flipInput, f25Fn]; ring
    have hdiff : ((T u₀).pmf true - (T u₁).pmf true) ^ 2 = η₁ * η₂ := by
      rw [hT_eval u₀, hT_eval u₁]; simp [u₀, u₁, flipInput, f25Fn, η₁, η₂]; ring
    have hlb := two_point_coord_lower_bound T α hmi 2 u₀ u₁
      (by simp [u₀, u₁, flipInput]) (fun i hi => by simp [u₀, u₁, flipInput, hi]) hsum1
    rw [hdiff] at hlb; exact hlb
  -- Combine: `3 η = η₂ * η₁ + η₂ * η₁ + η₁ * η₂`.
  have hη₂_nn : 0 ≤ η₂ := sq_nonneg _
  have hcomb : 3 * (η₁ * η₂) ≤
      η₂ * (∑ A : Finset (Fin 3), if (0 : Fin 3) ∈ A then α A else 0) +
      η₂ * (∑ A : Finset (Fin 3), if (1 : Fin 3) ∈ A then α A else 0) +
      (∑ A : Finset (Fin 3), if (2 : Fin 3) ∈ A then α A else 0) := by
    have ha := mul_le_mul_of_nonneg_left h0 hη₂_nn
    have hb := mul_le_mul_of_nonneg_left h1 hη₂_nn
    linarith
  have hrew : η₂ * (∑ A : Finset (Fin 3), if (0 : Fin 3) ∈ A then α A else 0) +
      η₂ * (∑ A : Finset (Fin 3), if (1 : Fin 3) ∈ A then α A else 0) +
      (∑ A : Finset (Fin 3), if (2 : Fin 3) ∈ A then α A else 0) =
      ∑ A : Finset (Fin 3), α A *
        ((if (2 : Fin 3) ∈ A then (1 : ℝ) else 0) + η₂ * ((A.erase 2).card : ℝ)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro A _
    have hcard : ((A.erase 2).card : ℝ) =
        (if (0 : Fin 3) ∈ A then 1 else 0) + (if (1 : Fin 3) ∈ A then 1 else 0) := by
      have : (A.erase 2).card = ∑ i : Fin 3, if i ∈ A.erase 2 then 1 else 0 := by
        rw [← Finset.card_filter]; congr 1; ext i; simp
      rw [this, Fin.sum_univ_three]; simp
    rw [hcard]; split_ifs <;> ring
  rw [hrew] at hcomb
  exact hcomb

/-- Exact algebraic identity for the `L`-gate `f_25` skip-chain barrier:
`2 η ∑_{t=0}^{L-1} η^t + η^L = 1` identically at `η = 1/3`, and `> 1` for all `η > 1/3`. -/
theorem f25_skip_chain_barrier_algebra (L : ℕ) (η : ℝ) :
    (2 * η * (∑ t ∈ Finset.range L, η ^ t) + η ^ L) - 1 =
      (3 * η - 1) * (∑ t ∈ Finset.range L, η ^ t) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- **Theorem 9 (Part 3(b), general `L ≥ 1`):** Any `α` on the `2L + 1` inputs of the `L`-gate
`f_25` weak-input skip-chain satisfying the `2L + 1` single-input local channel lower bounds
(`∑_{A ∋ u_{t,b}} α_A ≥ η₁ η^{L-1-t}` and `∑_{A ∋ z} α_A ≥ η^L`) has weighted cost
`≥ 2 η ∑_{t=0}^{L-1} η^t + η^L`, which equals `1` at `η = 1/3` and exceeds `1` for `η > 1/3`. -/
theorem f25_skip_chain_barrier_from_marginals (L : ℕ) {η₁ η₂ : ℝ} (hη₂ : 0 ≤ η₂)
    (α : Finset (Fin (2 * L + 1)) → ℝ)
    (hstrong : ∀ (t : Fin L) (b : Fin 2),
      η₁ * (η₁ * η₂) ^ (L - 1 - t.1) ≤
        ∑ A : Finset (Fin (2 * L + 1)), if ⟨2 * t.1 + b.1, by omega⟩ ∈ A then α A else 0)
    (hweak : (η₁ * η₂) ^ L ≤
      ∑ A : Finset (Fin (2 * L + 1)), if ⟨2 * L, by omega⟩ ∈ A then α A else 0) :
    2 * (η₁ * η₂) * (∑ t ∈ Finset.range L, (η₁ * η₂) ^ t) + (η₁ * η₂) ^ L ≤
      ∑ A : Finset (Fin (2 * L + 1)), α A *
        ((if ⟨2 * L, by omega⟩ ∈ A then (1 : ℝ) else 0) +
          η₂ * ((A.erase ⟨2 * L, by omega⟩).card : ℝ)) := by
  let η := η₁ * η₂
  let z : Fin (2 * L + 1) := ⟨2 * L, by omega⟩
  have hsum_strong : 2 * η * (∑ t ∈ Finset.range L, η ^ t) ≤
      η₂ * ∑ t : Fin L, ∑ b : Fin 2,
        ∑ A : Finset (Fin (2 * L + 1)), if ⟨2 * t.1 + b.1, by omega⟩ ∈ A then α A else 0 := by
    have h1 : ∑ t : Fin L, ∑ b : Fin 2, η₁ * η ^ (L - 1 - t.1) ≤
        ∑ t : Fin L, ∑ b : Fin 2,
          ∑ A : Finset (Fin (2 * L + 1)), if ⟨2 * t.1 + b.1, by omega⟩ ∈ A then α A else 0 :=
      Finset.sum_le_sum (fun t _ => Finset.sum_le_sum (fun b _ => hstrong t b))
    have h2 : η₂ * (∑ t : Fin L, ∑ b : Fin 2, η₁ * η ^ (L - 1 - t.1)) =
        2 * η * ∑ t ∈ Finset.range L, η ^ t := by
      simp only [Fin.sum_univ_two, Finset.mul_sum]
      have hrev : ∑ t : Fin L, η₂ * (η₁ * η ^ (L - 1 - t.1) + η₁ * η ^ (L - 1 - t.1)) =
          2 * η * ∑ t : Fin L, η ^ (L - 1 - t.1) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; dsimp [η]; ring
      rw [hrev, ← Finset.mul_sum]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun k => η ^ (L - 1 - k))]
      exact Finset.sum_range_reflect (fun k => η ^ k) L
    rw [← h2]
    exact mul_le_mul_of_nonneg_left h1 hη₂
  have hrew : η₂ * (∑ t : Fin L, ∑ b : Fin 2,
        ∑ A : Finset (Fin (2 * L + 1)), if ⟨2 * t.1 + b.1, by omega⟩ ∈ A then α A else 0) +
      (∑ A : Finset (Fin (2 * L + 1)), if z ∈ A then α A else 0) =
      ∑ A : Finset (Fin (2 * L + 1)), α A *
        ((if z ∈ A then (1 : ℝ) else 0) + η₂ * ((A.erase z).card : ℝ)) := by
    have hswap : (∑ t : Fin L, ∑ b : Fin 2,
        ∑ A : Finset (Fin (2 * L + 1)), if ⟨2 * t.1 + b.1, by omega⟩ ∈ A then α A else 0) =
        ∑ A : Finset (Fin (2 * L + 1)), α A * ((A.erase z).card : ℝ) := by
      trans (∑ A : Finset (Fin (2 * L + 1)), ∑ t : Fin L, ∑ b : Fin 2,
        if ⟨2 * t.1 + b.1, by omega⟩ ∈ A then α A else 0)
      · trans (∑ t : Fin L, ∑ A : Finset (Fin (2 * L + 1)), ∑ b : Fin 2,
          if ⟨2 * t.1 + b.1, by omega⟩ ∈ A then α A else 0)
        · apply Finset.sum_congr rfl; intro t _; exact Finset.sum_comm
        · exact Finset.sum_comm
      · apply Finset.sum_congr rfl; intro A _
        have hcount : (∑ t : Fin L, ∑ b : Fin 2,
            if (⟨2 * t.1 + b.1, by omega⟩ : Fin (2 * L + 1)) ∈ A then (1 : ℝ) else 0) =
            ((A.erase z).card : ℝ) := by
          have hbij : ∑ i ∈ Finset.univ.erase z, (if i ∈ A then (1 : ℝ) else 0) =
              ∑ t : Fin L, ∑ b : Fin 2,
                if (⟨2 * t.1 + b.1, by omega⟩ : Fin (2 * L + 1)) ∈ A then (1 : ℝ) else 0 := by
            rw [← Fintype.sum_prod_type']
            symm
            refine Finset.sum_nbij (fun tb : Fin L × Fin 2 => (⟨2 * tb.1.1 + tb.2.1, by omega⟩ : Fin (2 * L + 1)))
              ?_ ?_ ?_ ?_
            · intro ⟨t, b⟩ _
              rw [Finset.mem_erase]
              refine ⟨?_, Finset.mem_univ _⟩
              intro h; have := congrArg Fin.val h; dsimp [z] at this; omega
            · intro ⟨t1, b1⟩ _ ⟨t2, b2⟩ _ h
              have hv : 2 * t1.1 + b1.1 = 2 * t2.1 + b2.1 := by
                have := congrArg Fin.val h; exact this
              have ht1 : t1.1 < L := t1.2
              have ht2 : t2.1 < L := t2.2
              have hb1 : b1.1 < 2 := b1.2
              have hb2 : b2.1 < 2 := b2.2
              have ht : t1.1 = t2.1 := by omega
              have hb : b1.1 = b2.1 := by omega
              exact Prod.ext (Fin.ext ht) (Fin.ext hb)
            · intro i hi
              rw [Finset.mem_coe, Finset.mem_erase] at hi
              have hlt : i.1 < 2 * L := by
                have hne : i.1 ≠ 2 * L := fun h => hi.1 (Fin.ext h)
                omega
              refine ⟨(⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
              ext; dsimp; omega
            · intro _ _; rfl
          rw [← hbij]
          have : (A.erase z).card = ∑ i ∈ Finset.univ.erase z, if i ∈ A then 1 else 0 := by
            rw [← Finset.card_filter]; congr 1; ext i; simp [and_comm]
          rw [this]; push_cast; rfl
        have hfac : (∑ t : Fin L, ∑ b : Fin 2,
              if (⟨2 * t.1 + b.1, by omega⟩ : Fin (2 * L + 1)) ∈ A then α A else 0) =
            α A * ∑ t : Fin L, ∑ b : Fin 2,
              if (⟨2 * t.1 + b.1, by omega⟩ : Fin (2 * L + 1)) ∈ A then (1 : ℝ) else 0 := by
          simp_rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
          apply Finset.sum_congr rfl; intro b _; split_ifs <;> ring
        rw [hfac, hcount]
    rw [hswap, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro A _; split_ifs <;> ring
  linarith

/-- **Theorem 9 (Part 3(c): Gate-dependent split invariance for `f_25`).**
If `η₁(u) * η₂(u) = η` and `w_B(u) = η₂(u) * w_A(u)`, then the `1`-fresh `f_25` local condition
`η₁(v) * (w_B(u₀) + w_B(u₁) + η₂(z) * w_A(z)) ≤ w_A(v)` is equivalent to the split-independent
condition `η * (w_B(u₀) + w_B(u₁) + w_B(z)) ≤ w_B(v)`. In particular, if `w_B` is constant positive
(or minimized at some gate on a pure-`f_25` circuit), then `3 η ≤ 1`. -/
theorem f25_gate_dependent_split_barrier
    {η η₁v η₂v η₂z wAv wAz wBu0 wBu1 wBv wBz : ℝ}
    (hη₂v : 0 ≤ η₂v)
    (hsplit : η₁v * η₂v = η)
    (hwBv : wBv = η₂v * wAv) (hwBz : wBz = η₂z * wAz)
    (hineq : η₁v * (wBu0 + wBu1 + η₂z * wAz) ≤ wAv) :
    η * (wBu0 + wBu1 + wBz) ≤ wBv := by
  have h1 := mul_le_mul_of_nonneg_left hineq hη₂v
  calc
    η * (wBu0 + wBu1 + wBz)
        = η₂v * (η₁v * (wBu0 + wBu1 + η₂z * wAz)) := by rw [← hsplit, hwBz]; ring
    _ ≤ η₂v * wAv := h1
    _ = wBv := hwBv.symm

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
