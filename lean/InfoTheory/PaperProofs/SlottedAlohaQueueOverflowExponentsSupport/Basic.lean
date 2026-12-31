module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Basic Definitions for Buffered Slotted ALOHA Queue-Overflow Exponents

Core mathematical objects from Section II of
`Queue-Overflow Exponents and Effective Buffer Capacity of Slotted ALOHA`:
- Light-tailed and steep `ℕ`-valued arrival laws (`ArrivalLaw`) and their MGFs `M_A(z)`
- Bernoulli arrival laws (`bernoulliArrival`)
- Two-user interference-monotone MPR channels (`TwoUserMprChannel`) and Fréchet bounds
- Two-user face service parameters (`ν₁, ν₂, μ₁, μ₂, μ₁₂`), jump MGFs (`Φ₁₂, Φ₁, Φ₂, Φ₀`),
  log-MGFs (`γ₁₂, γ₁, γ₂`), sublevel sets (`Γbar, Γbar₁, Γbar₂`), and stability region
- Collision channel and symmetric capture MPR specializations
-/

@[expose] public section
noncomputable section

open Real Filter Topology

namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents

/-! ### Arrival Laws and Moment Generating Functions -/

/-- A light-tailed `ℕ`-valued arrival distribution with strictly positive mean `λ > 0`
and convergence radius `R > 1`. -/
structure ArrivalLaw where
  /-- Probability mass function `p k = P(A = k)`. -/
  pmf : ℕ → ℝ
  pmf_nonneg : ∀ k, 0 ≤ pmf k
  pmf_tsum_one : ∑' k, pmf k = 1
  /-- Mean arrival rate `λ = E[A]`. -/
  mean : ℝ
  mean_pos : 0 < mean
  mean_eq : ∑' k : ℕ, (k : ℝ) * pmf k = mean
  /-- Convergence radius `R_A > 1`. -/
  radius : WithTop ℝ
  one_lt_radius : (↑(1:ℝ) : WithTop ℝ) < radius
  /-- Summability of `p k * z^k` for `z ∈ [0, R_A)`. -/
  summable_mgf : ∀ z : ℝ, 0 ≤ z → (↑z : WithTop ℝ) < radius → Summable (fun k : ℕ => pmf k * z ^ k)
  /-- Summability of `k * p k * z^(k-1)` for `z ∈ [0, R_A)`. -/
  summable_mgfDeriv : ∀ z : ℝ, 0 ≤ z → (↑z : WithTop ℝ) < radius → Summable (fun k : ℕ => (k : ℝ) * pmf k * z ^ (k - 1))

/-- An arrival law is steep (essentially smooth) if `M_A(z) → ∞` as `z ↑ R_A`. -/
def ArrivalLaw.IsSteep (A : ArrivalLaw) : Prop :=
  Tendsto (fun z => ∑' k : ℕ, A.pmf k * z ^ k) (match A.radius with
    | ⊤ => atTop
    | (r : ℝ) => 𝓝[<] r) atTop

/-- Moment generating function `M_A(z) = E[z^A]` for `z ≥ 0`. -/
def ArrivalLaw.mgf (A : ArrivalLaw) (z : ℝ) : ℝ :=
  ∑' k : ℕ, A.pmf k * z ^ k

/-- Derivative of the MGF `M_A'(z) = E[A z^(A-1)]`. -/
def ArrivalLaw.mgfDeriv (A : ArrivalLaw) (z : ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * A.pmf k * z ^ (k - 1)

/-- Zero-arrival probability `p_0 = P(A = 0)`. -/
def ArrivalLaw.p0 (A : ArrivalLaw) : ℝ := A.pmf 0

lemma ArrivalLaw.mgf_one (A : ArrivalLaw) : A.mgf 1 = 1 := by
  simp [ArrivalLaw.mgf, A.pmf_tsum_one]

lemma ArrivalLaw.mgfDeriv_one (A : ArrivalLaw) : A.mgfDeriv 1 = A.mean := by
  simp [ArrivalLaw.mgfDeriv, A.mean_eq]

lemma ArrivalLaw.exists_pos_pmf (A : ArrivalLaw) : ∃ k : ℕ, 1 ≤ k ∧ 0 < A.pmf k := by
  by_contra h
  push Not at h
  have hzero : ∀ k : ℕ, (k : ℝ) * A.pmf k = 0 := by
    intro k
    cases k with
    | zero => simp
    | succ m =>
      have hle : A.pmf (m + 1) ≤ 0 := h (m + 1) (Nat.succ_pos m)
      have hge : 0 ≤ A.pmf (m + 1) := A.pmf_nonneg (m + 1)
      have heq : A.pmf (m + 1) = 0 := le_antisymm hle hge
      simp [heq]
  have hmean : A.mean = 0 := by rw [← A.mean_eq]; simp [hzero]
  linarith [A.mean_pos]

lemma ArrivalLaw.mgf_pos (A : ArrivalLaw) {z : ℝ} (hz : 0 < z) (hzR : (↑z : WithTop ℝ) < A.radius) :
    0 < A.mgf z := by
  obtain ⟨k, _, hpk⟩ := A.exists_pos_pmf
  have hterm : 0 < A.pmf k * z ^ k := mul_pos hpk (pow_pos hz k)
  have hle : A.pmf k * z ^ k ≤ A.mgf z :=
    Summable.le_tsum (A.summable_mgf z hz.le hzR) k (fun j _ => mul_nonneg (A.pmf_nonneg j) (pow_nonneg hz.le j))
  linarith

lemma ArrivalLaw.mgf_strictMono (A : ArrivalLaw) {z₁ z₂ : ℝ}
    (hz₁ : 0 < z₁) (hlt : z₁ < z₂) (hz₂R : (↑z₂ : WithTop ℝ) < A.radius) :
    A.mgf z₁ < A.mgf z₂ := by
  obtain ⟨k₀, hk₀, hpk₀⟩ := A.exists_pos_pmf
  have hs₁ := A.summable_mgf z₁ hz₁.le ((WithTop.coe_lt_coe.mpr hlt).trans hz₂R)
  have hs₂ := A.summable_mgf z₂ (hz₁.trans hlt).le hz₂R
  have hle : ∀ k, A.pmf k * z₁ ^ k ≤ A.pmf k * z₂ ^ k := fun k =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₁.le hlt.le k) (A.pmf_nonneg k)
  have hstrict : A.pmf k₀ * z₁ ^ k₀ < A.pmf k₀ * z₂ ^ k₀ :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hz₁.le (by omega)) hpk₀
  exact Summable.tsum_lt_tsum hle (i := k₀) hstrict hs₁ hs₂

lemma ArrivalLaw.mgf_ge_linear (A : ArrivalLaw) {x : ℝ} (hx : 1 ≤ x) (hxR : (↑x : WithTop ℝ) < A.radius) :
    1 - A.mean + A.mean * x ≤ A.mgf x := by
  have hs_mgf := A.summable_mgf x (by linarith) hxR
  have hs_p : Summable A.pmf := by
    have := A.summable_mgf 1 (by norm_num) A.one_lt_radius
    simpa using this
  have hs_k : Summable (fun k : ℕ => (k : ℝ) * A.pmf k) := by
    have := A.summable_mgfDeriv 1 (by norm_num) A.one_lt_radius
    simpa using this
  have hlin : ∀ k : ℕ, A.pmf k + (k : ℝ) * A.pmf k * (x - 1) ≤ A.pmf k * x ^ k := by
    intro k
    have hpow : 1 + (k : ℝ) * (x - 1) ≤ x ^ k := by
      induction k with
      | zero => simp
      | succ m ih =>
        push_cast
        have hx_nn : 0 ≤ x := by linarith
        have h1 : x ^ (m + 1) = x ^ m * x := pow_succ x m
        have h2 : (1 + (m : ℝ) * (x - 1)) * x ≤ x ^ m * x := mul_le_mul_of_nonneg_right ih hx_nn
        have h3 : 0 ≤ (m : ℝ) * (x - 1) ^ 2 := by positivity
        nlinarith
    have hmul := mul_le_mul_of_nonneg_left hpow (A.pmf_nonneg k)
    linarith
  have hs_lhs : Summable (fun k : ℕ => A.pmf k + (k : ℝ) * A.pmf k * (x - 1)) :=
    hs_p.add (hs_k.mul_right (x - 1))
  have htsum : ∑' k : ℕ, (A.pmf k + (k : ℝ) * A.pmf k * (x - 1)) ≤ A.mgf x :=
    Summable.tsum_le_tsum hlin hs_lhs hs_mgf
  rw [Summable.tsum_add hs_p (hs_k.mul_right (x - 1)), tsum_mul_right, A.pmf_tsum_one, A.mean_eq] at htsum
  linarith

lemma ArrivalLaw.mgf_gt_one (A : ArrivalLaw) {x : ℝ} (hx : 1 < x) (hxR : (↑x : WithTop ℝ) < A.radius) :
    1 < A.mgf x := by
  rw [← A.mgf_one]
  exact A.mgf_strictMono zero_lt_one hx hxR

/-- Bernoulli arrival law with parameter `λ ∈ (0, 1)`. -/
def bernoulliArrival (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) : ArrivalLaw where
  pmf k := if k = 0 then 1 - lam else if k = 1 then lam else 0
  pmf_nonneg k := by
    split_ifs <;> linarith
  pmf_tsum_one := by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · simp
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
  mean := lam
  mean_pos := h0
  mean_eq := by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · simp
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
  radius := ⊤
  one_lt_radius := WithTop.coe_lt_top _
  summable_mgf z _ _ := by
    apply summable_of_ne_finset_zero (s := ({0, 1} : Finset ℕ))
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2]
  summable_mgfDeriv z _ _ := by
    apply summable_of_ne_finset_zero (s := ({0, 1} : Finset ℕ))
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2]

/-- Bernoulli MGF evaluates to `1 - λ + λ z`. -/
lemma bernoulliArrival_mgf (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (z : ℝ) :
    (bernoulliArrival lam h0 h1).mgf z = 1 - lam + lam * z := by
  unfold ArrivalLaw.mgf bernoulliArrival
  dsimp only
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2]

/-- Every arrival law with an infinite radius and positive mean is steep. -/
theorem ArrivalLaw.steep_of_infinite_radius (A : ArrivalLaw) (h : A.radius = ⊤) :
    A.IsSteep := by
  unfold ArrivalLaw.IsSteep
  rw [h]
  change Tendsto A.mgf atTop atTop
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop ((b-1+A.mean)/A.mean)]
    with x hx hxb
  exact le_trans (by linarith only [(div_le_iff₀ A.mean_pos).mp hxb])
    (A.mgf_ge_linear hx (h.symm ▸ WithTop.coe_lt_top x))

theorem bernoulliArrival_steep (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    (bernoulliArrival lam h0 h1).IsSteep :=
  ArrivalLaw.steep_of_infinite_radius _ rfl

/-- Bernoulli MGF function directly on `ℝ`, convenient when `z` is unrestricted. -/
def bernMgf (lam z : ℝ) : ℝ := 1 - lam + lam * z

/-! ### Two-User Interference-Monotone MPR Channels -/

/-- Two-user interference-monotone MPR channel parameterized by `(q_{1|1}, q_{2|2}, q_{1|12}, q_{2|12}, q_{12})`
satisfying the interference-monotonicity and Fréchet bounds (eq:frechet). -/
structure TwoUserMprChannel where
  q1_1 : ℝ
  q2_2 : ℝ
  q1_12 : ℝ
  q2_12 : ℝ
  q12 : ℝ
  q1_1_le_one : q1_1 ≤ 1
  q2_2_le_one : q2_2 ≤ 1
  q1_12_nonneg : 0 ≤ q1_12
  q2_12_nonneg : 0 ≤ q2_12
  q1_mono : q1_12 ≤ q1_1
  q2_mono : q2_12 ≤ q2_2
  q12_nonneg : 0 ≤ q12
  q12_ge_frechet : q1_12 + q2_12 - 1 ≤ q12
  q12_le_q1 : q12 ≤ q1_12
  q12_le_q2 : q12 ≤ q2_12

/-- Fréchet lower bound `q_{12}^{\min} = max(0, q_{1|12} + q_{2|12} - 1)`. -/
def frechetMin (q1_12 q2_12 : ℝ) : ℝ := max 0 (q1_12 + q2_12 - 1)

/-- The two-user collision channel (`q_{1|1} = q_{2|2} = 1`, `q_{1|12} = q_{2|12} = q_{12} = 0`). -/
def collisionChannel2 : TwoUserMprChannel where
  q1_1 := 1
  q2_2 := 1
  q1_12 := 0
  q2_12 := 0
  q12 := 0
  q1_1_le_one := le_rfl
  q2_2_le_one := le_rfl
  q1_12_nonneg := le_rfl
  q2_12_nonneg := le_rfl
  q1_mono := by norm_num
  q2_mono := by norm_num
  q12_nonneg := le_rfl
  q12_ge_frechet := by norm_num
  q12_le_q1 := le_rfl
  q12_le_q2 := le_rfl

/-- Symmetric two-user MPR channel with `q_{1|1} = q_{2|2} = 1`, `q_{1|12} = q_{2|12} = q`,
and joint success probability `q12`. -/
def symMprChannel (q q12 : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq12_0 : 0 ≤ q12) (hq12_f : 2 * q - 1 ≤ q12) (hq12_u : q12 ≤ q) : TwoUserMprChannel where
  q1_1 := 1
  q2_2 := 1
  q1_12 := q
  q2_12 := q
  q12 := q12
  q1_1_le_one := le_rfl
  q2_2_le_one := le_rfl
  q1_12_nonneg := hq0
  q2_12_nonneg := hq0
  q1_mono := hq1
  q2_mono := hq1
  q12_nonneg := hq12_0
  q12_ge_frechet := by linarith
  q12_le_q1 := hq12_u
  q12_le_q2 := hq12_u

/-- Symmetric minimum-correlation (capture) MPR channel with `q_{12} = max(0, 2q - 1)`. -/
def minCorrSymMpr (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : TwoUserMprChannel :=
  symMprChannel q (max 0 (2 * q - 1)) hq0 hq1 (le_max_left _ _) (le_max_right _ _)
    (max_le hq0 (by linarith))

/-! ### Two-User Face Parameters and Jump MGFs (eq:face-params, eq:face-mgfs) -/

/-- Face service parameters `(ν₁, ν₂, μ₁, μ₂, μ₁₂)` for channel `ch` and transmission probabilities `(p₁, p₂)`. -/
def TwoUserMprChannel.nu1 (ch : TwoUserMprChannel) (p1 : ℝ) : ℝ := p1 * ch.q1_1
def TwoUserMprChannel.nu2 (ch : TwoUserMprChannel) (p2 : ℝ) : ℝ := p2 * ch.q2_2
def TwoUserMprChannel.mu12 (ch : TwoUserMprChannel) (p1 p2 : ℝ) : ℝ := p1 * p2 * ch.q12
def TwoUserMprChannel.mu1 (ch : TwoUserMprChannel) (p1 p2 : ℝ) : ℝ :=
  p1 * (1 - p2) * ch.q1_1 + p1 * p2 * ch.q1_12
def TwoUserMprChannel.mu2 (ch : TwoUserMprChannel) (p1 p2 : ℝ) : ℝ :=
  (1 - p1) * p2 * ch.q2_2 + p1 * p2 * ch.q2_12

lemma TwoUserMprChannel.mu1_le_nu1 (ch : TwoUserMprChannel) {p1 p2 : ℝ}
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) : ch.mu1 p1 p2 ≤ ch.nu1 p1 := by
  unfold mu1 nu1
  have h : p1 * p2 * ch.q1_12 ≤ p1 * p2 * ch.q1_1 :=
    mul_le_mul_of_nonneg_left ch.q1_mono (mul_nonneg hp1 hp2)
  linarith

lemma TwoUserMprChannel.mu2_le_nu2 (ch : TwoUserMprChannel) {p1 p2 : ℝ}
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) : ch.mu2 p1 p2 ≤ ch.nu2 p2 := by
  unfold mu2 nu2
  have h : p1 * p2 * ch.q2_12 ≤ p1 * p2 * ch.q2_2 :=
    mul_le_mul_of_nonneg_left ch.q2_mono (mul_nonneg hp1 hp2)
  linarith

lemma TwoUserMprChannel.mu12_le_mu1 (ch : TwoUserMprChannel) {p1 p2 : ℝ}
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp2' : p2 ≤ 1) : ch.mu12 p1 p2 ≤ ch.mu1 p1 p2 := by
  unfold mu12 mu1
  have h1 : 0 ≤ p1 * (1 - p2) * ch.q1_1 :=
    mul_nonneg (mul_nonneg hp1 (by linarith)) (ch.q1_12_nonneg.trans ch.q1_mono)
  have h2 : p1 * p2 * ch.q12 ≤ p1 * p2 * ch.q1_12 :=
    mul_le_mul_of_nonneg_left ch.q12_le_q1 (mul_nonneg hp1 hp2)
  linarith

lemma TwoUserMprChannel.mu12_le_mu2 (ch : TwoUserMprChannel) {p1 p2 : ℝ}
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hp2 : 0 ≤ p2) : ch.mu12 p1 p2 ≤ ch.mu2 p1 p2 := by
  unfold mu12 mu2
  have h1 : 0 ≤ (1 - p1) * p2 * ch.q2_2 :=
    mul_nonneg (mul_nonneg (by linarith) hp2) (ch.q2_12_nonneg.trans ch.q2_mono)
  have h2 : p1 * p2 * ch.q12 ≤ p1 * p2 * ch.q2_12 :=
    mul_le_mul_of_nonneg_left ch.q12_le_q2 (mul_nonneg hp1 hp2)
  linarith

lemma TwoUserMprChannel.mu12_nonneg (ch : TwoUserMprChannel) {p1 p2 : ℝ}
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) : 0 ≤ ch.mu12 p1 p2 :=
  mul_nonneg (mul_nonneg hp1 hp2) ch.q12_nonneg

/-- Interior jump MGF `Φ₁₂(x, y)` (eq:face-mgfs) for general MGFs `M₁, M₂` and face parameters. -/
def phi12Gen (M1 M2 : ℝ → ℝ) (mu1 mu2 mu12 x y : ℝ) : ℝ :=
  M1 x * M2 y * (1 - mu1 * (1 - x⁻¹) - mu2 * (1 - y⁻¹) + mu12 * (1 - x⁻¹) * (1 - y⁻¹))

/-- Face-1 jump MGF `Φ₁(x, y)` (eq:face-mgfs). -/
def phi1Gen (M1 M2 : ℝ → ℝ) (nu1 x y : ℝ) : ℝ :=
  M1 x * M2 y * (1 - nu1 * (1 - x⁻¹))

/-- Face-2 jump MGF `Φ₂(x, y)` (eq:face-mgfs). -/
def phi2Gen (M1 M2 : ℝ → ℝ) (nu2 x y : ℝ) : ℝ :=
  M1 x * M2 y * (1 - nu2 * (1 - y⁻¹))

/-- Origin jump MGF `Φ₀(x, y)` (eq:face-mgfs). -/
def phi0Gen (M1 M2 : ℝ → ℝ) (x y : ℝ) : ℝ :=
  M1 x * M2 y

/-- Channel-indexed interior jump MGF `Φ₁₂(x, y)`. -/
def phi12 (A1 A2 : ArrivalLaw) (ch : TwoUserMprChannel) (p1 p2 x y : ℝ) : ℝ :=
  phi12Gen A1.mgf A2.mgf (ch.mu1 p1 p2) (ch.mu2 p1 p2) (ch.mu12 p1 p2) x y

/-- Channel-indexed Face-1 jump MGF `Φ₁(x, y)`. -/
def phi1 (A1 A2 : ArrivalLaw) (ch : TwoUserMprChannel) (p1 x y : ℝ) : ℝ :=
  phi1Gen A1.mgf A2.mgf (ch.nu1 p1) x y

/-- Channel-indexed Face-2 jump MGF `Φ₂(x, y)`. -/
def phi2 (A1 A2 : ArrivalLaw) (ch : TwoUserMprChannel) (p2 x y : ℝ) : ℝ :=
  phi2Gen A1.mgf A2.mgf (ch.nu2 p2) x y

/-- Two-user stability condition (eq:2user-stability) of Naware–Mergen–Tong (2005). -/
def IsStable2 (lam1 lam2 nu1 nu2 mu1 mu2 : ℝ) : Prop :=
  (0 < mu2 ∧ lam2 < mu2 ∧ lam1 < nu1 - (nu1 - mu1) * (lam2 / mu2)) ∨
  (0 < mu1 ∧ lam1 < mu1 ∧ lam2 < nu2 - (nu2 - mu2) * (lam1 / mu1))

/-- Sublevel set `Γ̄ = {(x, y) ∈ (0, R₁) × (0, R₂) : Φ₁₂(x, y) ≤ 1}` in `(x, y)` coordinates. -/
def GammaBar (A1 A2 : ArrivalLaw) (ch : TwoUserMprChannel) (p1 p2 : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ (↑p.1 : WithTop ℝ) < A1.radius ∧ 0 < p.2 ∧ (↑p.2 : WithTop ℝ) < A2.radius ∧ phi12 A1 A2 ch p1 p2 p.1 p.2 ≤ 1}

/-- Sublevel set `Γ̄₁ = {(x, y) ∈ (0, R₁) × (0, R₂) : Φ₁(x, y) ≤ 1}`. -/
def GammaBar1 (A1 A2 : ArrivalLaw) (ch : TwoUserMprChannel) (p1 : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ (↑p.1 : WithTop ℝ) < A1.radius ∧ 0 < p.2 ∧ (↑p.2 : WithTop ℝ) < A2.radius ∧ phi1 A1 A2 ch p1 p.1 p.2 ≤ 1}

/-- Sublevel set `Γ̄₂ = {(x, y) ∈ (0, R₁) × (0, R₂) : Φ₂(x, y) ≤ 1}`. -/
def GammaBar2 (A1 A2 : ArrivalLaw) (ch : TwoUserMprChannel) (p2 : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ (↑p.1 : WithTop ℝ) < A1.radius ∧ 0 < p.2 ∧ (↑p.2 : WithTop ℝ) < A2.radius ∧ phi2 A1 A2 ch p2 p.1 p.2 ≤ 1}

/-- Saturated single-queue jump MGF `Φ₁₂(x, 1) = M_{A₁}(x)(1 - μ₁(1 - x⁻¹))`. -/
lemma phi12_at_y_one (A1 A2 : ArrivalLaw) (ch : TwoUserMprChannel) (p1 p2 x : ℝ) :
    phi12 A1 A2 ch p1 p2 x 1 = A1.mgf x * (1 - ch.mu1 p1 p2 * (1 - x⁻¹)) := by
  simp [phi12, phi12Gen, A2.mgf_one]

/-- Saturated single-queue root for Bernoulli arrivals: `x_1^{sat} = μ(1-λ) / (λ(1-μ))`. -/
def bernSatRoot (lam mu : ℝ) : ℝ := mu * (1 - lam) / (lam * (1 - mu))

lemma bern_phi12_satRoot (lam mu : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hmu0 : 0 < mu) (hmu1 : mu < 1) :
    bernMgf lam (bernSatRoot lam mu) * (1 - mu * (1 - (bernSatRoot lam mu)⁻¹)) = 1 := by
  unfold bernMgf bernSatRoot
  have h1 : lam * (1 - mu) ≠ 0 := by positivity
  have h2 : mu * (1 - lam) ≠ 0 := by positivity
  field_simp
  ring

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
