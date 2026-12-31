import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.AsymptoticsAndNmt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Proposition 1: Exact Heavy-Traffic Limit `λ → μ⁻`

Proves `prop1_ht_limit`: for symmetric two-user Bernoulli MPR with
`μ ∈ (0, 1)`, `ν ∈ [μ, 1]`, `μ₁₂ ∈ [max(0, 2μ - 1), μ]`, `r = (μ₁₂ - μ²) / (2μ(1-μ)) < 1/2`,
and `k_B = (ν - μ) / μ ≥ 0`, the ratio `log(x_sym(λ)) / θ^{sat}(λ)` converges as `λ → μ⁻`
to `htRatioA r` when `k_B ≥ (1 - r u_max) / u_max` and `htRatioB r k_B` otherwise
(including the tangent equality case `k_B = (1 - r u_max) / u_max`).
-/

noncomputable section

open Real Filter Topology Set

namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents

private def htPoly12 (μ μ12 ε a b : ℝ) : ℝ :=
  (1 - (1 - (μ - ε)) * a) * (1 - (1 - (μ - ε)) * b) * (1 - μ * a - μ * b + μ12 * a * b) -
    (1 - a) * (1 - b)

private def htPoly1 (μ ν ε a b : ℝ) : ℝ :=
  (1 - (1 - (μ - ε)) * a) * (1 - (1 - (μ - ε)) * b) * (1 - ν * a) - (1 - a) * (1 - b)

private lemma htPoly12_eq (μ μ12 lam x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    htPoly12 μ μ12 (μ - lam) (1 - x⁻¹) (1 - y⁻¹) =
      x⁻¹ * y⁻¹ * (phi12Gen (bernMgf lam) (bernMgf lam) μ μ μ12 x y - 1) := by
  unfold htPoly12 phi12Gen bernMgf
  field_simp [hx.ne', hy.ne']
  ring

private lemma htPoly1_eq (μ ν lam x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    htPoly1 μ ν (μ - lam) (1 - x⁻¹) (1 - y⁻¹) =
      x⁻¹ * y⁻¹ * (phi1Gen (bernMgf lam) (bernMgf lam) ν x y - 1) := by
  unfold htPoly1 phi1Gen bernMgf
  field_simp [hx.ne', hy.ne']
  ring

private lemma htPoly12_rem {μ μ12 ε a b : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hμ12_0 : 0 ≤ μ12) (hμ12_1 : μ12 ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ μ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |htPoly12 μ μ12 ε a b - (-ε * (a + b) + μ * (1 - μ) * (a ^ 2 + b ^ 2) + (μ12 - μ ^ 2) * a * b)| ≤
      12 * (ε * (a ^ 2 + b ^ 2) + (a + b) ^ 3) := by
  set q := 1 - (μ - ε)
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith
  have hq1 : q ≤ 1 := by dsimp only [q]; linarith
  have hdecomp : htPoly12 μ μ12 ε a b -
      (-ε * (a + b) + μ * (1 - μ) * (a ^ 2 + b ^ 2) + (μ12 - μ ^ 2) * a * b) =
      ε * (μ * (a ^ 2 + b ^ 2) + (2 + ε) * a * b) +
      (-(q * (q * μ + μ12)) * (a * b * (a + b)) + (q ^ 2 * μ12) * (a ^ 2 * b ^ 2)) := by
    unfold htPoly12; dsimp only [q]; ring
  rw [hdecomp]
  have hab : a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hab0 : 0 ≤ a * b := mul_nonneg ha0 hb0
  have hab3_nn : 0 ≤ a * b * (a + b) := mul_nonneg hab0 (by linarith)
  have hab3 : a * b * (a + b) ≤ (a + b) ^ 3 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hab4_nn : 0 ≤ a ^ 2 * b ^ 2 := by positivity
  have hab4 : a ^ 2 * b ^ 2 ≤ (a + b) ^ 3 := by
    have h1 : a * b ≤ a + b := by nlinarith
    have h2 : a * b ≤ (a + b) ^ 2 := by nlinarith
    nlinarith
  have hterm1 : |ε * (μ * (a ^ 2 + b ^ 2) + (2 + ε) * a * b)| ≤ 4 * ε * (a ^ 2 + b ^ 2) := by
    rw [abs_mul, abs_of_nonneg hε0]
    have hinner : |μ * (a ^ 2 + b ^ 2) + (2 + ε) * a * b| ≤ 4 * (a ^ 2 + b ^ 2) := by
      rw [abs_le]
      have h2ε : 2 + ε ≤ 3 := by linarith
      constructor <;> nlinarith
    nlinarith
  have hterm2 : |-(q * (q * μ + μ12)) * (a * b * (a + b)) + (q ^ 2 * μ12) * (a ^ 2 * b ^ 2)| ≤
      3 * (a + b) ^ 3 := by
    rw [abs_le]
    have hq2 : q ^ 2 ≤ 1 := by nlinarith
    have hc1 : 0 ≤ q * (q * μ + μ12) := by positivity
    have hc2 : q * (q * μ + μ12) ≤ 2 := by nlinarith
    have hc3 : 0 ≤ q ^ 2 * μ12 := by positivity
    have hc4 : q ^ 2 * μ12 ≤ 1 := by nlinarith
    constructor <;> nlinarith
  calc |ε * (μ * (a ^ 2 + b ^ 2) + (2 + ε) * a * b) +
        (-(q * (q * μ + μ12)) * (a * b * (a + b)) + (q ^ 2 * μ12) * (a ^ 2 * b ^ 2))|
      ≤ |ε * (μ * (a ^ 2 + b ^ 2) + (2 + ε) * a * b)| +
        |-(q * (q * μ + μ12)) * (a * b * (a + b)) + (q ^ 2 * μ12) * (a ^ 2 * b ^ 2)| := abs_add_le _ _
    _ ≤ 4 * ε * (a ^ 2 + b ^ 2) + 3 * (a + b) ^ 3 := by linarith
    _ ≤ 12 * (ε * (a ^ 2 + b ^ 2) + (a + b) ^ 3) := by nlinarith [sq_nonneg a, sq_nonneg b]

private lemma htPoly1_rem {μ ν ε a b : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ μ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |htPoly1 μ ν ε a b - (-(ν - μ) * a + μ * b - ε * (a + b))| ≤ 4 * (a + b) ^ 2 := by
  set q := 1 - (μ - ε)
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith
  have hq1 : q ≤ 1 := by dsimp only [q]; linarith
  have hdecomp : htPoly1 μ ν ε a b - (-(ν - μ) * a + μ * b - ε * (a + b)) =
      (q * ν) * a ^ 2 + (q ^ 2 + q * ν - 1) * (a * b) - (q ^ 2 * ν) * (a ^ 2 * b) := by
    unfold htPoly1; dsimp only [q]; ring
  rw [hdecomp, abs_le]
  have hab0 : 0 ≤ a * b := mul_nonneg ha0 hb0
  have hab : a * b ≤ (a + b) ^ 2 := by nlinarith
  have ha2 : a ^ 2 ≤ (a + b) ^ 2 := by nlinarith
  have ha2b0 : 0 ≤ a ^ 2 * b := by positivity
  have ha2b : a ^ 2 * b ≤ (a + b) ^ 2 := by
    have : a ^ 2 * b ≤ a ^ 2 := by nlinarith
    nlinarith
  have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
  have hq2_le : q ^ 2 ≤ 1 := by nlinarith
  have hqv_nn : 0 ≤ q * ν := mul_nonneg hq0 hν0
  have hqv_le : q * ν ≤ 1 := by nlinarith
  have hq2v_nn : 0 ≤ q ^ 2 * ν := mul_nonneg hq2_nn hν0
  have hq2v_le : q ^ 2 * ν ≤ 1 := by nlinarith
  constructor <;> nlinarith

private lemma phi12_ray_le_one {μ μ12 lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ12_0 : 0 ≤ μ12) (hμ12_le : μ12 ≤ μ) (hfree : 2 * μ - 1 ≤ μ12)
    {θ1 θ2 t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hphi : phi12Gen (bernMgf lam) (bernMgf lam) μ μ μ12 (exp θ1) (exp θ2) ≤ 1) :
    phi12Gen (bernMgf lam) (bernMgf lam) μ μ μ12 (exp (t * θ1)) (exp (t * θ2)) ≤ 1 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp [phi12Gen, bernMgf]
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · simpa using hphi
  have hyoung : ∀ u : ℝ, 0 < u → u ^ t ≤ t * u + (1 - t) := by
    intro u hu
    have hconv := convexOn_exp.2 (mem_univ (Real.log u)) (mem_univ 0) ht0 (by linarith : 0 ≤ 1 - t) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, Real.exp_log hu, mul_one] at hconv
    rwa [rpow_def_of_pos hu, mul_comm]
  have hle_term : ∀ w x : ℝ, 0 ≤ w → w * exp (t * x) ≤ t * (w * exp x) + (1 - t) * w := by
    intro w x hw
    have h1 := hyoung (exp x) (exp_pos x)
    rw [← Real.exp_mul, mul_comm x t] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hw
    linarith
  have hA1 : 0 ≤ 1 - lam := by linarith
  have hS0 : 0 ≤ 1 - 2 * μ + μ12 := by linarith
  have hS1 : 0 ≤ μ - μ12 := by linarith
  -- Sum hle_term over the 4 × 2 × 2 = 16 explicit outcomes!
  have hterm : ∀ (ws : ℝ) (ds1 ds2 : ℝ), 0 ≤ ws →
      ws * exp (t * (ds1 * θ1 + ds2 * θ2)) *
        ((1 - lam) + lam * exp (t * θ1)) * ((1 - lam) + lam * exp (t * θ2)) ≤
      t * (ws * exp (ds1 * θ1 + ds2 * θ2) * ((1 - lam) + lam * exp θ1) * ((1 - lam) + lam * exp θ2)) +
      (1 - t) * ws := by
    intro ws ds1 ds2 hws
    have h00 := hle_term (ws * (1 - lam) * (1 - lam)) (ds1 * θ1 + ds2 * θ2) (by positivity)
    have h10 := hle_term (ws * lam * (1 - lam)) ((1 + ds1) * θ1 + ds2 * θ2) (by positivity)
    have h01 := hle_term (ws * (1 - lam) * lam) (ds1 * θ1 + (1 + ds2) * θ2) (by positivity)
    have h11 := hle_term (ws * lam * lam) ((1 + ds1) * θ1 + (1 + ds2) * θ2) (by positivity)
    have he10 : ∀ s : ℝ, exp (s * ((1 + ds1) * θ1 + ds2 * θ2)) =
        exp (s * (ds1 * θ1 + ds2 * θ2)) * exp (s * θ1) := fun s => by
      rw [← Real.exp_add]; congr 1; ring
    have he01 : ∀ s : ℝ, exp (s * (ds1 * θ1 + (1 + ds2) * θ2)) =
        exp (s * (ds1 * θ1 + ds2 * θ2)) * exp (s * θ2) := fun s => by
      rw [← Real.exp_add]; congr 1; ring
    have he11 : ∀ s : ℝ, exp (s * ((1 + ds1) * θ1 + (1 + ds2) * θ2)) =
        exp (s * (ds1 * θ1 + ds2 * θ2)) * exp (s * θ1) * exp (s * θ2) := fun s => by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he10_1 : exp ((1 + ds1) * θ1 + ds2 * θ2) = exp (ds1 * θ1 + ds2 * θ2) * exp θ1 := by
      simpa using he10 1
    have he01_1 : exp (ds1 * θ1 + (1 + ds2) * θ2) = exp (ds1 * θ1 + ds2 * θ2) * exp θ2 := by
      simpa using he01 1
    have he11_1 : exp ((1 + ds1) * θ1 + (1 + ds2) * θ2) =
        exp (ds1 * θ1 + ds2 * θ2) * exp θ1 * exp θ2 := by
      simpa using he11 1
    rw [he10 t, he10_1] at h10
    rw [he01 t, he01_1] at h01
    rw [he11 t, he11_1] at h11
    linarith
  have hc00 := hterm (1 - 2 * μ + μ12) 0 0 hS0
  have hc10 := hterm (μ - μ12) (-1) 0 hS1
  have hc01 := hterm (μ - μ12) 0 (-1) hS1
  have hc11 := hterm μ12 (-1) (-1) hμ12_0
  have hcomb :
      phi12Gen (bernMgf lam) (bernMgf lam) μ μ μ12 (exp (t * θ1)) (exp (t * θ2)) ≤
      t * phi12Gen (bernMgf lam) (bernMgf lam) μ μ μ12 (exp θ1) (exp θ2) + (1 - t) := by
    simp only [zero_mul, add_zero, zero_add, neg_mul, one_mul, mul_zero,
      Real.exp_zero, Real.exp_neg, Real.exp_add] at hc00 hc10 hc01 hc11
    have heq : ∀ s : ℝ,
        phi12Gen (bernMgf lam) (bernMgf lam) μ μ μ12 (exp (s * θ1)) (exp (s * θ2)) =
        (1 - 2 * μ + μ12) * 1 * ((1 - lam) + lam * exp (s * θ1)) * ((1 - lam) + lam * exp (s * θ2)) +
        (μ - μ12) * (exp (s * θ1))⁻¹ * ((1 - lam) + lam * exp (s * θ1)) * ((1 - lam) + lam * exp (s * θ2)) +
        (μ - μ12) * (exp (s * θ2))⁻¹ * ((1 - lam) + lam * exp (s * θ1)) * ((1 - lam) + lam * exp (s * θ2)) +
        μ12 * ((exp (s * θ1))⁻¹ * (exp (s * θ2))⁻¹) * ((1 - lam) + lam * exp (s * θ1)) * ((1 - lam) + lam * exp (s * θ2)) := by
      intro s; unfold phi12Gen bernMgf; ring
    have heq1 := heq 1
    simp only [one_mul] at heq1
    have heqt := heq t
    have h10t : exp (t * -θ1) = (exp (t * θ1))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    have h01t : exp (t * -θ2) = (exp (t * θ2))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    have h11t : exp (t * (-θ1 + -θ2)) = (exp (t * θ1))⁻¹ * (exp (t * θ2))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [h10t] at hc10
    rw [h01t] at hc01
    rw [h11t] at hc11
    rw [heqt, heq1]
    linarith
  nlinarith

/-- Target heavy-traffic ratio of Proposition 1 (`eq:ht-ratio`). -/
def htTargetRatio (r kB : ℝ) : ℝ :=
  if (1 - r * htUmax r) / htUmax r ≤ kB then htRatioA r else htRatioB r kB

private lemma ht_limiting_max {r kB : ℝ} (hr_gt : -1 < r) (hr_lt : r < 1 / 2) (hkB : 0 ≤ kB) :
    let u_star := 2 * htTargetRatio r kB
    0 < u_star ∧
    (∀ u v, 0 ≤ u → 0 ≤ v → v ≤ kB * u →
      -(u + v) + (1 / 2) * (u ^ 2 + 2 * r * u * v + v ^ 2) ≤ 0 → u ≤ u_star) ∧
    (∀ η > 0, ∃ u v, 0 ≤ u ∧ 0 ≤ v ∧ (kB = 0 → v = 0) ∧ (0 < kB → v < kB * u) ∧
      -(u + v) + (1 / 2) * (u ^ 2 + 2 * r * u * v + v ^ 2) < 0 ∧ u_star - η < u) := by
  dsimp only
  obtain ⟨hell, hmax_ell, hum_pos, hvm_pos, _⟩ := prop1_ht_ellipse_and_boundary hr_gt hr_lt
  set um := htUmax r
  set vm := 1 - r * um
  have hq_pos : 0 < 1 + 2 * r * kB + kB ^ 2 := by
    have : (1 - r) * (1 + kB ^ 2) + r * (1 + kB) ^ 2 = 1 + 2 * r * kB + kB ^ 2 := by ring
    nlinarith [sq_nonneg (1 - kB), sq_nonneg (1 + kB)]
  by_cases hA : vm / um ≤ kB
  · have hus : 2 * htTargetRatio r kB = um := by
      unfold htTargetRatio
      rw [ite_eq_left hA]
      unfold htRatioA; dsimp only [um, htUmax]; field_simp [(show 1 + r ≠ 0 by linarith)]
    rw [hus]
    refine ⟨hum_pos, fun u v _ _ _ hle => hmax_ell u v hle, fun η hη => ?_⟩
    have hkB_pos : 0 < kB := lt_of_lt_of_le (div_pos hvm_pos hum_pos) hA
    set ε := min (1 / 2) (η / (2 * um))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hη (by linarith))
    have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set t := 1 - ε
    have ht_pos : 0 < t := by linarith
    have ht_lt1 : t < 1 := by linarith
    set δ := min (1 / 2) (ε * um / (2 * vm ^ 2 + 1))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (mul_pos hε_pos hum_pos) (by positivity))
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨t * um, t * (1 - δ) * vm, by positivity, by positivity,
      fun h0 => absurd h0 hkB_pos.ne', fun _ => ?_, ?_, ?_⟩
    · have h1 : vm ≤ kB * um := (div_le_iff₀ hum_pos).mp hA
      have h2 : (1 - δ) * vm < vm := by nlinarith
      nlinarith
    · have hcalc : -(t * um + t * (1 - δ) * vm) +
          (1 / 2) * ((t * um) ^ 2 + 2 * r * (t * um) * (t * (1 - δ) * vm) + (t * (1 - δ) * vm) ^ 2) =
          t * (-ε * (um + vm) + ε * δ * vm + (1 / 2) * t * δ ^ 2 * vm ^ 2) := by
        have hvm_def : r * um + vm = 1 := by dsimp only [vm]; ring
        have hsum_sq : um ^ 2 + 2 * r * um * vm + vm ^ 2 = 2 * (um + vm) := by linarith
        dsimp only [t]
        linear_combination (1 / 2) * (1 - ε) ^ 2 * hsum_sq + (1 - ε) * δ * vm * (1 - ε) * hvm_def
      rw [hcalc]
      apply mul_neg_of_pos_of_neg ht_pos
      have hδ_le : δ ≤ ε * um / (2 * vm ^ 2 + 1) := min_le_right _ _
      have hδ_vm2 : δ * (2 * vm ^ 2 + 1) ≤ ε * um := (le_div_iff₀ (by positivity)).mp hδ_le
      have h1 : ε * δ * vm ≤ ε * vm := by
        have := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hε_pos.le hδ_lt1.le) hvm_pos.le
        linarith
      have h2 : (1 / 2) * t * δ ^ 2 * vm ^ 2 < ε * um := by
        have hdv : δ * vm ^ 2 < δ * (2 * vm ^ 2 + 1) := by nlinarith [sq_nonneg vm]
        have htd : (1 / 2) * t * δ < 1 := by nlinarith
        have : (1 / 2) * t * δ * (δ * vm ^ 2) ≤ δ * vm ^ 2 :=
          mul_le_of_le_one_left (by positivity) htd.le
        linarith
      linarith
    · have hε_le : ε ≤ η / (2 * um) := min_le_right _ _
      have : ε * (2 * um) ≤ η := (le_div_iff₀ (by linarith)).mp hε_le
      dsimp only [t]; nlinarith
  · push Not at hA
    have hus : 2 * htTargetRatio r kB = 2 * (1 + kB) / (1 + 2 * r * kB + kB ^ 2) := by
      unfold htTargetRatio htRatioB
      rw [ite_eq_right (not_le.mpr hA)]
      ring
    rw [hus]
    set uB := 2 * (1 + kB) / (1 + 2 * r * kB + kB ^ 2)
    have huB_pos : 0 < uB := div_pos (by linarith) hq_pos
    refine ⟨huB_pos, fun u v hu hv hvkB hle => ?_, fun η hη => ?_⟩
    · rcases eq_or_lt_of_le hu with rfl | hu_pos
      · exact huB_pos.le
      set s := v / u
      have hs0 : 0 ≤ s := div_nonneg hv hu_pos.le
      have hskB : s ≤ kB := (div_le_iff₀ hu_pos).mpr hvkB
      have hqs_pos : 0 < 1 + 2 * r * s + s ^ 2 := by
        have : (1 - r) * (1 + s ^ 2) + r * (1 + s) ^ 2 = 1 + 2 * r * s + s ^ 2 := by ring
        nlinarith [sq_nonneg (1 - s), sq_nonneg (1 + s)]
      have hu_le_fs : u ≤ 2 * (1 + s) / (1 + 2 * r * s + s ^ 2) := by
        rw [le_div_iff₀ hqs_pos]
        have hv_eq : v = s * u := (div_mul_cancel₀ v hu_pos.ne').symm
        rw [hv_eq] at hle
        nlinarith
      have hbdry_zero : (1 - 2 * r) * um ^ 2 - 2 * um * vm - vm ^ 2 = 0 := by
        have h1 : r * um + vm - 1 = 0 := by dsimp only [vm]; ring
        have h2 : -(um + vm) + (1 / 2) * (um ^ 2 + 2 * r * um * vm + vm ^ 2) = 0 := hell
        linear_combination 2 * h2 - 2 * (um + vm) * h1
      have hkB_pos_quad : 0 < 1 - 2 * r - 2 * kB - kB ^ 2 := by
        have hlt : kB * um < vm := (lt_div_iff₀ hum_pos).mp hA
        have : (1 - 2 * r - 2 * kB - kB ^ 2) * um ^ 2 =
            (vm - kB * um) * (vm + kB * um + 2 * um) := by linarith [hbdry_zero]
        have hpos : 0 < (vm - kB * um) * (vm + kB * um + 2 * um) :=
          mul_pos (by linarith) (by nlinarith)
        nlinarith [sq_pos_of_pos hum_pos]
      have hmono : 2 * (1 + s) / (1 + 2 * r * s + s ^ 2) ≤ uB := by
        dsimp only [uB]
        rw [div_le_div_iff₀ hqs_pos hq_pos]
        have hdiff : 2 * (1 + kB) * (1 + 2 * r * s + s ^ 2) - 2 * (1 + s) * (1 + 2 * r * kB + kB ^ 2) =
            2 * (kB - s) * (1 - 2 * r - s - kB - s * kB) := by ring
        have hfac : 0 < 1 - 2 * r - s - kB - s * kB := by nlinarith
        nlinarith
      exact hu_le_fs.trans hmono
    · rcases eq_or_lt_of_le hkB with rfl | hkB_pos
      · have huB2 : uB = 2 := by dsimp only [uB]; ring
        set u := max (1 / 2) (2 - η / 2)
        refine ⟨u, 0, by positivity, le_rfl, fun _ => rfl, fun h => absurd h (lt_irrefl 0), ?_, ?_⟩
        · have hu_lt2 : u < 2 := max_lt (by norm_num) (by linarith)
          have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
          nlinarith
        · rw [huB2]; linarith [le_max_right (1 / 2 : ℝ) (2 - η / 2)]
      · have hcont : ContinuousAt (fun s : ℝ => 2 * (1 + s) / (1 + 2 * r * s + s ^ 2)) kB := by
          refine ContinuousAt.div
            (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
            ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add
              (continuousAt_id.pow 2)) hq_pos.ne'
        have hev : ∀ᶠ s in 𝓝[<] kB, uB - η / 2 < 2 * (1 + s) / (1 + 2 * r * s + s ^ 2) :=
          (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (Ioi_mem_nhds (show uB - η / 2 < 2 * (1 + kB) / (1 + 2 * r * kB + kB ^ 2) by dsimp only [uB]; linarith))
        have hev2 : ∀ᶠ s in 𝓝[<] kB, 0 < s ∧ s < kB := Ioo_mem_nhdsLT hkB_pos
        have : (𝓝[<] kB).NeBot := nhdsLT_neBot kB
        obtain ⟨s, ⟨hs0, hskB⟩, hfs⟩ := (hev2.and hev).exists
        have hqs_pos : 0 < 1 + 2 * r * s + s ^ 2 := by
          have : (1 - r) * (1 + s ^ 2) + r * (1 + s) ^ 2 = 1 + 2 * r * s + s ^ 2 := by ring
          nlinarith [sq_nonneg (1 - s), sq_nonneg (1 + s)]
        set fs := 2 * (1 + s) / (1 + 2 * r * s + s ^ 2)
        have hfs_pos : 0 < fs := div_pos (by linarith) hqs_pos
        set u := max (fs / 2) (fs - η / 2)
        have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hu_lt_fs : u < fs := max_lt (by linarith) (by linarith)
        refine ⟨u, s * u, hu_pos.le, by positivity, fun h0 => absurd h0 hkB_pos.ne',
          fun _ => mul_lt_mul_of_pos_right hskB hu_pos, ?_, ?_⟩
        · have h1 : u * (1 + 2 * r * s + s ^ 2) < 2 * (1 + s) :=
            (lt_div_iff₀ hqs_pos).mp hu_lt_fs
          nlinarith
        · linarith [le_max_right (fs / 2) (fs - η / 2)]

private lemma tendsto_sub_nhdsGT (μ : ℝ) : Tendsto (fun lam => μ - lam) (𝓝[<] μ) (𝓝[>] 0) := by
  have hcont : ContinuousAt (fun lam : ℝ => μ - lam) μ := continuousAt_const.sub continuousAt_id
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact sub_pos.mpr (mem_Iio.mp hlam)

private lemma prop1_ht_lower {μ ν μ12 : ℝ} {x_sym : ℝ → ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hν_ge : μ ≤ ν) (hν1 : ν ≤ 1)
    (hμ12_0 : 0 ≤ μ12) (hμ12_le : μ12 ≤ μ) (hfree : 2 * μ - 1 ≤ μ12)
    (hr_lt : (μ12 - μ ^ 2) / (2 * μ * (1 - μ)) < 1 / 2)
    (hmax : ∀ lam ∈ Ioo (0 : ℝ) μ, ∀ x y : ℝ, 1 ≤ x → 1 ≤ y →
      phi12Gen (bernMgf lam) (bernMgf lam) μ μ μ12 x y ≤ 1 →
      phi1Gen (bernMgf lam) (bernMgf lam) ν x y ≤ 1 → x ≤ x_sym lam)
    {δ : ℝ} (hδ : 0 < δ) :
    let σ2 := 2 * μ * (1 - μ)
    let r := (μ12 - μ ^ 2) / σ2
    let kB := (ν - μ) / μ
    ∀ᶠ lam in 𝓝[<] μ, htTargetRatio r kB - δ < Real.log (x_sym lam) / (2 * (μ - lam) / σ2) := by
  dsimp only
  set σ2 := 2 * μ * (1 - μ)
  have hσ2_pos : 0 < σ2 := by dsimp only [σ2]; nlinarith
  set r := (μ12 - μ ^ 2) / σ2
  set kB := (ν - μ) / μ
  have hkB_nn : 0 ≤ kB := div_nonneg (by linarith) hμ0.le
  have hr_ge : -(1 / 2 : ℝ) ≤ r := by
    dsimp only [r, σ2]; rw [le_div_iff₀ (by nlinarith)]
    by_cases hhalf : μ ≤ 1 / 2 <;> nlinarith
  have hμ12_eq : μ12 - μ ^ 2 = r * σ2 := (div_mul_cancel₀ _ hσ2_pos.ne').symm
  obtain ⟨_, _, hlim_min⟩ := ht_limiting_max (by linarith : -1 < r) hr_lt hkB_nn
  obtain ⟨u0, v0, hu0, hv0, h0, hkpos, hell_lt, hu0_gt⟩ := hlim_min (2 * δ) (by linarith)
  set c_ell := -(-(u0 + v0) + (1 / 2) * (u0 ^ 2 + 2 * r * u0 * v0 + v0 ^ 2))
  have hc_pos : 0 < c_ell := by dsimp only [c_ell]; linarith
  have hε_tend := (tendsto_sub_nhdsGT μ).mono_right nhdsWithin_le_nhds
  have h1 : ∀ᶠ lam in 𝓝[<] μ, 0 < lam ∧ lam < μ := Ioo_mem_nhdsLT hμ0
  have h2 : ∀ᶠ lam in 𝓝[<] μ, (μ - lam) / σ2 * u0 < 1 / 2 := by
    have ht : Tendsto (fun lam => (μ - lam) / σ2 * u0) (𝓝[<] μ) (𝓝 0) := by
      simpa using (hε_tend.div_const σ2).mul_const u0
    exact ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have h3 : ∀ᶠ lam in 𝓝[<] μ, (μ - lam) / σ2 * v0 < 1 / 2 := by
    have ht : Tendsto (fun lam => (μ - lam) / σ2 * v0) (𝓝[<] μ) (𝓝 0) := by
      simpa using (hε_tend.div_const σ2).mul_const v0
    exact ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  set K1 := 12 * ((u0 ^ 2 + v0 ^ 2) / σ2 ^ 2 + (u0 + v0) ^ 3 / σ2 ^ 3)
  have hK1 : ∀ᶠ lam in 𝓝[<] μ, (μ - lam) * K1 < c_ell / σ2 := by
    have ht : Tendsto (fun lam => (μ - lam) * K1) (𝓝[<] μ) (𝓝 0) := by simpa using hε_tend.mul_const K1
    exact ht.eventually (Iio_mem_nhds (div_pos hc_pos hσ2_pos))
  have h5 : ∀ᶠ lam in 𝓝[<] μ,
      0 < kB → 4 * ((μ - lam) / σ2 * u0 + (μ - lam) / σ2 * v0) ^ 2 <
        (μ - lam) / σ2 * (μ * (kB * u0 - v0)) := by
    by_cases hk : 0 < kB
    · have hgap : 0 < μ * (kB * u0 - v0) := mul_pos hμ0 (sub_pos.mpr (hkpos hk))
      set K2 := 4 * (u0 + v0) ^ 2 / σ2
      have hK2 : ∀ᶠ lam in 𝓝[<] μ, (μ - lam) * K2 < μ * (kB * u0 - v0) := by
        have ht : Tendsto (fun lam => (μ - lam) * K2) (𝓝[<] μ) (𝓝 0) := by simpa using hε_tend.mul_const K2
        exact ht.eventually (Iio_mem_nhds hgap)
      filter_upwards [h1, hK2] with lam hlam hlt _
      set ε := μ - lam
      have hε_pos : 0 < ε := sub_pos.mpr hlam.2
      have hcalc : 4 * (ε / σ2 * u0 + ε / σ2 * v0) ^ 2 = (ε / σ2) * (ε * K2) := by
        dsimp only [K2]; field_simp [hσ2_pos.ne']
      rw [hcalc]
      exact mul_lt_mul_of_pos_left hlt (div_pos hε_pos hσ2_pos)
    · exact Eventually.of_forall fun _ h => absurd h hk
  filter_upwards [h1, h2, h3, hK1, h5] with lam hlam ha_lt hb_lt hK1_lt hp1_rem
  set ε := μ - lam
  have hε_pos : 0 < ε := sub_pos.mpr hlam.2
  set a := ε / σ2 * u0
  set b := ε / σ2 * v0
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have h1ma : 0 < 1 - a := by linarith
  have h1mb : 0 < 1 - b := by linarith
  set x := (1 - a)⁻¹
  set y := (1 - b)⁻¹
  have hx1 : 1 ≤ x := (one_le_inv₀ h1ma).mpr (by linarith)
  have hy1 : 1 ≤ y := (one_le_inv₀ h1mb).mpr (by linarith)
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have ha_eq : 1 - x⁻¹ = a := by dsimp only [x]; rw [inv_inv]; ring
  have hb_eq : 1 - y⁻¹ = b := by dsimp only [y]; rw [inv_inv]; ring
  have hP12_neg : htPoly12 μ μ12 ε a b < 0 := by
    have hrem := htPoly12_rem hμ0.le hμ1.le hμ12_0 (hμ12_le.trans hμ1.le)
      hε_pos.le (by linarith) ha0 (by linarith) hb0 (by linarith)
    have hmain_eq : -ε * (a + b) + μ * (1 - μ) * (a ^ 2 + b ^ 2) + (μ12 - μ ^ 2) * a * b =
        -(ε ^ 2 / σ2 * c_ell) := by
      rw [hμ12_eq]; dsimp only [a, b, c_ell, σ2]
      field_simp [hμ0.ne', (show 1 - μ ≠ 0 by linarith)]; ring
    have hrem_lt : 12 * (ε * (a ^ 2 + b ^ 2) + (a + b) ^ 3) < ε ^ 2 / σ2 * c_ell := by
      have hcalc : 12 * (ε * (a ^ 2 + b ^ 2) + (a + b) ^ 3) = ε ^ 2 * (ε * K1) := by
        dsimp only [a, b, K1]; field_simp [hσ2_pos.ne']
      rw [hcalc]
      have hmul := mul_lt_mul_of_pos_left hK1_lt (sq_pos_of_pos hε_pos)
      linarith [show ε ^ 2 * (c_ell / σ2) = ε ^ 2 / σ2 * c_ell by ring]
    rw [hmain_eq] at hrem
    linarith [(abs_le.mp hrem).2]
  have hPhi12 : phi12Gen (bernMgf lam) (bernMgf lam) μ μ μ12 x y ≤ 1 := by
    have heq := htPoly12_eq μ μ12 lam x y hx_pos hy_pos
    rw [ha_eq, hb_eq] at heq
    have hneg : x⁻¹ * y⁻¹ * (phi12Gen (bernMgf lam) (bernMgf lam) μ μ μ12 x y - 1) < 0 := by
      rw [← heq]; exact hP12_neg
    have hxy : 0 < x⁻¹ * y⁻¹ := mul_pos (inv_pos.mpr hx_pos) (inv_pos.mpr hy_pos)
    nlinarith
  have hPhi1 : phi1Gen (bernMgf lam) (bernMgf lam) ν x y ≤ 1 := by
    rcases eq_or_lt_of_le hkB_nn with hk0 | hkpos'
    · have hv0' : v0 = 0 := h0 hk0.symm
      have hb0' : b = 0 := by dsimp only [b]; rw [hv0', mul_zero]
      have hy1' : y = 1 := by dsimp only [y]; rw [hb0']; norm_num
      have hνμ : ν = μ := by
        have : (ν - μ) / μ = 0 := hk0.symm
        have := (div_eq_zero_iff.mp this).resolve_right hμ0.ne'
        linarith
      rw [hy1', hνμ]
      have heq : phi1Gen (bernMgf lam) (bernMgf lam) μ x 1 =
          phi12Gen (bernMgf lam) (bernMgf lam) μ μ μ12 x 1 := by
        unfold phi1Gen phi12Gen; simp
      rw [heq]; rwa [hy1'] at hPhi12
    · have hrem := htPoly1_rem hμ0.le hμ1.le (hμ0.le.trans hν_ge) hν1
        hε_pos.le (by linarith) ha0 (by linarith) hb0 (by linarith)
      have hlin : -(ν - μ) * a + μ * b - ε * (a + b) =
          -(ε / σ2 * (μ * (kB * u0 - v0))) - ε * (a + b) := by
        have hν_eq : ν - μ = kB * μ := (div_mul_cancel₀ _ hμ0.ne').symm
        rw [hν_eq]; dsimp only [a, b]; ring
      have hP1_neg : htPoly1 μ ν ε a b < 0 := by
        have hrem2 := (abs_le.mp hrem).2
        rw [hlin] at hrem2
        have hεab : 0 ≤ ε * (a + b) := by positivity
        linarith [hp1_rem hkpos']
      have heq := htPoly1_eq μ ν lam x y hx_pos hy_pos
      rw [ha_eq, hb_eq] at heq
      have hneg : x⁻¹ * y⁻¹ * (phi1Gen (bernMgf lam) (bernMgf lam) ν x y - 1) < 0 := by
        rw [← heq]; exact hP1_neg
      have hxy : 0 < x⁻¹ * y⁻¹ := mul_pos (inv_pos.mpr hx_pos) (inv_pos.mpr hy_pos)
      nlinarith
  have hx_le : x ≤ x_sym lam := hmax lam hlam x y hx1 hy1 hPhi12 hPhi1
  have hlog_ge : a ≤ Real.log (x_sym lam) := by
    have h1' : a ≤ -Real.log (1 - a) := by linarith [Real.log_le_sub_one_of_pos h1ma]
    have h2' : -Real.log (1 - a) = Real.log x := by dsimp only [x]; rw [Real.log_inv]
    have h3' : Real.log x ≤ Real.log (x_sym lam) := Real.log_le_log hx_pos hx_le
    linarith
  have h2ε_pos : 0 < 2 * ε / σ2 := div_pos (by linarith) hσ2_pos
  rw [lt_div_iff₀ h2ε_pos]
  have hcalc : (htTargetRatio r kB - δ) * (2 * ε / σ2) < a := by
    have hlt2 : (htTargetRatio r kB - δ) * 2 < u0 := by linarith
    have hmul := mul_lt_mul_of_pos_left hlt2 (div_pos hε_pos hσ2_pos)
    dsimp only [a]
    linarith [show ε / σ2 * ((htTargetRatio r kB - δ) * 2) = (htTargetRatio r kB - δ) * (2 * ε / σ2) by ring]
  exact hcalc.trans_le hlog_ge

set_option maxHeartbeats 400000 in
private lemma prop1_ht_upper {μ ν μ12 : ℝ} {x_sym : ℝ → ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hν_ge : μ ≤ ν) (hν1 : ν ≤ 1)
    (hμ12_0 : 0 ≤ μ12) (hμ12_le : μ12 ≤ μ) (hfree : 2 * μ - 1 ≤ μ12)
    (hr_lt : (μ12 - μ ^ 2) / (2 * μ * (1 - μ)) < 1 / 2)
    (hfeas : ∀ lam ∈ Ioo (0 : ℝ) μ, 1 ≤ x_sym lam ∧
      ∃ y ≥ 1, phi12Gen (bernMgf lam) (bernMgf lam) μ μ μ12 (x_sym lam) y ≤ 1 ∧
        phi1Gen (bernMgf lam) (bernMgf lam) ν (x_sym lam) y ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    let σ2 := 2 * μ * (1 - μ)
    let r := (μ12 - μ ^ 2) / σ2
    let kB := (ν - μ) / μ
    ∀ᶠ lam in 𝓝[<] μ, Real.log (x_sym lam) / (2 * (μ - lam) / σ2) < htTargetRatio r kB + δ := by
  dsimp only
  set σ2 := 2 * μ * (1 - μ)
  have hσ2_pos : 0 < σ2 := by dsimp only [σ2]; nlinarith
  set r := (μ12 - μ ^ 2) / σ2
  set kB := (ν - μ) / μ
  have hkB_nn : 0 ≤ kB := div_nonneg (by linarith) hμ0.le
  have hr_ge : -(1 / 2 : ℝ) ≤ r := by
    dsimp only [r, σ2]; rw [le_div_iff₀ (by nlinarith)]
    by_cases hhalf : μ ≤ 1 / 2 <;> nlinarith
  have hμ12_eq : μ12 - μ ^ 2 = r * σ2 := (div_mul_cancel₀ _ hσ2_pos.ne').symm
  obtain ⟨hus_pos, hlim_max, _⟩ := ht_limiting_max (by linarith : -1 < r) hr_lt hkB_nn
  set C := 10 / σ2
  have hC_pos : 0 < C := div_pos (by norm_num) hσ2_pos
  have hε_tend := (tendsto_sub_nhdsGT μ).mono_right nhdsWithin_le_nhds
  have h1 : ∀ᶠ lam in 𝓝[<] μ, 0 < lam ∧ lam < μ := Ioo_mem_nhdsLT hμ0
  have hb1 : ∀ᶠ lam in 𝓝[<] μ, C * (μ - lam) < 1 / 2 := by
    have ht : Tendsto (fun lam => C * (μ - lam)) (𝓝[<] μ) (𝓝 0) := by
      simpa using hε_tend.const_mul C
    exact ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  set K3 := 12 * (2 * C ^ 2 + 8 * C ^ 3)
  have hb2 : ∀ᶠ lam in 𝓝[<] μ, (μ - lam) * K3 < 5 / σ2 := by
    have ht : Tendsto (fun lam => (μ - lam) * K3) (𝓝[<] μ) (𝓝 0) := by simpa using hε_tend.mul_const K3
    exact ht.eventually (Iio_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 5) hσ2_pos))
  set R := htTargetRatio r kB
  set S : Set (ℝ × ℝ) := Icc (2 * (R + δ / 2)) (C * σ2) ×ˢ Icc 0 (C * σ2)
  have hS_cpt : IsCompact S := isCompact_Icc.prod isCompact_Icc
  set g_sep : ℝ × ℝ → ℝ := fun p =>
    max (-(p.1 + p.2) + (1 / 2) * (p.1 ^ 2 + 2 * r * p.1 * p.2 + p.2 ^ 2)) (p.2 - kB * p.1)
  have hg_cont : Continuous g_sep := by dsimp only [g_sep]; fun_prop
  have hg_pos : ∀ p ∈ S, 0 < g_sep p := by
    intro p hp; dsimp only [g_sep]; by_contra hle; push Not at hle
    have h1' : -(p.1 + p.2) + (1 / 2) * (p.1 ^ 2 + 2 * r * p.1 * p.2 + p.2 ^ 2) ≤ 0 :=
      le_trans (le_max_left _ _) hle
    have h2' : p.2 - kB * p.1 ≤ 0 := le_trans (le_max_right _ _) hle
    have hmax_p := hlim_max p.1 p.2 (by linarith [hp.1.1]) hp.2.1 (by linarith) h1'
    linarith [hp.1.1]
  have hsep_ex : ∃ η0 > 0, ∀ p ∈ S, η0 ≤ g_sep p := by
    by_cases hne : S.Nonempty
    · obtain ⟨p0, hp0, hmin⟩ := hS_cpt.exists_isMinOn hne hg_cont.continuousOn
      exact ⟨g_sep p0, hg_pos p0 hp0, fun p hp => hmin hp⟩
    · refine ⟨1, one_pos, fun p hp => False.elim (hne ⟨p, hp⟩)⟩
  obtain ⟨η0, hη0_pos, hη0⟩ := hsep_ex
  have hu1 : ∀ᶠ lam in 𝓝[<] μ, (μ - lam) * K3 < η0 / σ2 := by
    have ht : Tendsto (fun lam => (μ - lam) * K3) (𝓝[<] μ) (𝓝 0) := by simpa using hε_tend.mul_const K3
    exact ht.eventually (Iio_mem_nhds (div_pos hη0_pos hσ2_pos))
  set K5 := 16 * C ^ 2 + 2 * C
  have hu2 : ∀ᶠ lam in 𝓝[<] μ, (μ - lam) * K5 < μ * η0 / σ2 := by
    have ht : Tendsto (fun lam => (μ - lam) * K5) (𝓝[<] μ) (𝓝 0) := by simpa using hε_tend.mul_const K5
    exact ht.eventually (Iio_mem_nhds (div_pos (mul_pos hμ0 hη0_pos) hσ2_pos))
  have hu3 : ∀ᶠ lam in 𝓝[<] μ, (R + δ / 2) / (1 - C * (μ - lam)) < R + δ := by
    have hcont : ContinuousAt (fun ε : ℝ => (R + δ / 2) / (1 - C * ε)) 0 :=
      continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        (by simp : (1 : ℝ) - C * 0 ≠ 0)
    have hlt : (R + δ / 2) / (1 - C * 0) < R + δ := by simp; linarith
    exact (hcont.tendsto.comp hε_tend).eventually (Iio_mem_nhds hlt)
  filter_upwards [h1, hb1, hb2, hu1, hu2, hu3] with lam hlam hCε_lt hb2_lt hu1_lt hu2_lt hlog_bd
  set ε := μ - lam
  have hε_pos : 0 < ε := sub_pos.mpr hlam.2
  have hbdry_rem : 12 * (ε * (2 * (C * ε) ^ 2) + (2 * C * ε) ^ 3) < 5 / σ2 * ε ^ 2 := by
    have hcalc : 12 * (ε * (2 * (C * ε) ^ 2) + (2 * C * ε) ^ 3) = ε ^ 2 * (ε * K3) := by
      dsimp only [K3]; ring
    rw [hcalc]
    have := mul_lt_mul_of_pos_left hb2_lt (sq_pos_of_pos hε_pos)
    linarith [show ε ^ 2 * (5 / σ2) = 5 / σ2 * ε ^ 2 by ring]
  have hrem1 : 12 * (ε * (2 * (C * ε) ^ 2) + (2 * C * ε) ^ 3) < ε ^ 2 / σ2 * η0 := by
    have hcalc : 12 * (ε * (2 * (C * ε) ^ 2) + (2 * C * ε) ^ 3) = ε ^ 2 * (ε * K3) := by
      dsimp only [K3]; ring
    rw [hcalc]
    have := mul_lt_mul_of_pos_left hu1_lt (sq_pos_of_pos hε_pos)
    linarith [show ε ^ 2 * (η0 / σ2) = ε ^ 2 / σ2 * η0 by ring]
  have hrem2 : 4 * (2 * C * ε) ^ 2 + ε * (2 * C * ε) < ε / σ2 * (μ * η0) := by
    have hcalc : 4 * (2 * C * ε) ^ 2 + ε * (2 * C * ε) = ε * (ε * K5) := by
      dsimp only [K5]; ring
    rw [hcalc]
    have := mul_lt_mul_of_pos_left hu2_lt hε_pos
    linarith [show ε * (μ * η0 / σ2) = ε / σ2 * (μ * η0) by ring]
  obtain ⟨hx1, y, hy1, hPhi12, hPhi1⟩ := hfeas lam hlam
  set x := x_sym lam
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  set a := 1 - x⁻¹
  set b := 1 - y⁻¹
  have ha0 : 0 ≤ a := sub_nonneg.mpr (inv_le_one_of_one_le₀ hx1)
  have hb0 : 0 ≤ b := sub_nonneg.mpr (inv_le_one_of_one_le₀ hy1)
  have ha1 : a < 1 := sub_lt_self 1 (inv_pos.mpr hx_pos)
  have hb1' : b < 1 := sub_lt_self 1 (inv_pos.mpr hy_pos)
  have hbox : a ≤ C * ε ∧ b ≤ C * ε := by
    by_contra hnot
    have hmax_gt : C * ε < max a b := by
      by_contra hle; push Not at hle
      exact hnot ⟨(le_max_left a b).trans hle, (le_max_right a b).trans hle⟩
    set θ1 := Real.log x
    set θ2 := Real.log y
    have hθ1 : 0 ≤ θ1 := Real.log_nonneg hx1
    have hθ2 : 0 ≤ θ2 := Real.log_nonneg hy1
    set mfun := fun t : ℝ => max (1 - Real.exp (-(t * θ1))) (1 - Real.exp (-(t * θ2)))
    have hm_cont : Continuous mfun := by dsimp only [mfun]; fun_prop
    have hm0 : mfun 0 = 0 := by simp [mfun]
    have hm1 : mfun 1 = max a b := by
      dsimp only [mfun, θ1, θ2, a, b]
      rw [one_mul, one_mul, Real.exp_neg, Real.exp_neg, Real.exp_log hx_pos, Real.exp_log hy_pos]
    have hmem : C * ε ∈ Icc (mfun 0) (mfun 1) := by rw [hm0, hm1]; exact ⟨by positivity, hmax_gt.le⟩
    obtain ⟨t, ht_mem, hmt⟩ := intermediate_value_Icc zero_le_one hm_cont.continuousOn hmem
    have hphi_xy : phi12Gen (bernMgf lam) (bernMgf lam) μ μ μ12 (Real.exp θ1) (Real.exp θ2) ≤ 1 := by
      rw [Real.exp_log hx_pos, Real.exp_log hy_pos]; exact hPhi12
    have hphi_t := phi12_ray_le_one hlam.1.le (hlam.2.le.trans hμ1.le) hμ0.le hμ12_0 hμ12_le hfree
      ht_mem.1 ht_mem.2 hphi_xy
    set at_ := 1 - Real.exp (-(t * θ1))
    set bt_ := 1 - Real.exp (-(t * θ2))
    have hat0 : 0 ≤ at_ := by
      dsimp only [at_]
      linarith [Real.exp_le_one_iff.mpr (show -(t * θ1) ≤ 0 by nlinarith [ht_mem.1])]
    have hbt0 : 0 ≤ bt_ := by
      dsimp only [bt_]
      linarith [Real.exp_le_one_iff.mpr (show -(t * θ2) ≤ 0 by nlinarith [ht_mem.1])]
    have hat_le : at_ ≤ C * ε := (le_max_left at_ bt_).trans hmt.le
    have hbt_le : bt_ ≤ C * ε := (le_max_right at_ bt_).trans hmt.le
    have hPt_le : htPoly12 μ μ12 ε at_ bt_ ≤ 0 := by
      have heq := htPoly12_eq μ μ12 lam (Real.exp (t * θ1)) (Real.exp (t * θ2)) (exp_pos _) (exp_pos _)
      have h1' : 1 - (Real.exp (t * θ1))⁻¹ = at_ := by rw [← Real.exp_neg]
      have h2' : 1 - (Real.exp (t * θ2))⁻¹ = bt_ := by rw [← Real.exp_neg]
      rw [h1', h2'] at heq
      rw [heq]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (inv_pos.mpr (exp_pos _)).le (inv_pos.mpr (exp_pos _)).le) (by linarith)
    have hquad_ge : (5 / σ2) * ε ^ 2 ≤
        -ε * (at_ + bt_) + μ * (1 - μ) * (at_ ^ 2 + bt_ ^ 2) + (μ12 - μ ^ 2) * at_ * bt_ := by
      rw [hμ12_eq]
      have hmt' : max at_ bt_ = C * ε := hmt
      have hsq_ge : (C * ε) ^ 2 ≤ at_ ^ 2 + bt_ ^ 2 := by
        rcases max_choice at_ bt_ with hm | hm
        · rw [hm] at hmt'; rw [← hmt']; linarith [sq_nonneg bt_]
        · rw [hm] at hmt'; rw [← hmt']; linarith [sq_nonneg at_]
      have hr_quad : (1 / 2) * (at_ ^ 2 + bt_ ^ 2) ≤ at_ ^ 2 + 2 * r * at_ * bt_ + bt_ ^ 2 := by
        have h1' : -(at_ * bt_) ≤ 2 * r * (at_ * bt_) := by
          have := mul_le_mul_of_nonneg_right (by linarith : (-1 : ℝ) ≤ 2 * r) (mul_nonneg hat0 hbt0)
          linarith
        linarith [sq_nonneg (at_ - bt_)]
      have hC_val : -2 * C * ε ^ 2 + (σ2 / 4) * (C * ε) ^ 2 = (5 / σ2) * ε ^ 2 := by
        dsimp only [C]; field_simp [hσ2_pos.ne']; ring
      have heq_main : -ε * (at_ + bt_) + μ * (1 - μ) * (at_ ^ 2 + bt_ ^ 2) + r * σ2 * at_ * bt_ =
          -ε * (at_ + bt_) + (σ2 / 2) * (at_ ^ 2 + 2 * r * at_ * bt_ + bt_ ^ 2) := by
        dsimp only [σ2]; ring
      have h1' : ε * (at_ + bt_) ≤ 2 * C * ε ^ 2 := by
        have := mul_le_mul_of_nonneg_left (show at_ + bt_ ≤ 2 * C * ε by linarith) hε_pos.le
        linarith
      have h2' : (σ2 / 4) * (C * ε) ^ 2 ≤ (σ2 / 2) * (at_ ^ 2 + 2 * r * at_ * bt_ + bt_ ^ 2) := by
        have h2a := mul_le_mul_of_nonneg_left hr_quad (show 0 ≤ σ2 / 2 by linarith)
        have h2b := mul_le_mul_of_nonneg_left hsq_ge (show 0 ≤ σ2 / 4 by linarith)
        linarith
      linarith
    have hrem := htPoly12_rem hμ0.le hμ1.le hμ12_0 (hμ12_le.trans hμ1.le)
      hε_pos.le (by linarith) hat0 (by linarith) hbt0 (by linarith)
    have hrem_bd : 12 * (ε * (at_ ^ 2 + bt_ ^ 2) + (at_ + bt_) ^ 3) ≤
        12 * (ε * (2 * (C * ε) ^ 2) + (2 * C * ε) ^ 3) := by
      have h1a : at_ ^ 2 ≤ (C * ε) ^ 2 := pow_le_pow_left₀ hat0 hat_le 2
      have h1b : bt_ ^ 2 ≤ (C * ε) ^ 2 := pow_le_pow_left₀ hbt0 hbt_le 2
      have h1' : ε * (at_ ^ 2 + bt_ ^ 2) ≤ ε * (2 * (C * ε) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
      have h2' : (at_ + bt_) ^ 3 ≤ (2 * C * ε) ^ 3 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 3
      linarith
    linarith [(abs_le.mp hrem).1]
  set u := σ2 * a / ε
  set v := σ2 * b / ε
  have hu_nn : 0 ≤ u := by positivity
  have hv_nn : 0 ≤ v := by positivity
  have hu_le_C : u ≤ C * σ2 := by
    dsimp only [u]; rw [div_le_iff₀ hε_pos]
    have := mul_le_mul_of_nonneg_left hbox.1 hσ2_pos.le; linarith
  have hv_le_C : v ≤ C * σ2 := by
    dsimp only [v]; rw [div_le_iff₀ hε_pos]
    have := mul_le_mul_of_nonneg_left hbox.2 hσ2_pos.le; linarith
  have ha_u : a = ε / σ2 * u := by dsimp only [u]; field_simp [hε_pos.ne', hσ2_pos.ne']
  have hb_v : b = ε / σ2 * v := by dsimp only [v]; field_simp [hε_pos.ne', hσ2_pos.ne']
  have hu_lt : u < 2 * (R + δ / 2) := by
    by_contra hge; push Not at hge
    have hpS : (u, v) ∈ S := ⟨⟨hge, hu_le_C⟩, ⟨hv_nn, hv_le_C⟩⟩
    have hsep := hη0 (u, v) hpS
    dsimp only [g_sep] at hsep
    rcases le_max_iff.mp hsep with h1' | h2'
    · have hP12_le : htPoly12 μ μ12 ε a b ≤ 0 := by
        have heq := htPoly12_eq μ μ12 lam x y hx_pos hy_pos
        rw [heq]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (inv_pos.mpr hx_pos).le (inv_pos.mpr hy_pos).le) (by linarith)
      have hrem := htPoly12_rem hμ0.le hμ1.le hμ12_0 (hμ12_le.trans hμ1.le)
        hε_pos.le (by linarith) ha0 (by linarith) hb0 (by linarith)
      have hmain_eq : -ε * (a + b) + μ * (1 - μ) * (a ^ 2 + b ^ 2) + (μ12 - μ ^ 2) * a * b =
          ε ^ 2 / σ2 * (-(u + v) + (1 / 2) * (u ^ 2 + 2 * r * u * v + v ^ 2)) := by
        rw [hμ12_eq, ha_u, hb_v]; dsimp only [σ2]
        field_simp [hμ0.ne', (show 1 - μ ≠ 0 by linarith)]; ring
      have hrem_bd : 12 * (ε * (a ^ 2 + b ^ 2) + (a + b) ^ 3) ≤
          12 * (ε * (2 * (C * ε) ^ 2) + (2 * C * ε) ^ 3) := by
        have ha2 : a ^ 2 ≤ (C * ε) ^ 2 := pow_le_pow_left₀ ha0 hbox.1 2
        have hb2' : b ^ 2 ≤ (C * ε) ^ 2 := pow_le_pow_left₀ hb0 hbox.2 2
        have h1' : ε * (a ^ 2 + b ^ 2) ≤ ε * (2 * (C * ε) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
        have hab3 : (a + b) ^ 3 ≤ (2 * C * ε) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith [hbox.1, hbox.2]) 3
        linarith
      have hquad_ge : ε ^ 2 / σ2 * η0 ≤
          -ε * (a + b) + μ * (1 - μ) * (a ^ 2 + b ^ 2) + (μ12 - μ ^ 2) * a * b := by
        rw [hmain_eq]
        exact mul_le_mul_of_nonneg_left h1' (div_nonneg (sq_nonneg ε) hσ2_pos.le)
      linarith [(abs_le.mp hrem).1]
    · have hP1_le : htPoly1 μ ν ε a b ≤ 0 := by
        have heq := htPoly1_eq μ ν lam x y hx_pos hy_pos
        rw [heq]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (inv_pos.mpr hx_pos).le (inv_pos.mpr hy_pos).le) (by linarith)
      have hrem := htPoly1_rem hμ0.le hμ1.le (hμ0.le.trans hν_ge) hν1
        hε_pos.le (by linarith) ha0 (by linarith) hb0 (by linarith)
      have hlin : -(ν - μ) * a + μ * b - ε * (a + b) =
          ε / σ2 * (μ * (v - kB * u)) - ε * (a + b) := by
        have hν_eq : ν - μ = kB * μ := (div_mul_cancel₀ _ hμ0.ne').symm
        rw [hν_eq, ha_u, hb_v]; ring
      have hrem_bd : 4 * (a + b) ^ 2 + ε * (a + b) ≤ 4 * (2 * C * ε) ^ 2 + ε * (2 * C * ε) := by
        have h1' : (a + b) ^ 2 ≤ (2 * C * ε) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith [hbox.1, hbox.2]) 2
        have h2' : ε * (a + b) ≤ ε * (2 * C * ε) :=
          mul_le_mul_of_nonneg_left (by linarith [hbox.1, hbox.2]) hε_pos.le
        linarith
      have hlin_ge : ε / σ2 * (μ * η0) ≤ ε / σ2 * (μ * (v - kB * u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2' hμ0.le) (div_nonneg hε_pos.le hσ2_pos.le)
      rw [hlin] at hrem
      linarith [(abs_le.mp hrem).1]
  have hlog_le : Real.log x ≤ a / (1 - a) := by
    have h1' : Real.log x = -Real.log (1 - a) := by
      dsimp only [a]; rw [show 1 - (1 - x⁻¹) = x⁻¹ by ring, Real.log_inv, neg_neg]
    rw [h1']
    have h2' := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - a))
    rw [Real.log_inv] at h2'
    have h3' : (1 - a)⁻¹ - 1 = a / (1 - a) := by field_simp [(by linarith : 1 - a ≠ 0)]; ring
    linarith
  have h2ε_pos : 0 < 2 * ε / σ2 := div_pos (by linarith) hσ2_pos
  rw [div_lt_iff₀ h2ε_pos]
  have ha_div : a / (1 - a) ≤ (ε / σ2 * (2 * (R + δ / 2))) / (1 - C * ε) := by
    have h1ma_ge : 1 - C * ε ≤ 1 - a := by linarith [hbox.1]
    have h1mC_pos : 0 < 1 - C * ε := by linarith
    have ha_le_u : a ≤ ε / σ2 * (2 * (R + δ / 2)) := by
      rw [ha_u]; exact mul_le_mul_of_nonneg_left hu_lt.le (div_nonneg hε_pos.le hσ2_pos.le)
    exact div_le_div₀ (by linarith [ha0]) ha_le_u h1mC_pos h1ma_ge
  have hcalc : (ε / σ2 * (2 * (R + δ / 2))) / (1 - C * ε) =
      (R + δ / 2) / (1 - C * ε) * (2 * ε / σ2) := by ring
  rw [hcalc] at ha_div
  have hstrict := mul_lt_mul_of_pos_right hlog_bd h2ε_pos
  linarith

/-- **Proposition 1 (`prop:ht-lt`), Exact heavy-traffic limit `λ → μ⁻`:**
For any symmetric two-user Bernoulli MPR channel (`μ ∈ (0, 1)`, `ν ∈ [μ, 1]`,
`max(0, 2μ - 1) ≤ μ₁₂ ≤ μ`, `r = (μ₁₂ - μ²) / (2μ(1-μ)) < 1/2`, `k_B = (ν - μ) / μ ≥ 0`)
and any symmetric geometric optimizer `x_sym(λ)` attaining
`max {x ≥ 1 : ∃ y ≥ 1, Φ₁₂(x, y; λ) ≤ 1 ∧ Φ₁(x, y; λ) ≤ 1}`,
the ratio `log(x_sym(λ)) / log(μ(1-λ)/(λ(1-μ)))` converges as `λ → μ⁻` to
`htTargetRatio r k_B` (Regime A ratio if `k_B ≥ (1 - r u_max)/u_max`, Regime B ratio otherwise). -/
theorem prop1_ht_limit {μ ν μ12 : ℝ} {x_sym : ℝ → ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hν_ge : μ ≤ ν) (hν1 : ν ≤ 1)
    (hμ12_0 : 0 ≤ μ12) (hμ12_le : μ12 ≤ μ) (hfree : 2 * μ - 1 ≤ μ12)
    (hr_lt : (μ12 - μ ^ 2) / (2 * μ * (1 - μ)) < 1 / 2)
    (hfeas : ∀ lam ∈ Ioo (0 : ℝ) μ, 1 ≤ x_sym lam ∧
      ∃ y ≥ 1, phi12Gen (bernMgf lam) (bernMgf lam) μ μ μ12 (x_sym lam) y ≤ 1 ∧
        phi1Gen (bernMgf lam) (bernMgf lam) ν (x_sym lam) y ≤ 1)
    (hmax : ∀ lam ∈ Ioo (0 : ℝ) μ, ∀ x y : ℝ, 1 ≤ x → 1 ≤ y →
      phi12Gen (bernMgf lam) (bernMgf lam) μ μ μ12 x y ≤ 1 →
      phi1Gen (bernMgf lam) (bernMgf lam) ν x y ≤ 1 → x ≤ x_sym lam) :
    let r := (μ12 - μ ^ 2) / (2 * μ * (1 - μ))
    let kB := (ν - μ) / μ
    Tendsto (fun lam => Real.log (x_sym lam) / Real.log (μ * (1 - lam) / (lam * (1 - μ))))
      (𝓝[<] μ) (𝓝 (htTargetRatio r kB)) := by
  dsimp only
  set σ2 := 2 * μ * (1 - μ)
  have hσ2_pos : 0 < σ2 := by dsimp only [σ2]; nlinarith
  set r := (μ12 - μ ^ 2) / σ2
  set kB := (ν - μ) / μ
  have hsat_lim : Tendsto (fun lam => Real.log (μ * (1 - lam) / (lam * (1 - μ))) / (2 * (μ - lam) / σ2))
      (𝓝[<] μ) (𝓝 1) := by
    have hderiv : HasDerivAt (fun lam => Real.log (μ * (1 - lam) / (lam * (1 - μ)))) (-(2 / σ2)) μ := by
      have h1 : HasDerivAt (fun lam : ℝ => μ * (1 - lam) / (lam * (1 - μ))) (-(2 / σ2)) μ := by
        have hnum : HasDerivAt (fun lam : ℝ => μ * (1 - lam)) (-μ) μ := by
          have := ((hasDerivAt_const μ (1 : ℝ)).sub (hasDerivAt_id μ)).const_mul μ
          simpa using this
        have hden : HasDerivAt (fun lam : ℝ => lam * (1 - μ)) (1 - μ) μ := by
          simpa using (hasDerivAt_id μ).mul_const (1 - μ)
        have hq := hnum.div hden (mul_pos hμ0 (by linarith : 0 < 1 - μ)).ne'
        convert hq using 1
        dsimp only [σ2]
        field_simp [hμ0.ne', (show 1 - μ ≠ 0 by linarith)]
        ring
      have hval : μ * (1 - μ) / (μ * (1 - μ)) = 1 := div_self (mul_pos hμ0 (by linarith)).ne'
      have hlog := h1.log (by rw [hval]; exact one_ne_zero)
      simpa [hval] using hlog
    have hslope' : Tendsto (fun lam => (Real.log (μ * (1 - lam) / (lam * (1 - μ))) - 0) / (lam - μ))
        (𝓝[<] μ) (𝓝 (-(2 / σ2))) := by
      have hval : Real.log (μ * (1 - μ) / (μ * (1 - μ))) = 0 := by
        rw [div_self (mul_pos hμ0 (by linarith)).ne', Real.log_one]
      have hs := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono μ fun x hx => ne_of_lt (mem_Iio.mp hx))
      refine hs.congr fun lam => ?_
      simp [slope_def_field, hval]
    have hneg_ne : -(2 / σ2) ≠ 0 := neg_ne_zero.mpr (div_pos two_pos hσ2_pos).ne'
    have hscaled : Tendsto (fun lam => ((Real.log (μ * (1 - lam) / (lam * (1 - μ))) - 0) / (lam - μ)) / (-(2 / σ2)))
        (𝓝[<] μ) (𝓝 1) := by
      simpa [div_self hneg_ne] using hslope'.div_const (-(2 / σ2))
    refine hscaled.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hμ0] with lam hlam
    have hε : μ - lam ≠ 0 := by linarith [hlam.2]
    have hε' : lam - μ ≠ 0 := by linarith [hlam.2]
    field_simp [hσ2_pos.ne', hε, hε']
    ring
  have hmain : Tendsto (fun lam => Real.log (x_sym lam) / (2 * (μ - lam) / σ2))
      (𝓝[<] μ) (𝓝 (htTargetRatio r kB)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [prop1_ht_lower hμ0 hμ1 hν_ge hν1 hμ12_0 hμ12_le hfree hr_lt hmax hδ,
      prop1_ht_upper hμ0 hμ1 hν_ge hν1 hμ12_0 hμ12_le hfree hr_lt hfeas hδ] with lam hl hu
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hdiv := hmain.div hsat_lim one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hμ0] with lam hlam
  have hε : 0 < μ - lam := by linarith [hlam.2]
  have h2ε : 2 * (μ - lam) / σ2 ≠ 0 := (div_pos (by linarith) hσ2_pos).ne'
  have hsat_pos : 0 < Real.log (μ * (1 - lam) / (lam * (1 - μ))) := by
    apply Real.log_pos
    rw [one_lt_div (mul_pos hlam.1 (by linarith))]
    nlinarith [hlam.2]
  dsimp only [Pi.div_apply]
  field_simp [h2ε, hsat_pos.ne']

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
