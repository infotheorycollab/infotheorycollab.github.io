import InfoTheory.PaperProofs.BosonicGaussianMixtureThresholdsSupport.Thresholds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Theorem 3(b): exact global two-crossing characterization of x_*^{amp}(G) vs x_G(G)
across G ∈ (1, ∞), including the rational parametrization, degree-5 polynomial root
counting, exact brackets N₂ ∈ (0.4392604, 0.4392605) and G₂ ∈ (1.702221, 1.702222),
and high-gain asymptotics x_*^{amp}(G) → 1/4 and x_G(G) ln(G - 1) → 1. -/

namespace InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds

open Filter
open scoped Topology

noncomputable section

/-- Natural-log bosonic thermal entropy g_nat(N) = (N + 1) ln(N + 1) - N ln N = (ln 2) g(N). -/
def gNat (N : ℝ) : ℝ := (N + 1) * Real.log (N + 1) - N * Real.log N

/-- Bosonic thermal entropy g(N) in bits. -/
def bosonicEntropy (N : ℝ) : ℝ := gNat N / Real.log 2

/-- Rational parametrization of excess gain k = G - 1 along the x_*^{amp}(G) curve. -/
def kStar (N : ℝ) : ℝ := (3 * N + 1) / (4 * N * (2 * N + 1))

/-- Rational parametrization of gain G = 1 + k_*(N). -/
def GStar (N : ℝ) : ℝ := 1 + kStar N

/-- Sign function Ψ(N) = (ln 2) g(N) - ln(G_*(N) / k_*(N)). -/
def Psi (N : ℝ) : ℝ := gNat N - Real.log ((8 * N ^ 2 + 7 * N + 1) / (3 * N + 1))

/-- First derivative Ψ'(N) on (0, ∞). -/
def PsiDeriv (N : ℝ) : ℝ :=
  Real.log (1 + 1 / N) - (16 * N + 7) / (8 * N ^ 2 + 7 * N + 1) + 3 / (3 * N + 1)

/-- Degree-5 numerator polynomial P(N) of Ψ''(N). -/
def descartesPoly (N : ℝ) : ℝ :=
  -48 * N ^ 5 - 41 * N ^ 4 + 68 * N ^ 3 + 50 * N ^ 2 + 4 * N - 1

/-- Rational identity G_*(N) / k_*(N) = (8N² + 7N + 1) / (3N + 1). -/
theorem GStar_div_kStar {N : ℝ} (hN : 0 < N) :
    GStar N / kStar N = (8 * N ^ 2 + 7 * N + 1) / (3 * N + 1) := by
  unfold GStar kStar
  have h1 : 0 < 3 * N + 1 := by positivity
  have h2 : 0 < 4 * N * (2 * N + 1) := by positivity
  field_simp [h1.ne', h2.ne']
  ring

/-- Along the parametrization k = k_*(N), we have x_*^{amp}(1 + k_*(N)) = k_*(N) * N. -/
theorem amplifierThreshold_kStar {N : ℝ} (hN : 0 < N) :
    amplifierThreshold (kStar N) = kStar N * N := by
  have hk : 0 < kStar N := by unfold kStar; positivity
  have hquad : 8 * (kStar N * N) ^ 2 + (4 * kStar N - 3) * (kStar N * N) - kStar N = 0 := by
    unfold kStar
    have h2 : 0 < 4 * N * (2 * N + 1) := by positivity
    field_simp [h2.ne']
    ring
  let q := 16 * kStar N ^ 2 + 8 * kStar N + 9
  let r := Real.sqrt q
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hsq : r ^ 2 = q := Real.sq_sqrt hq
  have hsmall : |4 * kStar N - 3| < r := (sq_lt_sq₀ (abs_nonneg _) hr).mp (by
    rw [sq_abs, hsq]; dsimp [q]; nlinarith)
  have hkn : 0 < kStar N * N := mul_pos hk hN
  have hpos : 0 < 16 * (kStar N * N) + 4 * kStar N - 3 + r := by
    linarith [(abs_lt.mp hsmall).1]
  have hprod :
      (16 * (kStar N * N) + 4 * kStar N - 3 - r) * (16 * (kStar N * N) + 4 * kStar N - 3 + r) =
        32 * (8 * (kStar N * N) ^ 2 + (4 * kStar N - 3) * (kStar N * N) - kStar N) := by
    dsimp [q] at hsq
    nlinarith only [hsq]
  rw [hquad, mul_zero] at hprod
  have hzero : 16 * (kStar N * N) + 4 * kStar N - 3 - r = 0 :=
    (mul_eq_zero.mp hprod).resolve_right hpos.ne'
  unfold amplifierThreshold
  change (3 - 4 * kStar N + r) / 16 = kStar N * N
  linarith

/-- kStar is strictly decreasing on (0, ∞). -/
theorem kStar_strictAnti : StrictAntiOn kStar (Set.Ioi 0) := by
  have hd : ∀ N > (0 : ℝ), HasDerivAt kStar
      (-(24 * N ^ 2 + 16 * N + 4) / (4 * N * (2 * N + 1)) ^ 2) N := by
    intro N hN
    have hden : 0 < 4 * N * (2 * N + 1) := by positivity
    have hnum : HasDerivAt (fun x : ℝ => 3 * x + 1) 3 N := by
      simpa using ((hasDerivAt_id' N).const_mul 3).fun_add (hasDerivAt_const N (1 : ℝ))
    have hden_d : HasDerivAt (fun x : ℝ => 4 * x * (2 * x + 1)) (16 * N + 4) N := by
      have h1 : HasDerivAt (fun x : ℝ => 4 * x) 4 N := by simpa using (hasDerivAt_id' N).const_mul 4
      have h2 : HasDerivAt (fun x : ℝ => 2 * x + 1) 2 N := by
        simpa using ((hasDerivAt_id' N).const_mul 2).fun_add (hasDerivAt_const N (1 : ℝ))
      convert h1.fun_mul h2 using 1; ring
    have h := hnum.fun_div hden_d hden.ne'
    change HasDerivAt (fun x => (3 * x + 1) / (4 * x * (2 * x + 1))) _ N
    convert h using 1; ring
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun N hN => (hd N hN).continuousAt.continuousWithinAt) ?_
  intro N hN
  rw [interior_Ioi] at hN
  have hN0 : 0 < N := hN
  rw [(hd N hN0).deriv]
  exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos (by positivity))

/-- kStar maps (0, ∞) onto (0, ∞): for every k > 0 there exists a unique N > 0 with kStar N = k. -/
theorem kStar_surjOn {k : ℝ} (hk : 0 < k) : ∃! N : ℝ, 0 < N ∧ kStar N = k := by
  let disc := (4 * k - 3) ^ 2 + 32 * k
  have hdisc : 0 < disc := by dsimp [disc]; positivity
  let N₀ := (3 - 4 * k + Real.sqrt disc) / (16 * k)
  have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc.le
  have hlt : |4 * k - 3| < Real.sqrt disc := (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by
    rw [sq_abs, hsq]; dsimp [disc]; nlinarith)
  have hN₀_pos : 0 < N₀ := by
    dsimp [N₀]
    exact div_pos (by linarith [(abs_lt.mp hlt).2]) (by positivity)
  have hN₀_eq : kStar N₀ = k := by
    have hquad : 8 * k * N₀ ^ 2 + (4 * k - 3) * N₀ - 1 = 0 := by
      dsimp [N₀]
      have hk16 : 16 * k ≠ 0 := by positivity
      field_simp [hk16]
      dsimp [disc] at hsq
      nlinarith only [hsq]
    unfold kStar
    have hden : 0 < 4 * N₀ * (2 * N₀ + 1) := by positivity
    rw [div_eq_iff hden.ne']
    linarith
  refine ⟨N₀, ⟨hN₀_pos, hN₀_eq⟩, ?_⟩
  rintro N ⟨hN, hNk⟩
  exact kStar_strictAnti.injOn hN hN₀_pos (hNk.trans hN₀_eq.symm)

/-- Derivative of gNat on (0, ∞). -/
theorem hasDerivAt_gNat {N : ℝ} (hN : 0 < N) :
    HasDerivAt gNat (Real.log (N + 1) - Real.log N) N := by
  have hN1 : 0 < N + 1 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => (x + 1) * Real.log (x + 1)) (Real.log (N + 1) + 1) N := by
    have ha : HasDerivAt (fun x : ℝ => x + 1) 1 N := by
      simpa using (hasDerivAt_id' N).fun_add (hasDerivAt_const N (1 : ℝ))
    have hb : HasDerivAt (fun x : ℝ => Real.log (x + 1)) (1 / (N + 1)) N := by
      simpa [div_eq_mul_inv] using ha.log hN1.ne'
    convert ha.fun_mul hb using 1
    field_simp [hN1.ne']
  have h2 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log N + 1) N := by
    convert (hasDerivAt_id' N).fun_mul (Real.hasDerivAt_log hN.ne') using 1
    field_simp [hN.ne']
  change HasDerivAt (fun x => (x + 1) * Real.log (x + 1) - x * Real.log x) _ N
  convert h1.fun_sub h2 using 1
  ring

/-- gNat is strictly increasing on (0, ∞). -/
theorem gNat_strictMono : StrictMonoOn gNat (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun N hN => (hasDerivAt_gNat hN).continuousAt.continuousWithinAt) ?_
  intro N hN
  rw [interior_Ioi] at hN
  have hN0 : 0 < N := hN
  rw [(hasDerivAt_gNat hN0).deriv]
  exact sub_pos.mpr (Real.log_lt_log hN0 (by linarith))

/-- Exact equivalence: at k = k_*(N) (G = G_*(N)), the multimode Gaussian threshold x_G
satisfies x_G < x_*^{amp}(G) ↔ Ψ(N) > 0, and x_G = x_*^{amp}(G) ↔ Ψ(N) = 0. -/
theorem threshold_comparison_iff_Psi {N xG : ℝ} (hN : 0 < N) (hxG : 0 < xG)
    (hGdef : bosonicEntropy (xG / kStar N) = Real.logb 2 (GStar N / kStar N)) :
    (xG < amplifierThreshold (kStar N) ↔ 0 < Psi N) ∧
    (xG = amplifierThreshold (kStar N) ↔ Psi N = 0) := by
  have hk : 0 < kStar N := by unfold kStar; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNG : 0 < xG / kStar N := div_pos hxG hk
  have hgEq : gNat (xG / kStar N) = Real.log ((8 * N ^ 2 + 7 * N + 1) / (3 * N + 1)) := by
    unfold bosonicEntropy at hGdef
    rw [Real.logb, GStar_div_kStar hN] at hGdef
    exact (div_left_inj' hlog2.ne').mp hGdef
  rw [amplifierThreshold_kStar hN]
  constructor
  · constructor
    · intro hlt
      have hdiv : xG / kStar N < N := (div_lt_iff₀ hk).mpr (by linarith)
      have hmono : gNat (xG / kStar N) < gNat N := gNat_strictMono hNG hN hdiv
      unfold Psi; linarith
    · intro hpos
      unfold Psi at hpos
      have hmono : gNat (xG / kStar N) < gNat N := by linarith
      have hdiv : xG / kStar N < N := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hgt
        · rw [← heq] at hmono; exact lt_irrefl _ hmono
        · exact lt_asymm hmono (gNat_strictMono hN hNG hgt)
      have := (div_lt_iff₀ hk).mp hdiv
      linarith
  · constructor
    · intro heq
      have hdiv : xG / kStar N = N := by rw [heq]; field_simp [hk.ne']
      unfold Psi; rw [← hgEq, hdiv, sub_self]
    · intro hzero
      unfold Psi at hzero
      have heq : gNat (xG / kStar N) = gNat N := by linarith
      have hdiv : xG / kStar N = N := gNat_strictMono.injOn hNG hN heq
      have := (div_eq_iff hk.ne').mp hdiv
      linarith

/-- Exact zero at N = 1 (corresponding to G = 4/3, x = 1/3). -/
theorem Psi_at_one : Psi 1 = 0 := by
  unfold Psi gNat
  have h1 : (8 * (1 : ℝ) ^ 2 + 7 * 1 + 1) / (3 * 1 + 1) = 4 := by norm_num
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  rw [h1, h4, Real.log_one]; ring

/-- Derivative of Psi on (0, ∞). -/
theorem hasDerivAt_Psi {N : ℝ} (hN : 0 < N) : HasDerivAt Psi (PsiDeriv N) N := by
  have hN1 : 0 < N + 1 := by linarith
  have hQ : 0 < 8 * N ^ 2 + 7 * N + 1 := by positivity
  have hL : 0 < 3 * N + 1 := by positivity
  have hg : HasDerivAt gNat (Real.log (1 + 1 / N)) N := by
    convert hasDerivAt_gNat hN using 1
    rw [show 1 + 1 / N = (N + 1) / N by field_simp [hN.ne'], Real.log_div hN1.ne' hN.ne']
  have hlogQ : HasDerivAt (fun x => Real.log (8 * x ^ 2 + 7 * x + 1))
      ((16 * N + 7) / (8 * N ^ 2 + 7 * N + 1)) N := by
    have hp : HasDerivAt (fun x : ℝ => 8 * x ^ 2 + 7 * x + 1) (16 * N + 7) N := by
      have h1 : HasDerivAt (fun x : ℝ => 8 * x ^ 2) (16 * N) N := by
        convert (hasDerivAt_pow 2 N).const_mul 8 using 1; ring
      have h2 : HasDerivAt (fun x : ℝ => 7 * x) 7 N := by
        simpa using (hasDerivAt_id' N).const_mul 7
      simpa using (h1.fun_add h2).fun_add (hasDerivAt_const N (1 : ℝ))
    simpa [div_eq_mul_inv] using hp.log hQ.ne'
  have hlogL : HasDerivAt (fun x => Real.log (3 * x + 1)) (3 / (3 * N + 1)) N := by
    have hp : HasDerivAt (fun x : ℝ => 3 * x + 1) 3 N := by
      simpa using ((hasDerivAt_id' N).const_mul 3).fun_add (hasDerivAt_const N (1 : ℝ))
    simpa [div_eq_mul_inv] using hp.log hL.ne'
  have hlog_eq : ∀ᶠ x in 𝓝 N,
      Real.log ((8 * x ^ 2 + 7 * x + 1) / (3 * x + 1)) =
        Real.log (8 * x ^ 2 + 7 * x + 1) - Real.log (3 * x + 1) := by
    filter_upwards [eventually_gt_nhds hN] with x hx
    exact Real.log_div (by positivity) (by positivity)
  have hlog_d : HasDerivAt (fun x => Real.log ((8 * x ^ 2 + 7 * x + 1) / (3 * x + 1)))
      ((16 * N + 7) / (8 * N ^ 2 + 7 * N + 1) - 3 / (3 * N + 1)) N :=
    (hlogQ.fun_sub hlogL).congr_of_eventuallyEq hlog_eq
  have h := hg.fun_sub hlog_d
  change HasDerivAt (fun x => gNat x - Real.log ((8 * x ^ 2 + 7 * x + 1) / (3 * x + 1))) _ N
  convert h using 1
  unfold PsiDeriv; ring

/-- Second derivative of Psi on (0, ∞): Ψ''(N) = P(N) / (N(N+1)(8N²+7N+1)²(3N+1)²). -/
theorem hasDerivAt_PsiDeriv {N : ℝ} (hN : 0 < N) :
    HasDerivAt PsiDeriv
      (descartesPoly N / (N * (N + 1) * (8 * N ^ 2 + 7 * N + 1) ^ 2 * (3 * N + 1) ^ 2)) N := by
  have hN1 : 0 < N + 1 := by linarith
  have hQ : 0 < 8 * N ^ 2 + 7 * N + 1 := by positivity
  have hL : 0 < 3 * N + 1 := by positivity
  have h1 : HasDerivAt (fun x => Real.log (1 + 1 / x)) (-1 / (N * (N + 1))) N := by
    have hinv : HasDerivAt (fun x : ℝ => 1 + 1 / x) (-(N ^ 2)⁻¹) N := by
      simpa [one_div] using (hasDerivAt_const N (1 : ℝ)).fun_add (hasDerivAt_inv hN.ne')
    have hpos : 0 < 1 + 1 / N := by positivity
    convert hinv.log hpos.ne' using 1
    field_simp [hN.ne', hN1.ne']
  have h2 : HasDerivAt (fun x => (16 * x + 7) / (8 * x ^ 2 + 7 * x + 1))
      (-(128 * N ^ 2 + 112 * N + 33) / (8 * N ^ 2 + 7 * N + 1) ^ 2) N := by
    have ha : HasDerivAt (fun x : ℝ => 16 * x + 7) 16 N := by
      simpa using ((hasDerivAt_id' N).const_mul 16).fun_add (hasDerivAt_const N (7 : ℝ))
    have hb : HasDerivAt (fun x : ℝ => 8 * x ^ 2 + 7 * x + 1) (16 * N + 7) N := by
      have ha1 : HasDerivAt (fun x : ℝ => 8 * x ^ 2) (16 * N) N := by
        convert (hasDerivAt_pow 2 N).const_mul 8 using 1; ring
      have ha2 : HasDerivAt (fun x : ℝ => 7 * x) 7 N := by
        simpa using (hasDerivAt_id' N).const_mul 7
      simpa using (ha1.fun_add ha2).fun_add (hasDerivAt_const N (1 : ℝ))
    convert ha.fun_div hb hQ.ne' using 1; ring
  have h3 : HasDerivAt (fun x => 3 / (3 * x + 1)) (-9 / (3 * N + 1) ^ 2) N := by
    have hb : HasDerivAt (fun x : ℝ => 3 * x + 1) 3 N := by
      simpa using ((hasDerivAt_id' N).const_mul 3).fun_add (hasDerivAt_const N (1 : ℝ))
    convert (hasDerivAt_const N (3 : ℝ)).fun_div hb hL.ne' using 1; ring
  have h := (h1.fun_sub h2).fun_add h3
  change HasDerivAt (fun x => Real.log (1 + 1 / x) - (16 * x + 7) / (8 * x ^ 2 + 7 * x + 1) +
    3 / (3 * x + 1)) _ N
  convert h using 1
  unfold descartesPoly
  field_simp [hN.ne', hN1.ne', hQ.ne', hL.ne']
  ring

/-- Exact root structure of P(N) on (0, ∞): there exist unique 0 < r₁ < 1/2 < 1 < r₂
such that P < 0 on (0, r₁), P > 0 on (r₁, r₂), and P < 0 on (r₂, ∞). -/
theorem descartesPoly_two_positive_roots :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < 1 / 2 ∧ 1 < r₂ ∧
      descartesPoly r₁ = 0 ∧ descartesPoly r₂ = 0 ∧
      (∀ x, 0 < x → x < r₁ → descartesPoly x < 0) ∧
      (∀ x, r₁ < x → x < r₂ → 0 < descartesPoly x) ∧
      (∀ x, r₂ < x → descartesPoly x < 0) := by
  let P1 : ℝ → ℝ := fun x => -240 * x ^ 4 - 164 * x ^ 3 + 204 * x ^ 2 + 100 * x + 4
  let P2 : ℝ → ℝ := fun x => -960 * x ^ 3 - 492 * x ^ 2 + 408 * x + 100
  let P3 : ℝ → ℝ := fun x => -2880 * x ^ 2 - 984 * x + 408
  have hP_d : ∀ x, HasDerivAt descartesPoly (P1 x) x := by
    intro x; unfold descartesPoly; dsimp [P1]
    have h := ((((((hasDerivAt_pow 5 x).const_mul (-48)).fun_sub
      ((hasDerivAt_pow 4 x).const_mul 41)).fun_add
      ((hasDerivAt_pow 3 x).const_mul 68)).fun_add
      ((hasDerivAt_pow 2 x).const_mul 50)).fun_add
      ((hasDerivAt_id' x).const_mul 4)).fun_sub (hasDerivAt_const x (1 : ℝ))
    convert h using 1; ring
  have hP1_d : ∀ x, HasDerivAt P1 (P2 x) x := by
    intro x; dsimp [P1, P2]
    have h := (((((hasDerivAt_pow 4 x).const_mul (-240)).fun_sub
      ((hasDerivAt_pow 3 x).const_mul 164)).fun_add
      ((hasDerivAt_pow 2 x).const_mul 204)).fun_add
      ((hasDerivAt_id' x).const_mul 100)).fun_add (hasDerivAt_const x (4 : ℝ))
    convert h using 1; ring
  have hP2_d : ∀ x, HasDerivAt P2 (P3 x) x := by
    intro x; dsimp [P2, P3]
    have h := ((((hasDerivAt_pow 3 x).const_mul (-960)).fun_sub
      ((hasDerivAt_pow 2 x).const_mul 492)).fun_add
      ((hasDerivAt_id' x).const_mul 408)).fun_add (hasDerivAt_const x (100 : ℝ))
    convert h using 1; ring
  have hP3_anti : StrictAntiOn P3 (Set.Ici 0) := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    dsimp [P3]; nlinarith
  have hP3_root : ∃ a₃ ∈ Set.Ioo (0 : ℝ) 1, P3 a₃ = 0 := by
    have hcont : ContinuousOn P3 (Set.Icc 0 1) := by dsimp [P3]; fun_prop
    have h0 : P3 0 = 408 := by dsimp [P3]; norm_num
    have h1 : P3 1 = -3456 := by dsimp [P3]; norm_num
    have hmem : (0 : ℝ) ∈ Set.Icc (P3 1) (P3 0) := by rw [h0, h1]; norm_num
    rcases intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem with ⟨a, ha, ha0⟩
    exact ⟨a, ⟨lt_of_le_of_ne ha.1 (by rintro rfl; linarith),
      lt_of_le_of_ne ha.2 (by rintro rfl; linarith)⟩, ha0⟩
  rcases hP3_root with ⟨a₃, ⟨ha₃0, ha₃1⟩, hP3a₃⟩
  have hP2_inc : StrictMonoOn P2 (Set.Icc 0 a₃) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 a₃)
      (fun x _ => (hP2_d x).continuousAt.continuousWithinAt) ?_
    intro x hx; rw [interior_Icc] at hx; rw [(hP2_d x).deriv, ← hP3a₃]
    exact hP3_anti hx.1.le ha₃0.le hx.2
  have hP2_dec : StrictAntiOn P2 (Set.Ici a₃) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici a₃)
      (fun x _ => (hP2_d x).continuousAt.continuousWithinAt) ?_
    intro x hx; rw [interior_Ici] at hx; rw [(hP2_d x).deriv, ← hP3a₃]
    exact hP3_anti ha₃0.le (ha₃0.le.trans hx.le) hx
  have hP2_pos_a₃ : 0 < P2 a₃ := by
    have h0 : P2 0 = 100 := by dsimp [P2]; norm_num
    linarith [hP2_inc ⟨le_rfl, ha₃0.le⟩ ⟨ha₃0.le, le_rfl⟩ ha₃0]
  have hP2_at_1 : P2 1 < 0 := by dsimp [P2]; norm_num
  have hP2_root : ∃ a₂ ∈ Set.Ioo a₃ 1, P2 a₂ = 0 := by
    have hcont : ContinuousOn P2 (Set.Icc a₃ 1) := fun x _ => (hP2_d x).continuousAt.continuousWithinAt
    rcases intermediate_value_Icc' ha₃1.le hcont ⟨hP2_at_1.le, hP2_pos_a₃.le⟩ with ⟨a, ha, ha0⟩
    exact ⟨a, ⟨lt_of_le_of_ne ha.1 (by rintro rfl; linarith),
      lt_of_le_of_ne ha.2 (by rintro rfl; linarith)⟩, ha0⟩
  rcases hP2_root with ⟨a₂, ⟨ha₂_gt, ha₂_lt⟩, hP2a₂⟩
  have ha₂0 : 0 < a₂ := ha₃0.trans ha₂_gt
  have hP2_pos : ∀ x, 0 ≤ x → x < a₂ → 0 < P2 x := by
    intro x hx0 hxa₂
    by_cases hxa₃ : x ≤ a₃
    · have h0 : P2 0 = 100 := by dsimp [P2]; norm_num
      rcases eq_or_lt_of_le hx0 with rfl | hpos
      · linarith
      · linarith [hP2_inc ⟨le_rfl, ha₃0.le⟩ ⟨hx0, hxa₃⟩ hpos]
    · push Not at hxa₃; rw [← hP2a₂]; exact hP2_dec hxa₃.le ha₂_gt.le hxa₂
  have hP2_neg : ∀ x, a₂ < x → P2 x < 0 := by
    intro x hxa₂; rw [← hP2a₂]; exact hP2_dec ha₂_gt.le (ha₂_gt.le.trans hxa₂.le) hxa₂
  have hP1_inc : StrictMonoOn P1 (Set.Icc 0 a₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 a₂)
      (fun x _ => (hP1_d x).continuousAt.continuousWithinAt) ?_
    intro x hx; rw [interior_Icc] at hx; rw [(hP1_d x).deriv]; exact hP2_pos x hx.1.le hx.2
  have hP1_dec : StrictAntiOn P1 (Set.Ici a₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici a₂)
      (fun x _ => (hP1_d x).continuousAt.continuousWithinAt) ?_
    intro x hx; rw [interior_Ici] at hx; rw [(hP1_d x).deriv]; exact hP2_neg x hx
  have hP1_pos_a₂ : 0 < P1 a₂ := by
    have h0 : P1 0 = 4 := by dsimp [P1]; norm_num
    linarith [hP1_inc ⟨le_rfl, ha₂0.le⟩ ⟨ha₂0.le, le_rfl⟩ ha₂0]
  have hP1_at_1 : P1 1 < 0 := by dsimp [P1]; norm_num
  have hP1_root : ∃ a₁ ∈ Set.Ioo a₂ 1, P1 a₁ = 0 := by
    have hcont : ContinuousOn P1 (Set.Icc a₂ 1) := fun x _ => (hP1_d x).continuousAt.continuousWithinAt
    rcases intermediate_value_Icc' ha₂_lt.le hcont ⟨hP1_at_1.le, hP1_pos_a₂.le⟩ with ⟨a, ha, ha0⟩
    exact ⟨a, ⟨lt_of_le_of_ne ha.1 (by rintro rfl; linarith),
      lt_of_le_of_ne ha.2 (by rintro rfl; linarith)⟩, ha0⟩
  rcases hP1_root with ⟨a₁, ⟨ha₁_gt, ha₁_lt⟩, hP1a₁⟩
  have ha₁0 : 0 < a₁ := ha₂0.trans ha₁_gt
  have hP1_pos : ∀ x, 0 ≤ x → x < a₁ → 0 < P1 x := by
    intro x hx0 hxa₁
    by_cases hxa₂ : x ≤ a₂
    · have h0 : P1 0 = 4 := by dsimp [P1]; norm_num
      rcases eq_or_lt_of_le hx0 with rfl | hpos
      · linarith
      · linarith [hP1_inc ⟨le_rfl, ha₂0.le⟩ ⟨hx0, hxa₂⟩ hpos]
    · push Not at hxa₂; rw [← hP1a₁]; exact hP1_dec hxa₂.le ha₁_gt.le hxa₁
  have hP1_neg : ∀ x, a₁ < x → P1 x < 0 := by
    intro x hxa₁; rw [← hP1a₁]; exact hP1_dec ha₁_gt.le (ha₁_gt.le.trans hxa₁.le) hxa₁
  have hP_inc : StrictMonoOn descartesPoly (Set.Icc 0 a₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 a₁)
      (fun x _ => (hP_d x).continuousAt.continuousWithinAt) ?_
    intro x hx; rw [interior_Icc] at hx; rw [(hP_d x).deriv]; exact hP1_pos x hx.1.le hx.2
  have hP_dec : StrictAntiOn descartesPoly (Set.Ici a₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici a₁)
      (fun x _ => (hP_d x).continuousAt.continuousWithinAt) ?_
    intro x hx; rw [interior_Ici] at hx; rw [(hP_d x).deriv]; exact hP1_neg x hx
  have hP0 : descartesPoly 0 = -1 := by unfold descartesPoly; norm_num
  have hPhalf : descartesPoly (1 / 2) = 287 / 16 := by unfold descartesPoly; norm_num
  have hP1val : descartesPoly 1 = 32 := by unfold descartesPoly; norm_num
  have hP2val : descartesPoly 2 = -1441 := by unfold descartesPoly; norm_num
  have ha₁_gt_half : 1 / 2 < a₁ := by
    by_contra hle; push Not at hle
    have hP1half : P1 (1 / 2) = 139 / 2 := by dsimp [P1]; norm_num
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hP1a₁; linarith
    · linarith [hP1_neg (1 / 2) hlt]
  have hr₁_ex : ∃ r₁ ∈ Set.Ioo (0 : ℝ) (1 / 2), descartesPoly r₁ = 0 := by
    have hcont : ContinuousOn descartesPoly (Set.Icc 0 (1 / 2)) :=
      fun x _ => (hP_d x).continuousAt.continuousWithinAt
    have hmem : (0 : ℝ) ∈ Set.Icc (descartesPoly 0) (descartesPoly (1 / 2)) := by
      rw [hP0, hPhalf]; norm_num
    rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont hmem with ⟨r, hr, hr0⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hr.2 (by rintro rfl; linarith)⟩, hr0⟩
  have hr₂_ex : ∃ r₂ ∈ Set.Ioo (1 : ℝ) 2, descartesPoly r₂ = 0 := by
    have hcont : ContinuousOn descartesPoly (Set.Icc 1 2) :=
      fun x _ => (hP_d x).continuousAt.continuousWithinAt
    have hmem : (0 : ℝ) ∈ Set.Icc (descartesPoly 2) (descartesPoly 1) := by
      rw [hP1val, hP2val]; norm_num
    rcases intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hcont hmem with ⟨r, hr, hr0⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hr.2 (by rintro rfl; linarith)⟩, hr0⟩
  rcases hr₁_ex with ⟨r₁, ⟨hr₁0, hr₁half⟩, hPr₁⟩
  rcases hr₂_ex with ⟨r₂, ⟨hr₂1, hr₂2⟩, hPr₂⟩
  have hr₁_lt_a₁ : r₁ < a₁ := hr₁half.trans ha₁_gt_half
  have ha₁_lt_r₂ : a₁ < r₂ := ha₁_lt.trans hr₂1
  refine ⟨r₁, r₂, hr₁0, hr₁half, hr₂1, hPr₁, hPr₂, ?_, ?_, ?_⟩
  · intro x hx0 hxr₁; rw [← hPr₁]
    exact hP_inc ⟨hx0.le, hxr₁.le.trans hr₁_lt_a₁.le⟩ ⟨hr₁0.le, hr₁_lt_a₁.le⟩ hxr₁
  · intro x hxr₁ hxr₂
    by_cases hxa₁ : x ≤ a₁
    · rw [← hPr₁]
      exact hP_inc ⟨hr₁0.le, hr₁_lt_a₁.le⟩ ⟨hr₁0.le.trans hxr₁.le, hxa₁⟩ hxr₁
    · push Not at hxa₁; rw [← hPr₂]
      exact hP_dec hxa₁.le ha₁_lt_r₂.le hxr₂
  · intro x hxr₂; rw [← hPr₂]
    exact hP_dec ha₁_lt_r₂.le (ha₁_lt_r₂.le.trans hxr₂.le) hxr₂

/-- Elementary Taylor bounds for log((1+t)/(1-t)) on [0, 1). -/
theorem log_one_add_div_one_sub_bounds (K : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (∑ j ∈ Finset.range K, t ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ≤
      Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (∑ j ∈ Finset.range K, t ^ (2 * j + 1) / (2 * j + 1 : ℝ)) +
        2 * t ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)) := by
  let S : ℝ → ℝ := fun x => 2 * ∑ j ∈ Finset.range K, x ^ (2 * j + 1) / (2 * j + 1 : ℝ)
  let R : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - S x
  have hS_d : ∀ x : ℝ, HasDerivAt S (2 * ∑ j ∈ Finset.range K, x ^ (2 * j)) x := by
    intro x
    have hsum : HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range K, y ^ (2 * j + 1) / (2 * j + 1 : ℝ))
        (∑ j ∈ Finset.range K, x ^ (2 * j)) x := by
      have hterm : ∀ j ∈ Finset.range K,
          HasDerivAt (fun y : ℝ => y ^ (2 * j + 1) / (2 * j + 1 : ℝ)) (x ^ (2 * j)) x := by
        intro j _
        have h := (hasDerivAt_pow (2 * j + 1) x).div_const (2 * j + 1 : ℝ)
        convert h using 1
        have hne : (2 * j + 1 : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hne]
      simpa using HasDerivAt.fun_sum hterm
    simpa [S] using hsum.const_mul 2
  have hR_d : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt R (2 * x ^ (2 * K) / (1 - x ^ 2)) x := by
    intro x hx
    have h1m : 0 < 1 - x := sub_pos.mpr hx.2
    have h1p : 0 < 1 + x := by linarith [hx.1]
    have h1sq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hlog : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := by
      have ha : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
      have hb : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      have hdiv : HasDerivAt (fun y => (1 + y) / (1 - y)) (2 / (1 - x) ^ 2) x := by
        convert ha.fun_div hb h1m.ne' using 1; ring
      have hl := hdiv.log (div_pos h1p h1m).ne'
      convert hl using 1
      field_simp [h1m.ne', h1p.ne', h1sq]; ring
    have hgeom : (∑ j ∈ Finset.range K, x ^ (2 * j)) * (1 - x ^ 2) = 1 - x ^ (2 * K) := by
      have h := geom_sum_mul (x ^ 2) K
      have hpow : ∀ j, (x ^ 2) ^ j = x ^ (2 * j) := fun j => by rw [← pow_mul]
      simp_rw [hpow] at h
      linarith
    change HasDerivAt (fun y => Real.log ((1 + y) / (1 - y)) - S y) _ x
    convert hlog.fun_sub (hS_d x) using 1
    field_simp [h1sq]; linarith
  have hR0 : R 0 = 0 := by
    dsimp [R, S]
    have hsum : (∑ j ∈ Finset.range K, (0 : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [zero_pow (by omega), zero_div]
    rw [hsum]; norm_num
  have hR_cont : ContinuousOn R (Set.Icc 0 t) := fun x hx =>
    (hR_d x ⟨hx.1, hx.2.trans_lt ht1⟩).continuousAt.continuousWithinAt
  constructor
  · have hmono : MonotoneOn R (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hR_cont ?_ ?_
      · intro x hx; rw [interior_Icc] at hx
        exact (hR_d x ⟨hx.1.le, hx.2.trans ht1⟩).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        have hx0 : 0 < x := hx.1
        have hx1 : x < 1 := hx.2.trans ht1
        rw [(hR_d x ⟨hx0.le, hx1⟩).deriv]
        exact div_nonneg (by positivity) (by nlinarith)
    have hle := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    rw [hR0] at hle; dsimp [R, S] at hle; linarith
  · let g : ℝ → ℝ := fun x => 2 * x ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)) - R x
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
    have hg_d : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt g (2 * x ^ (2 * K) / (1 - t ^ 2) - 2 * x ^ (2 * K) / (1 - x ^ 2)) x := by
      intro x hx
      have hp : HasDerivAt (fun y : ℝ => 2 * y ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)))
          (2 * x ^ (2 * K) / (1 - t ^ 2)) x := by
        have h := ((hasDerivAt_pow (2 * K + 1) x).const_mul 2).div_const
          ((2 * K + 1 : ℝ) * (1 - t ^ 2))
        convert h using 1
        have hne : (2 * K + 1 : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hne, h1t2.ne']
      exact hp.fun_sub (hR_d x ⟨hx.1, hx.2.trans_lt ht1⟩)
    have hmono : MonotoneOn g (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun x hx => (hg_d x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hg_d x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
      intro x hx; rw [interior_Icc] at hx
      have hx0 : 0 < x := hx.1
      have hxt : x < t := hx.2
      rw [(hg_d x ⟨hx0.le, hxt.le⟩).deriv]
      have hle : 1 - t ^ 2 ≤ 1 - x ^ 2 := by nlinarith
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) h1t2 hle)
    have hg0 : g 0 = 0 := by
      dsimp [g]; rw [hR0, zero_pow (by omega), mul_zero, zero_div, sub_zero]
    have hle := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    rw [hg0] at hle; dsimp [g, R, S] at hle; linarith

/-- Helper: log bounds for any x ≥ 1 via t = (x - 1)/(x + 1). -/
theorem log_bounds_of_one_le (K : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    let t := (x - 1) / (x + 1)
    2 * (∑ j ∈ Finset.range K, t ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ≤ Real.log x ∧
    Real.log x ≤
      2 * (∑ j ∈ Finset.range K, t ^ (2 * j + 1) / (2 * j + 1 : ℝ)) +
        2 * t ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)) := by
  intro t
  have hx0 : 0 < x + 1 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hx0.le
  have ht1 : t < 1 := (div_lt_one hx0).mpr (by linarith)
  have heq : (1 + t) / (1 - t) = x := by
    dsimp [t]; field_simp [hx0.ne']; ring
  simpa [heq] using log_one_add_div_one_sub_bounds K ht0 ht1

/-- Exact derivative sign: Ψ'(1/2) = ln 3 - 72/65 < 0. -/
theorem PsiDeriv_at_half_neg : PsiDeriv (1 / 2) < 0 := by
  unfold PsiDeriv
  have hrew : (1 : ℝ) + 1 / (1 / 2) = 3 := by norm_num
  have hlog3 : Real.log 3 < 72 / 65 := by
    have h := (log_bounds_of_one_le 4 (by norm_num : (1 : ℝ) ≤ 3)).2
    norm_num [Finset.sum_range_succ] at h; linarith
  rw [hrew]; linarith

/-- Exact derivative sign: Ψ'(1) = ln 2 - 11/16 > 0. -/
theorem PsiDeriv_at_one_pos : 0 < PsiDeriv 1 := by
  unfold PsiDeriv
  have hrew : (1 : ℝ) + 1 / 1 = 2 := by norm_num
  have hlog2 : (11 / 16 : ℝ) < Real.log 2 := by
    have h := (log_bounds_of_one_le 2 (by norm_num : (1 : ℝ) ≤ 2)).1
    norm_num [Finset.sum_range_succ] at h; linarith
  rw [hrew]; linarith

/-- Exact bracket witness: Ψ(0.4392604) > 0. -/
theorem Psi_at_lower_bracket_pos : 0 < Psi (4392604 / 10000000) := by
  have hlog_5_4 := log_bounds_of_one_le 5 (by norm_num : (1 : ℝ) ≤ 5 / 4)
  have hlog_2 := log_bounds_of_one_le 10 (by norm_num : (1 : ℝ) ≤ 2)
  set N : ℝ := 4392604 / 10000000
  have hN : 0 < N := by dsimp [N]; norm_num
  have ha : 1 ≤ (N + 1) / (5 / 4) := by dsimp [N]; norm_num
  have hlog_a := log_bounds_of_one_le 5 ha
  have hlog_N1 : Real.log (N + 1) = Real.log ((N + 1) / (5 / 4)) + Real.log (5 / 4) := by
    rw [← Real.log_mul (by linarith) (by norm_num)]; congr 1; ring
  have hb : 1 ≤ 1 / (2 * N) := by dsimp [N]; norm_num
  have hlog_b := log_bounds_of_one_le 5 hb
  have hlog_N : Real.log N = -(Real.log (1 / (2 * N)) + Real.log 2) := by
    rw [← Real.log_mul (by linarith) (by norm_num),
      show 1 / (2 * N) * 2 = N⁻¹ by field_simp [hN.ne'], Real.log_inv]; ring
  set Q : ℝ := (8 * N ^ 2 + 7 * N + 1) / (3 * N + 1)
  have hc : 1 ≤ Q / 2 := by dsimp [Q, N]; norm_num
  have hlog_c := log_bounds_of_one_le 5 hc
  have hlog_Q : Real.log Q = Real.log (Q / 2) + Real.log 2 := by
    rw [← Real.log_mul (by linarith) (by norm_num)]; congr 1; ring
  unfold Psi gNat
  change 0 < (N + 1) * Real.log (N + 1) - N * Real.log N - Real.log Q
  rw [hlog_N1, hlog_N, hlog_Q]
  norm_num [Finset.sum_range_succ, N, Q] at hlog_5_4 hlog_2 hlog_a hlog_b hlog_c
  dsimp [N]; linarith

/-- Exact bracket witness: Ψ(0.4392605) < 0. -/
theorem Psi_at_upper_bracket_neg : Psi (4392605 / 10000000) < 0 := by
  have hlog_5_4 := log_bounds_of_one_le 5 (by norm_num : (1 : ℝ) ≤ 5 / 4)
  have hlog_2 := log_bounds_of_one_le 10 (by norm_num : (1 : ℝ) ≤ 2)
  set N : ℝ := 4392605 / 10000000
  have hN : 0 < N := by dsimp [N]; norm_num
  have ha : 1 ≤ (N + 1) / (5 / 4) := by dsimp [N]; norm_num
  have hlog_a := log_bounds_of_one_le 5 ha
  have hlog_N1 : Real.log (N + 1) = Real.log ((N + 1) / (5 / 4)) + Real.log (5 / 4) := by
    rw [← Real.log_mul (by linarith) (by norm_num)]; congr 1; ring
  have hb : 1 ≤ 1 / (2 * N) := by dsimp [N]; norm_num
  have hlog_b := log_bounds_of_one_le 5 hb
  have hlog_N : Real.log N = -(Real.log (1 / (2 * N)) + Real.log 2) := by
    rw [← Real.log_mul (by linarith) (by norm_num),
      show 1 / (2 * N) * 2 = N⁻¹ by field_simp [hN.ne'], Real.log_inv]; ring
  set Q : ℝ := (8 * N ^ 2 + 7 * N + 1) / (3 * N + 1)
  have hc : 1 ≤ Q / 2 := by dsimp [Q, N]; norm_num
  have hlog_c := log_bounds_of_one_le 5 hc
  have hlog_Q : Real.log Q = Real.log (Q / 2) + Real.log 2 := by
    rw [← Real.log_mul (by linarith) (by norm_num)]; congr 1; ring
  unfold Psi gNat
  change (N + 1) * Real.log (N + 1) - N * Real.log N - Real.log Q < 0
  rw [hlog_N1, hlog_N, hlog_Q]
  norm_num [Finset.sum_range_succ, N, Q] at hlog_5_4 hlog_2 hlog_a hlog_b hlog_c
  dsimp [N]; linarith

/-- Limit of Ψ(N) as N ↓ 0 is 0. -/
theorem Psi_tendsto_zero : Tendsto Psi (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun N : ℝ => (N + 1) * Real.log (N + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun N : ℝ => (N + 1) * Real.log (N + 1)) 0 :=
      (continuousAt_id.add continuousAt_const).mul
        ((Real.continuousAt_log (by norm_num)).comp (continuousAt_id.add continuousAt_const))
    have h0 : ((0 : ℝ) + 1) * Real.log (0 + 1) = 0 := by norm_num
    simpa [h0] using hc.continuousWithinAt.tendsto
  have h2 : Tendsto (fun N : ℝ => N * Real.log N) (𝓝[>] 0) (𝓝 0) := by
    have h1' := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h1'
    have hcomp := (h1'.comp tendsto_inv_nhdsGT_zero).neg
    simp only [neg_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with N hN
    have hN0 : (0 : ℝ) < N := hN
    simp only [Function.comp_apply, Real.log_inv]
    field_simp [hN0.ne']
  have h3 : Tendsto (fun N : ℝ => Real.log ((8 * N ^ 2 + 7 * N + 1) / (3 * N + 1))) (𝓝[>] 0) (𝓝 0) := by
    have hq : ContinuousAt (fun N : ℝ => (8 * N ^ 2 + 7 * N + 1) / (3 * N + 1)) 0 := by
      have ha : ContinuousAt (fun N : ℝ => 8 * N ^ 2 + 7 * N + 1) 0 := by fun_prop
      have hb : ContinuousAt (fun N : ℝ => 3 * N + 1) 0 := by fun_prop
      exact ha.div hb (by norm_num)
    have hc : ContinuousAt (fun N : ℝ => Real.log ((8 * N ^ 2 + 7 * N + 1) / (3 * N + 1))) 0 :=
      (Real.continuousAt_log (by norm_num)).comp hq
    have h0 : Real.log ((8 * (0 : ℝ) ^ 2 + 7 * 0 + 1) / (3 * 0 + 1)) = 0 := by norm_num
    simpa [h0] using hc.continuousWithinAt.tendsto
  have h := (h1.sub h2).sub h3
  simp only [sub_zero] at h
  exact h

/-- Limit of Ψ'(N) as N ↓ 0 is +∞, so Ψ'(N) > 0 for small N > 0. -/
theorem PsiDeriv_eventually_pos_near_zero : ∃ δ > 0, ∀ N, 0 < N → N < δ → 0 < PsiDeriv N := by
  have hlim : Tendsto PsiDeriv (𝓝[>] 0) atTop := by
    have hlog : Tendsto (fun N : ℝ => Real.log (1 + 1 / N)) (𝓝[>] 0) atTop := by
      refine Real.tendsto_log_atTop.comp ?_
      have hinv : Tendsto (fun N : ℝ => 1 / N) (𝓝[>] 0) atTop := by
        simpa [one_div] using tendsto_inv_nhdsGT_zero
      exact tendsto_atTop_add_const_left _ 1 hinv
    have hrat : Tendsto (fun N : ℝ => -(16 * N + 7) / (8 * N ^ 2 + 7 * N + 1) + 3 / (3 * N + 1))
        (𝓝[>] 0) (𝓝 (-4)) := by
      have hc1 : ContinuousAt (fun N : ℝ => -(16 * N + 7) / (8 * N ^ 2 + 7 * N + 1)) 0 := by
        have ha : ContinuousAt (fun N : ℝ => -(16 * N + 7)) 0 := by fun_prop
        have hb : ContinuousAt (fun N : ℝ => 8 * N ^ 2 + 7 * N + 1) 0 := by fun_prop
        exact ha.div hb (by norm_num)
      have hc2 : ContinuousAt (fun N : ℝ => 3 / (3 * N + 1)) 0 := by
        have ha : ContinuousAt (fun _ : ℝ => (3 : ℝ)) 0 := continuousAt_const
        have hb : ContinuousAt (fun N : ℝ => 3 * N + 1) 0 := by fun_prop
        exact ha.div hb (by norm_num)
      have hval : -(16 * (0 : ℝ) + 7) / (8 * 0 ^ 2 + 7 * 0 + 1) + 3 / (3 * 0 + 1) = -4 := by norm_num
      have hc : ContinuousAt
          (fun N : ℝ => -(16 * N + 7) / (8 * N ^ 2 + 7 * N + 1) + 3 / (3 * N + 1)) 0 := hc1.add hc2
      rw [← hval]
      exact hc.continuousWithinAt.tendsto
    have hadd := Filter.Tendsto.atTop_add hlog hrat
    refine hadd.congr fun N => ?_
    unfold PsiDeriv; ring
  have hev := Metric.mem_nhdsWithin_iff.mp (hlim.eventually (eventually_gt_atTop (0 : ℝ)))
  rcases hev with ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, fun N hN0 hNδ => h ⟨?_, hN0⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hN0]
  exact hNδ

/-- Limit of Ψ'(N) as N → ∞ is 0. -/
theorem PsiDeriv_tendsto_zero_atTop : Tendsto PsiDeriv atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℝ => Real.log (1 + 1 / N)) atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℝ => (1 : ℝ) + 1 / N) atTop (𝓝 (1 : ℝ)) := by
      simpa [one_div, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
    have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp ht
    rw [Real.log_one] at hlog
    exact hlog
  have h2 : Tendsto (fun N : ℝ => (16 * N + 7) / (8 * N ^ 2 + 7 * N + 1)) atTop (𝓝 0) := by
    have ha : ContinuousAt (fun u : ℝ => 16 * u + 7 * u ^ 2) 0 := by fun_prop
    have hb : ContinuousAt (fun u : ℝ => 8 + 7 * u + u ^ 2) 0 := by fun_prop
    have hc : ContinuousAt (fun u : ℝ => (16 * u + 7 * u ^ 2) / (8 + 7 * u + u ^ 2)) 0 :=
      ha.div hb (by norm_num)
    have h0 : (16 * (0 : ℝ) + 7 * 0 ^ 2) / (8 + 7 * 0 + 0 ^ 2) = 0 := by norm_num
    have hf : Tendsto (fun u : ℝ => (16 * u + 7 * u ^ 2) / (8 + 7 * u + u ^ 2)) (𝓝 0) (𝓝 0) := by
      simpa [h0] using hc.tendsto
    refine (hf.comp tendsto_inv_atTop_zero).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    simp only [Function.comp_apply]
    field_simp [hN.ne', (show 8 * N ^ 2 + 7 * N + 1 ≠ 0 by positivity)]
  have h3 : Tendsto (fun N : ℝ => 3 / (3 * N + 1)) atTop (𝓝 0) := by
    have ha : ContinuousAt (fun u : ℝ => 3 * u) 0 := by fun_prop
    have hb : ContinuousAt (fun u : ℝ => 3 + u) 0 := by fun_prop
    have hc : ContinuousAt (fun u : ℝ => 3 * u / (3 + u)) 0 := ha.div hb (by norm_num)
    have h0 : 3 * (0 : ℝ) / (3 + 0) = 0 := by norm_num
    have hf : Tendsto (fun u : ℝ => 3 * u / (3 + u)) (𝓝 0) (𝓝 0) := by simpa [h0] using hc.tendsto
    refine (hf.comp tendsto_inv_atTop_zero).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    simp only [Function.comp_apply]
    field_simp [hN.ne', (show 3 * N + 1 ≠ 0 by positivity)]
  have h := (h1.sub h2).add h3
  simp only [sub_zero, add_zero] at h
  exact h

/-- Theorem 3(b) core: Ψ(N) has exactly two positive zeros: N₁ = 1 and a unique
N₂ ∈ (0.4392604, 0.4392605), with Ψ(N) > 0 ↔ N ∈ (0, N₂) ∪ (1, ∞). -/
theorem Psi_exact_two_zeros :
    ∃ N₂ : ℝ, (4392604 / 10000000 : ℝ) < N₂ ∧ N₂ < 4392605 / 10000000 ∧
      Psi N₂ = 0 ∧
      (∀ N, 0 < N → (0 < Psi N ↔ N < N₂ ∨ 1 < N)) ∧
      (∀ N, 0 < N → (Psi N = 0 ↔ N = N₂ ∨ N = 1)) := by
  rcases descartesPoly_two_positive_roots with
    ⟨r₁, r₂, hr₁0, hr₁half, hr₂1, hPr₁, hPr₂, hPneg1, hPpos, hPneg2⟩
  have hPsi'_cont : ContinuousOn PsiDeriv (Set.Ioi 0) := fun x hx =>
    (hasDerivAt_PsiDeriv hx).continuousAt.continuousWithinAt
  have hPsi'_dec1 : StrictAntiOn PsiDeriv (Set.Ioc 0 r₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 r₁)
      (hPsi'_cont.mono fun x hx => hx.1) ?_
    intro x hx; rw [interior_Ioc] at hx
    have hx0 : 0 < x := hx.1
    rw [(hasDerivAt_PsiDeriv hx0).deriv]
    exact div_neg_of_neg_of_pos (hPneg1 x hx0 hx.2) (by positivity)
  have hPsi'_inc : StrictMonoOn PsiDeriv (Set.Icc r₁ r₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc r₁ r₂)
      (hPsi'_cont.mono fun x hx => hr₁0.trans_le hx.1) ?_
    intro x hx; rw [interior_Icc] at hx
    have hx0 : 0 < x := hr₁0.trans hx.1
    rw [(hasDerivAt_PsiDeriv hx0).deriv]
    exact div_pos (hPpos x hx.1 hx.2) (by positivity)
  have hPsi'_dec2 : StrictAntiOn PsiDeriv (Set.Ici r₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici r₂)
      (hPsi'_cont.mono fun x hx => (by have : r₂ ≤ x := hx; linarith : (0 : ℝ) < x)) ?_
    intro x hx; rw [interior_Ici] at hx
    have hx0 : 0 < x := by have : r₂ < x := hx; linarith
    rw [(hasDerivAt_PsiDeriv hx0).deriv]
    exact div_neg_of_neg_of_pos (hPneg2 x hx) (by positivity)
  have hr₂_gt_half : (1 / 2 : ℝ) < r₂ := by linarith
  have hPsi'_r₁_neg : PsiDeriv r₁ < 0 := by
    have hlt := hPsi'_inc ⟨le_rfl, (hr₁half.trans hr₂_gt_half).le⟩ ⟨hr₁half.le, hr₂_gt_half.le⟩ hr₁half
    linarith [PsiDeriv_at_half_neg]
  have hPsi'_pos_ge_r₂ : ∀ x, r₂ ≤ x → 0 < PsiDeriv x := by
    intro x hx
    by_contra hle; push Not at hle
    have hlt : PsiDeriv (x + 1) < PsiDeriv x :=
      hPsi'_dec2 hx (le_trans hx (by linarith)) (by linarith)
    have hneg : PsiDeriv (x + 1) < 0 := by linarith
    have hev := PsiDeriv_tendsto_zero_atTop.eventually
      (eventually_gt_nhds (show PsiDeriv (x + 1) < 0 from hneg))
    rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
    let y := max M (x + 2)
    have hy1 : x + 1 < y := by dsimp [y]; linarith [le_max_right M (x + 2)]
    have hy2 : PsiDeriv (x + 1) < PsiDeriv y := hM y (le_max_left M (x + 2))
    have hy3 : PsiDeriv y < PsiDeriv (x + 1) :=
      hPsi'_dec2 (le_trans hx (by linarith)) (le_trans hx (by linarith)) hy1
    linarith
  rcases PsiDeriv_eventually_pos_near_zero with ⟨δ, hδ, hδpos⟩
  let a₀ := min (δ / 2) (r₁ / 2)
  have ha₀0 : 0 < a₀ := lt_min (by positivity) (by positivity)
  have ha₀_lt_r₁ : a₀ < r₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hPsi'_a₀_pos : 0 < PsiDeriv a₀ :=
    hδpos a₀ ha₀0 (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hc₁_ex : ∃ c₁ ∈ Set.Ioo a₀ r₁, PsiDeriv c₁ = 0 := by
    have hcont : ContinuousOn PsiDeriv (Set.Icc a₀ r₁) :=
      hPsi'_cont.mono fun x hx => ha₀0.trans_le hx.1
    rcases intermediate_value_Icc' ha₀_lt_r₁.le hcont ⟨hPsi'_r₁_neg.le, hPsi'_a₀_pos.le⟩ with
      ⟨c, hc, hc0⟩
    exact ⟨c, ⟨lt_of_le_of_ne hc.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hc.2 (by rintro rfl; linarith)⟩, hc0⟩
  rcases hc₁_ex with ⟨c₁, ⟨hc₁_gt, hc₁_lt⟩, hPsi'c₁⟩
  have hc₁0 : 0 < c₁ := ha₀0.trans hc₁_gt
  have hc₂_ex : ∃ c₂ ∈ Set.Ioo (1 / 2 : ℝ) 1, PsiDeriv c₂ = 0 := by
    have hcont : ContinuousOn PsiDeriv (Set.Icc (1 / 2) 1) :=
      hPsi'_cont.mono fun x hx => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hx.1
    rcases intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hcont
      ⟨PsiDeriv_at_half_neg.le, PsiDeriv_at_one_pos.le⟩ with ⟨c, hc, hc0⟩
    exact ⟨c, ⟨lt_of_le_of_ne hc.1 (by rintro rfl; linarith [PsiDeriv_at_half_neg]),
      lt_of_le_of_ne hc.2 (by rintro rfl; linarith [PsiDeriv_at_one_pos])⟩, hc0⟩
  rcases hc₂_ex with ⟨c₂, ⟨hc₂_gt, hc₂_lt⟩, hPsi'c₂⟩
  have hPsi'_pos1 : ∀ x, 0 < x → x < c₁ → 0 < PsiDeriv x := by
    intro x hx0 hxc₁; rw [← hPsi'c₁]
    exact hPsi'_dec1 ⟨hx0, hxc₁.le.trans hc₁_lt.le⟩ ⟨hc₁0, hc₁_lt.le⟩ hxc₁
  have hPsi'_neg : ∀ x, c₁ < x → x < c₂ → PsiDeriv x < 0 := by
    intro x hxc₁ hxc₂
    by_cases hxr₁ : x ≤ r₁
    · rw [← hPsi'c₁]; exact hPsi'_dec1 ⟨hc₁0, hc₁_lt.le⟩ ⟨hc₁0.trans hxc₁, hxr₁⟩ hxc₁
    · push Not at hxr₁; rw [← hPsi'c₂]
      exact hPsi'_inc ⟨hxr₁.le, hxc₂.le.trans (hc₂_lt.le.trans hr₂1.le)⟩
        ⟨hr₁half.le.trans hc₂_gt.le, hc₂_lt.le.trans hr₂1.le⟩ hxc₂
  have hPsi'_pos2 : ∀ x, c₂ < x → 0 < PsiDeriv x := by
    intro x hxc₂
    by_cases hxr₂ : x ≤ r₂
    · rw [← hPsi'c₂]
      exact hPsi'_inc ⟨hr₁half.le.trans hc₂_gt.le, hc₂_lt.le.trans hr₂1.le⟩
        ⟨hr₁half.le.trans (hc₂_gt.le.trans hxc₂.le), hxr₂⟩ hxc₂
    · push Not at hxr₂; exact hPsi'_pos_ge_r₂ x hxr₂.le
  have hPsi_cont : ContinuousOn Psi (Set.Ioi 0) := fun x hx =>
    (hasDerivAt_Psi hx).continuousAt.continuousWithinAt
  have hPsi_inc1 : StrictMonoOn Psi (Set.Ioc 0 c₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 c₁)
      (hPsi_cont.mono fun x hx => hx.1) ?_
    intro x hx; rw [interior_Ioc] at hx
    rw [(hasDerivAt_Psi hx.1).deriv]; exact hPsi'_pos1 x hx.1 hx.2
  have hPsi_dec : StrictAntiOn Psi (Set.Icc c₁ c₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc c₁ c₂)
      (hPsi_cont.mono fun x hx => hc₁0.trans_le hx.1) ?_
    intro x hx; rw [interior_Icc] at hx
    rw [(hasDerivAt_Psi (hc₁0.trans hx.1)).deriv]; exact hPsi'_neg x hx.1 hx.2
  have hPsi_inc2 : StrictMonoOn Psi (Set.Ici c₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici c₂)
      (hPsi_cont.mono fun x hx => (by have : c₂ ≤ x := hx; linarith : (0 : ℝ) < x)) ?_
    intro x hx; rw [interior_Ici] at hx
    have hx0 : 0 < x := by have : c₂ < x := hx; linarith
    rw [(hasDerivAt_Psi hx0).deriv]; exact hPsi'_pos2 x hx
  have hPsi_pos_on_Ioc : ∀ x, 0 < x → x ≤ c₁ → 0 < Psi x := by
    intro x hx0 hxc₁
    by_contra hle; push Not at hle
    have hlt : Psi (x / 2) < Psi x := hPsi_inc1 ⟨by positivity, by linarith⟩ ⟨hx0, hxc₁⟩ (by linarith)
    have hneg : Psi (x / 2) < 0 := by linarith
    have hev := Metric.mem_nhdsWithin_iff.mp (Psi_tendsto_zero.eventually (eventually_gt_nhds hneg))
    rcases hev with ⟨ε, hε, h⟩
    let y := min (ε / 2) (x / 4)
    have hy0 : 0 < y := lt_min (by positivity) (by positivity)
    have hy_lt : y < x / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hy_mem : y ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy0]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h1 : Psi (x / 2) < Psi y := h ⟨hy_mem, hy0⟩
    have h2 : Psi y < Psi (x / 2) := hPsi_inc1 ⟨hy0, by linarith⟩ ⟨by positivity, by linarith⟩ hy_lt
    linarith
  have hN₂_ex : ∃ N₂ ∈ Set.Ioo (4392604 / 10000000 : ℝ) (4392605 / 10000000), Psi N₂ = 0 := by
    have hcont : ContinuousOn Psi (Set.Icc (4392604 / 10000000) (4392605 / 10000000)) :=
      hPsi_cont.mono fun x hx => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4392604 / 10000000) hx.1
    rcases intermediate_value_Icc' (by norm_num : (4392604 / 10000000 : ℝ) ≤ 4392605 / 10000000)
      hcont ⟨Psi_at_upper_bracket_neg.le, Psi_at_lower_bracket_pos.le⟩ with ⟨N₂, hN₂, hPsiN₂⟩
    exact ⟨N₂, ⟨lt_of_le_of_ne hN₂.1 (by rintro rfl; linarith [Psi_at_lower_bracket_pos]),
      lt_of_le_of_ne hN₂.2 (by rintro rfl; linarith [Psi_at_upper_bracket_neg])⟩, hPsiN₂⟩
  rcases hN₂_ex with ⟨N₂, ⟨hN₂_lo, hN₂_hi⟩, hPsiN₂⟩
  have hc₁_lt_N₂ : c₁ < N₂ := by
    by_contra hle; push Not at hle
    linarith [hPsi_pos_on_Ioc N₂ (by linarith) hle]
  have hN₂_lt_c₂ : N₂ < c₂ := by linarith
  have hsign : ∀ N, 0 < N →
      (N < N₂ → 0 < Psi N) ∧
      (N₂ < N → N < 1 → Psi N < 0) ∧
      (1 < N → 0 < Psi N) := by
    intro N hN
    refine ⟨?_, ?_, ?_⟩
    · intro hlt
      by_cases hNc₁ : N ≤ c₁
      · exact hPsi_pos_on_Ioc N hN hNc₁
      · push Not at hNc₁; rw [← hPsiN₂]
        exact hPsi_dec ⟨hNc₁.le, hlt.le.trans hN₂_lt_c₂.le⟩ ⟨hc₁_lt_N₂.le, hN₂_lt_c₂.le⟩ hlt
    · intro hgt hlt
      by_cases hNc₂ : N ≤ c₂
      · rw [← hPsiN₂]
        exact hPsi_dec ⟨hc₁_lt_N₂.le, hN₂_lt_c₂.le⟩ ⟨hc₁_lt_N₂.le.trans hgt.le, hNc₂⟩ hgt
      · push Not at hNc₂; rw [← Psi_at_one]
        exact hPsi_inc2 hNc₂.le hc₂_lt.le hlt
    · intro hgt; rw [← Psi_at_one]
      exact hPsi_inc2 hc₂_lt.le (hc₂_lt.le.trans hgt.le) hgt
  refine ⟨N₂, hN₂_lo, hN₂_hi, hPsiN₂, ?_, ?_⟩
  · intro N hN
    rcases hsign N hN with ⟨h1, h2, h3⟩
    constructor
    · intro hpos; by_contra h; push Not at h
      rcases eq_or_lt_of_le h.1 with rfl | hgt
      · linarith
      · rcases eq_or_lt_of_le h.2 with rfl | hlt
        · linarith [Psi_at_one]
        · linarith [h2 hgt hlt]
    · rintro (hlt | hgt)
      · exact h1 hlt
      · exact h3 hgt
  · intro N hN
    rcases hsign N hN with ⟨h1, h2, h3⟩
    constructor
    · intro hz
      rcases lt_trichotomy N N₂ with hlt | heq | hgt
      · linarith [h1 hlt]
      · exact Or.inl heq
      · rcases lt_trichotomy N 1 with hlt1 | heq1 | hgt1
        · linarith [h2 hgt hlt1]
        · exact Or.inr heq1
        · linarith [h3 hgt1]
    · rintro (rfl | rfl)
      · exact hPsiN₂
      · exact Psi_at_one

/-- Theorem 3(b) global crossing theorem in gain coordinates G ∈ (1, ∞). -/
theorem theorem3b_global_two_crossing :
    ∃ G₂ : ℝ, (1702221 / 1000000 : ℝ) < G₂ ∧ G₂ < 1702222 / 1000000 ∧
      (∀ G xG : ℝ, 1 < G → 0 < xG →
        bosonicEntropy (xG / (G - 1)) = Real.logb 2 (G / (G - 1)) →
        (xG < amplifierThreshold (G - 1) ↔ G < 4 / 3 ∨ G₂ < G) ∧
        (xG = amplifierThreshold (G - 1) ↔ G = 4 / 3 ∨ G = G₂)) := by
  rcases Psi_exact_two_zeros with ⟨N₂, hN₂_lo, hN₂_hi, hPsiN₂, hpos, hzero⟩
  have hN₂0 : 0 < N₂ := by linarith
  refine ⟨GStar N₂, ?_, ?_, ?_⟩
  · have hlt : kStar (4392605 / 10000000) < kStar N₂ :=
      kStar_strictAnti hN₂0 (by norm_num) hN₂_hi
    have hval : (1702221 / 1000000 : ℝ) < 1 + kStar (4392605 / 10000000) := by
      unfold kStar; norm_num
    unfold GStar; linarith
  · have hlt : kStar N₂ < kStar (4392604 / 10000000) :=
      kStar_strictAnti (by norm_num) hN₂0 hN₂_lo
    have hval : 1 + kStar (4392604 / 10000000) < 1702222 / 1000000 := by
      unfold kStar; norm_num
    unfold GStar; linarith
  · intro G xG hG hxG hGdef
    have hk : 0 < G - 1 := sub_pos.mpr hG
    rcases (kStar_surjOn hk).exists with ⟨N, hN, hNk⟩
    have hGN : GStar N = G := by unfold GStar; linarith
    have hG1 : GStar 1 = 4 / 3 := by unfold GStar kStar; norm_num
    have hGdef' : bosonicEntropy (xG / kStar N) = Real.logb 2 (GStar N / kStar N) := by
      rw [hNk, hGN]; exact hGdef
    have hcmp := threshold_comparison_iff_Psi hN hxG hGdef'
    rw [hNk] at hcmp
    have hstrict_G : StrictAntiOn GStar (Set.Ioi 0) := by
      intro x hx y hy hxy; unfold GStar; linarith [kStar_strictAnti hx hy hxy]
    have hlt_iff : ∀ a > 0, GStar N < GStar a ↔ a < N := fun a ha => by
      constructor
      · intro hlt; by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt (hstrict_G hN ha hlt')
      · intro hgt; exact hstrict_G ha hN hgt
    have hgt_iff : ∀ a > 0, GStar a < GStar N ↔ N < a := fun a ha => by
      constructor
      · intro hlt; by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt (hstrict_G ha hN hlt')
      · intro hgt; exact hstrict_G hN ha hgt
    constructor
    · rw [hcmp.1, hpos N hN, ← hGN, ← hG1, hlt_iff 1 one_pos, hgt_iff N₂ hN₂0]; tauto
    · rw [hcmp.2, hzero N hN, ← hGN, ← hG1]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rintro (heq | heq)
        · exact Or.inr (hstrict_G.injOn hN (Set.mem_Ioi.mpr one_pos) heq)
        · exact Or.inl (hstrict_G.injOn hN hN₂0 heq)

/-- High-gain limit of x_*^{amp}(1 + k) as k → ∞ is 1/4. -/
theorem amplifierThreshold_high_gain :
    Tendsto amplifierThreshold atTop (𝓝 (1 / 4)) := by
  have hpar : Tendsto amplifierParallel atTop (𝓝 (1 / 4)) := by
    have ha : ContinuousAt (fun u : ℝ => 1 + u / 2) 0 := by fun_prop
    have hb : ContinuousAt (fun u : ℝ => 2 * (Real.sqrt (1 + u + u ^ 2 / 2) + 1)) 0 := by fun_prop
    have hc : ContinuousAt
        (fun u : ℝ => (1 + u / 2) / (2 * (Real.sqrt (1 + u + u ^ 2 / 2) + 1))) 0 :=
      ha.div hb (by norm_num)
    have h0 : (1 + (0 : ℝ) / 2) / (2 * (Real.sqrt (1 + 0 + 0 ^ 2 / 2) + 1)) = 1 / 4 := by
      norm_num
    have hlim : Tendsto (fun u : ℝ => (1 + u / 2) / (2 * (Real.sqrt (1 + u + u ^ 2 / 2) + 1)))
        (𝓝 0) (𝓝 (1 / 4)) := by
      rw [← h0]; exact hc.tendsto
    refine (hlim.comp tendsto_inv_atTop_zero).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    simp only [Function.comp_apply]
    unfold amplifierParallel
    have hsqrt : Real.sqrt (k ^ 2 + k + 1 / 2) = k * Real.sqrt (1 + k⁻¹ + (k⁻¹) ^ 2 / 2) := by
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hk.ne']
    rw [hsqrt]
    have hsq : Real.sqrt (1 + k⁻¹ + (k⁻¹) ^ 2 / 2) ^ 2 = 1 + k⁻¹ + (k⁻¹) ^ 2 / 2 :=
      Real.sq_sqrt (by positivity)
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    calc (1 + k⁻¹ / 2) * 2 = 2 * k * (k⁻¹ + (k⁻¹) ^ 2 / 2) := by field_simp [hk.ne']
      _ = 2 * k * (Real.sqrt (1 + k⁻¹ + (k⁻¹) ^ 2 / 2) ^ 2 - 1) := by rw [hsq]; ring
      _ = (k * Real.sqrt (1 + k⁻¹ + (k⁻¹) ^ 2 / 2) - k) *
            (2 * (Real.sqrt (1 + k⁻¹ + (k⁻¹) ^ 2 / 2) + 1)) := by ring
  have hgap : Tendsto (fun k => amplifierThreshold k - amplifierParallel k) atTop (𝓝 0) := by
    have h := amplifier_gap_high_gain.mul (tendsto_inv_atTop_zero.pow 2)
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    field_simp [hk.ne']
  simpa using hpar.add hgap

/-- High-gain asymptotic for the multimode Gaussian threshold: x_G(k) * ln k → 1 as k → ∞. -/
theorem gaussianThreshold_high_gain {xG : ℝ → ℝ}
    (hxG_pos : ∀ᶠ k in atTop, 0 < xG k)
    (hxG_def : ∀ᶠ k in atTop, bosonicEntropy (xG k / k) = Real.logb 2 ((k + 1) / k)) :
    Tendsto (fun k => xG k * Real.log k) atTop (𝓝 1) := by
  have hgNat_bounds : ∀ N : ℝ, 0 < N →
      N * Real.log (1 / N) + N ≤ gNat N ∧ gNat N ≤ N * Real.log (1 / N) + N + N ^ 2 := by
    intro N hN
    have hlog1 : Real.log (N + 1) ≤ N := by
      have := Real.log_le_sub_one_of_pos (show 0 < N + 1 by linarith); linarith
    have hlog2 : N / (N + 1) ≤ Real.log (N + 1) := by
      have := Real.log_le_sub_one_of_pos (show 0 < (N + 1)⁻¹ by positivity)
      rw [Real.log_inv] at this
      have hrew : 1 - (N + 1)⁻¹ = N / (N + 1) := by
        field_simp [(show N + 1 ≠ 0 by linarith)]; ring
      linarith
    have heq : gNat N = N * Real.log (1 / N) + (N + 1) * Real.log (N + 1) := by
      unfold gNat; rw [one_div, Real.log_inv]; ring
    rw [heq]
    constructor
    · have hmul := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ N + 1 by linarith)
      have hcan : (N + 1) * (N / (N + 1)) = N := by field_simp [(show N + 1 ≠ 0 by linarith)]
      linarith
    · have hmul := mul_le_mul_of_nonneg_left hlog1 (show 0 ≤ N + 1 by linarith)
      nlinarith
  have hgEq : ∀ᶠ k in atTop, gNat (xG k / k) = Real.log (1 + 1 / k) := by
    filter_upwards [hxG_def, eventually_gt_atTop (0 : ℝ)] with k hdef hk
    unfold bosonicEntropy at hdef
    rw [Real.logb] at hdef
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have h := (div_left_inj' hlog2).mp hdef
    rw [show (k + 1) / k = 1 + 1 / k by field_simp [hk.ne']] at h
    exact h
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδ2 : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hlo : ∀ᶠ k in atTop, gNat ((1 - δ) / (k * Real.log k)) < Real.log (1 + 1 / k) := by
    have hratio : Tendsto (fun k : ℝ =>
        (1 - δ) * (1 + (Real.log (Real.log k) - Real.log (1 - δ) + 1 + (1 - δ) / (k * Real.log k)) / Real.log k) -
        k / (k + 1)) atTop (𝓝 ((1 - δ) * (1 + 0) - 1)) := by
      have hll : Tendsto (fun k : ℝ => Real.log (Real.log k) / Real.log k) atTop (𝓝 0) := by
        have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        simp only [pow_one, one_mul, add_zero] at h1
        exact h1.comp Real.tendsto_log_atTop
      have hc : Tendsto (fun k : ℝ => (-Real.log (1 - δ) + 1) / Real.log k) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      have h3 : Tendsto (fun k : ℝ => ((1 - δ) / (k * Real.log k)) / Real.log k) atTop (𝓝 0) := by
        have hden : Tendsto (fun k : ℝ => k * Real.log k * Real.log k) atTop atTop :=
          (Filter.Tendsto.atTop_mul_atTop₀ tendsto_id Real.tendsto_log_atTop).atTop_mul_atTop₀
            Real.tendsto_log_atTop
        refine ((tendsto_const_nhds (x := 1 - δ)).div_atTop hden).congr' ?_
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with k _
        simp only [div_div]
      have hsum : Tendsto (fun k : ℝ =>
          (Real.log (Real.log k) - Real.log (1 - δ) + 1 + (1 - δ) / (k * Real.log k)) / Real.log k)
          atTop (𝓝 0) := by
        have h := (hll.add hc).add h3
        simp only [add_zero] at h
        refine h.congr fun k => ?_; ring
      have hkdiv : Tendsto (fun k : ℝ => k / (k + 1)) atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero) (by norm_num)
        simp only [add_zero, div_one] at h
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
        simp only [Pi.div_apply]
        field_simp [hk.ne', (show k + 1 ≠ 0 by linarith)]
      exact (tendsto_const_nhds.mul (tendsto_const_nhds.add hsum)).sub hkdiv
    have hneg : (1 - δ) * (1 + 0) - 1 < 0 := by linarith
    filter_upwards [hratio.eventually (eventually_lt_nhds hneg),
      eventually_gt_atTop (Real.exp 1)] with k hlt hk
    have hk0 : 0 < k := lt_trans (Real.exp_pos 1) hk
    have hlk : 1 < Real.log k := by
      have := Real.log_lt_log (Real.exp_pos 1) hk; rwa [Real.log_exp] at this
    have h1d : 0 < 1 - δ := by linarith
    set N := (1 - δ) / (k * Real.log k)
    have hN0 : 0 < N := by dsimp [N]; positivity
    have hub := (hgNat_bounds N hN0).2
    have hlogN : Real.log (1 / N) = Real.log k + Real.log (Real.log k) - Real.log (1 - δ) := by
      dsimp [N]
      rw [one_div_div, Real.log_div (by positivity) h1d.ne', Real.log_mul hk0.ne' (by linarith)]
    have hlog_k : 1 / (k + 1) ≤ Real.log (1 + 1 / k) := by
      have h := Real.log_le_sub_one_of_pos (show 0 < (1 + 1 / k)⁻¹ by positivity)
      rw [Real.log_inv] at h
      have hrew : 1 - (1 + 1 / k)⁻¹ = 1 / (k + 1) := by
        field_simp [hk0.ne', (show k + 1 ≠ 0 by linarith)]; ring
      linarith
    have hmul := mul_lt_mul_of_pos_right hlt (inv_pos.mpr hk0)
    rw [zero_mul] at hmul
    rw [hlogN] at hub
    have hrew1 : N * (Real.log k + Real.log (Real.log k) - Real.log (1 - δ)) + N + N ^ 2 =
        (1 - δ) * (1 + (Real.log (Real.log k) - Real.log (1 - δ) + 1 + N) / Real.log k) * k⁻¹ := by
      dsimp [N]; field_simp [hk0.ne', (show Real.log k ≠ 0 by linarith)]; ring
    have hrew2 : k / (k + 1) * k⁻¹ = 1 / (k + 1) := by
      field_simp [hk0.ne', (show k + 1 ≠ 0 by linarith)]
    linarith
  have hhi : ∀ᶠ k in atTop, Real.log (1 + 1 / k) < gNat ((1 + δ) / (k * Real.log k)) := by
    have hratio : Tendsto (fun k : ℝ =>
        (1 + δ) * (1 + (Real.log (Real.log k) - Real.log (1 + δ) + 1) / Real.log k) - 1)
        atTop (𝓝 ((1 + δ) * (1 + 0) - 1)) := by
      have hll : Tendsto (fun k : ℝ => Real.log (Real.log k) / Real.log k) atTop (𝓝 0) := by
        have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        simp only [pow_one, one_mul, add_zero] at h1
        exact h1.comp Real.tendsto_log_atTop
      have hc : Tendsto (fun k : ℝ => (-Real.log (1 + δ) + 1) / Real.log k) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      have hsum : Tendsto (fun k : ℝ =>
          (Real.log (Real.log k) - Real.log (1 + δ) + 1) / Real.log k) atTop (𝓝 0) := by
        have h := hll.add hc
        simp only [add_zero] at h
        refine h.congr fun k => ?_; ring
      exact (tendsto_const_nhds.mul (tendsto_const_nhds.add hsum)).sub tendsto_const_nhds
    have hpos : 0 < (1 + δ) * (1 + 0) - 1 := by linarith
    filter_upwards [hratio.eventually (eventually_gt_nhds hpos),
      eventually_gt_atTop (Real.exp 1)] with k hgt hk
    have hk0 : 0 < k := lt_trans (Real.exp_pos 1) hk
    have hlk : 1 < Real.log k := by
      have := Real.log_lt_log (Real.exp_pos 1) hk; rwa [Real.log_exp] at this
    have h1d : 0 < 1 + δ := by linarith
    set N := (1 + δ) / (k * Real.log k)
    have hN0 : 0 < N := by dsimp [N]; positivity
    have hlb := (hgNat_bounds N hN0).1
    have hlogN : Real.log (1 / N) = Real.log k + Real.log (Real.log k) - Real.log (1 + δ) := by
      dsimp [N]
      rw [one_div_div, Real.log_div (by positivity) h1d.ne', Real.log_mul hk0.ne' (by linarith)]
    have hlog_k : Real.log (1 + 1 / k) ≤ 1 / k := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / k by positivity); linarith
    have hmul := mul_lt_mul_of_pos_right hgt (inv_pos.mpr hk0)
    rw [zero_mul] at hmul
    rw [hlogN] at hlb
    have hrew : N * (Real.log k + Real.log (Real.log k) - Real.log (1 + δ)) + N =
        (1 + δ) * (1 + (Real.log (Real.log k) - Real.log (1 + δ) + 1) / Real.log k) * k⁻¹ := by
      dsimp [N]; field_simp [hk0.ne', (show Real.log k ≠ 0 by linarith)]; ring
    rw [one_div] at hlog_k
    have hmul' : k⁻¹ < (1 + δ) * (1 + (Real.log (Real.log k) - Real.log (1 + δ) + 1) / Real.log k) * k⁻¹ := by
      linarith
    have : k⁻¹ < gNat N := by linarith
    have hlog_k' : Real.log (1 + 1 / k) ≤ k⁻¹ := by simpa [one_div] using hlog_k
    exact lt_of_le_of_lt hlog_k' this
  have hev := hlo.and (hhi.and (hgEq.and (hxG_pos.and (eventually_gt_atTop (Real.exp 1)))))
  rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
  refine ⟨M, fun k hk => ?_⟩
  rcases hM k hk with ⟨h1, h2, heq, hxpos, hkexp⟩
  have hk0 : 0 < k := lt_trans (Real.exp_pos 1) hkexp
  have hlk : 1 < Real.log k := by
    have := Real.log_lt_log (Real.exp_pos 1) hkexp; rwa [Real.log_exp] at this
  have hNk_pos : 0 < xG k / k := div_pos hxpos hk0
  have h1d : 0 < 1 - δ := by linarith
  have hlo_pos : 0 < (1 - δ) / (k * Real.log k) := div_pos h1d (mul_pos hk0 (by linarith))
  have hhi_pos : 0 < (1 + δ) / (k * Real.log k) := div_pos (by linarith) (mul_pos hk0 (by linarith))
  have hlo_lt : (1 - δ) / (k * Real.log k) < xG k / k := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h | h
    · rw [← h] at h1; linarith
    · have hgt : gNat (xG k / k) < gNat ((1 - δ) / (k * Real.log k)) :=
        gNat_strictMono hNk_pos hlo_pos h
      linarith
  have hhi_lt : xG k / k < (1 + δ) / (k * Real.log k) := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h | h
    · rw [h] at h2; linarith
    · have hgt : gNat ((1 + δ) / (k * Real.log k)) < gNat (xG k / k) :=
        gNat_strictMono hhi_pos hNk_pos h
      linarith
  have hkl : 0 < k * Real.log k := by positivity
  have h1' : 1 - δ < xG k * Real.log k := by
    have := mul_lt_mul_of_pos_right hlo_lt hkl
    have hl : (1 - δ) / (k * Real.log k) * (k * Real.log k) = 1 - δ := by field_simp [hkl.ne']
    have hr : xG k / k * (k * Real.log k) = xG k * Real.log k := by field_simp [hk0.ne']
    linarith
  have h2' : xG k * Real.log k < 1 + δ := by
    have := mul_lt_mul_of_pos_right hhi_lt hkl
    have hl : (1 + δ) / (k * Real.log k) * (k * Real.log k) = 1 + δ := by field_simp [hkl.ne']
    have hr : xG k / k * (k * Real.log k) = xG k * Real.log k := by field_simp [hk0.ne']
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end
end InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds
