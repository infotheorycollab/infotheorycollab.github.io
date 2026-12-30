import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GaussModel

/-!
# Moments of the Gaussian precision-perturbation ratio (Lemma 5)

`rat k s z = ∏ √(1 + s k_j) exp(- s k_j z_j² / 2)` is the density ratio between a Gaussian with
precision `diag(1 + s k)` and the standard one.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter Topology ProbabilityTheory

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

/-- `y - y² ≤ ln(1+y)` on `|y| ≤ 2/3`. -/
lemma sub_sq_le_log {y : ℝ} (h1 : -(2/3) ≤ y) (h2 : y ≤ 2/3) : y - y ^ 2 ≤ Real.log (1 + y) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  rcases le_total 0 y with h | h
  · have hlt : y - y ^ 2 < 1 := by nlinarith
    have h3 : Real.exp (y - y ^ 2) * (1 - (y - y ^ 2)) ≤ 1 := by
      have := Real.add_one_le_exp (-(y - y ^ 2))
      calc Real.exp (y - y ^ 2) * (1 - (y - y ^ 2)) ≤
            Real.exp (y - y ^ 2) * Real.exp (-(y - y ^ 2)) := by
              gcongr; linarith
        _ = 1 := by rw [← Real.exp_add]; simp
    have h4 : 1 ≤ (1 + y) * (1 - (y - y ^ 2)) := by nlinarith [pow_nonneg h 3]
    have h5 : 0 < 1 - (y - y ^ 2) := by linarith
    nlinarith
  · obtain ⟨z, rfl⟩ : ∃ z, y = -z := ⟨-y, by ring⟩
    have hz0 : 0 ≤ z := by linarith
    have hz1 : z ≤ 2/3 := by linarith
    have hw : 0 ≤ z + z ^ 2 := by positivity
    have h3 := Real.sum_le_exp_of_nonneg hw 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h3
    norm_num at h3
    have h4 : 1 ≤ (1 - z) * Real.exp (z + z ^ 2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by linarith))
      have key : 0 ≤ (1 - z) * (1 + (z + z ^ 2) + (z + z ^ 2) ^ 2 / 2 + (z + z ^ 2) ^ 3 / 6 +
          (z + z ^ 2) ^ 4 / 24) - 1 := by
        have e : (1 - z) * (1 + (z + z ^ 2) + (z + z ^ 2) ^ 2 / 2 + (z + z ^ 2) ^ 3 / 6 +
            (z + z ^ 2) ^ 4 / 24) - 1 = z ^ 2 * (1/2 - 1/3 * z - 1/8 * z^2 - 3/8*z^3 - 1/4 * z^4
            - 1/4*z^5 - 1/8 * z^6 - 1/24*z^7) := by ring
        rw [e]
        refine mul_nonneg (sq_nonneg z) ?_
        have p : ∀ n : ℕ, z ^ n ≤ (2/3 : ℝ) ^ n := fun n => pow_le_pow_left₀ hz0 hz1 n
        have p2 := p 2; have p3 := p 3; have p4 := p 4; have p5 := p 5; have p6 := p 6
        have p7 := p 7
        norm_num at p2 p3 p4 p5 p6 p7
        linarith
      linarith
    have h5 : Real.exp (-z - (-z) ^ 2) = (Real.exp (z + z ^ 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h5, inv_le_comm₀ (Real.exp_pos _) (by linarith), inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith

variable {ι : Type*} [Fintype ι]

/-- Density ratio for the precision `diag(1 + s k)`. -/
noncomputable def rat (k : ι → ℝ) (s : ℝ) (z : ι → ℝ) : ℝ :=
  ∏ j, (Real.sqrt (1 + s * k j) * Real.exp (-(s * k j * z j ^ 2 / 2)))

/-- Centered quadratic form. -/
noncomputable def Qf (k z : ι → ℝ) : ℝ := ∑ j, k j * (z j ^ 2 - 1) / 2

/-- Normalizing exponent. -/
noncomputable def cf (k : ι → ℝ) (s : ℝ) : ℝ := ∑ j, (s * k j / 2 - Real.log (1 + s * k j) / 2)

lemma rat_eq {k : ι → ℝ} {s : ℝ} (hs : ∀ j, 0 < 1 + s * k j) (z : ι → ℝ) :
    rat k s z = Real.exp (-(s * Qf k z) - cf k s) := by
  have h1 : -(s * Qf k z) - cf k s =
      ∑ j, (Real.log (1 + s * k j) / 2 + -(s * k j * z j ^ 2 / 2)) := by
    rw [Qf, cf, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Real.exp_sum, rat]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Real.exp_add, Real.exp_half, Real.exp_log (hs j)]

lemma rat_pos {k : ι → ℝ} {s : ℝ} (hs : ∀ j, 0 < 1 + s * k j) (z : ι → ℝ) : 0 < rat k s z := by
  rw [rat_eq hs]; exact Real.exp_pos _

lemma cf_nonneg {k : ι → ℝ} {s : ℝ} (hs : ∀ j, 0 < 1 + s * k j) : 0 ≤ cf k s :=
  Finset.sum_nonneg fun j _ => by
    have := Real.log_le_sub_one_of_pos (hs j); linarith

lemma cf_le {k : ι → ℝ} {s : ℝ} (hs : ∀ j, |s * k j| ≤ 2/3) :
    cf k s ≤ s ^ 2 * (∑ j, k j ^ 2) / 2 := by
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := abs_le.mp (hs j)
  have := sub_sq_le_log (y := s * k j) (by linarith [h.1]) h.2
  nlinarith

lemma pos_of_abs_le {k : ι → ℝ} {s : ℝ} (hs : ∀ j, |s * k j| ≤ 2/3) (j : ι) : 0 < 1 + s * k j := by
  have := (abs_le.mp (hs j)).1; linarith

lemma measurable_rat (k : ι → ℝ) (s : ℝ) : Measurable (rat k s) := by
  unfold rat; fun_prop

lemma measurable_Qf (k : ι → ℝ) : Measurable (Qf k) := by
  unfold Qf; fun_prop

lemma gaussianPDF_ratio_scale {b : ℝ} (hb : 0 < b) (x : ℝ) :
    gaussianPDFReal 0 (Real.toNNReal b⁻¹) x / gaussianPDFReal 0 1 x =
      Real.sqrt b * Real.exp (-((b - 1) * x ^ 2 / 2)) := by
  simp only [gaussianPDFReal, Real.coe_toNNReal _ (inv_nonneg.mpr hb.le), NNReal.coe_one, sub_zero,
    mul_one]
  have hp : (0:ℝ) < 2 * Real.pi := by positivity
  have h1 : Real.sqrt (2 * Real.pi * b⁻¹) = Real.sqrt (2 * Real.pi) * (Real.sqrt b)⁻¹ := by
    rw [Real.sqrt_mul hp.le, Real.sqrt_inv]
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr hp
  rw [h1, mul_div_mul_comm, ← Real.exp_sub]
  congr 1
  · field_simp
  · congr 1; field_simp; ring

/-- The scaled Gaussian vector has density `rat k s`. -/
theorem stdPi_map_scale {k : ι → ℝ} {s : ℝ} (hs : ∀ j, 0 < 1 + s * k j) :
    (stdPi ι).map (fun z j => (Real.sqrt (1 + s * k j))⁻¹ * z j) =
      (stdPi ι).withDensity fun z => ENNReal.ofReal (rat k s z) := by
  classical
  have hv : ∀ j, Real.toNNReal (1 + s * k j)⁻¹ ≠ 0 := fun j => by
    simpa using hs j
  have h1 : (stdPi ι).map (fun z j => (Real.sqrt (1 + s * k j))⁻¹ * z j) =
      Measure.pi fun j => gaussianReal 0 (Real.toNNReal (1 + s * k j)⁻¹) := by
    have h0 : ∀ j, (gaussianReal 0 1).map (fun x => (Real.sqrt (1 + s * k j))⁻¹ * x) =
        gaussianReal 0 (Real.toNNReal (1 + s * k j)⁻¹) := by
      intro j
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
      ext
      rw [NNReal.coe_mul, NNReal.coe_one, mul_one, Real.coe_toNNReal _ (inv_nonneg.mpr (hs j).le)]
      change (Real.sqrt (1 + s * k j))⁻¹ ^ 2 = _
      rw [inv_pow, Real.sq_sqrt (hs j).le]
    have := (Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1)
      (f := fun j x => (Real.sqrt (1 + s * k j))⁻¹ * x) fun j => by fun_prop)
    simp only [h0] at this
    exact this
  rw [h1]
  have h2 : ∀ j, gaussianReal 0 (Real.toNNReal (1 + s * k j)⁻¹) = (gaussianReal 0 1).withDensity
      fun x => ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal (1 + s * k j)⁻¹) x /
        gaussianPDFReal 0 1 x) := fun j => gaussianReal_withDensity 0 (hv j)
  haveI : ∀ j, SigmaFinite ((gaussianReal 0 1).withDensity fun x =>
      ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal (1 + s * k j)⁻¹) x /
        gaussianPDFReal 0 1 x)) := fun j => by rw [← h2 j]; infer_instance
  rw [show (fun j => gaussianReal 0 (Real.toNNReal (1 + s * k j)⁻¹)) = _ from funext h2,
    pi_withDensity (μ := fun _ : ι => gaussianReal 0 1) fun j => measurable_ratio 0 _]
  unfold stdPi
  congr 1
  ext z
  rw [rat, ENNReal.ofReal_prod_of_nonneg fun j _ => by positivity]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [gaussianPDF_ratio_scale (hs j)]
  congr 3
  ring

lemma lintegral_rat {k : ι → ℝ} {s : ℝ} (hs : ∀ j, 0 < 1 + s * k j) :
    ∫⁻ z, ENNReal.ofReal (rat k s z) ∂(stdPi ι) = 1 := by
  have h := congrArg (fun μ : Measure (ι → ℝ) => μ univ) (stdPi_map_scale hs)
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [← h, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp

lemma lintegral_exp_Q {k : ι → ℝ} {κ : ℝ} (hκ : ∀ j, |κ * k j| ≤ 2/3) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (κ * Qf k z)) ∂(stdPi ι) ≤
      ENNReal.ofReal (Real.exp (κ ^ 2 * (∑ j, k j ^ 2) / 2)) := by
  have hκ' : ∀ j, |-κ * k j| ≤ 2/3 := fun j => by rw [neg_mul, abs_neg]; exact hκ j
  have h1 : ∀ z, ENNReal.ofReal (Real.exp (κ * Qf k z)) =
      ENNReal.ofReal (Real.exp (cf k (-κ))) * ENNReal.ofReal (rat k (-κ) z) := by
    intro z
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, rat_eq (pos_of_abs_le hκ'), ← Real.exp_add]
    congr 2; ring
  simp_rw [h1]
  rw [lintegral_const_mul _ (measurable_rat _ _).ennreal_ofReal, lintegral_rat (pos_of_abs_le hκ'),
    mul_one]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  simpa using cf_le hκ'

lemma lintegral_exp_absQ {k : ι → ℝ} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ j, |κ * k j| ≤ 2/3) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (κ * |Qf k z|)) ∂(stdPi ι) ≤
      ENNReal.ofReal (2 * Real.exp (κ ^ 2 * (∑ j, k j ^ 2) / 2)) := by
  have hκ' : ∀ j, |-κ * k j| ≤ 2/3 := fun j => by rw [neg_mul, abs_neg]; exact hκ j
  calc _ ≤ ∫⁻ z, (ENNReal.ofReal (Real.exp (κ * Qf k z)) +
        ENNReal.ofReal (Real.exp (-κ * Qf k z))) ∂(stdPi ι) := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases abs_cases (Qf k z) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]; linarith [Real.exp_pos (-κ * Qf k z)]
        · rw [h, show κ * -Qf k z = -κ * Qf k z by ring]; linarith [Real.exp_pos (κ * Qf k z)]
    _ ≤ _ := by
        rw [lintegral_add_left ((measurable_Qf k).const_mul κ).exp.ennreal_ofReal]
        refine (add_le_add (lintegral_exp_Q hκ) (lintegral_exp_Q hκ')).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1; rw [neg_sq]; ring

lemma pow_le_exp {X τ : ℝ} (hX : 0 ≤ X) (hτ : 0 < τ) {n : ℕ} (hn : 0 < n) :
    X ^ n ≤ (n / τ) ^ n * Real.exp (τ * X - n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : τ * X / n ≤ Real.exp (τ * X / n - 1) := by
    have := Real.add_one_le_exp (τ * X / n - 1); linarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 n
  rw [← Real.exp_nat_mul] at h2
  have e1 : (n:ℝ) * (τ * X / n - 1) = τ * X - n := by field_simp
  rw [e1] at h2
  calc X ^ n = (n / τ) ^ n * (τ * X / n) ^ n := by rw [← mul_pow]; congr 1; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

section Bounds
variable {k : ι → ℝ} {L s : ℝ}

lemma abs_k_le (hL : 0 < L) (hk : ∑ j, k j ^ 2 ≤ 4 * L ^ 2) (j : ι) : |k j| ≤ 2 * L := by
  have h1 : k j ^ 2 ≤ (2 * L) ^ 2 := by
    refine (Finset.single_le_sum (f := fun j => k j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ j)).trans (hk.trans (le_of_eq (by ring)))
  exact abs_le_of_sq_le_sq h1 (by positivity)

lemma abs_mul_k_le (hL : 0 < L) (hk : ∑ j, k j ^ 2 ≤ 4 * L ^ 2) {κ : ℝ} (hκ : |κ| ≤ 1 / (3 * L))
    (j : ι) : |κ * k j| ≤ 2/3 := by
  rw [abs_mul]
  calc |κ| * |k j| ≤ 1 / (3 * L) * (2 * L) :=
        mul_le_mul hκ (abs_k_le hL hk j) (abs_nonneg _) (by positivity)
    _ = 2/3 := by field_simp

lemma cf_le' (hL : 0 < L) (hk : ∑ j, k j ^ 2 ≤ 4 * L ^ 2) (hs : |s| ≤ 1 / (3 * L)) :
    cf k s ≤ 2 * s ^ 2 * L ^ 2 := by
  refine (cf_le (abs_mul_k_le hL hk hs)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hk (sq_nonneg s)]

/-- Even moments of `(r-1)/s`. -/
lemma lintegral_ypow (hL : 0 < L) (hk : ∑ j, k j ^ 2 ≤ 4 * L ^ 2) (hs : 0 < s) {n : ℕ}
    (hn : 0 < n) (he : Even n) (hsn : n * s < 1 / (3 * L)) :
    ∫⁻ z, ENNReal.ofReal (((rat k s z - 1) / s) ^ n) ∂(stdPi ι) ≤
      ENNReal.ofReal ((n / (1 / (3 * L) - n * s)) ^ n * Real.exp (2 / 3 * s * L - n) *
        (2 * Real.exp (2 / 9))) := by
  set t := 1 / (3 * L)
  have ht : 0 < t := by positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hst : s ≤ t := by nlinarith
  have hsa : |s| ≤ 1 / (3 * L) := by rw [abs_of_pos hs]; exact hst
  have hpos := pos_of_abs_le (abs_mul_k_le hL hk hsa)
  have hτ : 0 < t - n * s := by linarith
  have htk : ∀ j, |t * k j| ≤ 2/3 := abs_mul_k_le hL hk (by rw [abs_of_pos ht])
  have htL : t * L = 1 / 3 := by simp only [t]; field_simp
  have hpt : ∀ z, ((rat k s z - 1) / s) ^ n ≤
      ((n / (t - n * s)) ^ n * Real.exp (2 / 3 * s * L - n)) * Real.exp (t * |Qf k z|) := by
    intro z
    set X := |Qf k z| + 2 * s * L ^ 2
    have hX : 0 ≤ X := by positivity
    have hu : |-(s * Qf k z) - cf k s| ≤ s * X := by
      calc |-(s * Qf k z) - cf k s| ≤ |-(s * Qf k z)| + |cf k s| := abs_sub _ _
        _ ≤ s * |Qf k z| + 2 * s ^ 2 * L ^ 2 := by
            rw [abs_neg, abs_mul, abs_of_pos hs, abs_of_nonneg (cf_nonneg hpos)]
            gcongr; exact cf_le' hL hk hsa
        _ = s * X := by simp only [X]; ring
    have h1 : |rat k s z - 1| ≤ s * X * Real.exp (s * X) := by
      rw [rat_eq hpos]
      set u := -(s * Qf k z) - cf k s
      have h2 : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
        rw [abs_le]
        have a1 := Real.add_one_le_exp u
        have a2 := Real.add_one_le_exp (-u)
        have a3 : (1:ℝ) ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
        have a4 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr (le_abs_self u)
        constructor
        · nlinarith [neg_abs_le u, abs_nonneg u, mul_nonneg (abs_nonneg u) (sub_nonneg.mpr a3)]
        · have a5 : Real.exp u - 1 ≤ u * Real.exp u := by
            have : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
            nlinarith [Real.exp_pos u]
          have a6 : u * Real.exp u ≤ |u| * Real.exp u :=
            mul_le_mul_of_nonneg_right (le_abs_self u) (Real.exp_pos u).le
          have a7 : |u| * Real.exp u ≤ |u| * Real.exp |u| :=
            mul_le_mul_of_nonneg_left a4 (abs_nonneg u)
          linarith
      refine h2.trans ?_
      gcongr
    have h3 : |(rat k s z - 1) / s| ≤ X * Real.exp (s * X) := by
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
      calc _ ≤ _ := h1
        _ = _ := by ring
    calc ((rat k s z - 1) / s) ^ n = |(rat k s z - 1) / s| ^ n := (he.pow_abs _).symm
      _ ≤ (X * Real.exp (s * X)) ^ n := pow_le_pow_left₀ (abs_nonneg _) h3 n
      _ = X ^ n * Real.exp (n * (s * X)) := by rw [mul_pow, ← Real.exp_nat_mul]
      _ ≤ ((n / (t - n * s)) ^ n * Real.exp ((t - n * s) * X - n)) * Real.exp (n * (s * X)) := by
          gcongr; exact pow_le_exp hX hτ hn
      _ = _ := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2
          have : t * (2 * s * L ^ 2) = 2 / 3 * s * L := by
            calc t * (2 * s * L ^ 2) = 2 * s * L * (t * L) := by ring
              _ = _ := by rw [htL]; ring
          simp only [X]
          linear_combination this
  set K := (n / (t - n * s)) ^ n * Real.exp (2 / 3 * s * L - n)
  have hK : 0 ≤ K := by positivity
  calc _ ≤ ∫⁻ z, ENNReal.ofReal K * ENNReal.ofReal (Real.exp (t * |Qf k z|)) ∂(stdPi ι) := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_mul hK]
        exact ENNReal.ofReal_le_ofReal (hpt z)
    _ = ENNReal.ofReal K * ∫⁻ z, ENNReal.ofReal (Real.exp (t * |Qf k z|)) ∂(stdPi ι) :=
        lintegral_const_mul _ (by have := measurable_Qf k; fun_prop)
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (2 * Real.exp (2 / 9)) := by
        gcongr
        refine (lintegral_exp_absQ ht.le htk).trans (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) two_pos.le
        have : t ^ 2 * (4 * L ^ 2) / 2 = 2 / 9 := by
          calc t ^ 2 * (4 * L ^ 2) / 2 = 2 * (t * L) ^ 2 := by ring
            _ = _ := by rw [htL]; norm_num
        rw [← this]
        have := mul_le_mul_of_nonneg_left hk (sq_nonneg t)
        linarith
    _ = _ := by rw [← ENNReal.ofReal_mul hK]

/-- Negative moments of `r`. -/
lemma lintegral_rat_inv (hL : 0 < L) (hk : ∑ j, k j ^ 2 ≤ 4 * L ^ 2) (hs : 0 < s)
    (hsn : 6 * s ≤ 1 / (3 * L)) :
    ∫⁻ z, ENNReal.ofReal ((rat k s z)⁻¹ ^ 6) ∂(stdPi ι) ≤
      ENNReal.ofReal (Real.exp (12 * s ^ 2 * L ^ 2) * (2 * Real.exp (2 / 9))) := by
  set t := 1 / (3 * L)
  have ht : 0 < t := by positivity
  have hst : s ≤ t := by linarith
  have hsa : |s| ≤ 1 / (3 * L) := by rw [abs_of_pos hs]; exact hst
  have hpos := pos_of_abs_le (abs_mul_k_le hL hk hsa)
  have htk : ∀ j, |t * k j| ≤ 2/3 := abs_mul_k_le hL hk (by rw [abs_of_pos ht])
  have htL : t * L = 1 / 3 := by simp only [t]; field_simp
  calc _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (12 * s ^ 2 * L ^ 2)) *
        ENNReal.ofReal (Real.exp (t * |Qf k z|)) ∂(stdPi ι) := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [rat_eq hpos, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 := cf_le' hL hk hsa
        have h2 : s * Qf k z ≤ s * |Qf k z| := mul_le_mul_of_nonneg_left (le_abs_self _) hs.le
        have h3 : 6 * s * |Qf k z| ≤ t * |Qf k z| := mul_le_mul_of_nonneg_right hsn (abs_nonneg _)
        push_cast
        linarith
    _ = ENNReal.ofReal (Real.exp (12 * s ^ 2 * L ^ 2)) *
        ∫⁻ z, ENNReal.ofReal (Real.exp (t * |Qf k z|)) ∂(stdPi ι) :=
        lintegral_const_mul _ (by have := measurable_Qf k; fun_prop)
    _ ≤ ENNReal.ofReal (Real.exp (12 * s ^ 2 * L ^ 2)) * ENNReal.ofReal (2 * Real.exp (2 / 9)) := by
        gcongr
        refine (lintegral_exp_absQ ht.le htk).trans (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) two_pos.le
        have : t ^ 2 * (4 * L ^ 2) / 2 = 2 / 9 := by
          calc t ^ 2 * (4 * L ^ 2) / 2 = 2 * (t * L) ^ 2 := by ring
            _ = _ := by rw [htL]; norm_num
        rw [← this]
        have := mul_le_mul_of_nonneg_left hk (sq_nonneg t)
        linarith
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- The arithmetic mean of the two ratios is at least `1 - 2 s² L²`. -/
lemma half_rat_add_ge (hL : 0 < L) (hk : ∑ j, k j ^ 2 ≤ 4 * L ^ 2) (hs : |s| ≤ 1 / (3 * L))
    (z : ι → ℝ) : 1 - 2 * s ^ 2 * L ^ 2 ≤ (rat k s z + rat (fun j => -k j) s z) / 2 := by
  have hk' : ∑ j, (-k j) ^ 2 ≤ 4 * L ^ 2 := by simpa using hk
  rw [rat_eq (pos_of_abs_le (abs_mul_k_le hL hk hs)),
    rat_eq (k := fun j => -k j) (pos_of_abs_le (abs_mul_k_le (k := fun j => -k j) hL hk' hs))]
  have hQ : Qf (fun j => -k j) z = -Qf k z := by
    rw [Qf, Qf, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have h1 := cf_le' hL hk hs
  have h2 := cf_le' (k := fun j => -k j) hL hk' hs
  have h3 := Real.add_one_le_exp (-(s * Qf k z) - cf k s)
  have h4 := Real.add_one_le_exp (-(s * Qf (fun j => -k j) z) - cf (fun j => -k j) s)
  rw [hQ] at h4 ⊢
  linarith

end Bounds

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
