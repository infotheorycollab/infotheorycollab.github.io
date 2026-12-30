import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernaryGram
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianGram
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthPoissonCells
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthDensityConvergence
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineCommutator

/-!
# Gaussian limit of the Poisson Gram energy at the binary face

The ratio of the Gram integrand to the sum of the endpoint rows is
uniformly bounded. Cell interpolation is exact for the resulting homogeneous
integrand, and the endpoint density converges in (L^1).
-/

open Filter MeasureTheory Set
open scoped Topology
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private noncomputable def gramEnergy (p c₁ c₂ L M R : ℝ) : ℝ :=
  (c₁ * (R - L) + c₂ * (M - L)) ^ 2 / ((1 - p) * L + p * R)

private theorem gramEnergy_nonneg {p c₁ c₂ L M R : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    0 ≤ gramEnergy p c₁ c₂ L M R :=
  div_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (sub_nonneg.mpr hp₁) hL) (mul_nonneg hp₀ hR))

private theorem gramEnergy_le {p c₁ c₂ L M R K : ℝ}
    (hp₀ : 1 / 4 ≤ p) (hp₁ : p ≤ 3 / 4) (hL : 0 ≤ L) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hK : 1 ≤ K) (hML : M ≤ K * (L + R)) :
    gramEnergy p c₁ c₂ L M R ≤ 4 * (|c₁| + |c₂| * K) ^ 2 * (L + R) := by
  have hS : 0 ≤ L + R := add_nonneg hL hR
  have hQ : (L + R) / 4 ≤ (1 - p) * L + p * R := by
    nlinarith only [mul_nonneg (show 0 ≤ p - 1 / 4 by linarith) hR,
      mul_nonneg (show 0 ≤ 1 - p - 1 / 4 by linarith) hL]
  have hd₁ : |R - L| ≤ L + R := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd₂ : |M - L| ≤ K * (L + R) :=
    abs_le.mpr ⟨by nlinarith only [hM, hR, mul_nonneg (sub_nonneg.mpr hK) hS],
      by linarith only [hML, hL]⟩
  let C := |c₁| + |c₂| * K
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hnum : |c₁ * (R - L) + c₂ * (M - L)| ≤ C * (L + R) := by
    calc
      _ ≤ |c₁ * (R - L)| + |c₂ * (M - L)| := abs_add_le _ _
      _ ≤ |c₁| * (L + R) + |c₂| * (K * (L + R)) := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hd₁ (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hd₂ (abs_nonneg _))
      _ = _ := by dsimp [C]; ring
  rcases hS.eq_or_lt with hS₀ | hSp
  · have hL₀ : L = 0 := by linarith
    have hR₀ : R = 0 := by linarith
    simp [gramEnergy, hL₀, hR₀]
  · unfold gramEnergy
    have hQp : 0 < (1 - p) * L + p * R := (div_pos hSp (by norm_num)).trans_le hQ
    apply (div_le_iff₀ hQp).2
    calc
      _ ≤ (C * (L + R)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hnum 2
      _ = (4 * C ^ 2 * (L + R)) * ((L + R) / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by positivity)

private theorem poissonSpread_energy {r : ℝ} (hr : 0 < r)
    (p c₁ c₂ : ℝ) (L M R : ℕ → ℝ) (v : ℝ) :
    poissonSpread r (fun y => gramEnergy p c₁ c₂ (L y) (M y) (R y)) v =
      gramEnergy p c₁ c₂ (poissonSpread r L v) (poissonSpread r M v) (poissonSpread r R v) := by
  by_cases hv : ∃ y, v ∈ poissonCountCell r y
  · obtain ⟨y, hy⟩ := hv
    simp only [poissonSpread_eq_on_cell hr _ hy]
    unfold gramEnergy
    have hnum : (c₁ * (r * R y - r * L y) + c₂ * (r * M y - r * L y)) ^ 2 =
        r * (r * (c₁ * (R y - L y) + c₂ * (M y - L y)) ^ 2) := by ring
    have hden : (1 - p) * (r * L y) + p * (r * R y) =
        r * ((1 - p) * L y + p * R y) := by ring
    rw [hnum, hden, mul_div_assoc, mul_div_mul_left _ _ hr.ne']
  · push Not at hv
    simp only [poissonSpread, indicator_of_notMem (hv _), tsum_zero, gramEnergy, sub_self, mul_zero,
      zero_add, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div]

private theorem integral_gaussPdf_shift_eq_one (x : ℝ) : (∫ v, gaussPdf (v - x)) = 1 := by
  rw [integral_sub_right_eq_self, integral_gaussPdf_eq_one]

/-- The Poisson Gram energy of an arbitrary fixed linear combination of
the two signed rows converges to the corresponding Gaussian energy. -/
theorem poissonTernaryGram_energy_tendsto_integrable {b a t p : ℕ → ℝ} {A c₁ c₂ : ℝ}
    (hA : 0 < A) (hb₀ : ∀ n, 0 < b n) (ha₀ : ∀ n, 0 < a n)
    (htₗ : ∀ n, -a n < t n) (htᵣ : ∀ n, t n < a n)
    (hpₗ : ∀ n, 1 / 4 ≤ p n) (hpᵣ : ∀ n, p n ≤ 3 / 4)
    (hb : Tendsto b atTop atTop) (ha : Tendsto a atTop (𝓝 A))
    (ht : Tendsto t atTop (𝓝 0)) (hp : Tendsto p atTop (𝓝 (1 / 2))) :
    let L n := poissonPmf ((b n) ^ 2)
    let M n := poissonPmf ((b n + (a n + t n) / 2) ^ 2)
    let R n := poissonPmf ((b n + a n) ^ 2)
    let E₀ := fun v => (c₁ * (gaussPdf (v - A) - gaussPdf (v + A)) +
      c₂ * (gaussPdf v - gaussPdf (v + A))) ^ 2 / ((gaussPdf (v + A) + gaussPdf (v - A)) / 2)
    Tendsto (fun n => ∑' y, (c₁ * (R n y - L n y) + c₂ * (M n y - L n y)) ^ 2 /
      ((1 - p n) * L n y + p n * R n y)) atTop (𝓝 (∫ v, E₀ v)) ∧ Integrable E₀ := by
  intro L M R E₀
  let r (n : ℕ) := b n + a n / 2
  let l := fun n => poissonSpread (r n) (L n)
  let m := fun n => poissonSpread (r n) (M n)
  let u := fun n => poissonSpread (r n) (R n)
  let σ := fun n v => l n v + u n v
  let lG := fun v => gaussPdf (v + A)
  let mG := gaussPdf
  let uG := fun v => gaussPdf (v - A)
  let σG := fun v => lG v + uG v
  let H := fun n v => gramEnergy (p n) c₁ c₂ (l n v) (m n v) (u n v) / σ n v
  let HG := fun v => gramEnergy (1 / 2) c₁ c₂ (lG v) (mG v) (uG v) / σG v
  let lo n := (b n) ^ 2
  let mid n := (b n + (a n + t n) / 2) ^ 2
  let hi n := (b n + a n) ^ 2
  let K n := Real.exp (((hi n - lo n) ^ 2) / lo n)
  have hr₀ (n : ℕ) : 0 < r n := by dsimp [r]; positivity [hb₀ n, ha₀ n]
  have hr : Tendsto r atTop atTop := hb.atTop_add (ha.div_const 2)
  have hlo (n : ℕ) : 0 < lo n := sq_pos_of_pos (hb₀ n)
  have hm₀ (n : ℕ) : lo n ≤ mid n := pow_le_pow_left₀ (hb₀ n).le (by linarith [htₗ n]) 2
  have hm₁ (n : ℕ) : mid n ≤ hi n := by
    exact pow_le_pow_left₀ (by linarith [hb₀ n, htₗ n]) (by linarith [htᵣ n]) 2
  have hk₀ (n : ℕ) : 1 ≤ K n := Real.one_le_exp (div_nonneg (sq_nonneg _) (hlo n).le)
  have hL (n y : ℕ) : 0 ≤ L n y := poissonPmf_nonneg (hlo n).le y
  have hM (n y : ℕ) : 0 ≤ M n y := poissonPmf_nonneg ((hlo n).le.trans (hm₀ n)) y
  have hR (n y : ℕ) : 0 ≤ R n y :=
    poissonPmf_nonneg (((hlo n).le.trans (hm₀ n)).trans (hm₁ n)) y
  have hl (v : ℝ) : Tendsto (fun n => l n v) atTop (𝓝 (lG v)) := by
    have h := poissonSpread_row_tendsto hr ha.neg v
    have he (n : ℕ) : r n + (-a n) / 2 = b n := by dsimp [r]; ring
    simpa only [he, sub_neg_eq_add] using h
  have hm (v : ℝ) : Tendsto (fun n => m n v) atTop (𝓝 (mG v)) := by
    have h := poissonSpread_row_tendsto hr ht v
    have he (n : ℕ) : r n + t n / 2 = b n + (a n + t n) / 2 := by dsimp [r]; ring
    simpa only [he, sub_zero] using h
  have hu (v : ℝ) : Tendsto (fun n => u n v) atTop (𝓝 (uG v)) := by
    have h := poissonSpread_row_tendsto hr ha v
    have he (n : ℕ) : r n + a n / 2 = b n + a n := by dsimp [r]; ring
    simpa only [he] using h
  have hLG (v : ℝ) : 0 < lG v := by unfold lG gaussPdf; positivity
  have hUG (v : ℝ) : 0 < uG v := by unfold uG gaussPdf; positivity
  have hσ₀ (v : ℝ) : 0 < σG v := add_pos (hLG v) (hUG v)
  have hqG (v : ℝ) : 0 < (1 - (1 / 2 : ℝ)) * lG v + (1 / 2 : ℝ) * uG v := by
    linarith only [hLG v, hUG v]
  have hHlim (v : ℝ) : Tendsto (fun n => H n v) atTop (𝓝 (HG v)) := by
    have hq := (((tendsto_const_nhds (x := (1 : ℝ))).sub hp).mul (hl v)).add (hp.mul (hu v))
    have hnum := ((((hu v).sub (hl v)).const_mul c₁).add (((hm v).sub (hl v)).const_mul c₂)).pow 2
    exact (hnum.div hq (hqG v).ne').div ((hl v).add (hu v)) (hσ₀ v).ne'
  have hsumₗ (n : ℕ) : HasSum (L n) 1 := poissonPmf_hasSum_one (hlo n).le
  have hsumᵣ (n : ℕ) : HasSum (R n) 1 := poissonPmf_hasSum_one
    (((hlo n).le.trans (hm₀ n)).trans (hm₁ n))
  have hiₗ (n : ℕ) : Integrable (l n) :=
    poissonSpread_integrable_of_nonneg (hr₀ n) (hsumₗ n).summable (hL n)
  have hiᵣ (n : ℕ) : Integrable (u n) :=
    poissonSpread_integrable_of_nonneg (hr₀ n) (hsumᵣ n).summable (hR n)
  have hiσ (n : ℕ) : Integrable (σ n) := (hiₗ n).add (hiᵣ n)
  have hiG : Integrable σG := (integrable_gaussPdf_shift (-A)).add (integrable_gaussPdf_shift A) |>.congr
    (Eventually.of_forall fun v => by simp [σG, lG, uG])
  have hmσ (n : ℕ) : (∫ v, σ n v) = 2 := by
    rw [show (∫ v, σ n v) = (∫ v, l n v) + ∫ v, u n v from integral_add (hiₗ n) (hiᵣ n)]
    change (∫ v, poissonSpread (r n) (L n) v) + (∫ v, poissonSpread (r n) (R n) v) = 2
    rw [integral_poissonSpread (hr₀ n) (hsumₗ n).summable,
      integral_poissonSpread (hr₀ n) (hsumᵣ n).summable, (hsumₗ n).tsum_eq, (hsumᵣ n).tsum_eq]
    norm_num
  have hmG : (∫ v, σG v) = 2 := by
    have hl' : lG = fun v => gaussPdf (v - -A) := by funext v; simp [lG]
    change (∫ v, lG v + uG v) = 2
    rw [hl', integral_add (integrable_gaussPdf_shift (-A)) (integrable_gaussPdf_shift A)]
    change (∫ v, gaussPdf (v - -A)) + (∫ v, gaussPdf (v - A)) = 2
    rw [integral_gaussPdf_shift_eq_one, integral_gaussPdf_shift_eq_one]
    norm_num
  have hnnσ (n : ℕ) (v : ℝ) : 0 ≤ σ n v :=
    add_nonneg (poissonSpread_nonneg (hr₀ n).le (hL n) v) (poissonSpread_nonneg (hr₀ n).le (hR n) v)
  have hL1 := integral_abs_sub_tendsto_zero_of_density_tendsto hiσ hiG hnnσ
    (fun v => (hσ₀ v).le) (fun v => (hl v).add (hu v))
    (show Tendsto (fun n => ∫ v, σ n v) atTop (𝓝 (∫ v, σG v)) by
      simp only [hmσ, hmG]; exact tendsto_const_nhds)
  have hKlim : Tendsto K atTop (𝓝 (Real.exp ((2 * A) ^ 2))) := by
    have hrInv : Tendsto (fun n => (b n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hb
    have hs : Tendsto (fun n => (2 * a n + (a n) ^ 2 * (b n)⁻¹) ^ 2)
        atTop (𝓝 ((2 * A) ^ 2)) := by
      simpa only [mul_zero, add_zero] using ((ha.const_mul 2).add ((ha.pow 2).mul hrInv)).pow 2
    refine (Real.continuous_exp.continuousAt.tendsto.comp hs).congr' (Eventually.of_forall fun n => ?_)
    dsimp only [Function.comp_apply, K, hi, lo]
    congr 1
    field_simp [(hb₀ n).ne']
    ring
  let Kmax := Real.exp ((2 * A) ^ 2) + 1
  have hKmax : 1 ≤ Kmax := by dsimp [Kmax]; linarith [Real.exp_pos ((2 * A) ^ 2)]
  have hKe : ∀ᶠ n in atTop, K n ≤ Kmax :=
    (hKlim.eventually (Iio_mem_nhds (by dsimp [Kmax]; linarith : Real.exp ((2 * A) ^ 2) < Kmax))).mono
      fun _ hh => hh.le
  have hmBd (n y : ℕ) : M n y ≤ K n * (L n y + R n y) :=
    poissonPmf_mid_le_endpoint_sum (hlo n) (hm₀ n) (hm₁ n) y
  have hmB (n : ℕ) (v : ℝ) : m n v ≤ K n * σ n v := by
    by_cases hh : ∃ y, v ∈ poissonCountCell (r n) y
    · obtain ⟨y, hy⟩ := hh
      change poissonSpread (r n) (M n) v ≤ K n *
        (poissonSpread (r n) (L n) v + poissonSpread (r n) (R n) v)
      simp only [poissonSpread_eq_on_cell (hr₀ n) _ hy]
      have hh := mul_le_mul_of_nonneg_left (hmBd n y) (hr₀ n).le
      nlinarith only [hh]
    · push Not at hh
      simp only [m, σ, l, u, poissonSpread, indicator_of_notMem (hh _), tsum_zero, add_zero,
        mul_zero, le_refl]
  have hbnd : ∀ᶠ n in atTop, ∀ v, |H n v| ≤ 4 * (|c₁| + |c₂| * Kmax) ^ 2 := by
    filter_upwards [hKe] with n hn v
    have hl' := poissonSpread_nonneg (hr₀ n).le (hL n) v
    have hm' := poissonSpread_nonneg (hr₀ n).le (hM n) v
    have hu' := poissonSpread_nonneg (hr₀ n).le (hR n) v
    have hb' := (hmB n v).trans (mul_le_mul_of_nonneg_right hn (hnnσ n v))
    have hG := gramEnergy_le (c₁ := c₁) (c₂ := c₂) (hpₗ n) (hpᵣ n) hl' hm' hu' hKmax hb'
    have hnn : 0 ≤ H n v := div_nonneg
      (gramEnergy_nonneg (by linarith [hpₗ n]) (by linarith [hpᵣ n]) hl' hu') (hnnσ n v)
    rw [abs_of_nonneg hnn]
    rcases (hnnσ n v).eq_or_lt with hs | hs
    · have hz : σ n v = 0 := hs.symm
      simp only [H, hz, div_zero]
      positivity
    · exact (div_le_iff₀ hs).2 hG
  have hHm (n : ℕ) : AEStronglyMeasurable (H n) volume := by
    have hₗ := poissonSpread_measurable (r n) (L n)
    have hₘ := poissonSpread_measurable (r n) (M n)
    have hᵣ := poissonSpread_measurable (r n) (R n)
    have hnum := (((hᵣ.sub hₗ).const_mul c₁).add ((hₘ.sub hₗ).const_mul c₂)).pow_const (2 : ℕ)
    have hden := (hₗ.const_mul (1 - p n)).add (hᵣ.const_mul (p n))
    exact ((hnum.div hden).div (hₗ.add hᵣ)).aestronglyMeasurable
  have hlim := integral_density_mul_tendsto hiσ hiG hHm (fun v => (hσ₀ v).le)
    hbnd (Eventually.of_forall hHlim) hL1
  have hsum (n : ℕ) : Summable (fun y => gramEnergy (p n) c₁ c₂ (L n y) (M n y) (R n y)) := by
    have hmajor := ((hsumₗ n).summable.add (hsumᵣ n).summable).mul_left
      (4 * (|c₁| + |c₂| * K n) ^ 2)
    refine Summable.of_nonneg_of_le (fun y => gramEnergy_nonneg (by linarith [hpₗ n])
      (by linarith [hpᵣ n]) (hL n y) (hR n y)) (fun y => ?_) hmajor
    exact gramEnergy_le (hpₗ n) (hpᵣ n) (hL n y) (hM n y) (hR n y) (hk₀ n) (hmBd n y)
  have hEq (n : ℕ) (v : ℝ) : σ n v * H n v =
      gramEnergy (p n) c₁ c₂ (l n v) (m n v) (u n v) := by
    rcases (hnnσ n v).eq_or_lt with hz | hp
    · have hh : l n v + u n v = 0 := hz.symm
      have hₗ := poissonSpread_nonneg (hr₀ n).le (hL n) v
      have hᵣ := poissonSpread_nonneg (hr₀ n).le (hR n) v
      have hl₀ : l n v = 0 := by linarith
      have hu₀ : u n v = 0 := by linarith
      simp [σ, hh, gramEnergy, hl₀, hu₀]
    · exact mul_div_cancel₀ _ hp.ne'
  have hIntEq (n : ℕ) : (∫ v, σ n v * H n v) =
      ∑' y, gramEnergy (p n) c₁ c₂ (L n y) (M n y) (R n y) := by
    simp_rw [hEq n]
    have hspread (v : ℝ) :
        poissonSpread (r n) (fun y => gramEnergy (p n) c₁ c₂ (L n y) (M n y) (R n y)) v =
          gramEnergy (p n) c₁ c₂ (l n v) (m n v) (u n v) :=
      poissonSpread_energy (hr₀ n) (p n) c₁ c₂ (L n) (M n) (R n) v
    exact (integral_congr_ae (Eventually.of_forall fun v => (hspread v).symm)).trans
      (integral_poissonSpread (hr₀ n) (hsum n))
  have hGval (v : ℝ) : σG v * HG v =
      (c₁ * (gaussPdf (v - A) - gaussPdf (v + A)) + c₂ * (gaussPdf v - gaussPdf (v + A))) ^ 2 /
        ((gaussPdf (v + A) + gaussPdf (v - A)) / 2) := by
    dsimp only [HG]
    rw [mul_div_cancel₀ _ (hσ₀ v).ne']
    unfold gramEnergy
    congr 1
    dsimp [lG, uG]
    ring
  simp_rw [hIntEq, hGval] at hlim
  have hHGm : Measurable HG := by
    unfold HG σG gramEnergy lG mG uG gaussPdf
    fun_prop
  have hHGB (v : ℝ) : |HG v| ≤ 4 * (|c₁| + |c₂| * Kmax) ^ 2 :=
    le_of_tendsto (hHlim v).abs (hbnd.mono fun _ h => h v)
  have hE : Integrable (fun v => σG v * HG v) :=
    (hiG.const_mul (4 * (|c₁| + |c₂| * Kmax) ^ 2)).mono'
      (hiG.aestronglyMeasurable.mul hHGm.aestronglyMeasurable)
      (Eventually.of_forall fun v => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hσ₀ v), mul_comm _ (σG v)]
        exact mul_le_mul_of_nonneg_left (hHGB v) (hσ₀ v).le)
  exact ⟨hlim, hE.congr (Eventually.of_forall hGval)⟩

private theorem integral_polarization {f g h j : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h)
    (hpol : ∀ v, (f v - g v - h v) / 2 = j v) :
    ((∫ v, f v) - (∫ v, g v) - (∫ v, h v)) / 2 = ∫ v, j v := by
  have hsub := integral_sub' (hf.sub hg) hh
  rw [integral_sub' hf hg] at hsub
  rw [← hsub, ← integral_div]
  exact integral_congr_ae (Eventually.of_forall hpol)

set_option maxHeartbeats 600000 in
/-- The exact Poisson Schur complement converges to a strictly positive
Gaussian Schur complement. -/
theorem poissonTernaryGram_schur_tendsto {b a t p : ℕ → ℝ} {A : ℝ}
    (hA : 0 < A) (hb₀ : ∀ n, 0 < b n) (ha₀ : ∀ n, 0 < a n)
    (htₗ : ∀ n, -a n < t n) (htᵣ : ∀ n, t n < a n)
    (hpₗ : ∀ n, 1 / 4 ≤ p n) (hpᵣ : ∀ n, p n ≤ 3 / 4)
    (hb : Tendsto b atTop atTop) (ha : Tendsto a atTop (𝓝 A))
    (ht : Tendsto t atTop (𝓝 0)) (hp : Tendsto p atTop (𝓝 (1 / 2))) :
    let L n := poissonPmf ((b n) ^ 2)
    let M n := poissonPmf ((b n + (a n + t n) / 2) ^ 2)
    let R n := poissonPmf ((b n + a n) ^ 2)
    let Q n y := (1 - p n) * L n y + p n * R n y
    let D₁ n y := R n y - L n y
    let D₂ n y := M n y - L n y
    let QG v := (gaussPdf (v + A) + gaussPdf (v - A)) / 2
    let DG₁ v := gaussPdf (v - A) - gaussPdf (v + A)
    let DG₂ v := gaussPdf v - gaussPdf (v + A)
    let G₁₁ := ∫ v, DG₁ v ^ 2 / QG v
    let G₁₂ := ∫ v, DG₁ v * DG₂ v / QG v
    let G₂₂ := ∫ v, DG₂ v ^ 2 / QG v
    let S := G₂₂ - G₁₂ ^ 2 / G₁₁
    0 < S ∧ Tendsto (fun n => (∑' y, D₂ n y ^ 2 / Q n y) -
      (∑' y, D₁ n y * D₂ n y / Q n y) ^ 2 / (∑' y, D₁ n y ^ 2 / Q n y)) atTop (𝓝 S) := by
  intro L M R Q D₁ D₂ QG DG₁ DG₂ G₁₁ G₁₂ G₂₂ S
  have hG := gaussian_binary_gram_schur_pos hA
  have hGp : 0 < G₁₁ := hG.1
  have hSchur : 0 < S := hG.2
  have hlim (c₁ c₂ : ℝ) :=
    poissonTernaryGram_energy_tendsto_integrable (c₁ := c₁) (c₂ := c₂) hA hb₀ ha₀ htₗ htᵣ
      hpₗ hpᵣ hb ha ht hp
  obtain ⟨h10, i10⟩ := hlim 1 0
  obtain ⟨h01, i01⟩ := hlim 0 1
  obtain ⟨h11, i11⟩ := hlim 1 1
  have h10' : Tendsto (fun n => ∑' y, D₁ n y ^ 2 / Q n y) atTop (𝓝 G₁₁) := by
    simpa only [one_mul, zero_mul, add_zero, L, R, D₁, Q, G₁₁, DG₁, QG] using h10
  have h01' : Tendsto (fun n => ∑' y, D₂ n y ^ 2 / Q n y) atTop (𝓝 G₂₂) := by
    simpa only [one_mul, zero_mul, zero_add, L, M, R, D₂, Q, G₂₂, DG₂, QG] using h01
  have h11' : Tendsto (fun n => ∑' y, (D₁ n y + D₂ n y) ^ 2 / Q n y)
      atTop (𝓝 (∫ v, (DG₁ v + DG₂ v) ^ 2 / QG v)) := by
    simpa only [one_mul, L, M, R, D₁, D₂, Q, DG₁, DG₂, QG] using h11
  have hpolar (x y q : ℝ) : ((x + y) ^ 2 / q - x ^ 2 / q - y ^ 2 / q) / 2 = x * y / q := by
    simp only [div_eq_mul_inv]
    ring
  have hG₁₂ : ((∫ v, (DG₁ v + DG₂ v) ^ 2 / QG v) - G₁₁ - G₂₂) / 2 = G₁₂ := by
    have hA₀ : Integrable (fun v => (DG₁ v + DG₂ v) ^ 2 / QG v) := by
      simpa only [one_mul, DG₁, DG₂, QG] using i11
    have hA₁ : Integrable (fun v => DG₁ v ^ 2 / QG v) := by
      simpa only [one_mul, zero_mul, add_zero, DG₁, DG₂, QG] using i10
    have hA₂ : Integrable (fun v => DG₂ v ^ 2 / QG v) := by
      simpa only [one_mul, zero_mul, zero_add, DG₁, DG₂, QG] using i01
    exact integral_polarization hA₀ hA₁ hA₂ (fun v => hpolar (DG₁ v) (DG₂ v) (QG v))
  have hP₁₂ (n : ℕ) : ((∑' y, (D₁ n y + D₂ n y) ^ 2 / Q n y) -
      (∑' y, D₁ n y ^ 2 / Q n y) - (∑' y, D₂ n y ^ 2 / Q n y)) / 2 =
        ∑' y, D₁ n y * D₂ n y / Q n y := by
    have hl : b n < b n + (a n + t n) / 2 := by linarith [htₗ n]
    have hr : b n + (a n + t n) / 2 < b n + a n := by linarith [htᵣ n]
    have hsum {c₁ c₂ : ℝ} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
        Summable (fun y => (c₁ * D₁ n y + c₂ * D₂ n y) ^ 2 / Q n y) :=
      (poisson_ternary_gram_form_pos (sq_pos_of_pos (hb₀ n))
        (pow_lt_pow_left₀ hl (hb₀ n).le (by norm_num))
        (pow_lt_pow_left₀ hr ((hb₀ n).trans hl).le (by norm_num))
        (hpₗ n) (hpᵣ n) hc).1
    have hA₀ : Summable (fun y => (D₁ n y + D₂ n y) ^ 2 / Q n y) := by
      simpa only [one_mul] using hsum (c₁ := 1) (c₂ := 1) (Or.inl one_ne_zero)
    have hA₁ : Summable (fun y => D₁ n y ^ 2 / Q n y) := by
      simpa only [one_mul, zero_mul, add_zero] using hsum (c₁ := 1) (c₂ := 0) (Or.inl one_ne_zero)
    have hA₂ : Summable (fun y => D₂ n y ^ 2 / Q n y) := by
      simpa only [one_mul, zero_mul, zero_add] using hsum (c₁ := 0) (c₂ := 1) (Or.inr one_ne_zero)
    rw [← hA₀.tsum_sub hA₁, ← (hA₀.sub hA₁).tsum_sub hA₂, ← tsum_div_const]
    simp only [hpolar]
  have h12 : Tendsto (fun n => ∑' y, D₁ n y * D₂ n y / Q n y) atTop (𝓝 G₁₂) := by
    simpa only [hP₁₂, hG₁₂] using ((h11'.sub h10').sub h01').div_const 2
  exact ⟨hSchur, h01'.sub ((h12.pow 2).div h10' hGp.ne')⟩

/-- A positive limiting contrast slope and Schur complement give positive
limits for the middle-weight and capacity coefficients. -/
theorem poissonTransition_coefficients_tendsto {g S : ℕ → ℝ} {g₀ S₀ : ℝ}
    (hg₀ : 0 < g₀) (hS₀ : 0 < S₀)
    (hg : Tendsto g atTop (𝓝 g₀)) (hS : Tendsto S atTop (𝓝 S₀)) :
    0 < g₀ / S₀ ∧ 0 < g₀ ^ 2 / S₀ ∧
      Tendsto (fun n => g n / S n) atTop (𝓝 (g₀ / S₀)) ∧
      Tendsto (fun n => g n ^ 2 / S n) atTop (𝓝 (g₀ ^ 2 / S₀)) :=
  ⟨div_pos hg₀ hS₀, div_pos (sq_pos_of_pos hg₀) hS₀, hg.div hS hS₀.ne',
    (hg.pow 2).div hS hS₀.ne'⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonTernaryGram_energy_tendsto_integrable,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonTernaryGram_schur_tendsto,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonTransition_coefficients_tendsto] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
