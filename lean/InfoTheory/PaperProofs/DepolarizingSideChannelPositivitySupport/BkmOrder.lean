import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.RelativeEntropyDPI
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Module 1: BKM Fisher Metric, Relative-Entropy Integral Identity, and Less-Noisy Order Equivalence

Formalizes Section II-B and **Lemma 1 (`lem:bkm-equiv`)** of
`depolarizing-side-channel-positivity`:
1. Logarithmic mean `logMean` and its resolvent integral `∫_{0}^{∞} ((a+t)(b+t))⁻¹ dt = L(a,b)⁻¹`.
2. Bogoliubov–Kubo–Mori (BKM) Fisher quadratic form `bkmMetric X σ` in spectral eigenbasis form,
   its equivalence to the resolvent integral `∫_{0}^{∞} Re Tr(X (σ + tI)⁻¹ X (σ + tI)⁻¹) dt`,
   and its invariance/homogeneity properties.
3. Natural-logarithm Umegaki relative entropy `relEntNat` and Holevo information `holevoNat`.
4. Exact integral identity (`relEntNat_eq_bkm_integral`):
   `D(ρ ‖ σ) = ∫_{0}^{1} (1 - t) J_BKM(ρ - σ ‖ (1 - t)σ + tρ) dt` for faithful states `ρ, σ`.
5. **Lemma 1 (`lem_bkm_equiv`)**: Equivalence of Holevo (`IsLessNoisy`), relative-entropy
   (`IsRelEntDominated`), and BKM (`IsBkmDominated`) channel orders on finite-dimensional spaces.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology MeasureTheory intervalIntegral

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

noncomputable section

/-! ### Section 1: Logarithmic Mean and Resolvent Integral -/

/-- The logarithmic mean `L(a, b) = (a - b) / (ln a - ln b)` with `L(a, a) = a`. -/
def logMean (a b : ℝ) : ℝ :=
  if a = b then a else (a - b) / (Real.log a - Real.log b)

/-- The conjugate logarithmic mean `L*(a, b) = a b / L(a, b)`. -/
def logMeanStar (a b : ℝ) : ℝ :=
  a * b / logMean a b

lemma logMean_self (a : ℝ) : logMean a a = a := by
  simp [logMean]

lemma logMean_symm (a b : ℝ) : logMean a b = logMean b a := by
  unfold logMean
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    simp only [h, h', ↓reduceIte]
    rw [← neg_sub a b, ← neg_sub (Real.log a) (Real.log b), neg_div_neg_eq]

lemma logMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < logMean a b := by
  unfold logMean
  by_cases h : a = b
  · subst h; simpa using ha
  · simp only [h, ↓reduceIte]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact div_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (Real.log_lt_log ha hlt))
    · exact div_pos (sub_pos.mpr hgt) (sub_pos.mpr (Real.log_lt_log hb hgt))

lemma logMean_eq_div_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    logMean a b = (a - b) / Real.log (a / b) := by
  simp only [logMean, hab, ↓reduceIte, Real.log_div ha.ne' hb.ne']

lemma logMeanStar_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    logMeanStar a b = a * b * Real.log (a / b) / (a - b) := by
  rw [logMeanStar, logMean_eq_div_log_div ha hb hab, div_div_eq_mul_div]

lemma logMean_mul_left {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    logMean (c * a) (c * b) = c * logMean a b := by
  unfold logMean
  by_cases h : a = b
  · subst h; simp
  · have h' : c * a ≠ c * b := fun hc' => h (mul_left_cancel₀ hc.ne' hc')
    simp only [h, h', ↓reduceIte, Real.log_mul hc.ne' ha.ne', Real.log_mul hc.ne' hb.ne']
    ring

lemma min_le_logMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min a b ≤ logMean a b := by
  wlog hle : a ≤ b generalizing a b
  · rw [min_comm, logMean_symm]
    exact this hb ha (le_of_not_ge hle)
  rw [min_eq_left hle]
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [logMean_self]
  · rw [logMean, ite_eq_right_iff.mpr (fun h => absurd h hlt.ne)]
    have hlog : Real.log a < Real.log b := Real.log_lt_log ha hlt
    have hba : 0 < Real.log b - Real.log a := sub_pos.mpr hlog
    rw [← neg_sub b a, ← neg_sub (Real.log b) (Real.log a), neg_div_neg_eq, le_div_iff₀ hba]
    have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h1
    have h2 : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) :=
      mul_le_mul_of_nonneg_left h1 ha.le
    have h3 : a * (b / a - 1) = b - a := by field_simp [ha.ne']
    linarith

/-- Resolvent integral identity for the logarithmic mean:
`∫_{0}^{∞} ((a + t)(b + t))⁻¹ dt = (logMean a b)⁻¹` for `a, b > 0`. -/
lemma integral_Ioi_inv_mul_eq_inv_logMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), ((a + t) * (b + t))⁻¹ = (logMean a b)⁻¹ := by
  have hint_pos : ∀ c : ℝ, 0 < c → ∀ t ∈ Set.Ici (0 : ℝ), 0 < c + t := fun c hc t ht => by
    linarith [Set.mem_Ici.mp ht]
  have hcont : ContinuousOn (fun t : ℝ => ((a + t) * (b + t))⁻¹) (Set.Ici 0) := by
    refine ContinuousOn.inv₀ ?_ (fun t ht => mul_ne_zero (hint_pos a ha t ht).ne' (hint_pos b hb t ht).ne')
    exact (continuousOn_const.add continuousOn_id).mul (continuousOn_const.add continuousOn_id)
  have hbound : ∀ R : ℝ, 0 ≤ R →
      ∫ t in (0 : ℝ)..R, ((a + t) * (b + t))⁻¹ =
        if a = b then a⁻¹ - (a + R)⁻¹
        else (Real.log ((a + R) / (b + R)) - Real.log (a / b)) / (b - a) := by
    intro R hR
    split_ifs with hab
    · subst hab
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun x => -(a + x)⁻¹) (((a + t) * (a + t))⁻¹) t := by
        intro t ht
        rw [Set.uIcc_of_le hR] at ht
        have hpos : a + t ≠ 0 := by linarith [ht.1]
        have h1 : HasDerivAt (fun x => a + x) 1 t := by
          simpa using (hasDerivAt_id t).const_add a
        have h2 := (h1.inv hpos).neg
        convert h2 using 1
        field_simp [hpos]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont.mono (by rw [Set.uIcc_of_le hR]; exact fun t ht => ht.1)).intervalIntegrable
      rw [hftc]; ring
    · have hd : ∀ t ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun x => (Real.log (a + x) - Real.log (b + x)) / (b - a))
            (((a + t) * (b + t))⁻¹) t := by
        intro t ht
        rw [Set.uIcc_of_le hR] at ht
        have hap : a + t ≠ 0 := by linarith [ht.1]
        have hbp : b + t ≠ 0 := by linarith [ht.1]
        have h1 : HasDerivAt (fun x => Real.log (a + x)) (1 / (a + t)) t := by
          simpa using ((hasDerivAt_id t).const_add a).log hap
        have h2 : HasDerivAt (fun x => Real.log (b + x)) (1 / (b + t)) t := by
          simpa using ((hasDerivAt_id t).const_add b).log hbp
        have h3 := (h1.sub h2).div_const (b - a)
        convert h3 using 1
        have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
        field_simp [hap, hbp, hne]
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont.mono (by rw [Set.uIcc_of_le hR]; exact fun t ht => ht.1)).intervalIntegrable
      rw [hftc, add_zero, add_zero,
        Real.log_div (by linarith : a + R ≠ 0) (by linarith : b + R ≠ 0),
        Real.log_div ha.ne' hb.ne']
      ring
  have htend : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, ((a + t) * (b + t))⁻¹)
      atTop (𝓝 (logMean a b)⁻¹) := by
    have hcongr : (fun R : ℝ => ∫ t in (0 : ℝ)..R, ((a + t) * (b + t))⁻¹) =ᶠ[atTop]
        fun R => if a = b then a⁻¹ - (a + R)⁻¹
          else (Real.log ((a + R) / (b + R)) - Real.log (a / b)) / (b - a) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact hbound R hR
    refine Tendsto.congr' hcongr.symm ?_
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, logMean_self]
      have hadd : Tendsto (fun R : ℝ => a + R) atTop atTop :=
        tendsto_atTop_add_const_left atTop a tendsto_id
      have h0 : Tendsto (fun R : ℝ => (a + R)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hadd
      simpa using tendsto_const_nhds.sub h0
    · simp only [hab, ↓reduceIte, logMean_eq_div_log_div ha hb hab]
      have hrat : Tendsto (fun R : ℝ => (a + R) / (b + R)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun R : ℝ => (a / R + 1) / (b / R + 1)) atTop (𝓝 ((0 + 1) / (0 + 1))) :=
          ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).div
            ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds) (by norm_num)
        simp only [zero_add, div_one] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        have hR' : R ≠ 0 := hR.ne'
        have hbR : b + R ≠ 0 := by linarith
        field_simp [hR', hbR]
      have hlog1 : Tendsto (fun R : ℝ => Real.log ((a + R) / (b + R))) atTop (𝓝 0) := by
        have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
        simpa [Function.comp_def, Real.log_one] using h
      have hsub : Tendsto (fun R : ℝ => (Real.log ((a + R) / (b + R)) - Real.log (a / b)) / (b - a))
          atTop (𝓝 ((0 - Real.log (a / b)) / (b - a))) :=
        (hlog1.sub tendsto_const_nhds).div_const (b - a)
      convert hsub using 1
      rw [zero_sub, neg_div, inv_div, ← neg_sub a b, div_neg, neg_neg]
  have hint : IntegrableOn (fun t : ℝ => ((a + t) * (b + t))⁻¹) (Set.Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (logMean a b)⁻¹ 0
      (fun R => ?_) tendsto_id ?_
    · change IntegrableOn (fun t : ℝ => ((a + t) * (b + t))⁻¹) (Set.Ioc 0 R) volume
      by_cases hR : 0 ≤ R
      · exact (hcont.mono (Set.Icc_subset_Ici_self)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      · rw [Set.Ioc_eq_empty (by linarith)]; exact integrableOn_empty
    · refine htend.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hR] at ht
      have hpos : 0 < ((a + t) * (b + t))⁻¹ :=
        inv_pos.mpr (mul_pos (by linarith [ht.1]) (by linarith [ht.1]))
      exact (Real.norm_of_nonneg hpos.le).symm
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id) htend

lemma integrableOn_Ioi_inv_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => ((a + t) * (b + t))⁻¹) (Set.Ioi 0) volume := by
  have hcont : ContinuousOn (fun t : ℝ => ((a + t) * (b + t))⁻¹) (Set.Ici 0) := by
    refine ContinuousOn.inv₀ ?_ (fun t ht =>
      mul_ne_zero (add_pos_of_pos_of_nonneg ha (Set.mem_Ici.mp ht)).ne'
        (add_pos_of_pos_of_nonneg hb (Set.mem_Ici.mp ht)).ne')
    exact (continuousOn_const.add continuousOn_id).mul (continuousOn_const.add continuousOn_id)
  have hbound : ∀ R : ℝ, 0 ≤ R →
      ∫ t in (0 : ℝ)..R, ‖((a + t) * (b + t))⁻¹‖ ≤ (min a b)⁻¹ := by
    intro R hR
    have hm : 0 < min a b := lt_min ha hb
    have hle : ∀ t ∈ Set.uIcc (0 : ℝ) R, ‖((a + t) * (b + t))⁻¹‖ ≤ ((min a b + t) * (min a b + t))⁻¹ := by
      intro t ht
      rw [Set.uIcc_of_le hR] at ht
      have h1 : 0 < min a b + t := by linarith [ht.1]
      have h2 : (min a b + t) * (min a b + t) ≤ (a + t) * (b + t) :=
        mul_le_mul (by linarith [min_le_left a b]) (by linarith [min_le_right a b]) h1.le (by linarith [min_le_left a b])
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg (by linarith [ht.1]) (by linarith [ht.1])))]
      exact inv_anti₀ (mul_pos h1 h1) h2
    have hcont_m : ContinuousOn (fun t : ℝ => ((min a b + t) * (min a b + t))⁻¹) (Set.Ici 0) := by
      refine ContinuousOn.inv₀ ?_ (fun t ht =>
        mul_ne_zero (add_pos_of_pos_of_nonneg hm (Set.mem_Ici.mp ht)).ne'
          (add_pos_of_pos_of_nonneg hm (Set.mem_Ici.mp ht)).ne')
      exact (continuousOn_const.add continuousOn_id).mul (continuousOn_const.add continuousOn_id)
    calc ∫ t in (0 : ℝ)..R, ‖((a + t) * (b + t))⁻¹‖
        ≤ ∫ t in (0 : ℝ)..R, ((min a b + t) * (min a b + t))⁻¹ :=
          intervalIntegral.integral_mono_on hR
            (hcont.norm.mono (by rw [Set.uIcc_of_le hR]; exact fun t ht => ht.1)).intervalIntegrable
            (hcont_m.mono (by rw [Set.uIcc_of_le hR]; exact fun t ht => ht.1)).intervalIntegrable
            (fun t ht => hle t (by rwa [Set.uIcc_of_le hR]))
      _ = (min a b)⁻¹ - (min a b + R)⁻¹ := by
          have hd : ∀ t ∈ Set.uIcc (0 : ℝ) R,
              HasDerivAt (fun x => -(min a b + x)⁻¹) (((min a b + t) * (min a b + t))⁻¹) t := by
            intro t ht
            rw [Set.uIcc_of_le hR] at ht
            have hpos : min a b + t ≠ 0 := by linarith [ht.1]
            have h1 : HasDerivAt (fun x => min a b + x) 1 t := by
              simpa using (hasDerivAt_id t).const_add (min a b)
            convert (h1.inv hpos).neg using 1
            field_simp [hpos]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (hcont_m.mono (by rw [Set.uIcc_of_le hR]; exact fun t ht => ht.1)).intervalIntegrable]
          ring
      _ ≤ (min a b)⁻¹ := by
          have : 0 ≤ (min a b + R)⁻¹ := inv_nonneg.mpr (by linarith)
          linarith
  exact integrableOn_Ioi_of_intervalIntegral_norm_bounded (min a b)⁻¹ 0
    (fun R => by
      change IntegrableOn _ (Set.Ioc 0 R) volume
      by_cases hR : 0 ≤ R
      · exact (hcont.mono (Set.Icc_subset_Ici_self)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      · rw [Set.Ioc_eq_empty (by linarith)]; exact integrableOn_empty)
    tendsto_id (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR; exact hbound R hR)

/-- Scalar logarithm difference as an improper resolvent integral:
`∫_{0}^{∞} ((b + t)⁻¹ - (a + t)⁻¹) dt = ln a - ln b` for `a, b > 0`. -/
lemma integral_Ioi_sub_inv_eq_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), ((b + t)⁻¹ - (a + t)⁻¹) = Real.log a - Real.log b := by
  have heq : ∀ t ∈ Set.Ioi (0 : ℝ), (b + t)⁻¹ - (a + t)⁻¹ = (a - b) * ((a + t) * (b + t))⁻¹ := by
    intro t ht
    have hat : a + t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have hbt : b + t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    field_simp [hat, hbt]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_const_mul,
    integral_Ioi_inv_mul_eq_inv_logMean ha hb]
  by_cases hab : a = b
  · subst hab; simp
  · rw [logMean, ite_eq_right_iff.mpr (fun h => absurd h hab), inv_div]
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
    field_simp [hne]

/-! ### Section 2: BKM Fisher Metric and Spectral / Resolvent Equivalence -/

section BkmMetric

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Natural-logarithm matrix logarithm `ln M` via spectral functional calculus (0 on kernel). -/
def matLogNat (M : Matrix I I ℂ) : Matrix I I ℂ :=
  matFunc (fun x => if 0 < x then Real.log x else 0) M

/-- Natural-logarithm Umegaki relative entropy `D(ρ ‖ σ)` (in nats). -/
def relEntNat (ρ σ : Matrix I I ℂ) : ℝ :=
  Real.log 2 * qRelEnt ρ σ

/-- Natural-logarithm von Neumann entropy `S(ρ) = -Tr(ρ ln ρ)` (in nats). -/
def vnEntropyNat (ρ : Matrix I I ℂ) : ℝ := by
  classical
  exact if h : ρ.IsHermitian then
    -∑ i : I, (if 0 < h.eigenvalues i then h.eigenvalues i * Real.log (h.eigenvalues i) else 0)
  else 0

/-- Natural-logarithm Holevo information `χ({p_x, ρ_x}) = ∑_x p_x D(ρ_x ‖ ∑_y p_y ρ_y)`. -/
def holevoNat {X : Type*} [Fintype X] (p : X → ℝ) (ρ : X → Matrix I I ℂ) : ℝ :=
  ∑ x : X, p x * relEntNat (ρ x) (∑ y : X, (p y : ℂ) • ρ y)

/-- Spectral eigenbasis definition of the BKM Fisher quadratic form:
`J_BKM(X ‖ σ) = ∑_{j,k} |X_{jk}|^2 / L(λ_j, λ_k)`. -/
def bkmMetric (X σ : Matrix I I ℂ) : ℝ := by
  classical
  exact if hσ : σ.IsHermitian then
    let U : Matrix I I ℂ := hσ.eigenvectorUnitary
    let X' := Uᴴ * X * U
    ∑ j : I, ∑ k : I, Complex.normSq (X' j k) / logMean (hσ.eigenvalues j) (hσ.eigenvalues k)
  else 0

/-- Spectral resolvent inverse `(σ + tI)⁻¹` for `σ ≻ 0` and `t ≥ 0`. -/
def posResolvent (σ : Matrix I I ℂ) (t : ℝ) : Matrix I I ℂ :=
  matFunc (fun x => (x + t)⁻¹) σ

lemma posResolvent_mul_left {σ : Matrix I I ℂ} (hσ : IsStrictlyPos σ) {t : ℝ} (ht : 0 ≤ t) :
    posResolvent σ t * (σ + (t : ℂ) • 1) = 1 := by
  have hσH := hσ.isHermitian
  let U : Matrix I I ℂ := hσH.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hσH
  have hUU' : U * Uᴴ = 1 := eigenvectorUnitary_mul_right hσH
  have hspec := spectral_decomp_mat hσH
  have hres : posResolvent σ t = U * Matrix.diagonal (fun i => (((hσH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uᴴ :=
    matFunc_eq_of_isHermitian _ hσH
  have hshift : σ + (t : ℂ) • 1 = U * Matrix.diagonal (fun i => ((hσH.eigenvalues i + t : ℝ) : ℂ)) * Uᴴ := by
    calc σ + (t : ℂ) • 1
        = U * Matrix.diagonal (fun i => (hσH.eigenvalues i : ℂ)) * Uᴴ +
          U * ((t : ℂ) • 1) * Uᴴ := by
            rw [← hspec, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU']
      _ = U * (Matrix.diagonal (fun i => (hσH.eigenvalues i : ℂ)) + (t : ℂ) • 1) * Uᴴ := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.diagonal (fun i => ((hσH.eigenvalues i + t : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext i j; by_cases h : i = j
            · subst h; simp [Complex.ofReal_add]
            · simp [h]
  rw [hres, hshift]
  calc (U * Matrix.diagonal (fun i => (((hσH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i => ((hσH.eigenvalues i + t : ℝ) : ℂ)) * Uᴴ)
      = U * (Matrix.diagonal (fun i => (((hσH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => ((hσH.eigenvalues i + t : ℝ) : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => (((hσH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => ((hσH.eigenvalues i + t : ℝ) : ℂ))) * Uᴴ := by
        rw [hU'U, Matrix.mul_one]
    _ = U * 1 * Uᴴ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2; ext i j; by_cases h : i = j
        · subst h
          have hpos : hσH.eigenvalues i + t ≠ 0 := by linarith [hσ.eigenvalues_pos i]
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
          rw [inv_mul_cancel₀ hpos, Complex.ofReal_one]
        · simp [h]
    _ = 1 := by rw [Matrix.mul_one, hUU']

lemma posResolvent_mul_right {σ : Matrix I I ℂ} (hσ : IsStrictlyPos σ) {t : ℝ} (ht : 0 ≤ t) :
    (σ + (t : ℂ) • 1) * posResolvent σ t = 1 := by
  have hσH := hσ.isHermitian
  let U : Matrix I I ℂ := hσH.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hσH
  have hUU' : U * Uᴴ = 1 := eigenvectorUnitary_mul_right hσH
  have hspec := spectral_decomp_mat hσH
  have hres : posResolvent σ t = U * Matrix.diagonal (fun i => (((hσH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uᴴ :=
    matFunc_eq_of_isHermitian _ hσH
  have hshift : σ + (t : ℂ) • 1 = U * Matrix.diagonal (fun i => ((hσH.eigenvalues i + t : ℝ) : ℂ)) * Uᴴ := by
    calc σ + (t : ℂ) • 1
        = U * Matrix.diagonal (fun i => (hσH.eigenvalues i : ℂ)) * Uᴴ +
          U * ((t : ℂ) • 1) * Uᴴ := by
            rw [← hspec, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU']
      _ = U * (Matrix.diagonal (fun i => (hσH.eigenvalues i : ℂ)) + (t : ℂ) • 1) * Uᴴ := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.diagonal (fun i => ((hσH.eigenvalues i + t : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext i j; by_cases h : i = j
            · subst h; simp [Complex.ofReal_add]
            · simp [h]
  rw [hres, hshift]
  calc (U * Matrix.diagonal (fun i => ((hσH.eigenvalues i + t : ℝ) : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i => (((hσH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uᴴ)
      = U * (Matrix.diagonal (fun i => ((hσH.eigenvalues i + t : ℝ) : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => (((hσH.eigenvalues i + t)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => ((hσH.eigenvalues i + t : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => (((hσH.eigenvalues i + t)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
        rw [hU'U, Matrix.mul_one]
    _ = U * 1 * Uᴴ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2; ext i j; by_cases h : i = j
        · subst h
          have hpos : hσH.eigenvalues i + t ≠ 0 := by linarith [hσ.eigenvalues_pos i]
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
          rw [mul_inv_cancel₀ hpos, Complex.ofReal_one]
        · simp [h]
    _ = 1 := by rw [Matrix.mul_one, hUU']

lemma bkmMetric_nonneg {X σ : Matrix I I ℂ} (hσ : IsStrictlyPos σ) :
    0 ≤ bkmMetric X σ := by
  simp only [bkmMetric, hσ.isHermitian, ↓reduceDIte]
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  exact div_nonneg (Complex.normSq_nonneg _)
    (logMean_pos (hσ.eigenvalues_pos j) (hσ.eigenvalues_pos k)).le

lemma bkmMetric_smul_left (c : ℝ) (X σ : Matrix I I ℂ) :
    bkmMetric ((c : ℂ) • X) σ = c ^ 2 * bkmMetric X σ := by
  unfold bkmMetric
  split_ifs with hσ
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      map_mul, Complex.normSq_ofReal, ← sq, mul_div_assoc]
  · ring

/-- Resolvent integral representation of the BKM Fisher metric:
`J_BKM(X ‖ σ) = ∫_{0}^{∞} Re Tr(X (σ + tI)⁻¹ X (σ + tI)⁻¹) dt`. -/
lemma bkmMetric_eq_resolvent_integral {X σ : Matrix I I ℂ} (hX : X.IsHermitian)
    (hσ : IsStrictlyPos σ) :
    bkmMetric X σ =
      ∫ t in Set.Ioi (0 : ℝ), (X * posResolvent σ t * X * posResolvent σ t).trace.re := by
  have hσH := hσ.isHermitian
  let U : Matrix I I ℂ := hσH.eigenvectorUnitary
  let X' := Uᴴ * X * U
  have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hσH
  have hUU' : U * Uᴴ = 1 := eigenvectorUnitary_mul_right hσH
  have hX'H : X'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hX.eq, ← Matrix.mul_assoc]
  have htrace : ∀ t : ℝ,
      (X * posResolvent σ t * X * posResolvent σ t).trace.re =
        ∑ j : I, ∑ k : I, Complex.normSq (X' j k) *
          ((hσH.eigenvalues j + t) * (hσH.eigenvalues k + t))⁻¹ := by
    intro t
    let D : Matrix I I ℂ := Matrix.diagonal (fun i => (((hσH.eigenvalues i + t)⁻¹ : ℝ) : ℂ))
    have hres : posResolvent σ t = U * D * Uᴴ := matFunc_eq_of_isHermitian _ hσH
    have hcyc : (X * (U * D * Uᴴ) * X * (U * D * Uᴴ)).trace = (X' * D * X' * D).trace := by
      have h1 : X * (U * D * Uᴴ) * X * (U * D * Uᴴ) = (X * (U * D * Uᴴ) * X * (U * D)) * Uᴴ := by
        rw [← Matrix.mul_assoc (X * (U * D * Uᴴ) * X) (U * D) Uᴴ]
      rw [h1, Matrix.trace_mul_comm]
      have h2 : Uᴴ * (X * (U * D * Uᴴ) * X * (U * D)) = X' * D * X' * D := by
        dsimp only [X']
        calc Uᴴ * (X * (U * D * Uᴴ) * X * (U * D))
            = Uᴴ * (X * ((U * D) * Uᴴ) * X * (U * D)) := rfl
          _ = Uᴴ * (X * U * D * Uᴴ * X * U * D) := by
              simp only [Matrix.mul_assoc]
          _ = Uᴴ * X * U * D * (Uᴴ * X * U) * D := by
              simp only [Matrix.mul_assoc]
      rw [h2]
    rw [hres, hcyc]
    have hval : (X' * D * X' * D).trace =
        ∑ j : I, ∑ k : I, ((Complex.normSq (X' j k) *
          ((hσH.eigenvalues j + t) * (hσH.eigenvalues k + t))⁻¹ : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hkj : X' k j = (starRingEnd ℂ) (X' j k) := by
        have h := congrFun (congrFun hX'H.eq k) j
        rw [Matrix.conjTranspose_apply] at h
        exact h.symm
      rw [hkj]
      have hns : X' j k * (starRingEnd ℂ) (X' j k) = (Complex.normSq (X' j k) : ℂ) :=
        Complex.mul_conj (X' j k)
      have hinv : (((hσH.eigenvalues j + t)⁻¹ : ℝ) : ℂ) * (((hσH.eigenvalues k + t)⁻¹ : ℝ) : ℂ) =
          ((((hσH.eigenvalues j + t) * (hσH.eigenvalues k + t))⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, mul_inv]
      calc X' j k * (((hσH.eigenvalues k + t)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (X' j k) *
            (((hσH.eigenvalues j + t)⁻¹ : ℝ) : ℂ)
          = (X' j k * (starRingEnd ℂ) (X' j k)) *
            ((((hσH.eigenvalues j + t)⁻¹ : ℝ) : ℂ) * (((hσH.eigenvalues k + t)⁻¹ : ℝ) : ℂ)) := by ring
        _ = ((Complex.normSq (X' j k) : ℝ) : ℂ) *
            ((((hσH.eigenvalues j + t) * (hσH.eigenvalues k + t))⁻¹ : ℝ) : ℂ) := by rw [hns, hinv]
        _ = ((Complex.normSq (X' j k) *
            ((hσH.eigenvalues j + t) * (hσH.eigenvalues k + t))⁻¹ : ℝ) : ℂ) := by
            rw [Complex.ofReal_mul]
    rw [hval]
    simp only [Complex.re_sum, Complex.ofReal_re]
  simp_rw [htrace]
  have hint_jk : ∀ j k : I, IntegrableOn
      (fun t : ℝ => Complex.normSq (X' j k) * ((hσH.eigenvalues j + t) * (hσH.eigenvalues k + t))⁻¹)
      (Set.Ioi 0) volume := fun j k =>
    (integrableOn_Ioi_inv_mul (hσ.eigenvalues_pos j) (hσ.eigenvalues_pos k)).const_mul _
  have hint_sum : ∀ (s : Finset I) (f : I → ℝ → ℝ),
      (∀ a ∈ s, IntegrableOn (f a) (Set.Ioi 0) volume) →
      IntegrableOn (fun t => ∑ a ∈ s, f a t) (Set.Ioi 0) volume := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have heq : (fun t => ∑ b ∈ insert a s, f b t) = fun t => f a t + ∑ b ∈ s, f b t := by
        ext t; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
  have hsum_int : ∀ (s : Finset I) (f : I → ℝ → ℝ),
      (∀ a ∈ s, IntegrableOn (f a) (Set.Ioi 0) volume) →
      ∫ t in Set.Ioi (0 : ℝ), ∑ a ∈ s, f a t = ∑ a ∈ s, ∫ t in Set.Ioi (0 : ℝ), f a t := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have heq : (fun t => ∑ b ∈ insert a s, f b t) = fun t => f a t + ∑ b ∈ s, f b t := by
        ext t; exact Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
        (hint_sum s f fun b hb => hf b (Finset.mem_insert_of_mem hb)),
        ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]
  rw [hsum_int Finset.univ _ (fun j _ => hint_sum Finset.univ _ (fun k _ => hint_jk j k))]
  simp only [bkmMetric, hσH, ↓reduceDIte]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsum_int Finset.univ _ (fun k _ => hint_jk j k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MeasureTheory.integral_const_mul, integral_Ioi_inv_mul_eq_inv_logMean (hσ.eigenvalues_pos j) (hσ.eigenvalues_pos k),
    div_eq_mul_inv]

/-- Unitary conjugation preserves strict positivity. -/
lemma isStrictlyPos_unitary_conj {σ V : Matrix I I ℂ} (hσ : IsStrictlyPos σ)
    (hVV' : V * Vᴴ = 1) : IsStrictlyPos (V * σ * Vᴴ) := by
  have hpsd : (V * σ * Vᴴ).PosSemidef := hσ.posSemidef.mul_mul_conjTranspose_same V
  refine ⟨hpsd, fun j => ?_⟩
  have hH := hpsd.isHermitian
  let v : I → ℂ := fun i => (hH.eigenvectorUnitary : Matrix I I ℂ) i j
  have hv_norm : star v ⬝ᵥ v = 1 := by
    have h1 := congrFun (congrFun (eigenvectorUnitary_mul_left hH) j) j
    simpa [v, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using h1
  have hv_ne : v ≠ 0 := by
    intro h0; simp [h0] at hv_norm
  have hVhv_ne : Vᴴ.mulVec v ≠ 0 := by
    intro h0; apply hv_ne
    have := congrArg V.mulVec h0
    rw [Matrix.mulVec_mulVec, hVV', Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hspec := spectral_decomp_mat hH
  have hquad_eq : star v ⬝ᵥ (V * σ * Vᴴ).mulVec v = ((hH.eigenvalues j : ℝ) : ℂ) := by
    have hcol : (V * σ * Vᴴ).mulVec v = ((hH.eigenvalues j : ℝ) : ℂ) • v := by
      ext i
      conv_lhs => rw [hspec]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, Pi.smul_apply, smul_eq_mul, v]
      have hortho : ∀ k : I, ∑ l : I,
          star ((hH.eigenvectorUnitary : Matrix I I ℂ) l k) *
            (hH.eigenvectorUnitary : Matrix I I ℂ) l j = if k = j then 1 else 0 := by
        intro k
        have h1 := congrFun (congrFun (eigenvectorUnitary_mul_left hH) k) j
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
      calc ∑ l : I, (∑ m : I, (∑ k : I, (hH.eigenvectorUnitary : Matrix I I ℂ) i k *
              (if k = m then (hH.eigenvalues k : ℂ) else 0)) *
              star ((hH.eigenvectorUnitary : Matrix I I ℂ) l m)) *
              (hH.eigenvectorUnitary : Matrix I I ℂ) l j
          = ∑ k : I, (hH.eigenvectorUnitary : Matrix I I ℂ) i k * (hH.eigenvalues k : ℂ) *
              (∑ l : I, star ((hH.eigenvectorUnitary : Matrix I I ℂ) l k) *
                (hH.eigenvectorUnitary : Matrix I I ℂ) l j) := by
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
              Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
        _ = (hH.eigenvalues j : ℂ) * (hH.eigenvectorUnitary : Matrix I I ℂ) i j := by
            simp only [hortho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
              ite_true]
            ring
    rw [hcol, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
  have hpos_re : 0 < (star (Vᴴ.mulVec v) ⬝ᵥ σ.mulVec (Vᴴ.mulVec v)).re := by
    have hσH := hσ.isHermitian
    let w := (hσH.eigenvectorUnitary : Matrix I I ℂ)ᴴ.mulVec (Vᴴ.mulVec v)
    have hw_ne : w ≠ 0 := by
      intro h0; apply hVhv_ne
      have := congrArg (hσH.eigenvectorUnitary : Matrix I I ℂ).mulVec h0
      rw [Matrix.mulVec_mulVec, eigenvectorUnitary_mul_right hσH, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : I, w k₀ ≠ 0 := Function.ne_iff.mp hw_ne
    have hq : (star (Vᴴ.mulVec v) ⬝ᵥ σ.mulVec (Vᴴ.mulVec v)).re =
        ∑ k : I, hσH.eigenvalues k * Complex.normSq (w k) := by
      conv_lhs => rw [spectral_decomp_mat hσH]
      have h1 : star (Vᴴ.mulVec v) ⬝ᵥ ((hσH.eigenvectorUnitary : Matrix I I ℂ) *
          Matrix.diagonal (fun k => (hσH.eigenvalues k : ℂ)) *
          (hσH.eigenvectorUnitary : Matrix I I ℂ)ᴴ).mulVec (Vᴴ.mulVec v) =
          ∑ k : I, ((hσH.eigenvalues k * Complex.normSq (w k) : ℝ) : ℂ) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
        have hsw : star (Vᴴ.mulVec v) ᵥ* (hσH.eigenvectorUnitary : Matrix I I ℂ) = star w := by
          ext k
          simp only [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
            Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsw]
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, ← Complex.mul_conj (w k)]
        ring
      rw [h1]; simp [Complex.re_sum]
    rw [hq]
    refine Finset.sum_pos' (fun k _ => mul_nonneg (hσ.eigenvalues_pos k).le (Complex.normSq_nonneg _))
      ⟨k₀, Finset.mem_univ k₀, mul_pos (hσ.eigenvalues_pos k₀) (Complex.normSq_pos.mpr hk₀)⟩
  have heq : star v ⬝ᵥ (V * σ * Vᴴ).mulVec v = star (Vᴴ.mulVec v) ⬝ᵥ σ.mulVec (Vᴴ.mulVec v) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    congr 1
    ext k
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
      Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hre : hH.eigenvalues j = (star (Vᴴ.mulVec v) ⬝ᵥ σ.mulVec (Vᴴ.mulVec v)).re := by
    have := congrArg Complex.re (hquad_eq.symm.trans heq)
    simpa using this
  rw [hre]
  exact hpos_re

/-- Unitary invariance of `bkmMetric`: `J_BKM(V X Vᴴ ‖ V σ Vᴴ) = J_BKM(X ‖ σ)`. -/
lemma bkmMetric_unitary_conj {X σ V : Matrix I I ℂ} (hX : X.IsHermitian)
    (hσ : IsStrictlyPos σ) (hVV' : V * Vᴴ = 1) (hV'V : Vᴴ * V = 1) :
    bkmMetric (V * X * Vᴴ) (V * σ * Vᴴ) = bkmMetric X σ := by
  have hVX : (V * X * Vᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hX.eq, ← Matrix.mul_assoc]
  have hVσ : IsStrictlyPos (V * σ * Vᴴ) := isStrictlyPos_unitary_conj hσ hVV'
  rw [bkmMetric_eq_resolvent_integral hVX hVσ, bkmMetric_eq_resolvent_integral hX hσ]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hres : posResolvent (V * σ * Vᴴ) t = V * posResolvent σ t * Vᴴ := by
    have hmulR : (V * σ * Vᴴ + (t : ℂ) • 1) * (V * posResolvent σ t * Vᴴ) = 1 := by
      have hshift : V * σ * Vᴴ + (t : ℂ) • 1 = V * (σ + (t : ℂ) • 1) * Vᴴ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV']
      rw [hshift]
      calc (V * (σ + (t : ℂ) • 1) * Vᴴ) * (V * posResolvent σ t * Vᴴ)
          = V * ((σ + (t : ℂ) • 1) * (Vᴴ * V) * posResolvent σ t) * Vᴴ := by
              simp only [Matrix.mul_assoc]
        _ = V * ((σ + (t : ℂ) • 1) * posResolvent σ t) * Vᴴ := by rw [hV'V, Matrix.mul_one]
        _ = V * 1 * Vᴴ := by rw [posResolvent_mul_right hσ (Set.mem_Ioi.mp ht).le]
        _ = 1 := by rw [Matrix.mul_one, hVV']
    calc posResolvent (V * σ * Vᴴ) t
        = posResolvent (V * σ * Vᴴ) t * 1 := (Matrix.mul_one _).symm
      _ = posResolvent (V * σ * Vᴴ) t * ((V * σ * Vᴴ + (t : ℂ) • 1) * (V * posResolvent σ t * Vᴴ)) := by
          rw [hmulR]
      _ = (posResolvent (V * σ * Vᴴ) t * (V * σ * Vᴴ + (t : ℂ) • 1)) * (V * posResolvent σ t * Vᴴ) := by
          rw [← Matrix.mul_assoc]
      _ = V * posResolvent σ t * Vᴴ := by
          rw [posResolvent_mul_left hVσ (Set.mem_Ioi.mp ht).le, Matrix.one_mul]
  rw [hres]
  have htr : (V * X * Vᴴ * (V * posResolvent σ t * Vᴴ) * (V * X * Vᴴ) * (V * posResolvent σ t * Vᴴ)).trace =
      (X * posResolvent σ t * X * posResolvent σ t).trace := by
    have hsimp : V * X * Vᴴ * (V * posResolvent σ t * Vᴴ) * (V * X * Vᴴ) * (V * posResolvent σ t * Vᴴ) =
        V * (X * posResolvent σ t * X * posResolvent σ t) * Vᴴ := by
      calc V * X * Vᴴ * (V * posResolvent σ t * Vᴴ) * (V * X * Vᴴ) * (V * posResolvent σ t * Vᴴ)
          = V * X * (Vᴴ * V) * posResolvent σ t * (Vᴴ * V) * X * (Vᴴ * V) * posResolvent σ t * Vᴴ := by
              simp only [Matrix.mul_assoc]
        _ = V * (X * posResolvent σ t * X * posResolvent σ t) * Vᴴ := by
              rw [hV'V]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hsimp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV'V, Matrix.one_mul]
  rw [htr]

end BkmMetric

end

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
