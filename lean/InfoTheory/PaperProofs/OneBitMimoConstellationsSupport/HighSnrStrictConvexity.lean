import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.HighSnrLocalization
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.HighSnrUnitMargins

/-! Strict convexity of the high-SNR orthant dual payoff on `[3/2, ∞)^r`. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Matrix MeasureTheory Real Set
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
  (normalCdf normalCdf_pos normalPdf normalPdf_pos normalPdf_formula hasDerivAt_normalCdf)

variable {n r : ℕ}

/-- The cross-entropy interaction term in the orthant dual payoff. -/
noncomputable def orthantLogMass (q : (Fin r → Bool) → ℝ) (y : Fin r → Bool)
    (t : Fin r → ℝ) : ℝ :=
  ∑ z : Fin r → Bool,
    (∏ j : Fin r, gaussianPlus (outputSign (z j) * outputSign (y j) * t j)) *
      log (q z * (2 : ℝ) ^ r)

/-- The entropy plus cross-entropy part of the orthant dual payoff. -/
noncomputable def orthantEntropyLogPayoff (q : (Fin r → Bool) → ℝ) (y : Fin r → Bool)
    (t : Fin r → ℝ) : ℝ :=
  (∑ i : Fin r, gaussianConditionalEntropy (t i)) + orthantLogMass q y t

/-- The full orthant KKT negative-potential in margin coordinates. -/
noncomputable def orthantDualPayoff (H : Matrix (Fin r) (Fin n) ℝ)
    (q : (Fin r → Bool) → ℝ) (price : ℝ) (y : Fin r → Bool) (t : Fin r → ℝ) : ℝ :=
  orthantEntropyLogPayoff q y t + price * receiveMarginPower H y t

private theorem normalPdf_even (t : ℝ) : normalPdf (-t) = normalPdf t := by
  simp only [normalPdf_formula, neg_sq]

private theorem normalPdf_le_one (t : ℝ) : normalPdf t ≤ 1 := by
  rw [normalPdf_formula]
  have hpi : (1 : ℝ) ≤ sqrt (2 * π) := by
    rw [← sqrt_one]
    exact sqrt_le_sqrt (by linarith [pi_gt_three])
  have hinv : (sqrt (2 * π))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  have hexp : exp (-(1 / 2) * t ^ 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  nlinarith [exp_pos (-(1 / 2) * t ^ 2)]

private theorem hasDerivAt_normalPdf (t : ℝ) : HasDerivAt normalPdf (-t * normalPdf t) t := by
  have heq : normalPdf = fun u => (sqrt (2 * π))⁻¹ * exp (-(1 / 2) * u ^ 2) :=
    funext normalPdf_formula
  rw [heq]
  have h1 : HasDerivAt (fun u : ℝ => -(1 / 2) * u ^ 2) (-t) t := by
    convert ((hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ))) using 1
    ring
  convert (h1.exp.const_mul (sqrt (2 * π))⁻¹) using 1
  ring

private theorem outputSign_mul_sq (a b : Bool) : (outputSign a * outputSign b) ^ 2 = 1 := by
  cases a <;> cases b <;> norm_num [outputSign]

private theorem abs_outputSign_mul (a b : Bool) : |outputSign a * outputSign b| = 1 := by
  cases a <;> cases b <;> norm_num [outputSign]

private theorem normalPdf_mul_sign (a b : Bool) (u : ℝ) :
    normalPdf (outputSign a * outputSign b * u) = normalPdf u := by
  cases a <;> cases b <;> simp [outputSign, normalPdf_even]

private theorem hasDerivAt_gaussianPlus_line (σ u v s : ℝ) (hσ : |σ| = 1) :
    HasDerivAt (fun τ => gaussianPlus (σ * (u + τ * v)))
      (σ * v * normalPdf (u + s * v)) s := by
  have hlin0 : HasDerivAt (fun τ => u + τ * v) v s := by
    simpa only [id, one_mul] using ((hasDerivAt_id s).mul_const v).const_add u
  have hlin : HasDerivAt (fun τ => σ * (u + τ * v)) (σ * v) s := hlin0.const_mul σ
  have hc : HasDerivAt (fun τ => normalCdf (σ * (u + τ * v)))
      (normalPdf (σ * (u + s * v)) * (σ * v)) s :=
    (hasDerivAt_normalCdf _).comp s hlin
  have heven : normalPdf (σ * (u + s * v)) = normalPdf (u + s * v) := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hσ with rfl | rfl
    · simp
    · rw [show (-1 : ℝ) * (u + s * v) = -(u + s * v) by ring, normalPdf_even]
  simpa only [gaussianPlus_eq_normalCdf, heven, mul_comm (normalPdf _)] using hc

private theorem hasDerivAt_gaussianPlus_deriv_line (σ u v s : ℝ) :
    HasDerivAt (fun τ => σ * v * normalPdf (u + τ * v))
      (-(σ * (u + s * v) * v ^ 2 * normalPdf (u + s * v))) s := by
  have hlin : HasDerivAt (fun τ => u + τ * v) v s := by
    simpa only [id, one_mul] using ((hasDerivAt_id s).mul_const v).const_add u
  have hp : HasDerivAt (fun τ => normalPdf (u + τ * v))
      (-(u + s * v) * normalPdf (u + s * v) * v) s :=
    (hasDerivAt_normalPdf _).comp s hlin
  convert hp.const_mul (σ * v) using 1
  ring

private theorem sum_prod_erase_one (y : Fin r → Bool) (t : Fin r → ℝ) (i : Fin r) :
    ∑ z : Fin r → Bool,
      ∏ k ∈ Finset.univ.erase i, gaussianPlus (outputSign (z k) * outputSign (y k) * t k) = 2 := by
  classical
  let f : Fin r → Bool → ℝ := fun k b =>
    if k = i then 1 else gaussianPlus (outputSign b * outputSign (y k) * t k)
  have hprod (z : Fin r → Bool) :
      ∏ k ∈ Finset.univ.erase i, gaussianPlus (outputSign (z k) * outputSign (y k) * t k) =
        ∏ k : Fin r, f k (z k) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k => f k (z k)) (Finset.mem_univ i)]
    simp only [f, ↓reduceIte, one_mul]
    refine Finset.prod_congr rfl fun k hk => ?_
    simp [Finset.ne_of_mem_erase hk]
  simp_rw [hprod, ← Fintype.prod_sum f]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => ∑ b, f k b) (Finset.mem_univ i)]
  have hi : ∑ b : Bool, f i b = 2 := by simp [f]
  have hne : ∀ k ∈ Finset.univ.erase i, ∑ b : Bool, f k b = 1 := by
    intro k hk
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    simp only [f, hki, ↓reduceIte, Fintype.sum_bool]
    cases y k <;> simp [outputSign, gaussianPlus_neg]
  rw [hi, Finset.prod_eq_one hne, mul_one]

private theorem sum_prod_erase_two (y : Fin r → Bool) (t : Fin r → ℝ) {i j : Fin r} (hij : j ≠ i) :
    ∑ z : Fin r → Bool,
      ∏ k ∈ (Finset.univ.erase i).erase j,
        gaussianPlus (outputSign (z k) * outputSign (y k) * t k) = 4 := by
  classical
  let f : Fin r → Bool → ℝ := fun k b =>
    if k = i ∨ k = j then 1 else gaussianPlus (outputSign b * outputSign (y k) * t k)
  have hprod (z : Fin r → Bool) :
      ∏ k ∈ (Finset.univ.erase i).erase j,
        gaussianPlus (outputSign (z k) * outputSign (y k) * t k) = ∏ k : Fin r, f k (z k) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k => f k (z k)) (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => f k (z k))
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)]
    simp only [f, true_or, or_true, ↓reduceIte, one_mul]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [hki, hkj]
  simp_rw [hprod, ← Fintype.prod_sum f]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => ∑ b, f k b) (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => ∑ b, f k b)
    (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)]
  have hi : ∑ b : Bool, f i b = 2 := by simp [f]
  have hj : ∑ b : Bool, f j b = 2 := by simp [f]
  have hne : ∀ k ∈ (Finset.univ.erase i).erase j, ∑ b : Bool, f k b = 1 := by
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp only [f, hki, hkj, or_self, ↓reduceIte, Fintype.sum_bool]
    cases y k <;> simp [outputSign, gaussianPlus_neg]
  rw [hi, hj, Finset.prod_eq_one hne, mul_one]
  norm_num

private theorem orthantLogMass_line_secondDeriv_bound
    (q : (Fin r → Bool) → ℝ) (y : Fin r → Bool) {b : ℝ} (hb : 0 ≤ b)
    (hq : ∀ z, |log (q z * (2 : ℝ) ^ r)| ≤ b)
    (t v : Fin r → ℝ) {s : ℝ} (hs : ∀ i, (3/2 : ℝ) ≤ t i + s * v i) :
    |deriv (deriv (fun τ => orthantLogMass q y (t + τ • v))) s| ≤
      b * (2 + 4 * (r : ℝ)) * ∑ i : Fin r, (t i + s * v i) * normalPdf (t i + s * v i) * v i ^ 2 := by
  classical
  let f : (Fin r → Bool) → Fin r → ℝ → ℝ :=
    fun z i τ => gaussianPlus (outputSign (z i) * outputSign (y i) * (t i + τ * v i))
  let f' : (Fin r → Bool) → Fin r → ℝ → ℝ :=
    fun z i τ => outputSign (z i) * outputSign (y i) * v i * normalPdf (t i + τ * v i)
  let f'' : (Fin r → Bool) → Fin r → ℝ → ℝ :=
    fun z i τ => -(outputSign (z i) * outputSign (y i) * (t i + τ * v i) * v i ^ 2 *
      normalPdf (t i + τ * v i))
  have hf1 (z : Fin r → Bool) (i : Fin r) (τ : ℝ) : HasDerivAt (f z i) (f' z i τ) τ :=
    hasDerivAt_gaussianPlus_line _ (t i) (v i) τ (abs_outputSign_mul (z i) (y i))
  have hf2 (z : Fin r → Bool) (i : Fin r) (τ : ℝ) : HasDerivAt (f' z i) (f'' z i τ) τ :=
    hasDerivAt_gaussianPlus_deriv_line _ (t i) (v i) τ
  have hP1 (z : Fin r → Bool) (τ : ℝ) :
      HasDerivAt (fun u => ∏ i : Fin r, f z i u)
        (∑ i : Fin r, (∏ k ∈ Finset.univ.erase i, f z k τ) * f' z i τ) τ := by
    simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hf1 z i τ)
  have hP2 (z : Fin r → Bool) (τ : ℝ) :
      HasDerivAt (fun u => ∑ i : Fin r, (∏ k ∈ Finset.univ.erase i, f z k u) * f' z i u)
        (∑ i : Fin r,
          ((∑ j ∈ Finset.univ.erase i,
              (∏ k ∈ (Finset.univ.erase i).erase j, f z k τ) * f' z j τ) * f' z i τ +
            (∏ k ∈ Finset.univ.erase i, f z k τ) * f'' z i τ)) τ := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hprod : HasDerivAt (fun u => ∏ k ∈ Finset.univ.erase i, f z k u)
        (∑ j ∈ Finset.univ.erase i,
          (∏ k ∈ (Finset.univ.erase i).erase j, f z k τ) * f' z j τ) τ := by
      simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := Finset.univ.erase i)
        (fun j _ => hf1 z j τ)
    exact hprod.mul (hf2 z i τ)
  have hd1 : deriv (fun τ => orthantLogMass q y (t + τ • v)) =
      fun τ => ∑ z : Fin r → Bool,
        (∑ i : Fin r, (∏ k ∈ Finset.univ.erase i, f z k τ) * f' z i τ) *
          log (q z * (2 : ℝ) ^ r) := by
    funext τ
    have hsum : HasDerivAt (fun u => orthantLogMass q y (t + u • v))
        (∑ z : Fin r → Bool,
          (∑ i : Fin r, (∏ k ∈ Finset.univ.erase i, f z k τ) * f' z i τ) *
            log (q z * (2 : ℝ) ^ r)) τ := by
      have heq : (fun u => orthantLogMass q y (t + u • v)) =
          fun u => ∑ z : Fin r → Bool, (∏ i : Fin r, f z i u) * log (q z * (2 : ℝ) ^ r) := by
        funext u
        simp only [orthantLogMass, Pi.add_apply, Pi.smul_apply, smul_eq_mul, f]
      rw [heq]
      exact HasDerivAt.fun_sum fun z _ => (hP1 z τ).mul_const _
    exact hsum.deriv
  have hd2 : deriv (deriv (fun τ => orthantLogMass q y (t + τ • v))) s =
      ∑ z : Fin r → Bool,
        (∑ i : Fin r,
          ((∑ j ∈ Finset.univ.erase i,
              (∏ k ∈ (Finset.univ.erase i).erase j, f z k s) * f' z j s) * f' z i s +
            (∏ k ∈ Finset.univ.erase i, f z k s) * f'' z i s)) *
          log (q z * (2 : ℝ) ^ r) := by
    rw [hd1]
    exact (HasDerivAt.fun_sum fun z _ => (hP2 z s).mul_const _).deriv
  rw [hd2]
  have hf_nonneg (z : Fin r → Bool) (k : Fin r) : 0 ≤ f z k s := by
    simp only [f, gaussianPlus_eq_normalCdf]
    exact (normalCdf_pos _).le
  have hu_pos (i : Fin r) : 0 < t i + s * v i := by linarith [hs i]
  have hf'abs (z : Fin r → Bool) (i : Fin r) :
      |f' z i s| = |v i| * normalPdf (t i + s * v i) := by
    simp only [f', abs_mul, abs_of_pos (normalPdf_pos _)]
    cases z i <;> cases y i <;> simp [outputSign]
  have hf''abs (z : Fin r → Bool) (i : Fin r) :
      |f'' z i s| = (t i + s * v i) * v i ^ 2 * normalPdf (t i + s * v i) := by
    simp only [f'', abs_neg, abs_mul, abs_of_pos (hu_pos i), abs_sq, abs_of_pos (normalPdf_pos _)]
    cases z i <;> cases y i <;> simp [outputSign]
  -- Bound the diagonal and off-diagonal sums separately
  let diagSum : ℝ := ∑ i : Fin r,
    2 * ((t i + s * v i) * v i ^ 2 * normalPdf (t i + s * v i))
  let offSum : ℝ := ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i,
    4 * (|v j| * normalPdf (t j + s * v j) * (|v i| * normalPdf (t i + s * v i)))
  have hstep1 : |∑ z : Fin r → Bool,
      (∑ i : Fin r,
        ((∑ j ∈ Finset.univ.erase i,
            (∏ k ∈ (Finset.univ.erase i).erase j, f z k s) * f' z j s) * f' z i s +
          (∏ k ∈ Finset.univ.erase i, f z k s) * f'' z i s)) *
        log (q z * (2 : ℝ) ^ r)| ≤ b * (offSum + diagSum) := by
    calc
      _ ≤ ∑ z : Fin r → Bool,
          |(∑ i : Fin r,
            ((∑ j ∈ Finset.univ.erase i,
                (∏ k ∈ (Finset.univ.erase i).erase j, f z k s) * f' z j s) * f' z i s +
              (∏ k ∈ Finset.univ.erase i, f z k s) * f'' z i s))| *
            |log (q z * (2 : ℝ) ^ r)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun z _ => abs_mul _ _
      _ ≤ ∑ z : Fin r → Bool,
          (∑ i : Fin r,
            ((∑ j ∈ Finset.univ.erase i,
                (∏ k ∈ (Finset.univ.erase i).erase j, f z k s) * |f' z j s|) * |f' z i s| +
              (∏ k ∈ Finset.univ.erase i, f z k s) * |f'' z i s|)) * b := by
        refine Finset.sum_le_sum fun z _ => ?_
        have hinner : |∑ i : Fin r,
            ((∑ j ∈ Finset.univ.erase i,
                (∏ k ∈ (Finset.univ.erase i).erase j, f z k s) * f' z j s) * f' z i s +
              (∏ k ∈ Finset.univ.erase i, f z k s) * f'' z i s)| ≤
            ∑ i : Fin r,
              ((∑ j ∈ Finset.univ.erase i,
                  (∏ k ∈ (Finset.univ.erase i).erase j, f z k s) * |f' z j s|) * |f' z i s| +
                (∏ k ∈ Finset.univ.erase i, f z k s) * |f'' z i s|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun k _ => hf_nonneg z k)]
          · rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun k _ => hf_nonneg z k)]
        exact mul_le_mul hinner (hq z) (abs_nonneg _)
          (Finset.sum_nonneg fun i _ => add_nonneg
            (mul_nonneg (Finset.sum_nonneg fun j _ =>
              mul_nonneg (Finset.prod_nonneg fun k _ => hf_nonneg z k) (abs_nonneg _)) (abs_nonneg _))
            (mul_nonneg (Finset.prod_nonneg fun k _ => hf_nonneg z k) (abs_nonneg _)))
      _ = b * (offSum + diagSum) := by
        rw [← Finset.sum_mul, mul_comm]
        congr 1
        simp_rw [Finset.sum_add_distrib, Finset.sum_mul]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j hj => ?_
          simp_rw [hf'abs, ← Finset.sum_mul]
          have h4 := sum_prod_erase_two y (fun k => t k + s * v k) (Finset.ne_of_mem_erase hj)
          have h4' : ∑ z : Fin r → Bool, ∏ k ∈ (Finset.univ.erase i).erase j, f z k s = 4 := h4
          rw [h4']
          ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [hf''abs, ← Finset.sum_mul]
          have h2 := sum_prod_erase_one y (fun k => t k + s * v k) i
          have h2' : ∑ z : Fin r → Bool, ∏ k ∈ Finset.univ.erase i, f z k s = 2 := h2
          rw [h2']
  have hoff : offSum ≤ 4 * (r : ℝ) * ∑ i : Fin r, (t i + s * v i) * normalPdf (t i + s * v i) * v i ^ 2 := by
    have hpair (i j : Fin r) :
        4 * (|v j| * normalPdf (t j + s * v j) * (|v i| * normalPdf (t i + s * v i))) ≤
          2 * (v j ^ 2 * normalPdf (t j + s * v j) + v i ^ 2 * normalPdf (t i + s * v i)) := by
      have h1 : 2 * (|v j| * |v i|) ≤ v j ^ 2 + v i ^ 2 := by
        nlinarith [sq_nonneg (|v j| - |v i|), sq_abs (v j), sq_abs (v i)]
      have hpi := normalPdf_pos (t i + s * v i)
      have hpj := normalPdf_pos (t j + s * v j)
      have hpi1 := normalPdf_le_one (t i + s * v i)
      have hpj1 := normalPdf_le_one (t j + s * v j)
      have hprod : 4 * (|v j| * normalPdf (t j + s * v j) * (|v i| * normalPdf (t i + s * v i))) =
          2 * (2 * (|v j| * |v i|)) * (normalPdf (t j + s * v j) * normalPdf (t i + s * v i)) := by ring
      rw [hprod]
      have h2 : 2 * (2 * (|v j| * |v i|)) * (normalPdf (t j + s * v j) * normalPdf (t i + s * v i)) ≤
          2 * (v j ^ 2 + v i ^ 2) * (normalPdf (t j + s * v j) * normalPdf (t i + s * v i)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hpj.le hpi.le)
      have h3 : v j ^ 2 * (normalPdf (t j + s * v j) * normalPdf (t i + s * v i)) ≤
          v j ^ 2 * normalPdf (t j + s * v j) := by
        calc
          _ = (v j ^ 2 * normalPdf (t j + s * v j)) * normalPdf (t i + s * v i) := by ring
          _ ≤ (v j ^ 2 * normalPdf (t j + s * v j)) * 1 :=
            mul_le_mul_of_nonneg_left hpi1 (mul_nonneg (sq_nonneg _) hpj.le)
          _ = _ := mul_one _
      have h4 : v i ^ 2 * (normalPdf (t j + s * v j) * normalPdf (t i + s * v i)) ≤
          v i ^ 2 * normalPdf (t i + s * v i) := by
        calc
          _ = (v i ^ 2 * normalPdf (t i + s * v i)) * normalPdf (t j + s * v j) := by ring
          _ ≤ (v i ^ 2 * normalPdf (t i + s * v i)) * 1 :=
            mul_le_mul_of_nonneg_left hpj1 (mul_nonneg (sq_nonneg _) hpi.le)
          _ = _ := mul_one _
      linarith
    calc
      offSum ≤ ∑ i : Fin r, ∑ j : Fin r,
          2 * (v j ^ 2 * normalPdf (t j + s * v j) + v i ^ 2 * normalPdf (t i + s * v i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (Finset.sum_le_sum fun j _ => hpair i j).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _)
          fun j _ _ => by positivity [normalPdf_pos (t j + s * v j), normalPdf_pos (t i + s * v i)]
      _ = 4 * (r : ℝ) * ∑ i : Fin r, v i ^ 2 * normalPdf (t i + s * v i) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      _ ≤ 4 * (r : ℝ) * ∑ i : Fin r, (t i + s * v i) * normalPdf (t i + s * v i) * v i ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        have hti : 1 ≤ t i + s * v i := by linarith [hs i]
        calc
          v i ^ 2 * normalPdf (t i + s * v i) = 1 * (normalPdf (t i + s * v i) * v i ^ 2) := by ring
          _ ≤ (t i + s * v i) * (normalPdf (t i + s * v i) * v i ^ 2) :=
            mul_le_mul_of_nonneg_right hti (mul_nonneg (normalPdf_pos _).le (sq_nonneg _))
          _ = (t i + s * v i) * normalPdf (t i + s * v i) * v i ^ 2 := by ring
  have hdiag : diagSum = 2 * ∑ i : Fin r, (t i + s * v i) * normalPdf (t i + s * v i) * v i ^ 2 := by
    unfold diagSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  calc
    _ ≤ b * (offSum + diagSum) := hstep1
    _ ≤ b * (4 * (r : ℝ) * (∑ i : Fin r, (t i + s * v i) * normalPdf (t i + s * v i) * v i ^ 2) +
        2 * (∑ i : Fin r, (t i + s * v i) * normalPdf (t i + s * v i) * v i ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hoff hdiag.le) hb
    _ = b * (2 + 4 * (r : ℝ)) * ∑ i : Fin r, (t i + s * v i) * normalPdf (t i + s * v i) * v i ^ 2 := by
      ring

/-- Positive curvature along every nonconstant line in `[3/2, ∞)^r` when the output law
is sufficiently close to uniform. -/
theorem orthantEntropyLogPayoff_line_curvature
    (q : (Fin r → Bool) → ℝ) (y : Fin r → Bool) {b : ℝ} (hb : 0 ≤ b)
    (hsmall : b * (2 + 4 * (r : ℝ)) < 7 / 10)
    (hq : ∀ z, |log (q z * (2 : ℝ) ^ r)| ≤ b)
    {t v : Fin r → ℝ} (hv : v ≠ 0) {s : ℝ} (hs : ∀ i, (3/2 : ℝ) ≤ t i + s * v i) :
    0 < deriv (deriv (fun τ => orthantEntropyLogPayoff q y (t + τ • v))) s := by
  let gLine := fun τ : ℝ => ∑ i : Fin r, gaussianConditionalEntropy (t i + τ * v i)
  let pLine := fun τ : ℝ => orthantLogMass q y (t + τ • v)
  have hg1 : ∀ τ, HasDerivAt gLine
      (∑ i : Fin r, deriv gaussianConditionalEntropy (t i + τ * v i) * v i) τ := by
    intro τ
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hlin : HasDerivAt (fun u => t i + u * v i) (v i) τ := by
      simpa only [id, one_mul] using ((hasDerivAt_id τ).mul_const (v i)).const_add (t i)
    have hgd : DifferentiableAt ℝ gaussianConditionalEntropy (t i + τ * v i) := by
      rw [gaussianEntropy_eq_log_sub_divergence]
      exact ((hasDerivAt_const (t i + τ * v i) (log 2)).sub
        (gaussianDivergence_hasDerivAt_sign (t i + τ * v i))).differentiableAt
    exact HasDerivAt.comp (h₂ := gaussianConditionalEntropy) (h := fun u => t i + u * v i)
      τ hgd.hasDerivAt hlin
  have hg2 : HasDerivAt (deriv gLine)
      (∑ i : Fin r, deriv (deriv gaussianConditionalEntropy) (t i + s * v i) * v i ^ 2) s := by
    have hd : deriv gLine = fun τ => ∑ i : Fin r, deriv gaussianConditionalEntropy (t i + τ * v i) * v i :=
      funext fun τ => (hg1 τ).deriv
    rw [hd]
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hlin : HasDerivAt (fun u => t i + u * v i) (v i) s := by
      simpa only [id, one_mul] using ((hasDerivAt_id s).mul_const (v i)).const_add (t i)
    have hgdd : DifferentiableAt ℝ (deriv gaussianConditionalEntropy) (t i + s * v i) := by
      have hd' : deriv gaussianConditionalEntropy = fun u => -deriv gaussianDivergence u := by
        funext u
        rw [gaussianEntropy_eq_log_sub_divergence]
        have h := gaussianDivergence_hasDerivAt_sign u
        have he : HasDerivAt (fun x => log 2 - gaussianDivergence x)
            (0 - gaussianSignDensity u * logOdds (gaussianSignMean u)) u :=
          (hasDerivAt_const u (log 2)).sub h
        simpa only [zero_sub, h.deriv] using he.deriv
      rw [hd']
      exact (gaussianDivergence_deriv_hasDerivAt _).neg.differentiableAt
    have hcomp : HasDerivAt (fun τ => deriv gaussianConditionalEntropy (t i + τ * v i) * v i)
        ((deriv (deriv gaussianConditionalEntropy) (t i + s * v i) * v i) * v i) s :=
      (HasDerivAt.comp (h₂ := deriv gaussianConditionalEntropy) (h := fun u => t i + u * v i)
        s hgdd.hasDerivAt hlin).mul_const (v i)
    simpa only [mul_assoc, sq] using hcomp
  have hp1 : ∀ τ, DifferentiableAt ℝ pLine τ := by
    intro τ
    have heq : pLine = fun u => ∑ z : Fin r → Bool,
        (∏ j : Fin r, gaussianPlus (outputSign (z j) * outputSign (y j) * (t j + u * v j))) *
          log (q z * (2 : ℝ) ^ r) := by
      funext u
      simp only [pLine, orthantLogMass, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    refine DifferentiableAt.fun_sum fun z _ => (DifferentiableAt.mul_const ?_ _)
    refine DifferentiableAt.fun_finsetProd fun j _ => ?_
    exact (hasDerivAt_gaussianPlus_line _ (t j) (v j) τ (abs_outputSign_mul (z j) (y j))).differentiableAt
  have hp2 : DifferentiableAt ℝ (deriv pLine) s := by
    have hd : deriv pLine = fun τ => ∑ z : Fin r → Bool,
        (∑ i : Fin r,
          (∏ k ∈ Finset.univ.erase i,
            gaussianPlus (outputSign (z k) * outputSign (y k) * (t k + τ * v k))) *
            (outputSign (z i) * outputSign (y i) * v i * normalPdf (t i + τ * v i))) *
          log (q z * (2 : ℝ) ^ r) := by
      funext τ
      have heq : pLine = fun u => ∑ z : Fin r → Bool,
          (∏ j : Fin r, gaussianPlus (outputSign (z j) * outputSign (y j) * (t j + u * v j))) *
            log (q z * (2 : ℝ) ^ r) := by
        funext u
        simp only [pLine, orthantLogMass, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq]
      refine (HasDerivAt.fun_sum fun z _ => ?_).deriv
      have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ =>
        hasDerivAt_gaussianPlus_line _ (t i) (v i) τ (abs_outputSign_mul (z i) (y i))
      simpa [smul_eq_mul] using hprod.mul_const (log (q z * (2 : ℝ) ^ r))
    rw [hd]
    refine DifferentiableAt.fun_sum fun z _ => (DifferentiableAt.mul_const ?_ _)
    refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.mul ?_ ?_
    · refine DifferentiableAt.fun_finsetProd (u := Finset.univ.erase i)
        (f := fun k τ => gaussianPlus (outputSign (z k) * outputSign (y k) * (t k + τ * v k)))
        fun k _ => ?_
      exact (hasDerivAt_gaussianPlus_line _ (t k) (v k) s (abs_outputSign_mul (z k) (y k))).differentiableAt
    · exact (hasDerivAt_gaussianPlus_deriv_line _ (t i) (v i) s).differentiableAt
  have hsum_eq : (fun τ => orthantEntropyLogPayoff q y (t + τ • v)) = fun τ => gLine τ + pLine τ := by
    funext τ
    simp only [orthantEntropyLogPayoff, gLine, pLine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum_eq]
  have hd_add : deriv (fun τ => gLine τ + pLine τ) = fun τ => deriv gLine τ + deriv pLine τ := by
    funext τ
    exact deriv_fun_add (hg1 τ).differentiableAt (hp1 τ)
  rw [hd_add]
  have hd2_add : deriv (fun τ => deriv gLine τ + deriv pLine τ) s =
      deriv (deriv gLine) s + deriv (deriv pLine) s :=
    deriv_fun_add hg2.differentiableAt hp2
  rw [hd2_add, hg2.deriv]
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  let S : ℝ := ∑ i : Fin r, (t i + s * v i) * normalPdf (t i + s * v i) * v i ^ 2
  have hS_pos : 0 < S := by
    refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hti : 0 < t i + s * v i := by linarith [hs i]
      exact mul_nonneg (mul_nonneg hti.le (normalPdf_pos _).le) (sq_nonneg _)
    · have hti : 0 < t i₀ + s * v i₀ := by linarith [hs i₀]
      exact mul_pos (mul_pos hti (normalPdf_pos _)) (sq_pos_of_ne_zero hi₀)
  have hg_lb : (7/10 : ℝ) * S <
      ∑ i : Fin r, deriv (deriv gaussianConditionalEntropy) (t i + s * v i) * v i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hcurv := gaussianEntropy_secondDeriv_large_margin (hs i)
      nlinarith [sq_nonneg (v i)]
    · have hcurv := gaussianEntropy_secondDeriv_large_margin (hs i₀)
      have hsq : 0 < v i₀ ^ 2 := sq_pos_of_ne_zero hi₀
      nlinarith
  have hp_ub := (abs_le.mp (orthantLogMass_line_secondDeriv_bound q y hb hq t v hs)).1
  have hgap : b * (2 + 4 * (r : ℝ)) * S < (7/10 : ℝ) * S :=
    mul_lt_mul_of_pos_right hsmall hS_pos
  linarith

/-- Strict convexity of the entropy plus cross-entropy orthant payoff on `[3/2, ∞)^r`. -/
theorem strictConvexOn_orthantEntropyLogPayoff
    (q : (Fin r → Bool) → ℝ) (y : Fin r → Bool) {b : ℝ} (hb : 0 ≤ b)
    (hsmall : b * (2 + 4 * (r : ℝ)) < 7 / 10)
    (hq : ∀ z, |log (q z * (2 : ℝ) ^ r)| ≤ b) :
    StrictConvexOn ℝ {t : Fin r → ℝ | ∀ i, (3/2 : ℝ) ≤ t i} (orthantEntropyLogPayoff q y) := by
  have hconv : Convex ℝ {t : Fin r → ℝ | ∀ i, (3/2 : ℝ) ≤ t i} := by
    intro t₁ ht₁ t₂ ht₂ α β hα hβ hαβ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [ht₁ i, ht₂ i]
  refine ⟨hconv, ?_⟩
  intro t₁ ht₁ t₂ ht₂ hne α β hα hβ hαβ
  let v := t₂ - t₁
  have hv : v ≠ 0 := sub_ne_zero.mpr hne.symm
  let F := fun τ : ℝ => orthantEntropyLogPayoff q y (t₁ + τ • v)
  have hcont : Continuous F := by
    have hg : Continuous gaussianConditionalEntropy := by
      rw [gaussianEntropy_eq_log_sub_divergence]
      refine continuous_const.sub (continuous_iff_continuousAt.mpr fun u =>
        (gaussianDivergence_hasDerivAt_sign u).continuousAt)
    have hplus : Continuous gaussianPlus := by
      rw [show gaussianPlus = normalCdf from funext gaussianPlus_eq_normalCdf]
      exact continuous_iff_continuousAt.mpr fun u => (hasDerivAt_normalCdf u).continuousAt
    unfold F orthantEntropyLogPayoff orthantLogMass
    fun_prop
  have hF : StrictConvexOn ℝ (Icc (0 : ℝ) 1) F := by
    apply strictConvexOn_of_deriv2_pos' (convex_Icc 0 1) hcont.continuousOn
    intro τ hτ
    refine orthantEntropyLogPayoff_line_curvature q y hb hsmall hq hv fun i => ?_
    have h1 : 0 ≤ (1 - τ) * (t₁ i - 3/2) := mul_nonneg (sub_nonneg.mpr hτ.2) (sub_nonneg.mpr (ht₁ i))
    have h2 : 0 ≤ τ * (t₂ i - 3/2) := mul_nonneg hτ.1 (sub_nonneg.mpr (ht₂ i))
    dsimp only [v, Pi.sub_apply]
    linarith
  have h0 : F 0 = orthantEntropyLogPayoff q y t₁ := by simp [F]
  have h1 : F 1 = orthantEntropyLogPayoff q y t₂ := by
    simp [F, v, add_sub_cancel]
  have hβ' : F (α • (0 : ℝ) + β • 1) = orthantEntropyLogPayoff q y (α • t₁ + β • t₂) := by
    simp only [F, smul_eq_mul, mul_zero, zero_add, mul_one]
    congr 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, v]
    linear_combination -(t₁ i) * hαβ
  simpa only [hβ', h0, h1] using hF.2 (by norm_num : (0 : ℝ) ∈ Icc 0 1)
    (by norm_num : (1 : ℝ) ∈ Icc 0 1) (by norm_num : (0 : ℝ) ≠ 1) hα hβ hαβ

/-- Convexity of the nonnegative-price orthant power term. -/
theorem convexOn_price_receiveMarginPower (H : Matrix (Fin r) (Fin n) ℝ)
    (y : Fin r → Bool) {price : ℝ} (hprice : 0 ≤ price) (S : Set (Fin r → ℝ)) (hS : Convex ℝ S) :
    ConvexOn ℝ S (fun t => price * receiveMarginPower H y t) := by
  refine ⟨hS, ?_⟩
  intro t₁ _ t₂ _ α β hα hβ hαβ
  have hlin (i : Fin n) :
      (receiveInverseGram H *ᵥ signedReceiveMargins y (α • t₁ + β • t₂)) i =
        α * (receiveInverseGram H *ᵥ signedReceiveMargins y t₁) i +
          β * (receiveInverseGram H *ᵥ signedReceiveMargins y t₂) i := by
    have hsign : signedReceiveMargins y (α • t₁ + β • t₂) =
        α • signedReceiveMargins y t₁ + β • signedReceiveMargins y t₂ := by
      funext j
      simp only [signedReceiveMargins, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsign, mulVec_add, mulVec_smul, mulVec_smul]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hpow : receiveMarginPower H y (α • t₁ + β • t₂) ≤
      α * receiveMarginPower H y t₁ + β * receiveMarginPower H y t₂ := by
    unfold receiveMarginPower inputPower
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hlin i]
    have hdiff : α * ((receiveInverseGram H *ᵥ signedReceiveMargins y t₁) i) ^ 2 +
        β * ((receiveInverseGram H *ᵥ signedReceiveMargins y t₂) i) ^ 2 -
        (α * (receiveInverseGram H *ᵥ signedReceiveMargins y t₁) i +
          β * (receiveInverseGram H *ᵥ signedReceiveMargins y t₂) i) ^ 2 =
        α * β * ((receiveInverseGram H *ᵥ signedReceiveMargins y t₁) i -
          (receiveInverseGram H *ᵥ signedReceiveMargins y t₂) i) ^ 2 := by
      rw [show β = 1 - α by linarith]
      ring
    have hnonneg : 0 ≤ α * β * ((receiveInverseGram H *ᵥ signedReceiveMargins y t₁) i -
        (receiveInverseGram H *ᵥ signedReceiveMargins y t₂) i) ^ 2 :=
      mul_nonneg (mul_nonneg hα hβ) (sq_nonneg _)
    linarith
  change price * receiveMarginPower H y (α • t₁ + β • t₂) ≤
    α * (price * receiveMarginPower H y t₁) + β * (price * receiveMarginPower H y t₂)
  nlinarith

/-- Strict convexity of the full orthant dual payoff on `[3/2, ∞)^r`. -/
theorem strictConvexOn_orthantDualPayoff (H : Matrix (Fin r) (Fin n) ℝ)
    (q : (Fin r → Bool) → ℝ) {price b : ℝ} (hprice : 0 ≤ price) (hb : 0 ≤ b)
    (hsmall : b * (2 + 4 * (r : ℝ)) < 7 / 10)
    (hq : ∀ z, |log (q z * (2 : ℝ) ^ r)| ≤ b) (y : Fin r → Bool) :
    StrictConvexOn ℝ {t : Fin r → ℝ | ∀ i, (3/2 : ℝ) ≤ t i} (orthantDualPayoff H q price y) := by
  have h1 := strictConvexOn_orthantEntropyLogPayoff q y hb hsmall hq
  exact h1.add_convexOn (convexOn_price_receiveMarginPower H y hprice _ h1.1)

/-- Identification of the KKT potential at a minimum-power orthant point with the orthant dual payoff. -/
theorem kkt_eq_sub_orthantDualPayoff (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (μ : ProbabilityMeasure (Fin n → ℝ))
    (price : ℝ) (y : Fin r → Bool) (t : Fin r → ℝ) (ht : ∀ i, 0 ≤ t i) :
    let x := receiveInverseGram H *ᵥ signedReceiveMargins y t
    gaussianMimoConditionalKl H μ x - price * inputPower x =
      (r : ℝ) * log 2 - orthantDualPayoff H (gaussianMimoOutputMass H μ) price y t := by
  intro x
  have hHx : H *ᵥ x = signedReceiveMargins y t := receiveInverseGram_rightInverse H hH _
  have hrow (i : Fin r) : rowReadout (H i) x = outputSign (y i) * t i := by
    change (H *ᵥ x) i = signedReceiveMargins y t i
    rw [hHx]
  have hmass (z : Fin r → Bool) :
      gaussianMimoMass (H : Fin r → Fin n → ℝ) x z =
        ∏ j : Fin r, gaussianPlus (outputSign (z j) * outputSign (y j) * t j) := by
    unfold gaussianMimoMass
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hrow j]
    cases z j <;> cases y j <;> simp [outputSign]
  have hent : conditionalSignEntropy (H : Fin r → Fin n → ℝ) x =
      ∑ i : Fin r, gaussianConditionalEntropy (t i) := by
    rw [conditionalSignEntropy_eq_sum (H : Fin r → Fin n → ℝ) x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrow i, ← gaussianConditionalEntropy_abs]
    have habs : |outputSign (y i) * t i| = t i := by
      rw [abs_mul, abs_of_nonneg (ht i)]
      cases y i <;> simp [outputSign]
    rw [habs]
  rw [gaussianMimoConditionalKl_eq_uniform_cross (H : Fin r → Fin n → ℝ) μ x, hent]
  unfold orthantDualPayoff orthantEntropyLogPayoff orthantLogMass receiveMarginPower
  simp_rw [hmass]
  ring

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``orthantEntropyLogPayoff_line_curvature,
      ``strictConvexOn_orthantEntropyLogPayoff,
      ``convexOn_price_receiveMarginPower,
      ``strictConvexOn_orthantDualPayoff,
      ``kkt_eq_sub_orthantDualPayoff] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
