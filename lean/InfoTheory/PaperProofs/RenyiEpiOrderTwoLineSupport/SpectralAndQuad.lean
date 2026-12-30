import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.TrialCert
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.L2Helpers

/-!
# Lemmas 10–11 and Proposition 1: Spectral Bound, Quadratic Bound, and I.I.D. Maximizer

Formalizes Section V of the paper:
- **Lemma 10 (`lem:spectral`)**: For every even `h ∈ L²(I)` (vanishing outside `I`) with
  `∫_I h = 0` and `∫_I h v = 0`, `‖v * h‖ ≤ 0.1 ‖h‖`.
- **Lemma 11 (`lem:quad`)**: Local `L²` convolution bound `‖w * h‖ ≤ (0.1 + 0.867 a + 3 δ') a ≤ 0.183 a`
  and local strict concavity `J(q) ≤ J(v) + 4 ε √L a - 0.42 a²` (`w = v`) and
  `J(q) ≤ j - 0.42 a²` (`w = u`).
- **Proposition 1 (`prop:iid`)**: Uniqueness of the symmetric decreasing unit-norm maximizer `u`,
  `‖u - v‖ < 1.4 × 10⁻⁴⁶`, and `J(v) ≤ j ≤ J(v) + 4 L ε² / 0.42 < J(v) + 1.9 × 10⁻⁹³`.
-/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

noncomputable section

/-! ### Lemma 10: Spectral bound (`‖v * h‖ ≤ 0.1 ‖h‖`) -/

/-- Three-vector Bessel inequality on `L²(I)`: for any `f ∈ L²(I)` and orthonormal `e₁, e₂, e₃` on `I`,
`(∫_I f e₁)² + (∫_I f e₂)² + (∫_I f e₃)² ≤ ∫_I f²`. -/
lemma bessel_three_on_I {f e₁ e₂ e₃ : ℝ → ℝ}
    (hf : HasFiniteL2 (I.indicator f))
    (h1 : HasFiniteL2 (I.indicator e₁)) (h2 : HasFiniteL2 (I.indicator e₂)) (h3 : HasFiniteL2 (I.indicator e₃))
    (hn1 : l2Sq (I.indicator e₁) = 1) (hn2 : l2Sq (I.indicator e₂) = 1) (hn3 : l2Sq (I.indicator e₃) = 1)
    (h12 : l2Inner (I.indicator e₁) (I.indicator e₂) = 0)
    (h13 : l2Inner (I.indicator e₁) (I.indicator e₃) = 0)
    (h23 : l2Inner (I.indicator e₂) (I.indicator e₃) = 0) :
    l2Inner (I.indicator f) (I.indicator e₁) ^ 2 +
    l2Inner (I.indicator f) (I.indicator e₂) ^ 2 +
    l2Inner (I.indicator f) (I.indicator e₃) ^ 2 ≤ l2Sq (I.indicator f) := by
  set c₁ := l2Inner (I.indicator f) (I.indicator e₁)
  set c₂ := l2Inner (I.indicator f) (I.indicator e₂)
  set c₃ := l2Inner (I.indicator f) (I.indicator e₃)
  have hnn : 0 ≤ l2Sq (fun x => I.indicator f x - c₁ * I.indicator e₁ x -
      c₂ * I.indicator e₂ x - c₃ * I.indicator e₃ x) := l2Sq_nonneg _
  have hf_sq := hf.integrable_sq
  have h1_sq := h1.integrable_sq
  have h2_sq := h2.integrable_sq
  have h3_sq := h3.integrable_sq
  have hf1 := integrable_fun_mul hf h1
  have hf2 := integrable_fun_mul hf h2
  have hf3 := integrable_fun_mul hf h3
  have h12_int := integrable_fun_mul h1 h2
  have h13_int := integrable_fun_mul h1 h3
  have h23_int := integrable_fun_mul h2 h3
  have hexp : ∀ x, (I.indicator f x - c₁ * I.indicator e₁ x -
      c₂ * I.indicator e₂ x - c₃ * I.indicator e₃ x) ^ 2 =
      I.indicator f x ^ 2 +
      (c₁ ^ 2 * I.indicator e₁ x ^ 2 + c₂ ^ 2 * I.indicator e₂ x ^ 2 + c₃ ^ 2 * I.indicator e₃ x ^ 2) +
      (-(2 * c₁) * (I.indicator f x * I.indicator e₁ x) -
       (2 * c₂) * (I.indicator f x * I.indicator e₂ x) -
       (2 * c₃) * (I.indicator f x * I.indicator e₃ x)) +
      ((2 * c₁ * c₂) * (I.indicator e₁ x * I.indicator e₂ x) +
       (2 * c₁ * c₃) * (I.indicator e₁ x * I.indicator e₃ x) +
       (2 * c₂ * c₃) * (I.indicator e₂ x * I.indicator e₃ x)) := by
    intro x; ring
  have hA1 := integrable_fun_add (integrable_fun_const_mul (c₁ ^ 2) h1_sq) (integrable_fun_const_mul (c₂ ^ 2) h2_sq)
  have hA := integrable_fun_add hA1 (integrable_fun_const_mul (c₃ ^ 2) h3_sq)
  have hB1 := integrable_fun_sub (integrable_fun_const_mul (-(2 * c₁)) hf1) (integrable_fun_const_mul (2 * c₂) hf2)
  have hB := integrable_fun_sub hB1 (integrable_fun_const_mul (2 * c₃) hf3)
  have hC1 := integrable_fun_add (integrable_fun_const_mul (2 * c₁ * c₂) h12_int)
    (integrable_fun_const_mul (2 * c₁ * c₃) h13_int)
  have hC := integrable_fun_add hC1 (integrable_fun_const_mul (2 * c₂ * c₃) h23_int)
  unfold l2Sq at hnn
  simp_rw [hexp] at hnn
  rw [integral_add (integrable_fun_add (integrable_fun_add hf_sq hA) hB) hC,
      integral_add (integrable_fun_add hf_sq hA) hB,
      integral_add hf_sq hA,
      integral_add hA1 (integrable_fun_const_mul (c₃ ^ 2) h3_sq),
      integral_add (integrable_fun_const_mul (c₁ ^ 2) h1_sq) (integrable_fun_const_mul (c₂ ^ 2) h2_sq),
      integral_sub hB1 (integrable_fun_const_mul (2 * c₃) hf3),
      integral_sub (integrable_fun_const_mul (-(2 * c₁)) hf1) (integrable_fun_const_mul (2 * c₂) hf2),
      integral_add hC1 (integrable_fun_const_mul (2 * c₂ * c₃) h23_int),
      integral_add (integrable_fun_const_mul (2 * c₁ * c₂) h12_int)
        (integrable_fun_const_mul (2 * c₁ * c₃) h13_int)] at hnn
  simp_rw [integral_const_mul] at hnn
  change 0 ≤ l2Sq (I.indicator f) +
      (c₁ ^ 2 * l2Sq (I.indicator e₁) + c₂ ^ 2 * l2Sq (I.indicator e₂) + c₃ ^ 2 * l2Sq (I.indicator e₃)) +
      (-(2 * c₁) * c₁ - (2 * c₂) * c₂ - (2 * c₃) * c₃) +
      ((2 * c₁ * c₂) * l2Inner (I.indicator e₁) (I.indicator e₂) +
       (2 * c₁ * c₃) * l2Inner (I.indicator e₁) (I.indicator e₃) +
       (2 * c₂ * c₃) * l2Inner (I.indicator e₂) (I.indicator e₃)) at hnn
  rw [hn1, hn2, hn3, h12, h13, h23] at hnn
  linarith

private lemma v_supp_I (cert : TrialCertificate) : ∀ x, x ∉ I → cert.v x = 0 := by
  intro x hx
  apply cert.v_supp x
  have h34 : (3 / 4 : ℝ) < |x| := by
    by_contra hle; push Not at hle; exact hx (abs_le.mp hle)
  linarith [cert.r_lt]

private lemma mem_I_neg_iff (x : ℝ) : -x ∈ I ↔ x ∈ I := by
  unfold I; simp only [mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith

/-- **Lemma 10 (`lem:spectral`, Spectral bound)**:
For every even `h ∈ L²(ℝ)` vanishing outside `I = [-3/4, 3/4]` with `∫ h = 0` and `⟨h, v⟩ = 0`,
`‖v * h‖ ≤ 0.1 ‖h‖`. -/
theorem lemma10_spectral (cert : TrialCertificate) {h : ℝ → ℝ}
    (hh : HasFiniteL2 h) (hsupp : ∀ x, x ∉ I → h x = 0) (heven : IsEvenFn h)
    (hmean : ∫ x, h x = 0) (horth : l2Inner h cert.v = 0) :
    l2Norm (conv cert.v h) ≤ (1 / 10 : ℝ) * l2Norm h := by
  by_cases hh0 : l2Sq h = 0
  · have hnorm0 : l2Norm h = 0 := by rw [l2Norm, hh0, Real.sqrt_zero]
    rw [hnorm0, mul_zero]
    have hconv0 : l2Sq (conv cert.v h) ≤ (∫ y, |cert.v y|) ^ 2 * l2Sq h :=
      l2Sq_conv_le cert.v_density.2.2.1 hh
    rw [hh0, mul_zero] at hconv0
    have hsq0 : l2Sq (conv cert.v h) = 0 := le_antisymm hconv0 (l2Sq_nonneg _)
    rw [l2Norm, hsq0, Real.sqrt_zero]
  have hhpos : 0 < l2Sq h := lt_of_le_of_ne (l2Sq_nonneg h) (Ne.symm hh0)
  let e₁ : ℝ → ℝ := fun _ => (Real.sqrt L)⁻¹
  let e₂ : ℝ → ℝ := fun x => (cert.v x - L⁻¹) / Real.sqrt (1 - L⁻¹)
  let e₃ : ℝ → ℝ := fun x => h x / l2Norm h
  have hLpos : 0 < L := by unfold L; norm_num
  have h1L : 0 < 1 - L⁻¹ := by unfold L; norm_num
  have hv_supp := v_supp_I cert
  have h1_l2 : HasFiniteL2 (I.indicator e₁) := by
    have : I.indicator e₁ = fun x => (Real.sqrt L)⁻¹ * I.indicator (fun _ => (1 : ℝ)) x := by
      ext x; by_cases hx : x ∈ I <;> simp [hx, e₁]
    rw [this]; exact hasFiniteL2_fun_const_mul _ hasFiniteL2_ind_I
  have h2_l2 : HasFiniteL2 (I.indicator e₂) := by
    have : I.indicator e₂ = fun x => (1 / Real.sqrt (1 - L⁻¹)) * (cert.v x - L⁻¹ * I.indicator (fun _ => (1 : ℝ)) x) := by
      ext x; by_cases hx : x ∈ I
      · simp [hx, e₂, div_eq_mul_inv, mul_comm]
      · simp [hx, hv_supp x hx]
    rw [this]
    exact hasFiniteL2_fun_const_mul _ (hasFiniteL2_fun_sub cert.v_l2 (hasFiniteL2_fun_const_mul _ hasFiniteL2_ind_I))
  have h3_l2 : HasFiniteL2 (I.indicator e₃) := by
    have : I.indicator e₃ = fun x => (l2Norm h)⁻¹ * h x := by
      ext x; by_cases hx : x ∈ I
      · simp [hx, e₃, div_eq_inv_mul]
      · simp [hx, hsupp x hx]
    rw [this]; exact hasFiniteL2_fun_const_mul _ hh
  have hn1 : l2Sq (I.indicator e₁) = 1 := by
    unfold l2Sq
    have : (fun x => (I.indicator e₁ x) ^ 2) = fun x => L⁻¹ * I.indicator (fun _ => (1 : ℝ)) x := by
      ext x; by_cases hx : x ∈ I
      · simp [hx, e₁, inv_pow, Real.sq_sqrt hLpos.le]
      · simp [hx]
    rw [this, integral_const_mul, integral_indicator measurableSet_I, setIntegral_const,
        smul_eq_mul, mul_one, Measure.real, volume_I]
    field_simp [hLpos.ne']
  have hn2 : l2Sq (I.indicator e₂) = 1 := by
    unfold l2Sq
    have : (fun x => (I.indicator e₂ x) ^ 2) =
        fun x => (1 - L⁻¹)⁻¹ * ((cert.v x) ^ 2 - (2 * L⁻¹) * cert.v x + (L⁻¹) ^ 2 * I.indicator (fun _ => (1 : ℝ)) x) := by
      ext x; by_cases hx : x ∈ I
      · simp only [indicator_of_mem hx, e₂, div_pow, Real.sq_sqrt h1L.le]; ring
      · simp [hx, hv_supp x hx]
    rw [this, integral_const_mul,
        integral_add (integrable_fun_sub cert.v_l2.integrable_sq (integrable_fun_const_mul _ cert.v_density.2.2.1))
          (integrable_fun_const_mul _ integrable_ind_I),
        integral_sub cert.v_l2.integrable_sq (integrable_fun_const_mul _ cert.v_density.2.2.1),
        integral_const_mul, integral_const_mul, integral_indicator measurableSet_I, setIntegral_const,
        smul_eq_mul, mul_one, Measure.real, volume_I]
    have hv2 : ∫ a, cert.v a ^ 2 = 1 := cert.v_l2Sq
    rw [hv2, cert.v_density.2.2.2]; unfold L; norm_num
  have hn3 : l2Sq (I.indicator e₃) = 1 := by
    unfold l2Sq
    have : (fun x => (I.indicator e₃ x) ^ 2) = fun x => (l2Sq h)⁻¹ * (h x) ^ 2 := by
      ext x; by_cases hx : x ∈ I
      · simp only [indicator_of_mem hx, e₃, div_pow, l2Norm_sq]; ring
      · simp [hx, hsupp x hx]
    rw [this, integral_const_mul]
    change (l2Sq h)⁻¹ * l2Sq h = 1
    exact inv_mul_cancel₀ hhpos.ne'
  have h12 : l2Inner (I.indicator e₁) (I.indicator e₂) = 0 := by
    unfold l2Inner
    have : (fun x => I.indicator e₁ x * I.indicator e₂ x) =
        fun x => ((Real.sqrt L)⁻¹ / Real.sqrt (1 - L⁻¹)) *
          (cert.v x - L⁻¹ * I.indicator (fun _ => (1 : ℝ)) x) := by
      ext x; by_cases hx : x ∈ I
      · simp only [indicator_of_mem hx, e₁, e₂]; ring
      · simp [hx, hv_supp x hx]
    rw [this, integral_const_mul,
        integral_sub cert.v_density.2.2.1 (integrable_fun_const_mul _ integrable_ind_I),
        integral_const_mul, integral_indicator measurableSet_I, setIntegral_const, smul_eq_mul,
        mul_one, Measure.real, volume_I, cert.v_density.2.2.2]
    unfold L; norm_num
  have h13 : l2Inner (I.indicator e₁) (I.indicator e₃) = 0 := by
    unfold l2Inner
    have : (fun x => I.indicator e₁ x * I.indicator e₃ x) =
        fun x => ((Real.sqrt L)⁻¹ / l2Norm h) * h x := by
      ext x; by_cases hx : x ∈ I
      · simp only [indicator_of_mem hx, e₁, e₃]; ring
      · simp [hx, hsupp x hx]
    rw [this, integral_const_mul, hmean, mul_zero]
  have h23 : l2Inner (I.indicator e₂) (I.indicator e₃) = 0 := by
    unfold l2Inner
    have : (fun x => I.indicator e₂ x * I.indicator e₃ x) =
        fun x => (1 / (Real.sqrt (1 - L⁻¹) * l2Norm h)) * (h x * cert.v x - L⁻¹ * h x) := by
      ext x; by_cases hx : x ∈ I
      · simp only [indicator_of_mem hx, e₂, e₃]; ring
      · simp [hx, hsupp x hx]
    rw [this, integral_const_mul]
    have hh1 := (l1_le_sqrt_L_mul_l2Norm hh hsupp).1
    rw [integral_sub (integrable_fun_mul hh cert.v_l2) (integrable_fun_const_mul _ hh1),
        integral_const_mul, hmean]
    change _ * (l2Inner h cert.v - L⁻¹ * 0) = 0
    rw [horth]; ring
  have hinner_k : ∀ (y : ℝ) (g : ℝ → ℝ), IsEvenFn g → (∀ x, x ∉ I → g x = 0) →
      HasFiniteL2 g → l2Inner (I.indicator (fun x => (cert.v (y - x) + cert.v (y + x)) / 2)) g =
      conv cert.v g y := by
    intro y g hge hgs hg2
    have hv_sub := hasFiniteL2_comp_sub_left cert.v_l2 y
    have hv_add := hasFiniteL2_comp_add_left cert.v_l2 y
    unfold l2Inner conv
    have heq : (fun x => I.indicator (fun x => (cert.v (y - x) + cert.v (y + x)) / 2) x * g x) =
        fun x => (1 / 2) * (cert.v (y - x) * g x) + (1 / 2) * (cert.v (y + x) * g x) := by
      ext x; by_cases hx : x ∈ I
      · simp only [indicator_of_mem hx]; ring
      · simp [hx, hgs x hx]
    rw [heq, integral_add (integrable_fun_const_mul _ (integrable_fun_mul hv_sub hg2))
          (integrable_fun_const_mul _ (integrable_fun_mul hv_add hg2)),
        integral_const_mul, integral_const_mul]
    have hsym : ∫ x, cert.v (y + x) * g x = ∫ x, cert.v (y - x) * g x := by
      have hneg := integral_neg_eq_self (fun x => cert.v (y + x) * g x) volume
      rw [← hneg]; congr 1; ext x; rw [hge x, ← sub_eq_add_neg]
    rw [hsym]
    have hcomm : ∫ x, cert.v (y - x) * g x = ∫ u, cert.v u * g (y - u) := by
      have h := integral_sub_left_eq_self (fun u => cert.v u * g (y - u)) volume y
      simpa only [sub_sub_cancel] using h
    rw [hcomm]; ring
  have hpoint : ∀ y : ℝ,
      conv cert.v (I.indicator e₁) y ^ 2 +
      conv cert.v (I.indicator e₂) y ^ 2 +
      conv cert.v (I.indicator e₃) y ^ 2 ≤
      l2Sq (I.indicator (fun x => (cert.v (y - x) + cert.v (y + x)) / 2)) := by
    intro y
    have hk_l2 : HasFiniteL2 (I.indicator (fun x => (cert.v (y - x) + cert.v (y + x)) / 2)) := by
      have hsum := hasFiniteL2_fun_add (hasFiniteL2_comp_sub_left cert.v_l2 y)
        (hasFiniteL2_comp_add_left cert.v_l2 y)
      have hfull : HasFiniteL2 (fun x => (cert.v (y - x) + cert.v (y + x)) / 2) := by
        simpa only [div_eq_inv_mul] using hasFiniteL2_fun_const_mul (2⁻¹ : ℝ) hsum
      exact hfull.indicator measurableSet_I.nullMeasurableSet
    have hbes := bessel_three_on_I hk_l2 h1_l2 h2_l2 h3_l2 hn1 hn2 hn3 h12 h13 h23
    have he1_even : IsEvenFn (I.indicator e₁) := fun x => by
      by_cases hx : x ∈ I
      · simp [hx, (mem_I_neg_iff x).mpr hx, e₁]
      · simp [hx, mt (mem_I_neg_iff x).mp hx]
    have he2_even : IsEvenFn (I.indicator e₂) := fun x => by
      by_cases hx : x ∈ I
      · simp [hx, (mem_I_neg_iff x).mpr hx, e₂, cert.v_symmDecr.1 x]
      · simp [hx, mt (mem_I_neg_iff x).mp hx]
    have he3_even : IsEvenFn (I.indicator e₃) := fun x => by
      by_cases hx : x ∈ I
      · simp [hx, (mem_I_neg_iff x).mpr hx, e₃, heven x]
      · simp [hx, mt (mem_I_neg_iff x).mp hx]
    rw [hinner_k y (I.indicator e₁) he1_even (fun x hx => indicator_of_notMem hx _) h1_l2,
        hinner_k y (I.indicator e₂) he2_even (fun x hx => indicator_of_notMem hx _) h2_l2,
        hinner_k y (I.indicator e₃) he3_even (fun x hx => indicator_of_notMem hx _) h3_l2] at hbes
    exact hbes
  have hKe1_l2 : HasFiniteL2 (conv cert.v (I.indicator e₁)) := hasFiniteL2_conv cert.v_density.2.2.1 h1_l2
  have hKe2_l2 : HasFiniteL2 (conv cert.v (I.indicator e₂)) := hasFiniteL2_conv cert.v_density.2.2.1 h2_l2
  have hKe3_l2 : HasFiniteL2 (conv cert.v (I.indicator e₃)) := hasFiniteL2_conv cert.v_density.2.2.1 h3_l2
  have hHS_prod : Integrable (fun p : ℝ × ℝ =>
      I.indicator (fun x => ((cert.v (p.1 - x) + cert.v (p.1 + x)) / 2) ^ 2) p.2)
      (volume.prod volume) := by
    have hsq1 : Integrable (fun p : ℝ × ℝ => I.indicator (fun _ => (1 : ℝ)) p.2 * (cert.v (p.1 - p.2)) ^ 2)
        (volume.prod volume) := by
      have h := integrable_prod_abs_mul_sq integrable_ind_I cert.v_l2
      refine h.congr (ae_of_all _ fun p => ?_)
      by_cases hx : p.2 ∈ I <;> simp [hx]
    have hsq2 : Integrable (fun p : ℝ × ℝ => I.indicator (fun _ => (1 : ℝ)) p.2 * (cert.v (p.1 + p.2)) ^ 2)
        (volume.prod volume) := by
      let hequiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)
      have hmp_neg : MeasurePreserving hequiv (volume.prod volume) (volume.prod volume) :=
        MeasurePreserving.prod (MeasurePreserving.id volume) (Measure.measurePreserving_neg volume)
      have h := (hmp_neg.integrable_comp_emb hequiv.measurableEmbedding).mpr hsq1
      refine h.congr (ae_of_all _ fun p => ?_)
      change I.indicator (fun _ => (1 : ℝ)) (-p.2) * cert.v (p.1 - -p.2) ^ 2 =
        I.indicator (fun _ => (1 : ℝ)) p.2 * cert.v (p.1 + p.2) ^ 2
      by_cases hx : p.2 ∈ I
      · simp [hx, (mem_I_neg_iff p.2).mpr hx, sub_neg_eq_add]
      · simp [hx, mt (mem_I_neg_iff p.2).mp hx]
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        I.indicator (fun x => ((cert.v (p.1 - x) + cert.v (p.1 + x)) / 2) ^ 2) p.2)
        (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => cert.v (p.1 - p.2)) (volume.prod volume) :=
        (cert.v_l2.aestronglyMeasurable.comp_fst).comp_measurePreserving measurePreserving_sub_snd_prod
      have hmp_add : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + p.2, p.2))
          (volume.prod volume) (volume.prod volume) := by
        have hmp_neg : MeasurePreserving (fun p : ℝ × ℝ => (p.1, -p.2)) (volume.prod volume) (volume.prod volume) :=
          MeasurePreserving.prod (MeasurePreserving.id volume) (Measure.measurePreserving_neg volume)
        have hcomp := (hmp_neg.comp measurePreserving_sub_snd_prod).comp hmp_neg
        have hfun : (((fun p : ℝ × ℝ => (p.1, -p.2)) ∘ (subSndEquiv : ℝ × ℝ → ℝ × ℝ)) ∘
            (fun p : ℝ × ℝ => (p.1, -p.2))) = fun p : ℝ × ℝ => (p.1 + p.2, p.2) := by
          ext p <;> simp [subSndEquiv, sub_neg_eq_add]
        rwa [hfun] at hcomp
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => cert.v (p.1 + p.2)) (volume.prod volume) :=
        (cert.v_l2.aestronglyMeasurable.comp_fst).comp_measurePreserving hmp_add
      have hfull : AEStronglyMeasurable (fun p : ℝ × ℝ => ((cert.v (p.1 - p.2) + cert.v (p.1 + p.2)) / 2) ^ 2)
          (volume.prod volume) := by
        have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => (2⁻¹ * (cert.v (p.1 - p.2) + cert.v (p.1 + p.2))) ^ 2)
            (volume.prod volume) := ((h1.add h2).const_mul (2⁻¹ : ℝ)).pow 2
        refine hm.congr (ae_of_all _ fun p => ?_)
        ring
      have heq : (fun p : ℝ × ℝ => I.indicator (fun x => ((cert.v (p.1 - x) + cert.v (p.1 + x)) / 2) ^ 2) p.2) =
          (univ ×ˢ I).indicator (fun p : ℝ × ℝ => ((cert.v (p.1 - p.2) + cert.v (p.1 + p.2)) / 2) ^ 2) := by
        ext p; by_cases hx : p.2 ∈ I <;> simp [hx]
      rw [heq]
      exact hfull.indicator (MeasurableSet.univ.prod measurableSet_I)
    refine ((hsq1.add hsq2).const_mul (1 / 2 : ℝ)).mono' hmeas
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) _)]
    simp only [Pi.add_apply]
    by_cases hx : p.2 ∈ I
    · simp only [indicator_of_mem hx, one_mul]
      nlinarith [sq_nonneg (cert.v (p.1 - p.2) - cert.v (p.1 + p.2))]
    · simp [hx]
  have hRHS_eq : ∀ y : ℝ, l2Sq (I.indicator (fun x => (cert.v (y - x) + cert.v (y + x)) / 2)) =
      ∫ x, I.indicator (fun x => ((cert.v (y - x) + cert.v (y + x)) / 2) ^ 2) x := by
    intro y; unfold l2Sq; congr 1; ext x; by_cases hx : x ∈ I <;> simp [hx]
  have hRHS_int : Integrable (fun y => l2Sq (I.indicator (fun x => (cert.v (y - x) + cert.v (y + x)) / 2))) volume := by
    simp_rw [hRHS_eq]; exact hHS_prod.integral_prod_left
  have hLHS_int : Integrable (fun y => conv cert.v (I.indicator e₁) y ^ 2 +
      conv cert.v (I.indicator e₂) y ^ 2 + conv cert.v (I.indicator e₃) y ^ 2) volume :=
    integrable_fun_add (integrable_fun_add hKe1_l2.integrable_sq hKe2_l2.integrable_sq) hKe3_l2.integrable_sq
  have hint_le : l2Sq (conv cert.v (I.indicator e₁)) + l2Sq (conv cert.v (I.indicator e₂)) +
      l2Sq (conv cert.v (I.indicator e₃)) ≤
      ∫ y, ∫ x, I.indicator (fun x => ((cert.v (y - x) + cert.v (y + x)) / 2) ^ 2) x := by
    have h := integral_mono hLHS_int hRHS_int hpoint
    rw [integral_add (integrable_fun_add hKe1_l2.integrable_sq hKe2_l2.integrable_sq) hKe3_l2.integrable_sq,
        integral_add hKe1_l2.integrable_sq hKe2_l2.integrable_sq] at h
    simp_rw [hRHS_eq] at h
    exact h
  have hHS_val : ∫ y, ∫ x, I.indicator (fun x => ((cert.v (y - x) + cert.v (y + x)) / 2) ^ 2) x =
      L / 2 + 1 / 4 := by
    rw [integral_integral_swap hHS_prod]
    have hinner : ∀ x : ℝ, ∫ y, I.indicator (fun x => ((cert.v (y - x) + cert.v (y + x)) / 2) ^ 2) x =
        I.indicator (fun x => (1 + conv cert.v cert.v (2 * x)) / 2) x := by
      intro x
      by_cases hx : x ∈ I
      · simp only [indicator_of_mem hx]
        have h1 := hasFiniteL2_comp_sub_right cert.v_l2 x
        have h2 := hasFiniteL2_comp_add_right cert.v_l2 x
        have hexp : (fun y => ((cert.v (y - x) + cert.v (y + x)) / 2) ^ 2) =
            fun y => (1 / 4) * (cert.v (y - x) ^ 2) + (1 / 4) * (cert.v (y + x) ^ 2) +
              (1 / 2) * (cert.v (y - x) * cert.v (y + x)) := by ext y; ring
        rw [hexp, integral_add (integrable_fun_add (integrable_fun_const_mul _ h1.integrable_sq)
              (integrable_fun_const_mul _ h2.integrable_sq))
              (integrable_fun_const_mul _ (integrable_fun_mul h1 h2)),
            integral_add (integrable_fun_const_mul _ h1.integrable_sq)
              (integrable_fun_const_mul _ h2.integrable_sq),
            integral_const_mul, integral_const_mul, integral_const_mul]
        have hv1 : ∫ y, cert.v (y - x) ^ 2 = 1 := by
          rw [integral_sub_right_eq_self (fun u => cert.v u ^ 2) x]; exact cert.v_l2Sq
        have hv2 : ∫ y, cert.v (y + x) ^ 2 = 1 := by
          rw [integral_add_right_eq_self (fun u => cert.v u ^ 2) x]; exact cert.v_l2Sq
        have hcross : ∫ y, cert.v (y - x) * cert.v (y + x) = conv cert.v cert.v (2 * x) := by
          unfold conv
          have hsub := integral_add_right_eq_self (μ := volume) (fun u => cert.v u * cert.v (u + 2 * x)) (-x)
          have h1' : ∫ y, cert.v (y - x) * cert.v (y + x) = ∫ u, cert.v u * cert.v (u + 2 * x) := by
            convert hsub using 2; ext y; congr 2 <;> ring
          rw [h1']
          have hneg := integral_neg_eq_self (fun u => cert.v u * cert.v (u + 2 * x)) volume
          rw [← hneg]; congr 1; ext u; rw [cert.v_symmDecr.1 u]; congr 2; ring
        rw [hv1, hv2, hcross]; ring
      · simp [hx]
    simp_rw [hinner]
    have hA_supp : ∀ z, 3 / 2 < |z| → conv cert.v cert.v z = 0 := by
      intro z hz; unfold conv
      apply integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
      simp only [Pi.zero_apply]
      by_cases hy : cert.r < |y|
      · rw [cert.v_supp y hy, zero_mul]
      · push Not at hy
        have hz2 : cert.r < |z - y| := by have := abs_sub_abs_le_abs_sub z y; linarith [cert.r_lt]
        rw [cert.v_supp (z - y) hz2, mul_zero]
    have hA_int : ∫ x, conv cert.v cert.v (2 * x) = 1 / 2 := by
      rw [Measure.integral_comp_mul_left (conv cert.v cert.v) 2]
      simp only [abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), smul_eq_mul]
      have hvv_tot : ∫ z, conv cert.v cert.v z = 1 := by
        have hp : Integrable (fun p : ℝ × ℝ => cert.v p.2 * cert.v p.1) (volume.prod volume) := by
          simpa only [mul_comm] using cert.v_density.2.2.1.mul_prod cert.v_density.2.2.1
        have hprod : Integrable (fun p : ℝ × ℝ => cert.v p.2 * cert.v (p.1 - p.2)) (volume.prod volume) :=
          (measurePreserving_sub_snd_prod.integrable_comp_emb subSndEquiv.measurableEmbedding).mpr hp
        unfold conv
        rw [integral_integral_swap hprod]
        have hinner' : ∀ y, ∫ x, cert.v y * cert.v (x - y) = cert.v y := fun y => by
          rw [integral_const_mul, integral_sub_right_eq_self cert.v y, cert.v_density.2.2.2, mul_one]
        simp_rw [hinner', cert.v_density.2.2.2]
      rw [hvv_tot]; norm_num
    have hsplit : I.indicator (fun x => (1 + conv cert.v cert.v (2 * x)) / 2) =
        fun x => (1 / 2) * I.indicator (fun _ => (1 : ℝ)) x + (1 / 2) * conv cert.v cert.v (2 * x) := by
      ext x; by_cases hx : x ∈ I
      · simp only [indicator_of_mem hx]; ring
      · have h34 : (3 / 4 : ℝ) < |x| := by by_contra hle; push Not at hle; exact hx (abs_le.mp hle)
        have h0 : conv cert.v cert.v (2 * x) = 0 := by
          apply hA_supp; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        simp [hx, h0]
    have hA2_int : Integrable (fun x => conv cert.v cert.v (2 * x)) volume :=
      (integrable_conv_of_integrable cert.v_density.2.2.1 cert.v_density.2.2.1).comp_mul_left' (by norm_num)
    rw [hsplit, integral_add (integrable_fun_const_mul _ integrable_ind_I) (integrable_fun_const_mul _ hA2_int),
        integral_const_mul, integral_const_mul, integral_indicator measurableSet_I, setIntegral_const,
        smul_eq_mul, mul_one, Measure.real, volume_I, hA_int]
    ring
  set A := conv cert.v cert.v
  set Bv := ∫ x, max (L - |x|) 0 * A x
  set Cv := ∫ x in I, tripleConv cert.v x
  have h1I_even : IsEvenFn (I.indicator (fun _ => (1 : ℝ))) := fun x => by
    by_cases hx : x ∈ I
    · simp [hx, (mem_I_neg_iff x).mpr hx]
    · simp [hx, mt (mem_I_neg_iff x).mp hx]
  have h1I_conv : conv (I.indicator (fun _ => (1 : ℝ))) (I.indicator (fun _ => (1 : ℝ))) =
      fun x => max (L - |x|) 0 := by
    ext x; unfold conv
    have heq : (fun y => I.indicator (fun _ => (1 : ℝ)) y * I.indicator (fun _ => (1 : ℝ)) (x - y)) =
        (I ∩ Icc (x - 3 / 4) (x + 3 / 4)).indicator (fun _ => (1 : ℝ)) := by
      ext y
      have hmem : x - y ∈ I ↔ y ∈ Icc (x - 3 / 4) (x + 3 / 4) := by
        unfold I; simp only [mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
      by_cases h1 : y ∈ I <;> by_cases h2 : x - y ∈ I
      · simp [h1, h2, hmem.mp h2]
      · simp [h1, h2, mt hmem.mpr h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [heq, integral_indicator (measurableSet_I.inter measurableSet_Icc), setIntegral_const,
        smul_eq_mul, mul_one, Measure.real]
    unfold I L
    rw [Icc_inter_Icc, Real.volume_Icc]
    rcases le_total x 0 with hx | hx
    · rw [abs_of_nonpos hx, max_eq_left (by linarith : x - 3 / 4 ≤ -(3 / 4 : ℝ)),
          min_eq_right (by linarith : x + 3 / 4 ≤ 3 / 4)]
      by_cases h0 : 0 ≤ x + 3 / 4 - -(3 / 4 : ℝ)
      · rw [ENNReal.toReal_ofReal h0, max_eq_left (by linarith)]; ring
      · push Not at h0
        rw [ENNReal.ofReal_of_nonpos h0.le, ENNReal.toReal_zero, max_eq_right (by linarith)]
    · rw [abs_of_nonneg hx, max_eq_right (by linarith : -(3 / 4 : ℝ) ≤ x - 3 / 4),
          min_eq_left (by linarith : 3 / 4 ≤ x + 3 / 4)]
      by_cases h0 : 0 ≤ 3 / 4 - (x - 3 / 4 : ℝ)
      · rw [ENNReal.toReal_ofReal h0, max_eq_left (by linarith)]; ring
      · push Not at h0
        rw [ENNReal.ofReal_of_nonpos h0.le, ENNReal.toReal_zero, max_eq_right (by linarith)]
  have hKe1_sq : l2Sq (conv cert.v (I.indicator e₁)) = Bv / L := by
    have heq : conv cert.v (I.indicator e₁) = fun y => (Real.sqrt L)⁻¹ * conv cert.v (I.indicator (fun _ => (1 : ℝ))) y := by
      ext y; unfold conv; rw [← integral_const_mul]; congr 1; ext x
      by_cases hx : y - x ∈ I
      · simp only [indicator_of_mem hx, e₁]; ring
      · simp [hx]
    rw [heq]
    have hsq : l2Sq (fun y => (Real.sqrt L)⁻¹ * conv cert.v (I.indicator (fun _ => (1 : ℝ))) y) =
        L⁻¹ * l2Sq (conv cert.v (I.indicator (fun _ => (1 : ℝ)))) := by
      unfold l2Sq
      have : (fun y => ((Real.sqrt L)⁻¹ * conv cert.v (I.indicator (fun _ => (1 : ℝ))) y) ^ 2) =
          fun y => L⁻¹ * (conv cert.v (I.indicator (fun _ => (1 : ℝ))) y) ^ 2 := by
        ext y; rw [mul_pow, inv_pow, Real.sq_sqrt hLpos.le]
      rw [this, integral_const_mul]
    rw [hsq, ← l2Inner_conv_self_even cert.v_density.2.2.1 cert.v_l2 cert.v_symmDecr.1
          integrable_ind_I hasFiniteL2_ind_I h1I_even, h1I_conv, l2Inner_comm]
    unfold l2Inner; rw [div_eq_inv_mul]
  have hKe2_sq : l2Sq (conv cert.v (I.indicator e₂)) = (J cert.v - 2 * Cv / L + Bv / L ^ 2) / (1 - 1 / L) := by
    have heq : conv cert.v (I.indicator e₂) =
        fun y => (Real.sqrt (1 - L⁻¹))⁻¹ * (A y - L⁻¹ * conv cert.v (I.indicator (fun _ => (1 : ℝ))) y) := by
      ext y; unfold A conv
      have h1 := integrable_fun_mul cert.v_l2 (hasFiniteL2_comp_sub_left cert.v_l2 y)
      have h2 := integrable_fun_mul cert.v_l2 (hasFiniteL2_comp_sub_left hasFiniteL2_ind_I y)
      rw [← integral_const_mul, ← integral_sub h1 (integrable_fun_const_mul _ h2), ← integral_const_mul]
      congr 1; ext x; by_cases hx : y - x ∈ I
      · simp only [indicator_of_mem hx, e₂]; ring
      · simp [hx, hv_supp (y - x) hx]
    rw [heq]
    have hsq : l2Sq (fun y => (Real.sqrt (1 - L⁻¹))⁻¹ * (A y - L⁻¹ * conv cert.v (I.indicator (fun _ => (1 : ℝ))) y)) =
        (1 - L⁻¹)⁻¹ * l2Sq (fun y => A y - L⁻¹ * conv cert.v (I.indicator (fun _ => (1 : ℝ))) y) := by
      unfold l2Sq
      have : (fun y => ((Real.sqrt (1 - L⁻¹))⁻¹ * (A y - L⁻¹ * conv cert.v (I.indicator (fun _ => (1 : ℝ))) y)) ^ 2) =
          fun y => (1 - L⁻¹)⁻¹ * (A y - L⁻¹ * conv cert.v (I.indicator (fun _ => (1 : ℝ))) y) ^ 2 := by
        ext y; rw [mul_pow, inv_pow, Real.sq_sqrt h1L.le]
      rw [this, integral_const_mul]
    rw [hsq]
    have hA_l2 : HasFiniteL2 A := hasFiniteL2_conv cert.v_density.2.2.1 cert.v_l2
    have hv1I_l2 : HasFiniteL2 (conv cert.v (I.indicator (fun _ => (1 : ℝ)))) :=
      hasFiniteL2_conv cert.v_density.2.2.1 hasFiniteL2_ind_I
    rw [l2Sq_sub hA_l2 (hasFiniteL2_fun_const_mul _ hv1I_l2)]
    have hterm2 : l2Inner A (fun y => L⁻¹ * conv cert.v (I.indicator (fun _ => (1 : ℝ))) y) = Cv / L := by
      unfold l2Inner
      have : (fun y => A y * (L⁻¹ * conv cert.v (I.indicator (fun _ => (1 : ℝ))) y)) =
          fun y => L⁻¹ * (A y * conv cert.v (I.indicator (fun _ => (1 : ℝ))) y) := by ext y; ring
      rw [this, integral_const_mul, div_eq_inv_mul]
      congr 1
      have hA_int := integrable_conv_of_integrable cert.v_density.2.2.1 cert.v_density.2.2.1
      have hinner_eq := l2Inner_conv_right_even hA_int cert.v_density.2.2.1 integrable_ind_I
        hA_l2 cert.v_l2 hasFiniteL2_ind_I cert.v_symmDecr.1
      change l2Inner A (conv cert.v (I.indicator (fun _ => (1 : ℝ)))) = Cv
      rw [← hinner_eq]
      unfold l2Inner Cv tripleConv
      rw [← integral_indicator measurableSet_I]
      congr 1; ext x; by_cases hx : x ∈ I <;> simp [hx]
    have hterm3 : l2Sq (fun y => L⁻¹ * conv cert.v (I.indicator (fun _ => (1 : ℝ))) y) = Bv / L ^ 2 := by
      have : l2Sq (fun y => L⁻¹ * conv cert.v (I.indicator (fun _ => (1 : ℝ))) y) =
          (L⁻¹) ^ 2 * l2Sq (conv cert.v (I.indicator (fun _ => (1 : ℝ)))) := by
        unfold l2Sq
        have h1 : (fun y => (L⁻¹ * conv cert.v (I.indicator (fun _ => (1 : ℝ))) y) ^ 2) =
            fun y => (L⁻¹) ^ 2 * (conv cert.v (I.indicator (fun _ => (1 : ℝ))) y) ^ 2 := by ext y; ring
        rw [h1, integral_const_mul]
      rw [this, ← l2Inner_conv_self_even cert.v_density.2.2.1 cert.v_l2 cert.v_symmDecr.1
            integrable_ind_I hasFiniteL2_ind_I h1I_even, h1I_conv, l2Inner_comm]
      unfold l2Inner; rw [div_eq_inv_mul, inv_pow]
    rw [hterm2, hterm3]
    change (1 - L⁻¹)⁻¹ * (J cert.v - 2 * (Cv / L) + Bv / L ^ 2) =
      (J cert.v - 2 * Cv / L + Bv / L ^ 2) / (1 - 1 / L)
    rw [one_div, div_eq_inv_mul]; ring
  have hKe3_sq : l2Sq (conv cert.v (I.indicator e₃)) = l2Sq (conv cert.v h) / l2Sq h := by
    have heq : conv cert.v (I.indicator e₃) = fun y => (l2Norm h)⁻¹ * conv cert.v h y := by
      ext y; unfold conv; rw [← integral_const_mul]; congr 1; ext x
      by_cases hx : y - x ∈ I
      · simp only [indicator_of_mem hx, e₃]; ring
      · simp [hx, hsupp (y - x) hx]
    rw [heq]; unfold l2Sq
    have : (fun y => ((l2Norm h)⁻¹ * conv cert.v h y) ^ 2) = fun y => (l2Sq h)⁻¹ * (conv cert.v h y) ^ 2 := by
      ext y; rw [mul_pow, inv_pow, l2Norm_sq]
    rw [this, integral_const_mul, div_eq_inv_mul]; rfl
  rw [hHS_val, hKe1_sq, hKe2_sq, hKe3_sq] at hint_le
  have hrem := cert.trace_rem
  dsimp only at hrem
  have hquot_lt : l2Sq (conv cert.v h) / l2Sq h < 1 / 100 := by linarith
  have hsq_lt : l2Sq (conv cert.v h) ≤ (1 / 100) * l2Sq h := by
    have := (div_lt_iff₀ hhpos).mp hquot_lt; linarith
  rw [l2Norm, l2Norm]
  calc Real.sqrt (l2Sq (conv cert.v h))
      ≤ Real.sqrt ((1 / 100 : ℝ) * l2Sq h) := Real.sqrt_le_sqrt hsq_lt
    _ = Real.sqrt ((1 / 10 : ℝ) ^ 2) * Real.sqrt (l2Sq h) := by
        rw [Real.sqrt_mul (by norm_num)]; norm_num
    _ = (1 / 10 : ℝ) * Real.sqrt (l2Sq h) := by rw [Real.sqrt_sq (by norm_num)]

/-! ### Lemma 11: Local quadratic bound (`κ = 0.42`) -/

/-- Shared orthogonal projection step for `‖v * h‖` when `h` is even, supported in `I`, `∫ h = 0`. -/
private lemma conv_v_bound_of_mean_zero (cert : TrialCertificate) {h : ℝ → ℝ}
    (hh_l2 : HasFiniteL2 h) (hh_supp : ∀ x, x ∉ I → h x = 0)
    (hh_even : IsEvenFn h) (hh_mean : ∫ x, h x = 0) :
    l2Norm (conv cert.v h) ≤ (1 / 10) * l2Norm h + Real.sqrt 3 * |l2Inner cert.v h| := by
  have h1L : 0 < 1 - L⁻¹ := by unfold L; norm_num
  have hv_supp := v_supp_I cert
  let e₂ : ℝ → ℝ := I.indicator (fun x => (cert.v x - L⁻¹) / Real.sqrt (1 - L⁻¹))
  have he2_eq : e₂ = fun x => (Real.sqrt (1 - L⁻¹))⁻¹ * (cert.v x - L⁻¹ * I.indicator (fun _ => (1 : ℝ)) x) := by
    ext x; by_cases hx : x ∈ I
    · simp only [e₂, indicator_of_mem hx]; ring
    · simp [hx, e₂, hv_supp x hx]
  have he2_l2 : HasFiniteL2 e₂ := by
    rw [he2_eq]
    exact hasFiniteL2_fun_const_mul _ (hasFiniteL2_fun_sub cert.v_l2 (hasFiniteL2_fun_const_mul _ hasFiniteL2_ind_I))
  have he2_sq : l2Sq e₂ = 1 := by
    unfold l2Sq
    have : (fun x => (e₂ x) ^ 2) =
        fun x => (1 - L⁻¹)⁻¹ * ((cert.v x) ^ 2 - (2 * L⁻¹) * cert.v x + (L⁻¹) ^ 2 * I.indicator (fun _ => (1 : ℝ)) x) := by
      ext x; by_cases hx : x ∈ I
      · simp only [e₂, indicator_of_mem hx, div_pow, Real.sq_sqrt h1L.le]; ring
      · simp [hx, e₂, hv_supp x hx]
    rw [this, integral_const_mul,
        integral_add (integrable_fun_sub cert.v_l2.integrable_sq (integrable_fun_const_mul _ cert.v_density.2.2.1))
          (integrable_fun_const_mul _ integrable_ind_I),
        integral_sub cert.v_l2.integrable_sq (integrable_fun_const_mul _ cert.v_density.2.2.1),
        integral_const_mul, integral_const_mul, integral_indicator measurableSet_I, setIntegral_const,
        smul_eq_mul, mul_one, Measure.real, volume_I]
    have hv2 : ∫ a, cert.v a ^ 2 = 1 := cert.v_l2Sq
    rw [hv2, cert.v_density.2.2.2]; unfold L; norm_num
  have he2_mean : ∫ x, e₂ x = 0 := by
    rw [he2_eq, integral_const_mul,
        integral_sub cert.v_density.2.2.1 (integrable_fun_const_mul _ integrable_ind_I),
        integral_const_mul, integral_indicator measurableSet_I, setIntegral_const, smul_eq_mul,
        mul_one, Measure.real, volume_I, cert.v_density.2.2.2]
    unfold L; norm_num
  let c := l2Inner h e₂
  have hc_val : c = l2Inner cert.v h / Real.sqrt (1 - L⁻¹) := by
    unfold c l2Inner
    have : (fun x => h x * e₂ x) = fun x => (Real.sqrt (1 - L⁻¹))⁻¹ * (cert.v x * h x - L⁻¹ * h x) := by
      ext x; by_cases hx : x ∈ I
      · simp only [e₂, indicator_of_mem hx]; ring
      · simp [hx, e₂, hh_supp x hx]
    rw [this, integral_const_mul]
    have hh1 := (l1_le_sqrt_L_mul_l2Norm hh_l2 hh_supp).1
    rw [integral_sub (integrable_fun_mul cert.v_l2 hh_l2) (integrable_fun_const_mul _ hh1),
        integral_const_mul, hh_mean]
    change (Real.sqrt (1 - L⁻¹))⁻¹ * (l2Inner cert.v h - L⁻¹ * 0) = _
    rw [mul_zero, sub_zero, div_eq_inv_mul]; rfl
  let hperp : ℝ → ℝ := fun x => h x - c * e₂ x
  have hperp_l2 : HasFiniteL2 hperp := hasFiniteL2_fun_sub hh_l2 (hasFiniteL2_fun_const_mul c he2_l2)
  have hperp_supp : ∀ x, x ∉ I → hperp x = 0 := fun x hx => by simp [hperp, hh_supp x hx, e₂, hx]
  have hperp_even : IsEvenFn hperp := fun x => by
    have he2_ev : e₂ (-x) = e₂ x := by
      by_cases hx : x ∈ I
      · simp [e₂, hx, (mem_I_neg_iff x).mpr hx, cert.v_symmDecr.1 x]
      · simp [e₂, hx, mt (mem_I_neg_iff x).mp hx]
    simp [hperp, hh_even x, he2_ev]
  have hperp_mean : ∫ x, hperp x = 0 := by
    have hh1 := (l1_le_sqrt_L_mul_l2Norm hh_l2 hh_supp).1
    have he2_1 := (l1_le_sqrt_L_mul_l2Norm he2_l2 (fun x hx => indicator_of_notMem hx _)).1
    rw [integral_sub hh1 (integrable_fun_const_mul c he2_1), integral_const_mul, hh_mean, he2_mean]; ring
  have hperp_orth_v : l2Inner hperp cert.v = 0 := by
    have h1 : l2Inner e₂ cert.v = Real.sqrt (1 - L⁻¹) := by
      unfold l2Inner
      have : (fun x => e₂ x * cert.v x) =
          fun x => (Real.sqrt (1 - L⁻¹))⁻¹ * (cert.v x ^ 2 - L⁻¹ * cert.v x) := by
        ext x; by_cases hx : x ∈ I
        · simp only [e₂, indicator_of_mem hx]; ring
        · simp [hx, e₂, hv_supp x hx]
      rw [this, integral_const_mul,
          integral_sub cert.v_l2.integrable_sq (integrable_fun_const_mul _ cert.v_density.2.2.1),
          integral_const_mul]
      have hv2 : ∫ a, cert.v a ^ 2 = 1 := cert.v_l2Sq
      rw [hv2, cert.v_density.2.2.2, mul_one]
      have hpos := Real.sqrt_pos.mpr h1L
      rw [inv_mul_eq_iff_eq_mul₀ hpos.ne', Real.mul_self_sqrt h1L.le]
    unfold l2Inner
    have : (fun x => (h x - c * e₂ x) * cert.v x) = fun x => cert.v x * h x - c * (e₂ x * cert.v x) := by
      ext x; ring
    rw [this, integral_sub (integrable_fun_mul cert.v_l2 hh_l2)
          (integrable_fun_const_mul c (integrable_fun_mul he2_l2 cert.v_l2)),
        integral_const_mul]
    change l2Inner cert.v h - c * l2Inner e₂ cert.v = 0
    rw [hc_val, h1]
    have hpos := Real.sqrt_pos.mpr h1L
    field_simp [hpos.ne']; ring
  have hperp_norm_le : l2Norm hperp ≤ l2Norm h := by
    have hsq := l2Sq_sub hh_l2 (hasFiniteL2_fun_const_mul c he2_l2)
    have hin : l2Inner h (fun x => c * e₂ x) = c ^ 2 := by
      unfold l2Inner
      have : (fun x => h x * (c * e₂ x)) = fun x => c * (h x * e₂ x) := by ext x; ring
      rw [this, integral_const_mul]; change c * c = c ^ 2; ring
    have hcsq : l2Sq (fun x => c * e₂ x) = c ^ 2 := by
      unfold l2Sq
      have : (fun x => (c * e₂ x) ^ 2) = fun x => c ^ 2 * (e₂ x) ^ 2 := by ext x; ring
      rw [this, integral_const_mul]; change c ^ 2 * l2Sq e₂ = c ^ 2; rw [he2_sq, mul_one]
    have hle : l2Sq hperp ≤ l2Sq h := by
      change l2Sq (fun x => h x - c * e₂ x) ≤ l2Sq h
      rw [hsq, hin, hcsq]; nlinarith [sq_nonneg c]
    exact Real.sqrt_le_sqrt hle
  have hconv_split : conv cert.v h = fun y => conv cert.v hperp y + c * conv cert.v e₂ y := by
    ext y; unfold conv
    have h1 := integrable_fun_mul cert.v_l2 (hasFiniteL2_comp_sub_left hperp_l2 y)
    have h2 := integrable_fun_mul cert.v_l2 (hasFiniteL2_comp_sub_left he2_l2 y)
    rw [← integral_const_mul, ← integral_add h1 (integrable_fun_const_mul c h2)]
    congr 1; ext x; simp only [hperp]; ring
  rw [hconv_split]
  have htri := l2Norm_add_le (hasFiniteL2_conv cert.v_density.2.2.1 hperp_l2)
    (hasFiniteL2_fun_const_mul c (hasFiniteL2_conv cert.v_density.2.2.1 he2_l2))
  have hspec := lemma10_spectral cert hperp_l2 hperp_supp hperp_even hperp_mean hperp_orth_v
  have hve2 : l2Norm (conv cert.v e₂) ≤ 1 := by
    have h1 := l2Sq_conv_le cert.v_density.2.2.1 he2_l2
    have habs : ∫ y, |cert.v y| = 1 := by
      have : (fun y => |cert.v y|) = cert.v := by ext y; exact abs_of_nonneg (cert.v_density.2.1 y)
      rw [this, cert.v_density.2.2.2]
    rw [habs, he2_sq] at h1
    rw [l2Norm]
    calc Real.sqrt (l2Sq (conv cert.v e₂)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hsqrt3 : (Real.sqrt (1 - L⁻¹))⁻¹ = Real.sqrt 3 := by
    have h1 : 1 - L⁻¹ = 3⁻¹ := by unfold L; norm_num
    rw [h1, Real.sqrt_inv, inv_inv]
  have hc_abs : |c| = Real.sqrt 3 * |l2Inner cert.v h| := by
    rw [hc_val, abs_div, abs_of_pos (Real.sqrt_pos.mpr h1L), div_eq_inv_mul, hsqrt3]
  rw [l2Norm_smul] at htri
  calc l2Norm (fun y => conv cert.v hperp y + c * conv cert.v e₂ y)
      ≤ l2Norm (conv cert.v hperp) + |c| * l2Norm (conv cert.v e₂) := htri
    _ ≤ (1 / 10) * l2Norm hperp + |c| * 1 :=
        add_le_add hspec (mul_le_mul_of_nonneg_left hve2 (abs_nonneg c))
    _ ≤ (1 / 10) * l2Norm h + Real.sqrt 3 * |l2Inner cert.v h| := by rw [mul_one, hc_abs]; linarith

/-- Shared expansion of `J(w + h)` for even `w, h ∈ L¹ ∩ L²`. -/
private lemma J_expand_even {w q : ℝ → ℝ}
    (hw1 : Integrable w volume) (hw2 : HasFiniteL2 w) (hwe : IsEvenFn w)
    (hq1 : Integrable q volume) (hq2 : HasFiniteL2 q) (hqe : IsEvenFn q) :
    let h := fun x => q x - w x
    J q = J w + 4 * l2Inner (tripleConv w) h +
      6 * l2Sq (conv w h) + 4 * l2Inner (conv w h) (conv h h) + l2Sq (conv h h) := by
  intro h
  have hh1 : Integrable h volume := integrable_fun_sub hq1 hw1
  have hh2 : HasFiniteL2 h := hasFiniteL2_fun_sub hq2 hw2
  have hhe : IsEvenFn h := fun x => by simp [h, hqe x, hwe x]
  have hq_conv : conv q q = fun x => conv w w x + 2 * conv w h x + conv h h x := by
    ext x
    have hw_sub := hasFiniteL2_comp_sub_left hw2 x
    have hh_sub := hasFiniteL2_comp_sub_left hh2 x
    have hww := integrable_fun_mul hw2 hw_sub
    have hwh := integrable_fun_mul hw2 hh_sub
    have hhw := integrable_fun_mul hh2 hw_sub
    have hhh := integrable_fun_mul hh2 hh_sub
    have hcomm : ∫ y, h y * w (x - y) = ∫ y, w y * h (x - y) := congrFun (conv_comm h w) x
    unfold conv
    have heq : (fun y => q y * q (x - y)) =
        fun y => w y * w (x - y) + w y * h (x - y) + h y * w (x - y) + h y * h (x - y) := by
      ext y; simp only [h]; ring
    rw [heq, integral_add (integrable_fun_add (integrable_fun_add hww hwh) hhw) hhh,
        integral_add (integrable_fun_add hww hwh) hhw, integral_add hww hwh, hcomm]
    ring
  have hww_l2 := hasFiniteL2_conv hw1 hw2
  have hwh_l2 := hasFiniteL2_conv hw1 hh2
  have hhh_l2 := hasFiniteL2_conv hh1 hh2
  have hww_int := integrable_conv_of_integrable hw1 hw1
  unfold J
  rw [hq_conv, l2Sq_add (hasFiniteL2_fun_add hww_l2 (hasFiniteL2_fun_const_mul 2 hwh_l2)) hhh_l2,
      l2Sq_add hww_l2 (hasFiniteL2_fun_const_mul 2 hwh_l2)]
  have h1 : l2Inner (conv w w) (fun x => 2 * conv w h x) = 2 * l2Inner (tripleConv w) h := by
    have : l2Inner (conv w w) (fun x => 2 * conv w h x) = 2 * l2Inner (conv w w) (conv w h) := by
      unfold l2Inner; rw [← integral_const_mul]; congr 1; ext x; ring
    rw [this, ← l2Inner_conv_right_even hww_int hw1 hh1 hww_l2 hw2 hh2 hwe]; rfl
  have h2 : l2Sq (fun x => 2 * conv w h x) = 4 * l2Sq (conv w h) := by
    unfold l2Sq
    have : (fun x => (2 * conv w h x) ^ 2) = fun x => 4 * (conv w h x) ^ 2 := by ext x; ring
    rw [this, integral_const_mul]
  have h3 : l2Inner (fun x => conv w w x + 2 * conv w h x) (conv h h) =
      l2Sq (conv w h) + 2 * l2Inner (conv w h) (conv h h) := by
    unfold l2Inner
    have : (fun x => (conv w w x + 2 * conv w h x) * conv h h x) =
        fun x => conv w w x * conv h h x + 2 * (conv w h x * conv h h x) := by ext x; ring
    rw [this, integral_add (integrable_fun_mul hww_l2 hhh_l2)
          (integrable_fun_const_mul 2 (integrable_fun_mul hwh_l2 hhh_l2)), integral_const_mul]
    change l2Inner (conv w w) (conv h h) + 2 * l2Inner (conv w h) (conv h h) = _
    rw [l2Inner_conv_self_even hw1 hw2 hwe hh1 hh2 hhe]
    rfl
  rw [h1, h2, h3]; ring

/-- Part 1 of Lemma 11: `‖v * h‖ ≤ (0.1 + 0.867 a) a`. -/
lemma lemma11_vh_bound (cert : TrialCertificate) {q : ℝ → ℝ}
    (hq_dens : IsDensity q) (hq_l2 : HasFiniteL2 q) (hq_sq : l2Sq q = 1)
    (hq_even : IsEvenFn q) (hq_supp : ∀ x, x ∉ I → q x = 0) :
    let h := fun x => q x - cert.v x
    let a := l2Norm h
    l2Norm (conv cert.v h) ≤ (1 / 10 + (867 / 1000) * a) * a := by
  intro h a
  have hh_l2 : HasFiniteL2 h := hasFiniteL2_fun_sub hq_l2 cert.v_l2
  have hh_supp : ∀ x, x ∉ I → h x = 0 := fun x hx => by simp [h, hq_supp x hx, v_supp_I cert x hx]
  have hh_even : IsEvenFn h := fun x => by simp [h, hq_even x, cert.v_symmDecr.1 x]
  have hh_mean : ∫ x, h x = 0 := by
    rw [integral_sub hq_dens.2.2.1 cert.v_density.2.2.1, hq_dens.2.2.2, cert.v_density.2.2.2, sub_self]
  have hinner_vh : l2Inner cert.v h = -(a ^ 2) / 2 := by
    have hsq := l2Sq_sub hq_l2 cert.v_l2
    have ha2 : l2Sq h = a ^ 2 := (l2Norm_sq h).symm
    rw [ha2, hq_sq, cert.v_l2Sq] at hsq
    have hvh : l2Inner cert.v h = l2Inner q cert.v - l2Sq cert.v := by
      unfold l2Inner l2Sq
      have : (fun x => cert.v x * (q x - cert.v x)) = fun x => q x * cert.v x - cert.v x ^ 2 := by ext x; ring
      rw [this, integral_sub (integrable_fun_mul hq_l2 cert.v_l2) cert.v_l2.integrable_sq]
    rw [hvh, cert.v_l2Sq]; linarith
  have hbd := conv_v_bound_of_mean_zero cert hh_l2 hh_supp hh_even hh_mean
  rw [hinner_vh, abs_div, abs_neg, abs_of_nonneg (sq_nonneg a), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbd
  have hsqrt3_half : Real.sqrt 3 / 2 ≤ 867 / 1000 := by
    have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ (867 / 1000 : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  nlinarith [sq_nonneg a]

/-- **Lemma 11 (`lem:quad`, `‖u * h‖` bound for `w = u`)**:
`‖u * h‖ ≤ (0.1 + 0.867 a + 3 δ) a`. -/
lemma lemma11_uh_bound (cert : TrialCertificate) {u q : ℝ → ℝ}
    (hu_dens : IsDensity u) (hu_l2 : HasFiniteL2 u) (hu_sq : l2Sq u = 1)
    (hu_even : IsEvenFn u) (hu_supp : ∀ x, x ∉ I → u x = 0)
    (hq_dens : IsDensity q) (hq_l2 : HasFiniteL2 q) (hq_sq : l2Sq q = 1)
    (hq_even : IsEvenFn q) (hq_supp : ∀ x, x ∉ I → q x = 0) :
    let h := fun x => q x - u x
    let a := l2Norm h
    let δ := l2Norm (fun x => u x - cert.v x)
    l2Norm (conv u h) ≤ (1 / 10 + (867 / 1000) * a + 3 * δ) * a := by
  intro h a δ
  have hh_l2 : HasFiniteL2 h := hasFiniteL2_fun_sub hq_l2 hu_l2
  have hh_supp : ∀ x, x ∉ I → h x = 0 := fun x hx => by simp [h, hq_supp x hx, hu_supp x hx]
  have hh_even : IsEvenFn h := fun x => by simp [h, hq_even x, hu_even x]
  have hh_mean : ∫ x, h x = 0 := by
    rw [integral_sub hq_dens.2.2.1 hu_dens.2.2.1, hq_dens.2.2.2, hu_dens.2.2.2, sub_self]
  have hinner_uh : l2Inner u h = -(a ^ 2) / 2 := by
    have hsq := l2Sq_sub hq_l2 hu_l2
    have ha2 : l2Sq h = a ^ 2 := (l2Norm_sq h).symm
    rw [ha2, hq_sq, hu_sq] at hsq
    have huh : l2Inner u h = l2Inner q u - l2Sq u := by
      unfold l2Inner l2Sq
      have : (fun x => u x * (q x - u x)) = fun x => q x * u x - u x ^ 2 := by ext x; ring
      rw [this, integral_sub (integrable_fun_mul hq_l2 hu_l2) hu_l2.integrable_sq]
    rw [huh, hu_sq]; linarith
  have huv_l2 : HasFiniteL2 (fun x => u x - cert.v x) := hasFiniteL2_fun_sub hu_l2 cert.v_l2
  have hinner_vh_abs : |l2Inner cert.v h| ≤ a ^ 2 / 2 + δ * a := by
    have hsplit : l2Inner cert.v h = l2Inner u h - l2Inner (fun x => u x - cert.v x) h := by
      unfold l2Inner
      have : (fun x => cert.v x * h x) = fun x => u x * h x - (u x - cert.v x) * h x := by ext x; ring
      rw [this, integral_sub (integrable_fun_mul hu_l2 hh_l2) (integrable_fun_mul huv_l2 hh_l2)]
    rw [hsplit, hinner_uh]
    have hcs := l2Inner_le_mul_l2Norm huv_l2 hh_l2
    calc |-(a ^ 2) / 2 - l2Inner (fun x => u x - cert.v x) h|
        ≤ |-(a ^ 2) / 2| + |l2Inner (fun x => u x - cert.v x) h| := abs_sub _ _
      _ ≤ a ^ 2 / 2 + δ * a := by
          rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg a), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
  have hvh_bd := (conv_v_bound_of_mean_zero cert hh_l2 hh_supp hh_even hh_mean).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hinner_vh_abs (Real.sqrt_nonneg 3)))
  have huv_supp : ∀ x, x ∉ I → u x - cert.v x = 0 := fun x hx => by
    simp [hu_supp x hx, v_supp_I cert x hx]
  have ⟨huv_l1, huv_l1_bd⟩ := l1_le_sqrt_L_mul_l2Norm huv_l2 huv_supp
  have huv_conv_bd : l2Norm (conv (fun x => u x - cert.v x) h) ≤ Real.sqrt L * δ * a := by
    have h1 := l2Sq_conv_le huv_l1 hh_l2
    have h2 : l2Norm (conv (fun x => u x - cert.v x) h) ≤ (∫ x, |u x - cert.v x|) * a := by
      rw [l2Norm]
      calc Real.sqrt (l2Sq (conv (fun x => u x - cert.v x) h))
          ≤ Real.sqrt ((∫ x, |u x - cert.v x|) ^ 2 * l2Sq h) := Real.sqrt_le_sqrt h1
        _ = (∫ x, |u x - cert.v x|) * a := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (integral_nonneg fun _ => abs_nonneg _)]; rfl
    exact h2.trans (mul_le_mul_of_nonneg_right huv_l1_bd (l2Norm_nonneg h))
  have hsplit : conv u h = fun y => conv cert.v h y + conv (fun x => u x - cert.v x) h y := by
    ext y; unfold conv
    have hh_sub := hasFiniteL2_comp_sub_left hh_l2 y
    rw [← integral_add (integrable_fun_mul cert.v_l2 hh_sub) (integrable_fun_mul huv_l2 hh_sub)]
    congr 1; ext x; ring
  rw [hsplit]
  have htri := l2Norm_add_le (hasFiniteL2_conv cert.v_density.2.2.1 hh_l2) (hasFiniteL2_conv huv_l1 hh_l2)
  have hsqrt3_half : Real.sqrt 3 / 2 ≤ 867 / 1000 := by
    have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ (867 / 1000 : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hsqrt_sum : Real.sqrt 3 + Real.sqrt L ≤ 3 := by
    have h3 : Real.sqrt 3 ≤ 1733 / 1000 := by
      have hsq : Real.sqrt 3 ^ 2 ≤ (1733 / 1000 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    have hL : Real.sqrt L ≤ 1225 / 1000 := by
      have hsq : Real.sqrt L ^ 2 ≤ (1225 / 1000 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by unfold L; norm_num)]; unfold L; norm_num
      nlinarith [Real.sqrt_nonneg L]
    linarith
  have ha_nn : 0 ≤ a := l2Norm_nonneg h
  have hδ_nn : 0 ≤ δ := l2Norm_nonneg _
  have hvh_bd' : l2Norm (conv cert.v h) ≤ (1 / 10) * a + Real.sqrt 3 * (a ^ 2 / 2 + δ * a) := hvh_bd
  have htri' : l2Norm (fun y => conv cert.v h y + conv (fun x => u x - cert.v x) h y) ≤
      l2Norm (conv cert.v h) + l2Norm (conv (fun x => u x - cert.v x) h) := htri
  calc l2Norm (fun y => conv cert.v h y + conv (fun x => u x - cert.v x) h y)
      ≤ l2Norm (conv cert.v h) + l2Norm (conv (fun x => u x - cert.v x) h) := htri'
    _ ≤ ((1 / 10) * a + Real.sqrt 3 * (a ^ 2 / 2 + δ * a)) + Real.sqrt L * δ * a :=
        add_le_add hvh_bd' huv_conv_bd
    _ = (1 / 10) * a + (Real.sqrt 3 / 2) * a ^ 2 + (Real.sqrt 3 + Real.sqrt L) * (δ * a) := by ring
    _ ≤ (1 / 10) * a + (867 / 1000) * a ^ 2 + 3 * (δ * a) := by
        nlinarith [mul_nonneg hδ_nn ha_nn, sq_nonneg a]
    _ = (1 / 10 + (867 / 1000) * a + 3 * δ) * a := by ring

/-- **Lemma 11 (`lem:quad`, Quadratic bound for `w = v`)**:
`J(q) ≤ J(v) + 4 ε √L a - 0.42 a²`. -/
theorem lemma11_quad_v (cert : TrialCertificate) {q : ℝ → ℝ}
    (hq_dens : IsDensity q) (hq_l2 : HasFiniteL2 q) (hq_sq : l2Sq q = 1)
    (hq_even : IsEvenFn q) (hq_supp : ∀ x, x ∉ I → q x = 0)
    (ha_le : l2Norm (fun x => q x - cert.v x) ≤ 95 / 1000)
    (hTv_symmDecr : IsSymmDecr (tripleConv cert.v)) :
    let a := l2Norm (fun x => q x - cert.v x)
    J q ≤ J cert.v + 4 * eps_cert * Real.sqrt L * a - (42 / 100) * a ^ 2 := by
  intro a
  set h : ℝ → ℝ := fun x => q x - cert.v x
  have hh_l2 : HasFiniteL2 h := hasFiniteL2_fun_sub hq_l2 cert.v_l2
  have hh_supp : ∀ x, x ∉ I → h x = 0 := fun x hx => by simp [h, hq_supp x hx, v_supp_I cert x hx]
  have ⟨hh_l1, hh_l1_bd⟩ := l1_le_sqrt_L_mul_l2Norm hh_l2 hh_supp
  have ha_nn : 0 ≤ a := l2Norm_nonneg h
  have hvh_bd : l2Norm (conv cert.v h) ≤ (183 / 1000) * a := by
    have h1 := lemma11_vh_bound cert hq_dens hq_l2 hq_sq hq_even hq_supp
    dsimp only at h1; nlinarith
  have hhh_bd : l2Norm (conv h h) ≤ (117 / 1000) * a := by
    have h1 := l2Sq_conv_le hh_l1 hh_l2
    have h2 : l2Norm (conv h h) ≤ (∫ x, |h x|) * a := by
      rw [l2Norm]
      calc Real.sqrt (l2Sq (conv h h))
          ≤ Real.sqrt ((∫ x, |h x|) ^ 2 * l2Sq h) := Real.sqrt_le_sqrt h1
        _ = (∫ x, |h x|) * a := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (integral_nonneg fun _ => abs_nonneg _)]; rfl
    have h3 : l2Norm (conv h h) ≤ Real.sqrt L * a ^ 2 := by
      calc l2Norm (conv h h) ≤ (∫ x, |h x|) * a := h2
        _ ≤ (Real.sqrt L * a) * a := mul_le_mul_of_nonneg_right hh_l1_bd ha_nn
        _ = Real.sqrt L * a ^ 2 := by ring
    have hsqrtL : Real.sqrt L * (95 / 1000 : ℝ) ≤ 117 / 1000 := by
      have hsq : (Real.sqrt L * (95 / 1000 : ℝ)) ^ 2 ≤ (117 / 1000 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by unfold L; norm_num)]; unfold L; norm_num
      nlinarith [Real.sqrt_nonneg L]
    nlinarith
  have hexp_J := J_expand_even cert.v_density.2.2.1 cert.v_l2 cert.v_symmDecr.1
    hq_dens.2.2.1 hq_l2 hq_even
  dsimp only at hexp_J
  have hlin : 4 * l2Inner (tripleConv cert.v) h ≤ -J cert.v * a ^ 2 + 4 * eps_cert * Real.sqrt L * a := by
    have hpt : ∀ x, tripleConv cert.v x * h x ≤
        (1 / 2) * J cert.v * (1 + cert.v x) * h x + eps_cert * |h x| := by
      intro x
      by_cases hx : |x| ≤ cert.r
      · have hres := cert.Tv_resid x hx
        have h1 : |tripleConv cert.v x - (1 / 2) * J cert.v * (1 + cert.v x)| * |h x| ≤ eps_cert * |h x| :=
          mul_le_mul_of_nonneg_right hres (abs_nonneg _)
        rw [← abs_mul] at h1
        linarith [(le_abs_self _).trans h1]
      · push Not at hx
        have hv0 : cert.v x = 0 := cert.v_supp x hx
        have hh_nn : 0 ≤ h x := by simp only [h, hv0, sub_zero]; exact hq_dens.2.1 x
        have hTv_le : tripleConv cert.v x ≤ tripleConv cert.v cert.r := by
          have hr_nn : 0 ≤ cert.r := by linarith [cert.r_gt]
          have heq : tripleConv cert.v x = tripleConv cert.v |x| := by
            rcases le_total 0 x with h0 | h0
            · rw [abs_of_nonneg h0]
            · rw [abs_of_nonpos h0, hTv_symmDecr.1 x]
          rw [heq]; exact hTv_symmDecr.2 hr_nn (abs_nonneg x) hx.le
        have hTv_r : tripleConv cert.v cert.r ≤ (1 / 2) * J cert.v + eps_cert := by
          have hres := cert.Tv_resid cert.r (by rw [abs_of_pos (by linarith [cert.r_gt])])
          have hvr : cert.v cert.r = 0 := by
            have htend : Filter.Tendsto (fun n : ℕ => cert.v (cert.r + 1 / (n + 1 : ℝ)))
                Filter.atTop (nhds (cert.v cert.r)) := by
              apply cert.v_cont.continuousAt.tendsto.comp
              have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) Filter.atTop (nhds 0) :=
                tendsto_one_div_add_atTop_nhds_zero_nat
              simpa using tendsto_const_nhds.add h0
            have hzero : (fun n : ℕ => cert.v (cert.r + 1 / (n + 1 : ℝ))) = fun _ => 0 := by
              ext n; apply cert.v_supp
              have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
              rw [abs_of_pos (by linarith [cert.r_gt])]; linarith
            rw [hzero] at htend
            exact tendsto_nhds_unique htend tendsto_const_nhds
          rw [hvr, add_zero, mul_one] at hres
          linarith [(le_abs_self _).trans hres]
        rw [hv0, add_zero, mul_one, abs_of_nonneg hh_nn]; nlinarith
    have hTv_l2 : HasFiniteL2 (tripleConv cert.v) :=
      hasFiniteL2_conv (integrable_conv_of_integrable cert.v_density.2.2.1 cert.v_density.2.2.1) cert.v_l2
    have h1_int : Integrable (fun x => (1 / 2) * J cert.v * (1 + cert.v x) * h x) volume := by
      have : (fun x => (1 / 2) * J cert.v * (1 + cert.v x) * h x) =
          fun x => ((1 / 2) * J cert.v) * h x + ((1 / 2) * J cert.v) * (cert.v x * h x) := by ext x; ring
      rw [this]
      exact integrable_fun_add (integrable_fun_const_mul _ hh_l1)
        (integrable_fun_const_mul _ (integrable_fun_mul cert.v_l2 hh_l2))
    have habs_int : Integrable (fun x => eps_cert * |h x|) volume :=
      integrable_fun_const_mul _ (by simpa only [Real.norm_eq_abs] using hh_l1.norm)
    have hint := integral_mono (integrable_fun_mul hTv_l2 hh_l2) (integrable_fun_add h1_int habs_int) hpt
    have hmean : ∫ x, h x = 0 := by
      rw [integral_sub hq_dens.2.2.1 cert.v_density.2.2.1, hq_dens.2.2.2, cert.v_density.2.2.2, sub_self]
    have hinner_vh : l2Inner cert.v h = -(a ^ 2) / 2 := by
      have hsq := l2Sq_sub hq_l2 cert.v_l2
      have ha2 : l2Sq h = a ^ 2 := (l2Norm_sq h).symm
      rw [ha2, hq_sq, cert.v_l2Sq] at hsq
      have hvh : l2Inner cert.v h = l2Inner q cert.v - l2Sq cert.v := by
        unfold l2Inner l2Sq
        have : (fun x => cert.v x * (q x - cert.v x)) = fun x => q x * cert.v x - cert.v x ^ 2 := by ext x; ring
        rw [this, integral_sub (integrable_fun_mul hq_l2 cert.v_l2) cert.v_l2.integrable_sq]
      rw [hvh, cert.v_l2Sq]; linarith
    have hRHS_val : ∫ x, ((1 / 2) * J cert.v * (1 + cert.v x) * h x + eps_cert * |h x|) =
        -(1 / 4) * J cert.v * a ^ 2 + eps_cert * ∫ x, |h x| := by
      rw [integral_add h1_int habs_int]
      have hsplit : (fun x => (1 / 2) * J cert.v * (1 + cert.v x) * h x) =
          fun x => ((1 / 2) * J cert.v) * h x + ((1 / 2) * J cert.v) * (cert.v x * h x) := by ext x; ring
      rw [hsplit, integral_add (integrable_fun_const_mul _ hh_l1)
            (integrable_fun_const_mul _ (integrable_fun_mul cert.v_l2 hh_l2)),
          integral_const_mul, integral_const_mul, integral_const_mul, hmean]
      change (1 / 2) * J cert.v * 0 + (1 / 2) * J cert.v * l2Inner cert.v h + eps_cert * ∫ x, |h x| = _
      rw [hinner_vh]; ring
    rw [hRHS_val] at hint
    change l2Inner (tripleConv cert.v) h ≤ _ at hint
    have heps_nn : 0 ≤ eps_cert := by unfold eps_cert; positivity
    nlinarith [mul_le_mul_of_nonneg_left hh_l1_bd heps_nn]
  have hvh_l2 := hasFiniteL2_conv cert.v_density.2.2.1 hh_l2
  have hhh_l2 := hasFiniteL2_conv hh_l1 hh_l2
  have hcross_bd : l2Inner (conv cert.v h) (conv h h) ≤ (183 / 1000) * (117 / 1000) * a ^ 2 := by
    calc l2Inner (conv cert.v h) (conv h h)
        ≤ l2Norm (conv cert.v h) * l2Norm (conv h h) :=
          (le_abs_self _).trans (l2Inner_le_mul_l2Norm hvh_l2 hhh_l2)
      _ ≤ ((183 / 1000) * a) * ((117 / 1000) * a) :=
          mul_le_mul hvh_bd hhh_bd (l2Norm_nonneg _) (by positivity)
      _ = (183 / 1000) * (117 / 1000) * a ^ 2 := by ring
  have hvh_sq : l2Sq (conv cert.v h) ≤ ((183 / 1000) * a) ^ 2 := by
    rw [← l2Norm_sq]; exact sq_le_sq' (by linarith [l2Norm_nonneg (conv cert.v h)]) hvh_bd
  have hhh_sq : l2Sq (conv h h) ≤ ((117 / 1000) * a) ^ 2 := by
    rw [← l2Norm_sq]; exact sq_le_sq' (by linarith [l2Norm_nonneg (conv h h)]) hhh_bd
  have hJv := cert.Jv_gt
  nlinarith [sq_nonneg a]

/-- **Lemma 11 (`lem:quad`, Quadratic bound for `w = u`)**:
`J(q) ≤ j - 0.42 a²`. -/
theorem lemma11_quad_u (cert : TrialCertificate) {u q : ℝ → ℝ}
    (hu_dens : IsDensity u) (hu_l2 : HasFiniteL2 u) (hu_sq : l2Sq u = 1)
    (hu_even : IsEvenFn u) (hu_supp : ∀ x, x ∉ I → u x = 0)
    (hu_J : J u = jConst) (hj_ge : J cert.v ≤ jConst)
    (hδ : l2Norm (fun x => u x - cert.v x) ≤ (10 : ℝ) ^ (-40 : ℤ))
    (hu_EL_le : ∀ x, tripleConv u x ≤ (jConst / 2) * (1 + u x))
    (hu_EL_eq : ∀ x, 0 < u x → tripleConv u x = (jConst / 2) * (1 + u x))
    (hq_dens : IsDensity q) (hq_l2 : HasFiniteL2 q) (hq_sq : l2Sq q = 1)
    (hq_even : IsEvenFn q) (hq_supp : ∀ x, x ∉ I → q x = 0)
    (ha_le : l2Norm (fun x => q x - u x) ≤ 95 / 1000) :
    J q ≤ jConst - (42 / 100) * l2Norm (fun x => q x - u x) ^ 2 := by
  set h : ℝ → ℝ := fun x => q x - u x
  set a := l2Norm h
  have hh_l2 : HasFiniteL2 h := hasFiniteL2_fun_sub hq_l2 hu_l2
  have hh_supp : ∀ x, x ∉ I → h x = 0 := fun x hx => by simp [h, hq_supp x hx, hu_supp x hx]
  have ⟨hh_l1, hh_l1_bd⟩ := l1_le_sqrt_L_mul_l2Norm hh_l2 hh_supp
  have ha_nn : 0 ≤ a := l2Norm_nonneg h
  have huh_bd : l2Norm (conv u h) ≤ (183 / 1000) * a := by
    have h1 := lemma11_uh_bound cert hu_dens hu_l2 hu_sq hu_even hu_supp hq_dens hq_l2 hq_sq hq_even hq_supp
    dsimp only at h1
    have hδ' : l2Norm (fun x => u x - cert.v x) ≤ 1 / 10000 := hδ.trans (by norm_num)
    nlinarith
  have hhh_bd : l2Norm (conv h h) ≤ (117 / 1000) * a := by
    have h1 := l2Sq_conv_le hh_l1 hh_l2
    have h2 : l2Norm (conv h h) ≤ (∫ x, |h x|) * a := by
      rw [l2Norm]
      calc Real.sqrt (l2Sq (conv h h))
          ≤ Real.sqrt ((∫ x, |h x|) ^ 2 * l2Sq h) := Real.sqrt_le_sqrt h1
        _ = (∫ x, |h x|) * a := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (integral_nonneg fun _ => abs_nonneg _)]; rfl
    have h3 : l2Norm (conv h h) ≤ Real.sqrt L * a ^ 2 := by
      calc l2Norm (conv h h) ≤ (∫ x, |h x|) * a := h2
        _ ≤ (Real.sqrt L * a) * a := mul_le_mul_of_nonneg_right hh_l1_bd ha_nn
        _ = Real.sqrt L * a ^ 2 := by ring
    have hsqrtL : Real.sqrt L * (95 / 1000 : ℝ) ≤ 117 / 1000 := by
      have hsq : (Real.sqrt L * (95 / 1000 : ℝ)) ^ 2 ≤ (117 / 1000 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by unfold L; norm_num)]; unfold L; norm_num
      nlinarith [Real.sqrt_nonneg L]
    nlinarith
  have hexp_J := J_expand_even hu_dens.2.2.1 hu_l2 hu_even hq_dens.2.2.1 hq_l2 hq_even
  dsimp only at hexp_J
  have hlin : 4 * l2Inner (tripleConv u) h ≤ -jConst * a ^ 2 := by
    have hpt : ∀ x, tripleConv u x * h x ≤ (jConst / 2) * (1 + u x) * h x := by
      intro x
      by_cases hux : 0 < u x
      · rw [hu_EL_eq x hux]
      · have hu0 : u x = 0 := le_antisymm (not_lt.mp hux) (hu_dens.2.1 x)
        have hh_nn : 0 ≤ h x := by simp only [h, hu0, sub_zero]; exact hq_dens.2.1 x
        exact mul_le_mul_of_nonneg_right (hu_EL_le x) hh_nn
    have hTu_l2 : HasFiniteL2 (tripleConv u) :=
      hasFiniteL2_conv (integrable_conv_of_integrable hu_dens.2.2.1 hu_dens.2.2.1) hu_l2
    have hRHS_int : Integrable (fun x => (jConst / 2) * (1 + u x) * h x) volume := by
      have : (fun x => (jConst / 2) * (1 + u x) * h x) =
          fun x => (jConst / 2) * h x + (jConst / 2) * (u x * h x) := by ext x; ring
      rw [this]
      exact integrable_fun_add (integrable_fun_const_mul _ hh_l1)
        (integrable_fun_const_mul _ (integrable_fun_mul hu_l2 hh_l2))
    have hint := integral_mono (integrable_fun_mul hTu_l2 hh_l2) hRHS_int hpt
    have hmean : ∫ x, h x = 0 := by
      rw [integral_sub hq_dens.2.2.1 hu_dens.2.2.1, hq_dens.2.2.2, hu_dens.2.2.2, sub_self]
    have hinner_uh : l2Inner u h = -(a ^ 2) / 2 := by
      have hsq := l2Sq_sub hq_l2 hu_l2
      have ha2 : l2Sq h = a ^ 2 := (l2Norm_sq h).symm
      rw [ha2, hq_sq, hu_sq] at hsq
      have huh : l2Inner u h = l2Inner q u - l2Sq u := by
        unfold l2Inner l2Sq
        have : (fun x => u x * (q x - u x)) = fun x => q x * u x - u x ^ 2 := by ext x; ring
        rw [this, integral_sub (integrable_fun_mul hq_l2 hu_l2) hu_l2.integrable_sq]
      rw [huh, hu_sq]; linarith
    have hRHS_val : ∫ x, (jConst / 2) * (1 + u x) * h x = -(jConst / 4) * a ^ 2 := by
      have hsplit : (fun x => (jConst / 2) * (1 + u x) * h x) =
          fun x => (jConst / 2) * h x + (jConst / 2) * (u x * h x) := by ext x; ring
      rw [hsplit, integral_add (integrable_fun_const_mul _ hh_l1)
            (integrable_fun_const_mul _ (integrable_fun_mul hu_l2 hh_l2)),
          integral_const_mul, integral_const_mul, hmean]
      change (jConst / 2) * 0 + (jConst / 2) * l2Inner u h = _
      rw [hinner_uh]; ring
    rw [hRHS_val] at hint
    change l2Inner (tripleConv u) h ≤ _ at hint
    linarith
  have huh_l2 := hasFiniteL2_conv hu_dens.2.2.1 hh_l2
  have hhh_l2 := hasFiniteL2_conv hh_l1 hh_l2
  have hcross : l2Inner (conv u h) (conv h h) ≤ (183 / 1000) * (117 / 1000) * a ^ 2 := by
    calc l2Inner (conv u h) (conv h h)
        ≤ l2Norm (conv u h) * l2Norm (conv h h) :=
          (le_abs_self _).trans (l2Inner_le_mul_l2Norm huh_l2 hhh_l2)
      _ ≤ ((183 / 1000) * a) * ((117 / 1000) * a) :=
          mul_le_mul huh_bd hhh_bd (l2Norm_nonneg _) (by positivity)
      _ = (183 / 1000) * (117 / 1000) * a ^ 2 := by ring
  have huh_sq : l2Sq (conv u h) ≤ ((183 / 1000) * a) ^ 2 := by
    rw [← l2Norm_sq]; exact sq_le_sq' (by linarith [l2Norm_nonneg (conv u h)]) huh_bd
  have hhh_sq : l2Sq (conv h h) ≤ ((117 / 1000) * a) ^ 2 := by
    rw [← l2Norm_sq]; exact sq_le_sq' (by linarith [l2Norm_nonneg (conv h h)]) hhh_bd
  have hJv := cert.Jv_gt
  rw [hu_J] at hexp_J
  nlinarith [sq_nonneg a]

/-! ### Proposition 1: The i.i.d. maximizer -/

private lemma zpow10_pos (n : ℤ) : (0 : ℝ) < (10 : ℝ) ^ n :=
  zpow_pos (by norm_num) n

private lemma pow10_eq_mul (a b c : ℕ) (h : a = b + c) :
    (10 : ℝ) ^ a = (10 : ℝ) ^ b * (10 : ℝ) ^ c := by
  rw [h, pow_add]

set_option maxRecDepth 2000 in
private lemma eps_cert_sq_ub :
    4 * L * eps_cert ^ 2 / (42 / 100) < (19 / 10) * (10 : ℝ) ^ (-93 : ℤ) := by
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (-93 : ℤ) := zpow10_pos (-93)
  have heps_sq : eps_cert ^ 2 = (13225 / 100000 : ℝ) * (10 : ℝ) ^ (-93 : ℤ) := by
    unfold eps_cert
    rw [div_pow, show (-93 : ℤ) = -((93 : ℕ) : ℤ) from by omega, zpow_neg, zpow_natCast,
        div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    have hpow : ((10 : ℝ) ^ (49 : ℕ)) ^ 2 = (10 : ℝ) ^ (5 : ℕ) * (10 : ℝ) ^ (93 : ℕ) := by
      rw [← pow_mul]; exact pow10_eq_mul (49 * 2) 5 93 (by norm_num)
    have h115 : (115 : ℝ) ^ 2 = 13225 := by norm_num
    have h105 : (10 : ℝ) ^ (5 : ℕ) = 100000 := by norm_num
    rw [hpow, mul_inv, h115, h105]
  rw [heps_sq]
  have hcoef : 4 * L * (13225 / 100000 : ℝ) / (42 / 100) < 19 / 10 := by unfold L; norm_num
  set p93 : ℝ := (10 : ℝ) ^ (-93 : ℤ)
  calc 4 * L * ((13225 / 100000 : ℝ) * p93) / (42 / 100)
      = (4 * L * (13225 / 100000 : ℝ) / (42 / 100)) * p93 := by ring
    _ < (19 / 10) * p93 := mul_lt_mul_of_pos_right hcoef hpos

set_option maxRecDepth 2000 in
/-- **Proposition 1 (`prop:iid`, precision of the i.i.d. maximizer)**:
`‖u - v‖ < 1.4 × 10⁻⁴⁶` and `J(v) ≤ j ≤ J(v) + 4 L ε² / 0.42 < J(v) + 1.9 × 10⁻⁹³`. -/
theorem prop1_iid_bounds (cert : TrialCertificate) {u : ℝ → ℝ}
    (hu_dens : IsDensity u) (hu_l2 : HasFiniteL2 u) (hu_sq : l2Sq u = 1)
    (hu_even : IsEvenFn u) (hu_supp : ∀ x, x ∉ I → u x = 0)
    (hu_J : J u = jConst) (hj_ge : J cert.v ≤ jConst)
    (hu_loc : l2Norm (fun x => u x - cert.v x) < 9 / 100)
    (hTv_symmDecr : IsSymmDecr (tripleConv cert.v)) :
    l2Norm (fun x => u x - cert.v x) < (14 / 10) * (10 : ℝ) ^ (-46 : ℤ) ∧
    J cert.v ≤ jConst ∧
    jConst ≤ J cert.v + 4 * L * eps_cert ^ 2 / (42 / 100) ∧
    J cert.v + 4 * L * eps_cert ^ 2 / (42 / 100) < J cert.v + (19 / 10) * (10 : ℝ) ^ (-93 : ℤ) := by
  set a := l2Norm (fun x => u x - cert.v x)
  have ha_nn : 0 ≤ a := l2Norm_nonneg _
  have hq := lemma11_quad_v cert hu_dens hu_l2 hu_sq hu_even hu_supp (by linarith) hTv_symmDecr
  dsimp only at hq
  rw [hu_J] at hq
  have ha_le : a ≤ 4 * eps_cert * Real.sqrt L / (42 / 100) := by
    by_cases ha0 : a = 0
    · rw [ha0]; unfold eps_cert; positivity
    have hapos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have h1 : (42 / 100) * a ^ 2 ≤ 4 * eps_cert * Real.sqrt L * a := by linarith
    have h2 : (42 / 100) * a ≤ 4 * eps_cert * Real.sqrt L := by nlinarith
    linarith
  have hsqrtL : Real.sqrt L < 1225 / 1000 := by
    have hsq : Real.sqrt L ^ 2 < (1225 / 1000 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by unfold L; norm_num)]; unfold L; norm_num
    nlinarith [Real.sqrt_nonneg L]
  have ha_lt : a < (14 / 10) * (10 : ℝ) ^ (-46 : ℤ) := by
    have h1 : 4 * eps_cert * Real.sqrt L / (42 / 100) < (14 / 10) * (10 : ℝ) ^ (-46 : ℤ) := by
      have heps_eq : eps_cert = (115 / 1000 : ℝ) * (10 : ℝ) ^ (-46 : ℤ) := by
        unfold eps_cert
        rw [zpow_neg, show (10 : ℝ) ^ (46 : ℤ) = (10 : ℝ) ^ (46 : ℕ) from zpow_natCast 10 46,
            div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
        congr 1
        have hpow : (10 : ℝ) ^ (49 : ℕ) = (10 : ℝ) ^ (3 : ℕ) * (10 : ℝ) ^ (46 : ℕ) :=
          pow10_eq_mul 49 3 46 (by norm_num)
        rw [hpow, mul_inv]
        have h1000 : (10 : ℝ) ^ (3 : ℕ) = 1000 := by norm_num
        rw [h1000]
      rw [heps_eq]
      have hpos : (0 : ℝ) < (10 : ℝ) ^ (-46 : ℤ) := zpow10_pos (-46)
      have hcoef : 4 * (115 / 1000 : ℝ) * Real.sqrt L / (42 / 100) < 14 / 10 := by linarith
      calc 4 * ((115 / 1000 : ℝ) * (10 : ℝ) ^ (-46 : ℤ)) * Real.sqrt L / (42 / 100)
          = (4 * (115 / 1000 : ℝ) * Real.sqrt L / (42 / 100)) * (10 : ℝ) ^ (-46 : ℤ) := by ring
        _ < (14 / 10) * (10 : ℝ) ^ (-46 : ℤ) := mul_lt_mul_of_pos_right hcoef hpos
    exact ha_le.trans_lt h1
  have hj_ub : jConst ≤ J cert.v + 4 * L * eps_cert ^ 2 / (42 / 100) := by
    have hsq : 0 ≤ (42 / 100 : ℝ) * (a - 2 * eps_cert * Real.sqrt L / (42 / 100)) ^ 2 := by positivity
    have hid : 4 * eps_cert * Real.sqrt L * a - (42 / 100) * a ^ 2 =
        4 * eps_cert ^ 2 * (Real.sqrt L) ^ 2 / (42 / 100) -
        (42 / 100) * (a - 2 * eps_cert * Real.sqrt L / (42 / 100)) ^ 2 := by ring
    rw [Real.sq_sqrt (by unfold L; norm_num)] at hid
    linarith
  exact ⟨ha_lt, hj_ge, hj_ub, add_lt_add_of_le_of_lt le_rfl eps_cert_sq_ub⟩

/-- **Proposition 1 (`prop:iid`, uniqueness)**:
Any two symmetric decreasing unit-norm maximizers `u, u'` supported in `I` within `0.09` of `v`
have `‖u' - u‖ = 0`. -/
theorem prop1_iid_unique (cert : TrialCertificate) {u u' : ℝ → ℝ}
    (hu_dens : IsDensity u) (hu_l2 : HasFiniteL2 u) (hu_sq : l2Sq u = 1)
    (hu_even : IsEvenFn u) (hu_supp : ∀ x, x ∉ I → u x = 0)
    (hu_J : J u = jConst) (hj_ge : J cert.v ≤ jConst)
    (hu_loc : l2Norm (fun x => u x - cert.v x) < 9 / 100)
    (hu_EL_le : ∀ x, tripleConv u x ≤ (jConst / 2) * (1 + u x))
    (hu_EL_eq : ∀ x, 0 < u x → tripleConv u x = (jConst / 2) * (1 + u x))
    (hu'_dens : IsDensity u') (hu'_l2 : HasFiniteL2 u') (hu'_sq : l2Sq u' = 1)
    (hu'_even : IsEvenFn u') (hu'_supp : ∀ x, x ∉ I → u' x = 0)
    (hu'_J : J u' = jConst)
    (hu'_loc : l2Norm (fun x => u' x - cert.v x) < 9 / 100)
    (hTv_symmDecr : IsSymmDecr (tripleConv cert.v)) :
    l2Norm (fun x => u' x - u x) = 0 := by
  have hb := prop1_iid_bounds cert hu_dens hu_l2 hu_sq hu_even hu_supp hu_J hj_ge hu_loc hTv_symmDecr
  have hpow46 : (10 : ℝ) ^ (-46 : ℤ) ≤ (10 : ℝ) ^ (-41 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num)
  have h14_le : (14 / 10 : ℝ) * (10 : ℝ) ^ (-46 : ℤ) ≤ (10 : ℝ) ^ (-40 : ℤ) := by
    have h1 : (10 : ℝ) ^ (-41 : ℤ) = (1 / 10 : ℝ) * (10 : ℝ) ^ (-40 : ℤ) := by
      rw [show (-41 : ℤ) = -1 + -40 by norm_num, zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]
      norm_num
    have hpos : (0 : ℝ) < (10 : ℝ) ^ (-40 : ℤ) := by positivity
    nlinarith
  have hδ : l2Norm (fun x => u x - cert.v x) ≤ (10 : ℝ) ^ (-40 : ℤ) :=
    hb.1.le.trans h14_le
  have hdist : l2Norm (fun x => u' x - u x) ≤ 95 / 1000 := by
    have hsplit : (fun x => u' x - u x) = fun x => (u' x - cert.v x) - (u x - cert.v x) := by
      ext x; ring
    rw [hsplit]
    have htri := l2Norm_sub_le (hasFiniteL2_fun_sub hu'_l2 cert.v_l2) (hasFiniteL2_fun_sub hu_l2 cert.v_l2)
    have h1 : (10 : ℝ) ^ (-40 : ℤ) < 5 / 1000 := by
      have hle : (10 : ℝ) ^ (-40 : ℤ) ≤ (10 : ℝ) ^ (-3 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num)
      have h3 : (10 : ℝ) ^ (-3 : ℤ) < 5 / 1000 := by norm_num
      linarith
    linarith [hb.1]
  have hq := lemma11_quad_u cert hu_dens hu_l2 hu_sq hu_even hu_supp hu_J hj_ge hδ
    hu_EL_le hu_EL_eq hu'_dens hu'_l2 hu'_sq hu'_even hu'_supp hdist
  rw [hu'_J] at hq
  have hsq0 : l2Norm (fun x => u' x - u x) ^ 2 ≤ 0 := by linarith
  nlinarith [l2Norm_nonneg (fun x => u' x - u x)]

end

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
