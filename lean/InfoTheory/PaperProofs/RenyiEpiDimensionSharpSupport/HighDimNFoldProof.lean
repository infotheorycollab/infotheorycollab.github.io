import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.HighDimNFold

/-!
# High-Dimensional Sharpness for `n`-Fold Uniform Balls — Completion of Theorem 5(2)

Combines `HighDimNFold.nfold_ram_sason_lower` and `HighDimNFold.originOverlapVol_lower_bound`
with transverse factorization on the optimal spherical shell `‖x‖ ≈ n r₀*`
(`r₀* = (1 + (n - 1) α)^{-1/2}`) to prove `thm_sharp_highd_nfold_balls` (**Theorem 5(2)**).
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

open InfoTheory InfoTheory.Problems.RenyiEntropyPowerSharp

/-! ## Section 1: Multiple-integral representation & orthogonal invariance of `f^{*(m+1)}` -/

/-- Exact multiple-integral formula for the `(m + 1)`-fold convolution of any bounded nonnegative
integrable density `f` on `ℝ^d` (in particular `ballDensity d 1`). -/
lemma iterConv_ballDensity_eq_integral (d : ℕ) :
    ∀ (m : ℕ) (x : Fin d → ℝ),
      (iterConvDensity m (ballDensity d 1 zero_lt_one)).pdf x =
        ∫ y : Fin m → Fin d → ℝ,
          (∏ j : Fin m, (ballDensity d 1 zero_lt_one).pdf (y j)) *
          (ballDensity d 1 zero_lt_one).pdf (x - ∑ j : Fin m, y j)
  | 0, x => by
    have hvol0 : (volume : Measure (Fin 0 → Fin d → ℝ)) = Measure.dirac 0 := by
      ext s _
      by_cases h0 : (0 : Fin 0 → Fin d → ℝ) ∈ s
      · have hs_univ : s = Set.univ := Set.eq_univ_iff_forall.mpr fun z => Subsingleton.elim z 0 ▸ h0
        have h1 : (volume : Measure (Fin 0 → Fin d → ℝ)) Set.univ = 1 := by
          have hpi : (Set.univ : Set (Fin 0 → Fin d → ℝ)) = Set.univ.pi (fun _ : Fin 0 => Set.univ) := by ext z; simp
          rw [hpi]
          change (Measure.pi fun _ : Fin 0 => (volume : Measure (Fin d → ℝ))) (Set.univ.pi fun _ => Set.univ) = 1
          rw [Measure.pi_pi]; simp
        rw [hs_univ, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _), h1]; rfl
      · have hs_empty : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz => h0 (Subsingleton.elim z 0 ▸ hz)
        rw [hs_empty, measure_empty, measure_empty]
    simp [iterConvDensity, hvol0]
  | m + 1, x => by
    let f := ballDensity d 1 zero_lt_one
    change (∫ w : Fin d → ℝ, (iterConvDensity m f).pdf w * f.pdf (x - w)) = _
    have hrw : ∀ w, (iterConvDensity m f).pdf w =
        ∫ y : Fin m → Fin d → ℝ, (∏ j : Fin m, f.pdf (y j)) * f.pdf (w - ∑ j : Fin m, y j) :=
      iterConv_ballDensity_eq_integral d m
    simp_rw [hrw]
    -- Change variable `w ↦ w + ∑ j, y j` (or even simpler: swap `w` and `y` via Fubini, then shift `w = x - u`!)
    -- Notice: `(iterConvDensity (m + 1) f).pdf x = ∫ w, (iterConvDensity m f).pdf (x - w) * f.pdf w` by commutativity!
    -- Wait: direct Fubini on `(w, y)` with `u = w - ∑ j, y j` (so `w = u + ∑ j, y j` and `x - w = (x - ∑ j, y j) - u`)!
    let e : (Fin (m + 1) → Fin d → ℝ) ≃ᵐ (Fin d → ℝ) × (Fin m → Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin d → ℝ) 0
    have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => Fin d → ℝ) 0).symm
    rw [← hmp.integral_comp' (f := e.symm)]
    have he_rhs : (fun p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) =>
        (∏ j : Fin (m + 1), f.pdf (e.symm p j)) * f.pdf (x - ∑ j : Fin (m + 1), e.symm p j)) =
        fun p => (∏ j : Fin m, f.pdf (p.2 j)) * (f.pdf p.1 * f.pdf (x - (p.1 + ∑ j : Fin m, p.2 j))) := by
      funext ⟨u, y⟩
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      have h0 : e.symm (u, y) 0 = u := by simp [e, MeasurableEquiv.piFinSuccAbove]
      have hS : ∀ k : Fin m, e.symm (u, y) k.succ = y k := fun k => by simp [e, MeasurableEquiv.piFinSuccAbove]
      simp only [h0, hS]
      ring
    rw [he_rhs]
    have hf_le : ∀ z : Fin d → ℝ, f.pdf z ≤ (ballVol d)⁻¹ := fun z => by
      dsimp only [f, ballDensity]
      by_cases hz : z ∈ euclidBall d 1
      · rw [Set.indicator_of_mem hz, one_pow, one_mul]
      · rw [Set.indicator_of_notMem hz]; exact inv_nonneg.mpr (ballVol_pos d).le
    have hint_prod : Integrable (fun p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) =>
        (∏ j : Fin m, f.pdf (p.2 j)) * (f.pdf p.1 * f.pdf (x - (p.1 + ∑ j : Fin m, p.2 j))))
        (volume.prod volume) := by
      have hdom : Integrable (fun p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) =>
          (ballVol d)⁻¹ * (f.pdf p.1 * ∏ j : Fin m, f.pdf (p.2 j))) (volume.prod volume) := by
        have h2 : Integrable (fun y : Fin m → Fin d → ℝ => ∏ j : Fin m, f.pdf (y j)) volume :=
          Integrable.fintype_prod (f := fun _ : Fin m => f.pdf) (fun _ => f.integrable)
        exact (f.integrable.mul_prod h2).const_mul _
      refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
      · have hm_f : Measurable f.pdf :=
          measurable_const.indicator (measurableSet_euclidBall d 1)
        have hm1 : Measurable (fun p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) => ∏ j : Fin m, f.pdf (p.2 j)) :=
          Finset.measurable_prod Finset.univ fun j _ => hm_f.comp ((measurable_pi_apply j).comp measurable_snd)
        have hm2 : Measurable (fun p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) => f.pdf p.1) :=
          hm_f.comp measurable_fst
        have hm3 : Measurable (fun p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) =>
            f.pdf (x - (p.1 + ∑ j : Fin m, p.2 j))) :=
          hm_f.comp (measurable_const.sub (measurable_fst.add
            (Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply j).comp measurable_snd)))
        exact (hm1.mul (hm2.mul hm3)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => f.nonneg _) (mul_nonneg (f.nonneg _) (f.nonneg _)))]
        have h1 := mul_le_mul_of_nonneg_left (hf_le (x - (p.1 + ∑ j : Fin m, p.2 j)))
          (mul_nonneg (Finset.prod_nonneg (s := Finset.univ) fun j _ => f.nonneg (p.2 j)) (f.nonneg p.1))
        linarith
    rw [integral_prod_symm _ hint_prod]
    -- Also swap LHS `(w, y)` via Fubini and shift `w = u + ∑ j, y j`!
    have hint_lhs : Integrable (fun p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) =>
        (∏ j : Fin m, f.pdf (p.2 j)) * f.pdf (p.1 - ∑ j : Fin m, p.2 j) * f.pdf (x - p.1))
        (volume.prod volume) := by
      have hdom : Integrable (fun p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) =>
          (ballVol d)⁻¹ * (f.pdf (x - p.1) * ∏ j : Fin m, f.pdf (p.2 j))) (volume.prod volume) := by
        have h1 : Integrable (fun w : Fin d → ℝ => f.pdf (x - w)) volume := by
          have hmp_sub : MeasurePreserving (fun w : Fin d → ℝ => x - w) volume volume := by
            have h := (measurePreserving_add_left (volume : Measure (Fin d → ℝ)) x).comp
              (Measure.measurePreserving_neg (volume : Measure (Fin d → ℝ)))
            simpa [Function.comp_def, sub_eq_add_neg] using h
          exact hmp_sub.integrable_comp_of_integrable f.integrable
        have h2 : Integrable (fun y : Fin m → Fin d → ℝ => ∏ j : Fin m, f.pdf (y j)) volume :=
          Integrable.fintype_prod (f := fun _ : Fin m => f.pdf) (fun _ => f.integrable)
        exact (h1.mul_prod h2).const_mul _
      refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
      · have hm_f : Measurable f.pdf :=
          measurable_const.indicator (measurableSet_euclidBall d 1)
        have hm1 : Measurable (fun p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) => ∏ j : Fin m, f.pdf (p.2 j)) :=
          Finset.measurable_prod Finset.univ fun j _ => hm_f.comp ((measurable_pi_apply j).comp measurable_snd)
        have hm2 : Measurable (fun p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) => f.pdf (p.1 - ∑ j : Fin m, p.2 j)) :=
          hm_f.comp (measurable_fst.sub
            (Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply j).comp measurable_snd))
        have hm3 : Measurable (fun p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) => f.pdf (x - p.1)) :=
          hm_f.comp (measurable_const.sub measurable_fst)
        exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => f.nonneg _) (f.nonneg _)) (f.nonneg _))]
        have h1 := mul_le_mul_of_nonneg_left (hf_le (p.1 - ∑ j : Fin m, p.2 j))
          (mul_nonneg (Finset.prod_nonneg (s := Finset.univ) fun j _ => f.nonneg (p.2 j)) (f.nonneg (x - p.1)))
        linarith
    have hpull : ∀ w : Fin d → ℝ,
        (∫ y : Fin m → Fin d → ℝ, (∏ j : Fin m, f.pdf (y j)) * f.pdf (w - ∑ j : Fin m, y j)) * f.pdf (x - w) =
          ∫ y : Fin m → Fin d → ℝ, (∏ j : Fin m, f.pdf (y j)) * f.pdf (w - ∑ j : Fin m, y j) * f.pdf (x - w) :=
      fun w => (integral_mul_const _ _).symm
    simp_rw [hpull]
    rw [integral_integral_swap hint_lhs]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (∫ w : Fin d → ℝ, (∏ j : Fin m, f.pdf (y j)) * f.pdf (w - ∑ j : Fin m, y j) * f.pdf (x - w)) =
      ∫ u : Fin d → ℝ, (∏ j : Fin m, f.pdf (y j)) * (f.pdf u * f.pdf (x - (u + ∑ j : Fin m, y j)))
    have hshift := integral_add_right_eq_self (μ := volume)
      (fun w : Fin d → ℝ => (∏ j : Fin m, f.pdf (y j)) * f.pdf (w - ∑ j : Fin m, y j) * f.pdf (x - w))
      (∑ j : Fin m, y j)
    refine hshift.symm.trans ?_
    congr 1; funext u
    simp only [add_sub_cancel_right]; ring

/-- Orthogonal invariance of `iterConvDensity m (ballDensity d 1)`:
`(f^{*(m+1)})(x)` depends only on `euclidNorm x` and equals `(f^{*(m+1)})(R e_0)`. -/
lemma iterConv_ballDensity_eq_e0 {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (x : Fin d → ℝ) :
    (iterConvDensity m (ballDensity d 1 zero_lt_one)).pdf x =
      (iterConvDensity m (ballDensity d 1 zero_lt_one)).pdf
        (fun i : Fin d => if i = ⟨0, hd⟩ then euclidNorm x else 0) := by
  let e0 : Fin d → ℝ := fun i => if i = ⟨0, hd⟩ then euclidNorm x else 0
  by_cases hxeq : x = e0
  · conv_lhs => rw [hxeq]
  let v : Fin d → ℝ := e0 - x
  have hv_sq_pos : 0 < euclidNormSq v := by
    have hne : ∃ i : Fin d, v i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hxeq (funext fun i => by have := hall i; dsimp only [v] at this; simp at this; linarith)
    obtain ⟨i, hi⟩ := hne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))
  have he0_sq : euclidNormSq e0 = euclidNormSq x := by
    unfold euclidNormSq
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp [e0, euclidNorm_sq]; rfl
    · intro b _ hb; simp [e0, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  let Φ_lin : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun y => y - (2 * euclidDot y v / euclidNormSq v) • v
      map_add' := fun y1 y2 => by
        funext i
        have hdot : euclidDot (y1 + y2) v = euclidDot y1 v + euclidDot y2 v := by
          unfold euclidDot; rw [← Finset.sum_add_distrib]; congr 1; funext j; simp [add_mul]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdot]; ring
      map_smul' := fun c y => by
        funext i
        have hdot : euclidDot (c • y) v = c * euclidDot y v := by
          unfold euclidDot; rw [Finset.mul_sum]; congr 1; funext j; simp [mul_assoc]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hdot]; ring }
  have hΦ_inv : Φ_lin.comp Φ_lin = LinearMap.id := by
    refine LinearMap.ext fun y => funext fun i => ?_
    have hdot_v : euclidDot v v = euclidNormSq v := by
      unfold euclidDot euclidNormSq; congr 1; funext j; ring
    have hdot_Φ : euclidDot (Φ_lin y) v = -euclidDot y v := by
      unfold euclidDot
      dsimp only [Φ_lin, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ∀ j, (y j - 2 * euclidDot y v / euclidNormSq v * v j) * v j =
          y j * v j - (2 * euclidDot y v / euclidNormSq v) * (v j * v j) := fun j => by ring
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      change euclidDot y v - (2 * euclidDot y v / euclidNormSq v) * euclidDot v v = -euclidDot y v
      rw [hdot_v]; field_simp [hv_sq_pos.ne']; ring
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    change (Φ_lin y) i - (2 * euclidDot (Φ_lin y) v / euclidNormSq v) * v i = y i
    rw [hdot_Φ]
    change (y i - (2 * euclidDot y v / euclidNormSq v) * v i) - (2 * -euclidDot y v / euclidNormSq v) * v i = y i
    ring
  have hΦ_norm : ∀ y : Fin d → ℝ, euclidNormSq (Φ_lin y) = euclidNormSq y := fun y => by
    unfold euclidNormSq
    have h1 : ∀ i : Fin d, (Φ_lin y i) ^ 2 =
        (y i) ^ 2 - 2 * (2 * euclidDot y v / euclidNormSq v) * (y i * v i) +
          (2 * euclidDot y v / euclidNormSq v) ^ 2 * (v i) ^ 2 := fun i => by
      change (y i - (2 * euclidDot y v / euclidNormSq v) * v i) ^ 2 = _; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change euclidNormSq y - 2 * (2 * euclidDot y v / euclidNormSq v) * euclidDot y v +
      (2 * euclidDot y v / euclidNormSq v) ^ 2 * euclidNormSq v = euclidNormSq y
    field_simp [hv_sq_pos.ne']; ring
  have hΦ_e0 : Φ_lin e0 = x := by
    have hdot_e0 : 2 * euclidDot e0 v = euclidNormSq v := by
      have hv_exp : euclidNormSq v = euclidNormSq e0 - 2 * euclidDot e0 x + euclidNormSq x := by
        unfold euclidNormSq euclidDot; dsimp only [v]
        have h1 : ∀ i, (e0 i - x i) ^ 2 = (e0 i) ^ 2 - 2 * (e0 i * x i) + (x i) ^ 2 := fun i => by ring
        simp_rw [Pi.sub_apply, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hd_exp : euclidDot e0 v = euclidNormSq e0 - euclidDot e0 x := by
        unfold euclidDot euclidNormSq; dsimp only [v]
        have h1 : ∀ i, e0 i * (e0 i - x i) = (e0 i) ^ 2 - e0 i * x i := fun i => by ring
        simp_rw [Pi.sub_apply, h1, Finset.sum_sub_distrib]
      linarith
    funext i
    change e0 i - (2 * euclidDot e0 v / euclidNormSq v) * (e0 i - x i) = x i
    rw [hdot_e0, div_self hv_sq_pos.ne', one_mul]; ring
  have hΦ_det : |LinearMap.det Φ_lin| = 1 := by
    have h1 := congrArg LinearMap.det hΦ_inv
    rw [LinearMap.det_comp, LinearMap.det_id] at h1
    rcases sq_eq_one_iff.mp (show (LinearMap.det Φ_lin) ^ 2 = 1 by linarith [sq (LinearMap.det Φ_lin)]) with h | h <;>
      simp [h]
  let Φ : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofLinearMap Φ_lin Φ_lin hΦ_inv hΦ_inv
  let Φm : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) := Φ.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hΦ_mp : MeasurePreserving Φm volume volume := by
    refine ⟨Φm.measurable, ?_⟩
    change Measure.map Φ_lin volume = volume
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := Φ_lin)
      (by intro h0; rw [h0, abs_zero] at hΦ_det; norm_num at hΦ_det)]
    simp [hΦ_det]
  -- Apply `Φm` coordinatewise on `Fin m → Fin d → ℝ`!
  let Φprod : (Fin m → Fin d → ℝ) ≃ᵐ (Fin m → Fin d → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ : Fin m => Φm
  have hΦprod_mp : MeasurePreserving Φprod volume volume :=
    MeasureTheory.measurePreserving_pi (fun _ : Fin m => (volume : Measure (Fin d → ℝ)))
      (fun _ : Fin m => (volume : Measure (Fin d → ℝ))) (fun _ => hΦ_mp)
  rw [iterConv_ballDensity_eq_integral d m x, iterConv_ballDensity_eq_integral d m e0,
    ← hΦprod_mp.integral_comp' (f := Φprod)]
  congr 1; funext y
  have hpdf_Φ : ∀ w : Fin d → ℝ,
      (ballDensity d 1 zero_lt_one).pdf (Φm w) = (ballDensity d 1 zero_lt_one).pdf w := fun w => by
    classical
    have hmem : Φm w ∈ euclidBall d 1 ↔ w ∈ euclidBall d 1 := by
      change euclidNormSq (Φ_lin w) ≤ 1 ^ 2 ↔ euclidNormSq w ≤ 1 ^ 2
      rw [hΦ_norm]
    simp only [ballDensity, Set.indicator]
    rw [if_congr hmem rfl rfl]
  have hprod_eq : (∏ j : Fin m, (ballDensity d 1 zero_lt_one).pdf (Φprod y j)) =
      ∏ j : Fin m, (ballDensity d 1 zero_lt_one).pdf (y j) :=
    Finset.prod_congr rfl fun j _ => hpdf_Φ (y j)
  have hsum_eq : x - ∑ j : Fin m, Φprod y j = Φm (e0 - ∑ j : Fin m, y j) := by
    change x - ∑ j : Fin m, Φ_lin (y j) = Φ_lin (e0 - ∑ j : Fin m, y j)
    rw [map_sub, map_sum, hΦ_e0]
  rw [hprod_eq, hsum_eq, hpdf_Φ]

/-! ## Section 2: Transverse factorization on the optimal spherical shell -/

/-- Transverse factorization lower bound on `(f^{*(m+1)})(R e_0)` in `ℝ^{d + 1}`:
writing `y_j = (t_j, z_j) ∈ ℝ × ℝ^d` with `t_j ∈ [r0 - γ, r0 + γ]` and `z_j ∈ ρ • originOverlapSet m d`
where `R = (m + 1) * r0`, `0 < r0`, `γ > 0`, `r0 + m * γ < 1`, and `ρ = √(1 - (r0 + m * γ)^2)`:
`((2 * γ)^m * (ρ^(m * d) * originOverlapVol m d)) / (ballVol (d + 1))^(m + 1) ≤ (f^{*(m+1)})(R e_0)`. -/
lemma iterConv_ballDensity_transverse_lower {d m : ℕ} (hm : 1 ≤ m)
    {r0 γ : ℝ} (hr0 : 0 < r0) (hγ : 0 < γ) (hsum_lt : r0 + (m : ℝ) * γ < 1) :
    let R := ((m : ℝ) + 1) * r0
    let ρ := Real.sqrt (1 - (r0 + (m : ℝ) * γ) ^ 2)
    (ballVol (d + 1)) ^ (-(m + 1 : ℤ)) * ((2 * γ) ^ m * (ρ ^ (m * d) * originOverlapVol m d)) ≤
      (iterConvDensity m (ballDensity (d + 1) 1 zero_lt_one)).pdf
        (fun i : Fin (d + 1) => if i = 0 then R else 0) := by
  intro R ρ
  have h1sub : 0 < 1 - (r0 + (m : ℝ) * γ) ^ 2 := by
    have h0 : 0 < r0 + (m : ℝ) * γ := by positivity
    nlinarith only [h0, hsum_lt]
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr h1sub
  have hρ_sq : ρ ^ 2 = 1 - (r0 + (m : ℝ) * γ) ^ 2 := Real.sq_sqrt h1sub.le
  let e0 : Fin (d + 1) → ℝ := fun i => if i = 0 then R else 0
  rw [iterConv_ballDensity_eq_integral (d + 1) m e0]
  -- Split `Fin m → Fin (d + 1) → ℝ` into `(Fin m → ℝ) × (Fin m → Fin d → ℝ)`!
  let e1 : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have hmp1 : MeasurePreserving e1 volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  let eprod : (Fin m → Fin (d + 1) → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin m → Fin d → ℝ) :=
    (MeasurableEquiv.piCongrRight fun _ : Fin m => e1).trans (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin d → ℝ) (Fin m))
  have hmp_prod : MeasurePreserving eprod.symm (volume.prod volume) volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin m => e1) volume
        (Measure.pi fun _ : Fin m => (volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
      MeasureTheory.measurePreserving_pi _ _ (fun _ => hmp1)
    have h2 : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin d → ℝ) (Fin m))
        (Measure.pi fun _ : Fin m => (volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ)))
        (volume.prod volume) :=
      MeasureTheory.volume_measurePreserving_arrowProdEquivProdArrow ℝ (Fin d → ℝ) (Fin m)
    exact (h2.comp h1).symm
  rw [← hmp_prod.integral_comp' (f := eprod.symm)]
  -- Restrict to the product set `Tbox ×ˢ Zset` where `Tbox = [r0 - γ, r0 + γ]^m` and `Zset = ρ • originOverlapSet m d`!
  let Tbox : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m => Icc (r0 - γ) (r0 + γ)
  let Zset : Set (Fin m → Fin d → ℝ) := (fun z : Fin m → Fin d → ℝ => fun j => ρ⁻¹ • z j) ⁻¹' (originOverlapSet m d)
  have hTbox_meas : MeasurableSet Tbox := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hZset_meas : MeasurableSet Zset :=
    (measurableSet_originOverlapSet m d).preimage
      (measurable_pi_iff.mpr fun j => (measurable_pi_apply j).const_smul ρ⁻¹)
  have hTbox_vol : (volume Tbox).toReal = (2 * γ) ^ m := by
    change ((Measure.pi fun _ : Fin m => (volume : Measure ℝ)) Tbox).toReal = _
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    have h1 : (volume (Icc (r0 - γ) (r0 + γ))).toReal = 2 * γ := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]
  have hZset_vol : (volume Zset).toReal = ρ ^ (m * d) * originOverlapVol m d := by
    -- Coordinatewise scaling by `ρ⁻¹` on `Fin m → Fin d → ℝ`!
    have hpre : Zset = (fun z : Fin m → Fin d → ℝ => ρ⁻¹ • z) ⁻¹' (originOverlapSet m d) := rfl
    rw [hpre]
    have hvol := Measure.addHaar_preimage_smul (volume : Measure (Fin m → Fin d → ℝ)) (inv_ne_zero hρ_pos.ne') (originOverlapSet m d)
    have hfinrank : Module.finrank ℝ (Fin m → Fin d → ℝ) = m * d := by
      rw [Module.finrank_pi_fintype, Finset.sum_congr rfl fun _ _ => Module.finrank_fin_fun ℝ]
      simp [Fintype.card_fin]
    rw [hfinrank, inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hρ_pos.le (m * d))] at hvol
    rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ_pos.le (m * d))]
    rfl
  have hTbox_fin : volume Tbox < ⊤ := by
    change (Measure.pi fun _ : Fin m => (volume : Measure ℝ)) Tbox < ⊤
    rw [Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hZset_fin : volume Zset < ⊤ := by
    have hsub : originOverlapSet m d ⊆ Set.univ.pi fun _ : Fin m => euclidBall d 1 := fun y hy j _ => hy.1 j
    have hov_fin : volume (originOverlapSet m d) < ⊤ := by
      refine lt_of_le_of_lt (measure_mono hsub) ?_
      change (Measure.pi fun _ : Fin m => (volume : Measure (Fin d → ℝ))) (Set.univ.pi fun _ => euclidBall d 1) < ⊤
      rw [Measure.pi_pi]
      exact ENNReal.prod_lt_top fun _ _ => euclidBall_measure_lt_top d zero_le_one
    have hpre : Zset = (fun z : Fin m → Fin d → ℝ => ρ⁻¹ • z) ⁻¹' (originOverlapSet m d) := rfl
    rw [hpre, Measure.addHaar_preimage_smul (volume : Measure (Fin m → Fin d → ℝ)) (inv_ne_zero hρ_pos.ne')]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hov_fin
  have hTZ_fin : (volume.prod volume) (Tbox ×ˢ Zset) < ⊤ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hTbox_fin hZset_fin
  -- Show that for every `(t, z) ∈ Tbox ×ˢ Zset`, `y = eprod.symm (t, z)` satisfies `y j ∈ B_2^{d+1}` and `e0 - ∑ y j ∈ B_2^{d+1}`!
  have hmem_balls : ∀ p ∈ Tbox ×ˢ Zset,
      (∀ j : Fin m, eprod.symm p j ∈ euclidBall (d + 1) 1) ∧
      (e0 - ∑ j : Fin m, eprod.symm p j) ∈ euclidBall (d + 1) 1 := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    have hz_ov : (∀ j : Fin m, euclidNormSq (z j) ≤ ρ ^ 2) ∧ euclidNormSq (∑ j : Fin m, z j) ≤ ρ ^ 2 := by
      have hscale : ∀ w : Fin d → ℝ, euclidNormSq (ρ⁻¹ • w) ≤ 1 ^ 2 → euclidNormSq w ≤ ρ ^ 2 := fun w hw => by
        unfold euclidNormSq at hw ⊢
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, one_pow] at hw
        rw [inv_pow, ← div_eq_inv_mul, div_le_one (sq_pos_of_pos hρ_pos)] at hw
        exact hw
      refine ⟨fun j => hscale (z j) (hz.1 j), hscale (∑ j : Fin m, z j) ?_⟩
      have hsum_smul : (∑ j : Fin m, ρ⁻¹ • z j) = ρ⁻¹ • (∑ j : Fin m, z j) := (Finset.smul_sum).symm
      rw [← hsum_smul]; exact hz.2
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have heprod0 : ∀ j : Fin m, eprod.symm (t, z) j 0 = t j := fun j => by
      change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm (t j, z j)) 0 = t j
      simp [MeasurableEquiv.piFinSuccAbove]
    have heprodS : ∀ (j : Fin m) (k : Fin d), eprod.symm (t, z) j k.succ = z j k := fun j k => by
      change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm (t j, z j)) k.succ = z j k
      simp [MeasurableEquiv.piFinSuccAbove]
    have hnorm_j : ∀ j : Fin m, euclidNormSq (eprod.symm (t, z) j) = (t j) ^ 2 + euclidNormSq (z j) := fun j => by
      unfold euclidNormSq
      rw [Fin.sum_univ_succ, heprod0 j]
      simp_rw [heprodS j]
    have hPart1 : ∀ j : Fin m, eprod.symm (t, z) j ∈ euclidBall (d + 1) 1 := fun j => by
      show euclidNormSq (eprod.symm (t, z) j) ≤ 1 ^ 2
      rw [hnorm_j j, one_pow]
      have ht_j : |t j| ≤ r0 + (m : ℝ) * γ := by
        have h1 := ht j trivial
        rw [abs_le]
        constructor <;> nlinarith only [h1.1, h1.2, hr0, hγ, hm1]
      have ht_sq : (t j) ^ 2 ≤ (r0 + (m : ℝ) * γ) ^ 2 := by
        rw [← sq_abs (t j)]; exact pow_le_pow_left₀ (abs_nonneg _) ht_j 2
      linarith only [ht_sq, hz_ov.1 j, hρ_sq]
    have hPart2 : (e0 - ∑ j : Fin m, eprod.symm (t, z) j) ∈ euclidBall (d + 1) 1 := by
      show euclidNormSq (e0 - ∑ j : Fin m, eprod.symm (t, z) j) ≤ 1 ^ 2
      have hsplit : euclidNormSq (e0 - ∑ j : Fin m, eprod.symm (t, z) j) =
          (R - ∑ j : Fin m, t j) ^ 2 + euclidNormSq (∑ j : Fin m, z j) := by
        unfold euclidNormSq
        rw [Fin.sum_univ_succ]
        congr 1
        · simp only [Pi.sub_apply, Finset.sum_apply, e0, ↓reduceIte, heprod0]
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Pi.sub_apply, Finset.sum_apply, e0, Fin.succ_ne_zero, ↓reduceIte, zero_sub, neg_sq, heprodS]
      rw [hsplit, one_pow]
      have hsum_t : |R - ∑ j : Fin m, t j| ≤ r0 + (m : ℝ) * γ := by
        have heq : R - ∑ j : Fin m, t j = r0 + ∑ j : Fin m, (r0 - t j) := by
          dsimp only [R]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        rw [heq]
        calc |r0 + ∑ j : Fin m, (r0 - t j)|
            ≤ |r0| + |∑ j : Fin m, (r0 - t j)| := abs_add_le _ _
          _ ≤ r0 + ∑ j : Fin m, |r0 - t j| := by
              rw [abs_of_pos hr0]; exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ r0 + ∑ _j : Fin m, γ := by
              refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
              have h1 := ht j trivial
              rw [abs_le]; constructor <;> linarith only [h1.1, h1.2]
          _ = r0 + (m : ℝ) * γ := by simp [Finset.sum_const, nsmul_eq_mul]
      have htsq : (R - ∑ j : Fin m, t j) ^ 2 ≤ (r0 + (m : ℝ) * γ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsum_t 2
      linarith only [htsq, hz_ov.2, hρ_sq]
    exact ⟨hPart1, hPart2⟩
  -- Integrability of the integrand on `(Fin m → ℝ) × (Fin m → Fin d → ℝ)`
  let f := ballDensity (d + 1) 1 zero_lt_one
  have hint_full : Integrable (fun p : (Fin m → ℝ) × (Fin m → Fin d → ℝ) =>
      (∏ j : Fin m, f.pdf (eprod.symm p j)) * f.pdf (e0 - ∑ j : Fin m, eprod.symm p j))
      (volume.prod volume) := by
    have hint_y : Integrable (fun y : Fin m → Fin (d + 1) → ℝ =>
        (∏ j : Fin m, f.pdf (y j)) * f.pdf (e0 - ∑ j : Fin m, y j)) volume := by
      have hdom : Integrable (fun y : Fin m → Fin (d + 1) → ℝ =>
          (∏ j : Fin m, f.pdf (y j)) * (ballVol (d + 1))⁻¹) volume :=
        (Integrable.fintype_prod (f := fun _ : Fin m => f.pdf) (fun _ => f.integrable)).mul_const _
      refine hdom.mono' ?_ (Eventually.of_forall fun y => ?_)
      · have hm_f : Measurable f.pdf := measurable_const.indicator (measurableSet_euclidBall (d + 1) 1)
        exact ((Finset.measurable_prod Finset.univ fun j _ => hm_f.comp (measurable_pi_apply j)).mul
          (hm_f.comp (measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ => measurable_pi_apply j)))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => f.nonneg _) (f.nonneg _))]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => f.nonneg _)
        dsimp only [f, ballDensity]
        by_cases hmem : e0 - ∑ j : Fin m, y j ∈ euclidBall (d + 1) 1
        · rw [Set.indicator_of_mem hmem, one_pow, one_mul]
        · rw [Set.indicator_of_notMem hmem]; exact inv_nonneg.mpr (ballVol_pos _).le
    exact (hmp_prod.integrable_comp_emb eprod.symm.measurableEmbedding).mpr hint_y
  set c := (ballVol (d + 1)) ^ (-(m + 1 : ℤ))
  calc c * ((2 * γ) ^ m * (ρ ^ (m * d) * originOverlapVol m d))
      = ∫ _ in Tbox ×ˢ Zset, c ∂(volume.prod volume) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
          hTbox_vol, hZset_vol, mul_comm]
    _ ≤ ∫ p in Tbox ×ˢ Zset,
          (∏ j : Fin m, f.pdf (eprod.symm p j)) * f.pdf (e0 - ∑ j : Fin m, eprod.symm p j) ∂(volume.prod volume) := by
        refine setIntegral_mono_on (integrableOn_const hTZ_fin.ne) hint_full.integrableOn (hTbox_meas.prod hZset_meas) ?_
        intro p hp
        obtain ⟨h1, h2⟩ := hmem_balls p hp
        have hval : (∏ j : Fin m, f.pdf (eprod.symm p j)) * f.pdf (e0 - ∑ j : Fin m, eprod.symm p j) = c := by
          have hprod : ∏ j : Fin m, f.pdf (eprod.symm p j) = ((ballVol (d + 1))⁻¹) ^ m := by
            have heq : ∀ j : Fin m, f.pdf (eprod.symm p j) = (ballVol (d + 1))⁻¹ := fun j => by
              dsimp only [f, ballDensity]; rw [Set.indicator_of_mem (h1 j), one_pow, one_mul]
            simp [heq]
          have hlast : f.pdf (e0 - ∑ j : Fin m, eprod.symm p j) = (ballVol (d + 1))⁻¹ := by
            dsimp only [f, ballDensity]; rw [Set.indicator_of_mem h2, one_pow, one_mul]
          rw [hprod, hlast, ← pow_succ]
          dsimp only [c]
          rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, inv_pow]
        rw [hval]
    _ ≤ ∫ p : (Fin m → ℝ) × (Fin m → Fin d → ℝ),
          (∏ j : Fin m, f.pdf (eprod.symm p j)) * f.pdf (e0 - ∑ j : Fin m, eprod.symm p j) ∂(volume.prod volume) :=
        setIntegral_le_integral hint_full (Eventually.of_forall fun p =>
          mul_nonneg (Finset.prod_nonneg fun _ _ => f.nonneg _) (f.nonneg _))

/-! ## Section 3: Theorem 5(2) — `n`-Fold Uniform Balls Attain `c_*(α, n)` -/

/-- Exact algebraic identity for the `n`-fold shell maximum:
with `m = n - 1`, `r0* = (1 + m α)^{-1/2}`, `L_n = √(n^(n-2) / m^m)`, and
`M_n = n * r0* * (1 - (r0*)^2)^(m α / 2) * L_n^α`, we have
`M_n ^ (-(2 / (α - 1))) / n = cStarN α n`. -/
lemma nfold_shell_const_eq_cStarN {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 1 < α) :
    let m : ℕ := n - 1
    let r0star := (1 + (m : ℝ) * α) ^ (-(1 / 2 : ℝ))
    let Ln := Real.sqrt ((n : ℝ) ^ (n - 2) / (m : ℝ) ^ m)
    let Mn := (n : ℝ) * r0star * (1 - r0star ^ 2) ^ ((m : ℝ) * α / 2) * Ln ^ α
    Mn ^ (-(2 / (α - 1))) / (n : ℝ) = cStarN α n := by
  intro m r0star Ln Mn
  have hm1 : 1 ≤ m := by omega
  have hm_cast : (m : ℝ) = (n : ℝ) - 1 := by dsimp only [m]; exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hD_pos : 0 < 1 + (m : ℝ) * α := by positivity
  have hr0_pos : 0 < r0star := Real.rpow_pos_of_pos hD_pos _
  have hr0_sq : r0star ^ 2 = (1 + (m : ℝ) * α)⁻¹ := by
    dsimp only [r0star]
    rw [← Real.rpow_two, ← Real.rpow_mul hD_pos.le]
    norm_num; exact Real.rpow_neg_one _
  have h1mr0_eq : 1 - r0star ^ 2 = (m : ℝ) * α / (1 + (m : ℝ) * α) := by
    rw [hr0_sq]; field_simp [hD_pos.ne']; ring
  have h1mr0_pos : 0 < 1 - r0star ^ 2 := by rw [h1mr0_eq]; positivity
  have hLn_pos : 0 < Ln := Real.sqrt_pos.mpr (div_pos (pow_pos hn0 _) (pow_pos hm0 _))
  have hLn_sq : Ln ^ 2 = (n : ℝ) ^ (n - 2) / (m : ℝ) ^ m :=
    Real.sq_sqrt (div_nonneg (pow_nonneg hn0.le _) (pow_nonneg hm0.le _))
  have hMn_pos : 0 < Mn := by positivity
  have h1sub_eq : 1 + (m : ℝ) * α = (n : ℝ) * α * (1 - (α - 1) / ((n : ℝ) * α)) := by
    rw [hm_cast]; field_simp [hn0.ne', hα0.ne']; ring
  have h1sub_pos : 0 < 1 - (α - 1) / ((n : ℝ) * α) := by
    have : 0 < (n : ℝ) * α * (1 - (α - 1) / ((n : ℝ) * α)) := h1sub_eq ▸ hD_pos
    exact pos_of_mul_pos_right this (by positivity)
  have hrhs_pos : 0 < cStarN α n := by
    unfold cStarN; exact mul_pos (Real.rpow_pos_of_pos hα0 _) (Real.rpow_pos_of_pos h1sub_pos _)
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (div_pos (Real.rpow_pos_of_pos hMn_pos _) hn0))
    (Set.mem_Ioi.2 hrhs_pos) ?_
  rw [Real.log_div (Real.rpow_pos_of_pos hMn_pos _).ne' hn0.ne', Real.log_rpow hMn_pos]
  unfold cStarN
  rw [Real.log_mul (Real.rpow_pos_of_pos hα0 _).ne' (Real.rpow_pos_of_pos h1sub_pos _).ne',
    Real.log_rpow hα0, Real.log_rpow h1sub_pos]
  -- Compute `2 * Real.log Mn = Real.log (Mn ^ 2)`!
  have hlog_Mn2 : Real.log (Mn ^ 2) =
      (1 - α) * Real.log (n : ℝ) - Real.log α - ((n : ℝ) * α - α + 1) * Real.log (1 - (α - 1) / ((n : ℝ) * α)) := by
    have hMn2_eq : Mn ^ 2 = (n : ℝ) ^ 2 * r0star ^ 2 * (1 - r0star ^ 2) ^ ((m : ℝ) * α) * (Ln ^ 2) ^ α := by
      dsimp only [Mn]
      rw [mul_pow, mul_pow, mul_pow,
        ← Real.rpow_two ((1 - r0star ^ 2) ^ ((m : ℝ) * α / 2)), ← Real.rpow_mul h1mr0_pos.le,
        div_mul_cancel₀ _ two_ne_zero,
        ← Real.rpow_two (Ln ^ α), ← Real.rpow_mul hLn_pos.le, mul_comm α 2, Real.rpow_mul hLn_pos.le, Real.rpow_two]
    rw [hMn2_eq, h1mr0_eq, hr0_sq, hLn_sq,
      Real.log_mul (mul_pos (mul_pos (pow_pos hn0 2) (inv_pos.mpr hD_pos)) (Real.rpow_pos_of_pos (by positivity) _)).ne'
        (Real.rpow_pos_of_pos (div_pos (pow_pos hn0 _) (pow_pos hm0 _)) _).ne',
      Real.log_mul (mul_pos (pow_pos hn0 2) (inv_pos.mpr hD_pos)).ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
      Real.log_mul (pow_pos hn0 2).ne' (inv_pos.mpr hD_pos).ne',
      Real.log_pow, Real.log_inv, Real.log_rpow (by positivity), Real.log_div (mul_pos hm0 hα0).ne' hD_pos.ne',
      Real.log_mul hm0.ne' hα0.ne', Real.log_rpow (div_pos (pow_pos hn0 _) (pow_pos hm0 _)),
      Real.log_div (pow_pos hn0 _).ne' (pow_pos hm0 _).ne', Real.log_pow, Real.log_pow,
      h1sub_eq, Real.log_mul (mul_pos hn0 hα0).ne' h1sub_pos.ne', Real.log_mul hn0.ne' hα0.ne']
    have hn2_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by simpa using Nat.cast_sub (R := ℝ) hn
    rw [hn2_cast, hm_cast]
    push_cast; ring
  have hlog_Mn : Real.log Mn = Real.log (Mn ^ 2) / 2 := by
    rw [Real.log_pow]; push_cast; ring
  rw [hlog_Mn, hlog_Mn2]
  field_simp [hα1.ne']; ring

/-- **Theorem 5(2) (`n`-Fold i.i.d. Uniform Balls):**
For every `n ≥ 2` and `α > 1`, the `n`-summand linear R-EPI ratio of `n` i.i.d. uniform
Euclidean unit balls `X₁, ..., Xₙ ~ Unif(B_2^d)` converges to `c_*(α, n)` as `d → ∞`. -/
theorem thm_sharp_highd_nfold_balls {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 1 < α) :
    Tendsto (fun d : ℕ =>
        renyiPower α (iterConvDensity (n - 1) (ballDensity (d + 2) 1 zero_lt_one)) /
          ((n : ℝ) * renyiPower α (ballDensity (d + 2) 1 zero_lt_one)))
      atTop (𝓝 (cStarN α n)) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  set m := n - 1
  have hm1 : 1 ≤ m := by omega
  have hm_cast : (m : ℝ) = (n : ℝ) - 1 := by dsimp only [m]; exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
  have hm_add1 : (m : ℝ) + 1 = (n : ℝ) := by linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  -- Lower bound for every `d`: `cStarN α n ≤ ratio` from `nfold_ram_sason_lower`!
  have hlow : ∀ d : ℕ, cStarN α n ≤
      renyiPower α (iterConvDensity m (ballDensity (d + 2) 1 zero_lt_one)) /
        ((n : ℝ) * renyiPower α (ballDensity (d + 2) 1 zero_lt_one)) := fun d =>
    nfold_ram_sason_lower (by omega : 1 ≤ d + 2) hn hα
      (hasFiniteRenyiEntropy_ballDensity (d + 2) zero_lt_one hα0)
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun d => lt_of_lt_of_le ha (hlow d),
    fun b hb => ?_⟩
  -- Define `r0star = (1 + m α)^{-1/2}`, `Ln = √(n^(n-2) / m^m)`, `Mn = n * r0star * (1 - r0star^2)^(m α / 2) * Ln^α`.
  set r0star := (1 + (m : ℝ) * α) ^ (-(1 / 2 : ℝ))
  set Ln := Real.sqrt ((n : ℝ) ^ (n - 2) / (m : ℝ) ^ m)
  set Mn := (n : ℝ) * r0star * (1 - r0star ^ 2) ^ ((m : ℝ) * α / 2) * Ln ^ α
  have hD_pos : 0 < 1 + (m : ℝ) * α := by positivity
  have hr0_pos : 0 < r0star := Real.rpow_pos_of_pos hD_pos _
  have hr0_sq : r0star ^ 2 = (1 + (m : ℝ) * α)⁻¹ := by
    dsimp only [r0star]; rw [← Real.rpow_two, ← Real.rpow_mul hD_pos.le]; norm_num; exact Real.rpow_neg_one _
  have hr0_lt1 : r0star < 1 := by
    have hsq_lt : r0star ^ 2 < 1 := by rw [hr0_sq]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
    nlinarith only [hsq_lt, hr0_pos]
  have h1mr0_pos : 0 < 1 - r0star ^ 2 := by nlinarith only [hr0_pos, hr0_lt1]
  have hLn_pos : 0 < Ln := Real.sqrt_pos.mpr (div_pos (pow_pos hn0 _) (pow_pos hm0 _))
  have hLn_eq_prod : ∏ i ∈ Finset.range m, choleskyDiag m i = Ln := by
    rw [cholesky_diag_prod hm1]
    dsimp only [Ln]
    congr 1; rw [hm_add1]
    have hm2 : m - 1 = n - 2 := by omega
    rw [hm2]
  have hMn_pos : 0 < Mn := by positivity
  have hMn_val : Mn ^ (-(2 / (α - 1))) / (n : ℝ) = cStarN α n := nfold_shell_const_eq_cStarN hn hα
  -- Pick `M0 < M1 < Mn` with `M0^{-2/(α-1)} / n < b`!
  have hcont_M : ContinuousAt (fun M : ℝ => M ^ (-(2 / (α - 1))) / (n : ℝ)) Mn :=
    (Real.continuousAt_rpow_const Mn _ (Or.inl hMn_pos.ne')).div_const (n : ℝ)
  obtain ⟨εM, hεM_pos, hεM_spec⟩ := Metric.continuousAt_iff.mp hcont_M (b - cStarN α n) (by linarith only [hb])
  set M0 := max (Mn / 2) (Mn - εM / 2)
  have hM0_pos : 0 < M0 := lt_of_lt_of_le (by linarith only [hMn_pos]) (le_max_left _ _)
  have hM0_lt : M0 < Mn := max_lt (by linarith only [hMn_pos]) (by linarith only [hεM_pos])
  have hM0_val : M0 ^ (-(2 / (α - 1))) / (n : ℝ) < b := by
    have hdist : dist M0 Mn < εM := by
      rw [Real.dist_eq, abs_of_neg (by linarith only [hM0_lt]), neg_sub]
      have hmr : Mn - εM / 2 ≤ M0 := le_max_right _ _
      linarith only [hmr, hεM_pos]
    have h1 := hεM_spec hdist
    rw [hMn_val, Real.dist_eq] at h1
    linarith only [(abs_lt.mp h1).2]
  set M1 := (M0 + Mn) / 2
  have hM0_lt_M1 : M0 < M1 := by dsimp only [M1]; linarith only [hM0_lt]
  have hM1_lt_Mn : M1 < Mn := by dsimp only [M1]; linarith only [hM0_lt]
  -- Pick `ε ∈ (0, 1/2)` and `η ∈ (0, min (r0star / 2) ((1 - r0star) / 4))` small enough that
  -- `n * (r0star + η) * (1 - (r0star + 2 η)^2)^(m α / 2) * ((1 - ε)^m * Ln)^α > M1`!
  -- (Take `γ := η / m`, so for any `r0 ∈ [r0star - η, r0star + η]`, `r0 + m γ ≤ r0star + 2 η < 1`!)
  let F_param : ℝ × ℝ → ℝ := fun p =>
    (n : ℝ) * (r0star + p.1) * (1 - (r0star + 2 * p.1) ^ 2) ^ ((m : ℝ) * α / 2) * ((1 - p.2) ^ m * Ln) ^ α
  have hF_at0 : F_param (0, 0) = Mn := by
    dsimp only [F_param, Mn]; simp
  have hF_cont : ContinuousAt F_param (0, 0) := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ => (n : ℝ) * (r0star + p.1)) (0, 0) :=
      continuousAt_const.mul (continuousAt_const.add continuousAt_fst)
    have h2 : ContinuousAt (fun p : ℝ × ℝ => 1 - (r0star + 2 * p.1) ^ 2) (0, 0) :=
      continuousAt_const.sub ((continuousAt_const.add (continuousAt_const.mul continuousAt_fst)).pow 2)
    have h2_ne : 1 - (r0star + 2 * (0 : ℝ)) ^ 2 ≠ 0 := by simpa using h1mr0_pos.ne'
    have h2p : ContinuousAt (fun p : ℝ × ℝ => (1 - (r0star + 2 * p.1) ^ 2) ^ ((m : ℝ) * α / 2)) (0, 0) :=
      ContinuousAt.comp (g := fun x : ℝ => x ^ ((m : ℝ) * α / 2))
        (f := fun p : ℝ × ℝ => 1 - (r0star + 2 * p.1) ^ 2)
        (Real.continuousAt_rpow_const _ _ (Or.inl h2_ne)) h2
    have h3 : ContinuousAt (fun p : ℝ × ℝ => (1 - p.2) ^ m * Ln) (0, 0) :=
      ((continuousAt_const.sub continuousAt_snd).pow m).mul continuousAt_const
    have h3_ne : (1 - (0 : ℝ)) ^ m * Ln ≠ 0 := by simpa using hLn_pos.ne'
    have h3p : ContinuousAt (fun p : ℝ × ℝ => ((1 - p.2) ^ m * Ln) ^ α) (0, 0) :=
      ContinuousAt.comp (g := fun x : ℝ => x ^ α)
        (f := fun p : ℝ × ℝ => (1 - p.2) ^ m * Ln)
        (Real.continuousAt_rpow_const _ _ (Or.inl h3_ne)) h3
    exact (h1.mul h2p).mul h3p
  obtain ⟨ρp, hρp_pos, hρp_spec⟩ := Metric.continuousAt_iff.mp hF_cont (Mn - M1) (by linarith only [hM1_lt_Mn])
  have hparam_ex : ∃ η : ℝ, 0 < η ∧ η < ρp ∧ η < 1 / 2 ∧ η < r0star / 2 ∧ r0star + 2 * η < 1 := by
    refine ⟨min (min (ρp / 2) (1 / 4)) (min (r0star / 4) ((1 - r0star) / 4)), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (by linarith only [hρp_pos]) (by norm_num))
        (lt_min (by linarith only [hr0_pos]) (by linarith only [hr0_lt1]))
    · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith only [hρp_pos])
    · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith only [hr0_pos])
    · have h1 : min (min (ρp / 2) (1 / 4)) (min (r0star / 4) ((1 - r0star) / 4)) ≤ (1 - r0star) / 4 :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith only [h1, hr0_lt1]
  obtain ⟨η, hη_pos, hη_ρ, hη_half, hη_r0, hη_top⟩ := hparam_ex
  have hF_gt_M1 : M1 < F_param (η, η) := by
    have hdist : dist (η, η) (0, 0) < ρp := by
      rw [Prod.dist_eq, max_lt_iff]
      have h1 : dist η 0 < ρp := by rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]; exact hη_ρ
      exact ⟨h1, h1⟩
    have h1 := hρp_spec hdist
    rw [hF_at0, Real.dist_eq] at h1
    linarith only [(abs_lt.mp h1).1]
  -- Apply `originOverlapVol_lower_bound` with `ε = η ∈ (0, 1/2)`!
  obtain ⟨δ, ⟨hδ0, hδ_lt⟩, D₀, hD₀⟩ := originOverlapVol_lower_bound hm1 hη_pos hη_half
  set γ := η / (m : ℝ)
  have hγ_pos : 0 < γ := div_pos hη_pos hm0
  set ρ_min := Real.sqrt (1 - (r0star + 2 * η) ^ 2)
  have h1m2η_pos : 0 < 1 - (r0star + 2 * η) ^ 2 := by
    have h0 : 0 < r0star + 2 * η := by linarith only [hr0_pos, hη_pos]
    nlinarith only [h0, hη_top]
  have hρmin_pos : 0 < ρ_min := Real.sqrt_pos.mpr h1m2η_pos
  have hρmin_sq : ρ_min ^ 2 = 1 - (r0star + 2 * η) ^ 2 := Real.sq_sqrt h1m2η_pos.le
  -- Uniform lower bound on `(f^{*n})(x)` for `x ∈ Fin (d + 2) → ℝ` with `‖x‖ ∈ [n (r0star - η), n (r0star + η)]`!
  have hshell_lb : ∀ (d : ℕ) (x : Fin (d + 2) → ℝ),
      (n : ℝ) * (r0star - η) ≤ euclidNorm x → euclidNorm x ≤ (n : ℝ) * (r0star + η) →
      (ballVol (d + 2)) ^ (-(m + 1 : ℤ)) * ((2 * γ) ^ m * (ρ_min ^ (m * (d + 1)) * originOverlapVol m (d + 1))) ≤
        (iterConvDensity m (ballDensity (d + 2) 1 zero_lt_one)).pdf x := by
    intro d x hx1 hx2
    rw [iterConv_ballDensity_eq_e0 (by omega : 1 ≤ d + 2) m x]
    set r0 := euclidNorm x / (n : ℝ)
    have hr0_lo : r0star - η ≤ r0 := (le_div_iff₀' hn0).mpr hx1
    have hr0_hi : r0 ≤ r0star + η := (div_le_iff₀' hn0).mpr hx2
    have hr0_p : 0 < r0 := by linarith only [hr0_lo, hη_r0, hr0_pos]
    have hsum_le : r0 + (m : ℝ) * γ ≤ r0star + 2 * η := by
      have hmγ : (m : ℝ) * γ = η := mul_div_cancel₀ η hm0.ne'
      linarith only [hr0_hi, hmγ]
    have hsum_lt : r0 + (m : ℝ) * γ < 1 := lt_of_le_of_lt hsum_le hη_top
    have hR_eq : ((m : ℝ) + 1) * r0 = euclidNorm x := by
      rw [hm_add1]; exact mul_div_cancel₀ _ hn0.ne'
    have htr := iterConv_ballDensity_transverse_lower (d := d + 1) hm1 hr0_p hγ_pos hsum_lt
    dsimp only at htr
    rw [hR_eq] at htr
    refine le_trans ?_ htr
    have hρ_ge : ρ_min ≤ Real.sqrt (1 - (r0 + (m : ℝ) * γ) ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      have h0 : 0 ≤ r0 + (m : ℝ) * γ := by positivity
      nlinarith only [hsum_le, h0]
    have hov_nn : 0 ≤ originOverlapVol m (d + 1) := ENNReal.toReal_nonneg
    have hbv_nn : 0 ≤ (ballVol (d + 2)) ^ (-(m + 1 : ℤ)) := zpow_nonneg (ballVol_pos _).le _
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρmin_pos.le hρ_ge _) hov_nn) (by positivity)) hbv_nn
  -- Asymptotic lower bound as `d → ∞`!
  set Rlo := (n : ℝ) * (r0star - η)
  set Rhi := (n : ℝ) * (r0star + η)
  have hRlo_pos : 0 < Rlo := mul_pos hn0 (by linarith only [hη_r0, hr0_pos])
  have hRhi_pos : 0 < Rhi := mul_pos hn0 (by linarith only [hr0_pos, hη_pos])
  have hRrat_lt1 : Rlo / Rhi < 1 := (div_lt_one hRhi_pos).mpr (by dsimp only [Rlo, Rhi]; nlinarith only [hn0, hη_pos])
  have hpow_R : Tendsto (fun d : ℕ => (Rlo / Rhi) ^ (d + 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hRlo_pos.le hRhi_pos.le) hRrat_lt1).comp
      (tendsto_add_atTop_nat 2)
  have hshell_half : ∀ᶠ d : ℕ in atTop, (1 / 2 : ℝ) * Rhi ^ (d + 2) ≤ Rhi ^ (d + 2) - Rlo ^ (d + 2) := by
    filter_upwards [(tendsto_order.mp hpow_R).2 (1 / 2 : ℝ) (by norm_num)] with d hd
    have hpos : 0 < Rhi ^ (d + 2) := pow_pos hRhi_pos _
    have h1 : Rlo ^ (d + 2) / Rhi ^ (d + 2) < 1 / 2 := by rw [← div_pow]; exact hd
    have h2 : Rlo ^ (d + 2) < (1 / 2 : ℝ) * Rhi ^ (d + 2) := (div_lt_iff₀ hpos).mp h1
    linarith only [h2]
  have hpow_δ : Tendsto (fun d : ℕ => (1 - δ) ^ (d + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith only [hδ_lt]) (by linarith only [hδ0])).comp
      (tendsto_add_atTop_nat 1)
  have hδ_half : ∀ᶠ d : ℕ in atTop, (1 / 2 : ℝ) ≤ 1 - (1 - δ) ^ (d + 1) := by
    filter_upwards [(tendsto_order.mp hpow_δ).2 (1 / 2 : ℝ) (by norm_num)] with d hd
    linarith only [hd]
  -- Define constant prefactor `C0 > 0` independent of `d`!
  set A_base := ρ_min ^ m * ((1 - η) ^ m * Ln)
  have hA_pos : 0 < A_base := mul_pos (pow_pos hρmin_pos m) (mul_pos (pow_pos (by linarith only [hη_half]) m) hLn_pos)
  have hF_eq : F_param (η, η) = Rhi * A_base ^ α := by
    dsimp only [F_param, Rhi, A_base]
    rw [Real.mul_rpow (pow_nonneg hρmin_pos.le m) (mul_nonneg (pow_nonneg (by linarith only [hη_half]) m) hLn_pos.le),
      ← Real.rpow_natCast ρ_min m, ← Real.rpow_mul hρmin_pos.le]
    have hρ_pow : ρ_min ^ ((m : ℝ) * α) = (1 - (r0star + 2 * η) ^ 2) ^ ((m : ℝ) * α / 2) := by
      rw [← hρmin_sq, ← Real.rpow_two ρ_min, ← Real.rpow_mul hρmin_pos.le]
      congr 1; ring
    rw [hρ_pow]; ring
  set C0 := (1 / 2 : ℝ) * ((2 * γ) ^ m * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m) / A_base) ^ α
  have hC0_pos : 0 < C0 := by positivity
  have hC0_lim : Tendsto (fun d : ℕ => C0 ^ (1 / ((d + 2 : ℕ) : ℝ)) * (Rhi * A_base ^ α))
      atTop (𝓝 (Rhi * A_base ^ α)) := by
    have hexp0 : Tendsto (fun d : ℕ => (1 : ℝ) / ((d + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 2))
    have h1 : Tendsto (fun d : ℕ => C0 ^ (1 / ((d + 2 : ℕ) : ℝ))) atTop (𝓝 1) := by
      have hc := (Real.continuousAt_const_rpow (a := C0) (b := (0 : ℝ)) hC0_pos.ne').tendsto.comp hexp0
      simpa [Function.comp_def, Real.rpow_zero] using hc
    simpa [one_mul] using h1.mul_const (Rhi * A_base ^ α)
  have hC0_gt_M0 : ∀ᶠ d : ℕ in atTop, M0 < C0 ^ (1 / ((d + 2 : ℕ) : ℝ)) * (Rhi * A_base ^ α) :=
    (tendsto_order.mp hC0_lim).1 M0 (lt_trans hM0_lt_M1 (hF_eq ▸ hF_gt_M1))
  filter_upwards [hshell_half, hδ_half, hC0_gt_M0, eventually_ge_atTop D₀] with d hd_shell hd_δ hd_M0 hd_D0
  set N := d + 2
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let f := ballDensity N 1 zero_lt_one
  have hf := hasFiniteRenyiEntropy_ballDensity N zero_lt_one hα0
  have hfn := hasFiniteRenyiEntropy_iterConv hα f hf m
  -- Shell `Shell = euclidBall N Rhi \ euclidBall N Rlo`
  let Shell : Set (Fin N → ℝ) := euclidBall N Rhi \ euclidBall N Rlo
  have hShell_meas : MeasurableSet Shell := (measurableSet_euclidBall N Rhi).diff (measurableSet_euclidBall N Rlo)
  have hShell_sub : euclidBall N Rlo ⊆ euclidBall N Rhi := fun x hx => by
    change euclidNormSq x ≤ Rhi ^ 2
    change euclidNormSq x ≤ Rlo ^ 2 at hx
    have hle : Rlo ≤ Rhi := by
      show (n : ℝ) * (r0star - η) ≤ (n : ℝ) * (r0star + η)
      nlinarith only [hn0, hη_pos]
    exact le_trans hx (pow_le_pow_left₀ hRlo_pos.le hle 2)
  have hShell_fin : volume Shell < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) (euclidBall_measure_lt_top N hRhi_pos.le)
  have hShell_vol : (volume Shell).toReal = (Rhi ^ N - Rlo ^ N) * ballVol N := by
    rw [measure_sdiff hShell_sub (measurableSet_euclidBall N Rlo).nullMeasurableSet
        (euclidBall_measure_lt_top N hRlo_pos.le).ne,
      ENNReal.toReal_sub_of_le (measure_mono hShell_sub) (euclidBall_measure_lt_top N hRhi_pos.le).ne,
      euclidBall_volume_scale N hRhi_pos, euclidBall_volume_scale N hRlo_pos]
    ring
  -- Lower bound on `originOverlapVol m (d + 1)` from `hD₀` + `hd_δ`!
  have hbv_pos1 : 0 < ballVol (d + 1) := ballVol_pos (d + 1)
  have hbv_posN : 0 < ballVol N := ballVol_pos N
  have h1mη_pos : 0 < 1 - η := by linarith only [hη_half]
  have hov_lb : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m * ((1 - η) ^ m * Ln) ^ (d + 1) * (ballVol (d + 1)) ^ m ≤
      originOverlapVol m (d + 1) := by
    have h1 := hD₀ (d + 1) (by omega)
    rw [hLn_eq_prod] at h1
    refine le_trans ?_ h1
    gcongr
  -- Lower bound on `(ballVol (d + 1)) ^ m ≥ ((1 / 2) * ballVol N) ^ m` from `ballVol_ratio_ge_half`!
  have hbv_lb : ((1 / 2 : ℝ) * ballVol N) ^ m ≤ (ballVol (d + 1)) ^ m := by
    have h1 : (1 / 2 : ℝ) * ballVol N ≤ ballVol (d + 1) := (le_div_iff₀ (ballVol_pos N)).mp (ballVol_ratio_ge_half (d + 1))
    exact pow_le_pow_left₀ (by positivity) h1 m
  -- Combine into a clean constant lower bound `L0 * A_base ^ N * (ballVol N)⁻¹ ≤ (f^{*n})(x)` on `Shell`!
  set c_fac := (2 * γ) ^ m * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m) / A_base
  have hc_fac_pos : 0 < c_fac := by positivity
  set L := c_fac * A_base ^ N * (ballVol N)⁻¹
  have hL_pos : 0 < L := by positivity
  have hL_le_pdf : ∀ x ∈ Shell, L ≤ (iterConvDensity m f).pdf x := by
    intro x hx
    have hx1 : Rlo ≤ euclidNorm x := by
      have hnot : ¬ (euclidNormSq x ≤ Rlo ^ 2) := hx.2
      push Not at hnot
      have := Real.sqrt_lt_sqrt (sq_nonneg Rlo) hnot
      rw [Real.sqrt_sq hRlo_pos.le] at this
      exact this.le
    have hx2 : euclidNorm x ≤ Rhi := by
      have := Real.sqrt_le_sqrt hx.1
      rwa [Real.sqrt_sq hRhi_pos.le] at this
    refine le_trans ?_ (hshell_lb d x hx1 hx2)
    have hA_pow : A_base ^ N / A_base = A_base ^ (d + 1) := by
      change A_base ^ (d + 1 + 1) / A_base = A_base ^ (d + 1)
      rw [pow_succ, mul_div_cancel_right₀ _ hA_pos.ne']
    have hA_split : A_base ^ (d + 1) = ρ_min ^ (m * (d + 1)) * ((1 - η) ^ m * Ln) ^ (d + 1) := by
      dsimp only [A_base]; rw [mul_pow, pow_mul]
    have hbv_zpow : (ballVol N) ^ (-(m + 1 : ℤ)) * (ballVol N) ^ m = (ballVol N)⁻¹ := by
      rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        pow_succ, mul_inv]
      field_simp [(ballVol_pos N).ne']
    calc L = ((ballVol N) ^ (-(m + 1 : ℤ)) * (ballVol N) ^ m) *
              ((2 * γ) ^ m * (ρ_min ^ (m * (d + 1)) *
                ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m * ((1 - η) ^ m * Ln) ^ (d + 1) * ((1 / 2 : ℝ) ^ m)))) := by
            rw [hbv_zpow]; dsimp only [L, c_fac]
            rw [show (2 * γ) ^ m * (1 / 2 * (1 / 2) ^ m * (1 / 2) ^ m) / A_base * A_base ^ N * (ballVol N)⁻¹ =
              (ballVol N)⁻¹ * ((2 * γ) ^ m * (1 / 2 * (1 / 2) ^ m * (1 / 2) ^ m) * (A_base ^ N / A_base)) by ring,
              hA_pow, hA_split]; ring
      _ = (ballVol N) ^ (-(m + 1 : ℤ)) * ((2 * γ) ^ m * (ρ_min ^ (m * (d + 1)) *
            ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m * ((1 - η) ^ m * Ln) ^ (d + 1) * ((1 / 2 : ℝ) * ballVol N) ^ m))) := by
            rw [mul_pow]; ring
      _ ≤ (ballVol N) ^ (-(m + 1 : ℤ)) * ((2 * γ) ^ m * (ρ_min ^ (m * (d + 1)) * originOverlapVol m (d + 1))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (by positivity)) (zpow_nonneg (ballVol_pos N).le _)
            exact (mul_le_mul_of_nonneg_left hbv_lb
              (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (pow_nonneg (by linarith only [hη_half]) m) hLn_pos.le) _))).trans hov_lb
  -- Integrate `L^α` over `Shell`!
  have hI_lb : L ^ α * (volume Shell).toReal ≤ renyiNormPow α (iterConvDensity m f) := by
    calc L ^ α * (volume Shell).toReal
        = ∫ _ in Shell, L ^ α := by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      _ ≤ ∫ x in Shell, ((iterConvDensity m f).pdf x) ^ α :=
          setIntegral_mono_on (integrableOn_const hShell_fin.ne) hfn.integrableOn hShell_meas fun x hx =>
            Real.rpow_le_rpow hL_pos.le (hL_le_pdf x hx) hα0.le
      _ ≤ renyiNormPow α (iterConvDensity m f) :=
          setIntegral_le_integral hfn (Eventually.of_forall fun x => Real.rpow_nonneg ((iterConvDensity m f).nonneg x) α)
  -- Lower bound `I := (ballVol N)^(α - 1) * renyiNormPow α (iterConvDensity m f) ≥ C0 * (Rhi * A_base^α)^N`!
  set I := (ballVol N) ^ (α - 1) * renyiNormPow α (iterConvDensity m f)
  have hI_pos : 0 < I := mul_pos (Real.rpow_pos_of_pos (ballVol_pos N) _) (renyiNormPow_pos hα0 hfn)
  have hI_ge : C0 * (Rhi * A_base ^ α) ^ N ≤ I := by
    have hV_ge : (1 / 2 : ℝ) * Rhi ^ N * ballVol N ≤ (volume Shell).toReal := by
      rw [hShell_vol]; exact mul_le_mul_of_nonneg_right hd_shell (ballVol_pos N).le
    have h1 := mul_le_mul_of_nonneg_left (hV_ge.trans_eq rfl) (Real.rpow_nonneg hL_pos.le α)
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hI_lb) (Real.rpow_nonneg (ballVol_pos N).le (α - 1))
    refine le_trans (le_of_eq ?_) h2
    have hC0_eq : C0 = (1 / 2 : ℝ) * c_fac ^ α := rfl
    rw [hC0_eq]
    dsimp only [L]
    rw [Real.mul_rpow (mul_nonneg hc_fac_pos.le (pow_nonneg hA_pos.le N)) (inv_nonneg.mpr (ballVol_pos N).le),
      Real.mul_rpow hc_fac_pos.le (pow_nonneg hA_pos.le N),
      Real.inv_rpow (ballVol_pos N).le, ← Real.rpow_natCast A_base N, ← Real.rpow_mul hA_pos.le,
      mul_comm (N : ℝ) α, Real.rpow_mul hA_pos.le, Real.rpow_natCast, mul_pow]
    have hbv_cancel : (ballVol N) ^ (α - 1) * ((ballVol N) ^ α)⁻¹ * ballVol N = 1 := by
      have hpos := ballVol_pos N
      rw [show (ballVol N) ^ (α - 1) * ((ballVol N) ^ α)⁻¹ * ballVol N =
        ((ballVol N) ^ (α - 1) * ballVol N) / (ballVol N) ^ α by ring,
        ← Real.rpow_add_one hpos.ne', sub_add_cancel, div_self (Real.rpow_pos_of_pos hpos α).ne']
    calc (1 / 2 : ℝ) * c_fac ^ α * (Rhi ^ N * (A_base ^ α) ^ N)
        = (1 / 2 : ℝ) * c_fac ^ α * (Rhi ^ N * (A_base ^ α) ^ N) *
            ((ballVol N) ^ (α - 1) * ((ballVol N) ^ α)⁻¹ * ballVol N) := by rw [hbv_cancel, mul_one]
      _ = (ballVol N) ^ (α - 1) * (c_fac ^ α * (A_base ^ α) ^ N * ((ballVol N) ^ α)⁻¹ *
            (1 / 2 * Rhi ^ N * ballVol N)) := by ring
  have hA_gt_M0 : M0 < I ^ (1 / (N : ℝ)) := by
    refine lt_of_lt_of_le hd_M0 ?_
    have h1 := Real.rpow_le_rpow (mul_nonneg hC0_pos.le (pow_nonneg (mul_nonneg hRhi_pos.le (Real.rpow_nonneg hA_pos.le α)) N))
      hI_ge (show 0 ≤ 1 / (N : ℝ) by positivity)
    refine le_trans (le_of_eq ?_) h1
    rw [Real.mul_rpow hC0_pos.le (pow_nonneg (mul_nonneg hRhi_pos.le (Real.rpow_nonneg hA_pos.le α)) N),
      ← Real.rpow_natCast _ N, ← Real.rpow_mul (mul_nonneg hRhi_pos.le (Real.rpow_nonneg hA_pos.le α)),
      mul_one_div_cancel hNpos.ne', Real.rpow_one]
  -- Convert `renyiPower α (iterConvDensity m f) / (n * renyiPower α f) = (I^(1/N))^(-2/(α-1)) / n < b`!
  have hrat_eq : renyiPower α (iterConvDensity m f) / ((n : ℝ) * renyiPower α f) =
      (I ^ (1 / (N : ℝ))) ^ (-(2 / (α - 1))) / (n : ℝ) := by
    rw [renyiPower_eq_rpow hN1 hα hfn, renyiPower_ballDensity hN1 zero_lt_one hα, one_pow, one_mul,
      ← div_div, div_right_comm]
    congr 1
    rw [← Real.rpow_mul hI_pos.le]
    have hexp_I : 1 / (N : ℝ) * -(2 / (α - 1)) = -(2 / ((N : ℝ) * (α - 1))) := by
      field_simp [hNpos.ne', hα1.ne']
    rw [hexp_I]
    dsimp only [I]
    rw [Real.mul_rpow (Real.rpow_pos_of_pos (ballVol_pos N) _).le (renyiNormPow_pos hα0 hfn).le,
      ← Real.rpow_mul (ballVol_pos N).le]
    have hexp_v : (α - 1) * -(2 / ((N : ℝ) * (α - 1))) = -(2 / (N : ℝ)) := by
      field_simp [hNpos.ne', hα1.ne']
    rw [hexp_v, Real.rpow_neg (ballVol_pos N).le, inv_mul_eq_div]
  rw [hrat_eq]
  have hpow_lt : (I ^ (1 / (N : ℝ))) ^ (-(2 / (α - 1))) < M0 ^ (-(2 / (α - 1))) := by
    rw [Real.rpow_neg (Real.rpow_pos_of_pos hI_pos _).le, Real.rpow_neg hM0_pos.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hM0_pos _)
      (Real.rpow_lt_rpow hM0_pos.le hA_gt_M0 (by positivity))
  exact ((div_lt_div_iff_of_pos_right hn0).mpr hpow_lt).trans hM0_val

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp
