import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Defs
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.ScalarLi
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.SharpYoung1DProof

/-!
# Multidimensional Sharp Young Inequality, Proposition 1, Proposition 2, and Lemma 3(2)

1. `minkowski_integral_ennreal`: Minkowski's integral inequality in `ℝ≥0∞` on `ℝ × (Fin d → ℝ)`.
2. `sharp_young_nd_conv`: `d`-dimensional Brascamp–Lieb–Beckner Sharp Young convolution
   inequality by induction on `d` using Fubini, Minkowski's integral inequality, and
   `sharp_young_1d_conv`.
3. `prop_young_holder` (**Proposition 1**): Young–Hölder R-EPI `N_α(f * g) ≥ K_α(λ) N_α(f)^λ N_α(g)^{1-λ}`,
   ratio-dependent Ram–Sason bound `R_1(f, g) ≥ c_RS(α, t) ≥ c_*(α)`, Li's power-sum R-EPI
   `R_{β_L(α)}(f, g) ≥ 1`, and strictness for continuous compactly supported densities.
4. `prop_tensorization` (**Proposition 2**): Full tensorization double inequalities
   `c_*(α) ≤ c_{kd}(α) ≤ c_d(α) ≤ 1` and `1 ≤ β_d(α) ≤ β_{kd}(α) ≤ β_L(α)`.
5. `lem_li_scalar_part2` (**Lemma 3(2)**): Endpoint-ratio exclusion `R_β(f, g) > 1` for
   `min(N_α(f), N_α(g)) / max(N_α(f), N_α(g)) ≤ τ(α, β_0)`.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

open InfoTheory InfoTheory.Problems.RenyiEntropyPowerSharp

/-! ## Section 1: Minkowski's integral inequality in `ℝ≥0∞` -/

/-- Minkowski's integral inequality in `ℝ≥0∞` for `1 < α` on `ℝ × (Fin d → ℝ)`. -/
theorem minkowski_integral_ennreal_measurable {d : ℕ} {α : ℝ} (hα : 1 < α)
    {F : ℝ × (Fin d → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z' : Fin d → ℝ, (∫⁻ y : ℝ, F (y, z')) ^ α) ^ (1 / α) ≤
      ∫⁻ y : ℝ, (∫⁻ z' : Fin d → ℝ, F (y, z') ^ α) ^ (1 / α) := by
  have hα0 : 0 < α := by linarith
  set r := α / (α - 1)
  have hr : 1 < r := by dsimp only [r]; rw [one_lt_div (by linarith)]; linarith
  have hr0 : 0 < r := by linarith
  have hconj : α.HolderConjugate r := by
    refine Real.holderConjugate_iff.mpr ⟨hα, ?_⟩
    dsimp only [r]; field_simp [hα0.ne', (by linarith : α - 1 ≠ 0)]; ring
  have h1r : 1 / r = 1 - 1 / α := by dsimp only [r]; field_simp [hα0.ne', (by linarith : α - 1 ≠ 0)]
  set G : (Fin d → ℝ) → ℝ≥0∞ := fun z' => ∫⁻ y : ℝ, F (y, z')
  have hG_meas : Measurable G := Measurable.lintegral_prod_left (f := Function.curry F) hF
  let B : ℕ → Set (Fin d → ℝ) := fun n => Set.univ.pi fun _ : Fin d => Icc (-(n : ℝ)) n
  have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun n =>
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hB_fin : ∀ n : ℕ, (volume : Measure (Fin d → ℝ)) (B n) < ⊤ := fun n => by
    change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) (B n) < ⊤
    rw [Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hduality : ∀ n : ℕ,
      (∫⁻ z' in B n, min (G z') n ^ α) ^ (1 / α) ≤
        ∫⁻ y : ℝ, (∫⁻ z' : Fin d → ℝ, F (y, z') ^ α) ^ (1 / α) := fun n => by
    set Gn : (Fin d → ℝ) → ℝ≥0∞ := (B n).indicator (fun z' => min (G z') n)
    set hn : (Fin d → ℝ) → ℝ≥0∞ := fun z' => Gn z' ^ (α - 1)
    have hGn_meas : Measurable Gn := (hG_meas.min measurable_const).indicator (hB_meas n)
    have hhn_meas : Measurable hn := hGn_meas.pow_const (α - 1)
    have hGn_pow : ∀ z', Gn z' ^ α = Gn z' * hn z' := fun z' => by
      dsimp only [hn]
      conv_lhs => rw [show α = 1 + (α - 1) by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith), ENNReal.rpow_one]
    have hhn_pow : ∀ z', hn z' ^ r = Gn z' ^ α := fun z' => by
      dsimp only [hn, r]
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ α (by linarith : α - 1 ≠ 0)]
    have hIn_lt : ∫⁻ z' : Fin d → ℝ, Gn z' ^ α < ⊤ := by
      have hle : ∀ z', Gn z' ^ α ≤ (B n).indicator (fun _ => ((n : ℝ≥0∞) ^ α)) z' := fun z' => by
        by_cases hz : z' ∈ B n
        · simp only [Gn, Set.indicator_of_mem hz]
          exact ENNReal.rpow_le_rpow (min_le_right _ _) hα0.le
        · simp only [Gn, Set.indicator_of_notMem hz, ENNReal.zero_rpow_of_pos hα0, le_rfl]
      refine lt_of_le_of_lt (lintegral_mono hle) ?_
      rw [lintegral_indicator (hB_meas n), setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hα0.le (ENNReal.natCast_ne_top n)) (hB_fin n)
    have hIn_eq : ∫⁻ z' in B n, min (G z') n ^ α = ∫⁻ z' : Fin d → ℝ, Gn z' ^ α := by
      rw [← lintegral_indicator (hB_meas n)]
      congr 1; funext z'
      by_cases hz : z' ∈ B n
      · simp [Gn, Set.indicator_of_mem hz]
      · simp [Gn, Set.indicator_of_notMem hz, ENNReal.zero_rpow_of_pos hα0]
    rw [hIn_eq]
    by_cases hIn0 : ∫⁻ z' : Fin d → ℝ, Gn z' ^ α = 0
    · rw [hIn0, ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
    have hstep1 : ∫⁻ z' : Fin d → ℝ, Gn z' ^ α ≤
        ∫⁻ y : ℝ, ∫⁻ z' : Fin d → ℝ, F (y, z') * hn z' := by
      have h1 : ∫⁻ z' : Fin d → ℝ, Gn z' ^ α ≤ ∫⁻ z' : Fin d → ℝ, G z' * hn z' := by
        refine lintegral_mono fun z' => ?_
        rw [hGn_pow z']
        refine mul_le_mul_left ?_ _
        by_cases hz : z' ∈ B n
        · simp only [Gn, Set.indicator_of_mem hz]; exact min_le_left _ _
        · simp only [Gn, Set.indicator_of_notMem hz]; exact zero_le
      refine h1.trans_eq ?_
      have hm_prod : Measurable (fun p : ℝ × (Fin d → ℝ) => F p * hn p.2) :=
        hF.mul (hhn_meas.comp measurable_snd)
      have hpull : ∀ z' : Fin d → ℝ, G z' * hn z' = ∫⁻ y : ℝ, F (y, z') * hn z' := fun z' => by
        dsimp only [G]
        exact (lintegral_mul_const (hn z') (hF.comp (measurable_id.prodMk measurable_const))).symm
      simp_rw [hpull]
      rw [← lintegral_prod_symm _ hm_prod.aemeasurable, lintegral_prod _ hm_prod.aemeasurable]
    have hstep2 : ∫⁻ y : ℝ, ∫⁻ z' : Fin d → ℝ, F (y, z') * hn z' ≤
        (∫⁻ y : ℝ, (∫⁻ z' : Fin d → ℝ, F (y, z') ^ α) ^ (1 / α)) *
        (∫⁻ z' : Fin d → ℝ, Gn z' ^ α) ^ (1 / r) := by
      have hinner : ∀ y : ℝ, ∫⁻ z' : Fin d → ℝ, F (y, z') * hn z' ≤
          (∫⁻ z' : Fin d → ℝ, F (y, z') ^ α) ^ (1 / α) * (∫⁻ z' : Fin d → ℝ, Gn z' ^ α) ^ (1 / r) :=
        fun y => by
          have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := (volume : Measure (Fin d → ℝ)))
            (f := fun z' => F (y, z')) (g := hn) hconj
            (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable hhn_meas.aemeasurable
          have heq_r : (fun z' : Fin d → ℝ => hn z' ^ r) = fun z' => Gn z' ^ α := funext hhn_pow
          rw [heq_r] at hhol
          exact hhol
      refine (lintegral_mono hinner).trans_eq ?_
      have hm_y : AEMeasurable (fun y : ℝ => (∫⁻ z' : Fin d → ℝ, F (y, z') ^ α) ^ (1 / α)) volume :=
        ((hF.pow_const α).lintegral_prod_right.pow_const (1 / α)).aemeasurable
      exact lintegral_mul_const'' _ hm_y
    have htot := hstep1.trans hstep2
    set S := ∫⁻ z' : Fin d → ℝ, Gn z' ^ α
    have hS_pos : 0 < S := pos_iff_ne_zero.mpr hIn0
    have hS_ne_top : S ≠ ⊤ := hIn_lt.ne
    have hS_split : S = S ^ (1 / α) * S ^ (1 / r) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), h1r]
      have : 1 / α + (1 - 1 / α) = 1 := by ring
      rw [this, ENNReal.rpow_one]
    have hSr_pos : S ^ (1 / r) ≠ 0 := (ENNReal.rpow_pos hS_pos hS_ne_top).ne'
    have hSr_top : S ^ (1 / r) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hS_ne_top
    conv_lhs at htot => rw [hS_split]
    exact (ENNReal.mul_le_mul_iff_left hSr_pos hSr_top).mp htot
  -- Monotone convergence as `n → ∞`
  have hmono_int : Tendsto (fun n : ℕ => ∫⁻ z' in B n, min (G z') n ^ α) atTop
      (𝓝 (∫⁻ z' : Fin d → ℝ, G z' ^ α)) := by
    have heq : ∀ n : ℕ, ∫⁻ z' in B n, min (G z') n ^ α =
        ∫⁻ z' : Fin d → ℝ, (B n).indicator (fun w => min (G w) n ^ α) z' := fun n =>
      (lintegral_indicator (hB_meas n) _).symm
    simp_rw [heq]
    have hlim_pt : ∀ z' : Fin d → ℝ, Tendsto (fun n : ℕ =>
        (B n).indicator (fun w => min (G w) n ^ α) z') atTop (𝓝 (G z' ^ α)) := fun z' => by
      have hmax : ∃ N : ℕ, ∀ i : Fin d, |z' i| < (N : ℝ) := by
        obtain ⟨N, hN⟩ := exists_nat_gt (∑ i : Fin d, |z' i|)
        refine ⟨N, fun i => lt_of_le_of_lt ?_ hN⟩
        exact Finset.single_le_sum (fun j _ => abs_nonneg (z' j)) (Finset.mem_univ i)
      obtain ⟨N, hN⟩ := hmax
      have hmin : Tendsto (fun n : ℕ => min (G z') (n : ℝ≥0∞)) atTop (𝓝 (G z')) := by
        simpa using tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top
      have hrpow := (ENNReal.continuous_rpow_const (y := α)).continuousAt.tendsto.comp hmin
      refine hrpow.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hz : z' ∈ B n := by
        intro i _
        have h1 : |z' i| < (n : ℝ) := lt_of_lt_of_le (hN i) (Nat.cast_le.mpr hn)
        exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
      simp [Set.indicator_of_mem hz]
    have hmon : Monotone (fun n : ℕ => fun z' : Fin d → ℝ =>
        (B n).indicator (fun w => min (G w) n ^ α) z') := by
      intro m n hmn z'
      by_cases hm : z' ∈ B m
      · have hn : z' ∈ B n := fun i _ =>
          ⟨by linarith [(hm i trivial).1, (Nat.cast_le (α := ℝ)).mpr hmn],
           by linarith [(hm i trivial).2, (Nat.cast_le (α := ℝ)).mpr hmn]⟩
        simp only [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
        exact ENNReal.rpow_le_rpow (min_le_min le_rfl (Nat.cast_le.mpr hmn)) hα0.le
      · simp only [Set.indicator_of_notMem hm]; exact zero_le
    have hm_n : ∀ n : ℕ, Measurable (fun z' : Fin d → ℝ =>
        (B n).indicator (fun w => min (G w) n ^ α) z') := fun n =>
      ((hG_meas.min measurable_const).pow_const α).indicator (hB_meas n)
    have hiSup_int : ⨆ n : ℕ, ∫⁻ z' : Fin d → ℝ, (B n).indicator (fun w => min (G w) n ^ α) z' =
        ∫⁻ z' : Fin d → ℝ, G z' ^ α := by
      rw [← lintegral_iSup hm_n hmon]
      congr 1; funext z'
      exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn => hmon hmn z') (hlim_pt z')
    rw [← hiSup_int]
    exact tendsto_atTop_iSup fun m n hmn => lintegral_mono (hmon hmn)
  have hrpow_lim := (ENNReal.continuous_rpow_const (y := 1 / α)).continuousAt.tendsto.comp hmono_int
  exact le_of_tendsto hrpow_lim (Eventually.of_forall hduality)

/-! ## Section 2: `d`-dimensional Sharp Young convolution inequality -/

/-- `d`-dimensional Sharp Young convolution inequality in `ℝ≥0∞` (measurable form),
proved by induction on `d` using Fubini, Minkowski's integral inequality, and `sharp_young_1d_conv`. -/
theorem sharp_young_nd_conv_measurable :
    ∀ (d : ℕ) {p q α : ℝ}, 1 < p → 1 < q → 1 < α → 1 / p + 1 / q = 1 + 1 / α →
      ∀ {f g : (Fin d → ℝ) → ℝ≥0∞}, Measurable f → Measurable g →
        (∫⁻ z : Fin d → ℝ, (∫⁻ y : Fin d → ℝ, f y * g (z - y)) ^ α) ^ (1 / α) ≤
          ENNReal.ofReal ((youngConst p * youngConst q / youngConst α) ^ d) *
          (∫⁻ x : Fin d → ℝ, f x ^ p) ^ (1 / p) * (∫⁻ y : Fin d → ℝ, g y ^ q) ^ (1 / q)
  | 0, p, q, α, hp, hq, hα, _, f, g, _, _ => by
    have hp0 : 0 < p := by linarith
    have hq0 : 0 < q := by linarith
    have hα0 : 0 < α := by linarith
    have hvol0 : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 := by
      ext s hs
      by_cases h0 : (0 : Fin 0 → ℝ) ∈ s
      · have hs_univ : s = Set.univ := Set.eq_univ_iff_forall.mpr fun x => Subsingleton.elim x 0 ▸ h0
        have h1 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
          have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ : Fin 0 => (Set.univ : Set ℝ)) := by
            ext x; simp
          rw [hpi]
          change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) (Set.univ.pi fun _ => Set.univ) = 1
          rw [Measure.pi_pi]; simp
        rw [hs_univ, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _), h1]; rfl
      · have hs_empty : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => h0 (Subsingleton.elim x 0 ▸ hx)
        rw [hs_empty, measure_empty, measure_empty]
    simp only [hvol0, lintegral_dirac, pow_zero, ENNReal.ofReal_one, one_mul, sub_self]
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hα0.ne', ENNReal.rpow_one,
      ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
      ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  | d + 1, p, q, α, hp, hq, hα, hsum, f, g, hf, hg => by
    have hp0 : 0 < p := by linarith
    have hq0 : 0 < q := by linarith
    have hα0 : 0 < α := by linarith
    let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmp_symm : MeasurePreserving e.symm (volume.prod volume) volume := hmp.symm
    let f' : ℝ × (Fin d → ℝ) → ℝ≥0∞ := f ∘ e.symm
    let g' : ℝ × (Fin d → ℝ) → ℝ≥0∞ := g ∘ e.symm
    have hf' : Measurable f' := hf.comp e.symm.measurable
    have hg' : Measurable g' := hg.comp e.symm.measurable
    have he_sub : ∀ (z0 y0 : ℝ) (z' y' : Fin d → ℝ),
        e.symm (z0, z') - e.symm (y0, y') = e.symm (z0 - y0, z' - y') := by
      intro z0 y0 z' y'
      funext i
      refine Fin.cases ?_ ?_ i <;> simp [e, MeasurableEquiv.piFinSuccAbove]
    -- Rewrite the `d + 1` integral via `e.symm`
    have hconv_eq : ∀ (z0 : ℝ) (z' : Fin d → ℝ),
        (∫⁻ y : Fin (d + 1) → ℝ, f y * g (e.symm (z0, z') - y)) =
          ∫⁻ y0 : ℝ, ∫⁻ y' : Fin d → ℝ, f' (y0, y') * g' (z0 - y0, z' - y') := fun z0 z' => by
      rw [← hmp_symm.lintegral_comp_emb e.symm.measurableEmbedding]
      have heq : (fun p : ℝ × (Fin d → ℝ) => f (e.symm p) * g (e.symm (z0, z') - e.symm p)) =
          fun p => f' p * g' (z0 - p.1, z' - p.2) := by
        funext ⟨y0, y'⟩; dsimp only [f', g', Function.comp_def]; rw [he_sub]
      rw [heq]
      have hm : Measurable (fun p : ℝ × (Fin d → ℝ) => f' p * g' (z0 - p.1, z' - p.2)) :=
        hf'.mul (hg'.comp ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))
      exact lintegral_prod _ hm.aemeasurable
    have hlhs_eq : ∫⁻ z : Fin (d + 1) → ℝ, (∫⁻ y : Fin (d + 1) → ℝ, f y * g (z - y)) ^ α =
        ∫⁻ z0 : ℝ, ∫⁻ z' : Fin d → ℝ,
          (∫⁻ y0 : ℝ, ∫⁻ y' : Fin d → ℝ, f' (y0, y') * g' (z0 - y0, z' - y')) ^ α := by
      rw [← hmp_symm.lintegral_comp_emb e.symm.measurableEmbedding]
      have heq : (fun p : ℝ × (Fin d → ℝ) => (∫⁻ y : Fin (d + 1) → ℝ, f y * g (e.symm p - y)) ^ α) =
          fun p => (∫⁻ y0 : ℝ, ∫⁻ y' : Fin d → ℝ, f' (y0, y') * g' (p.1 - y0, p.2 - y')) ^ α := by
        funext ⟨z0, z'⟩; rw [hconv_eq]
      rw [heq]
      have hm_inner : Measurable (fun q : (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)) =>
          f' q.2 * g' (q.1.1 - q.2.1, q.1.2 - q.2.2)) :=
        (hf'.comp measurable_snd).mul
          (hg'.comp (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).prodMk
            ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd))))
      have hm_outer : Measurable (fun p : ℝ × (Fin d → ℝ) =>
          (∫⁻ y0 : ℝ, ∫⁻ y' : Fin d → ℝ, f' (y0, y') * g' (p.1 - y0, p.2 - y')) ^ α) := by
        have h1 : ∀ p : ℝ × (Fin d → ℝ),
            (∫⁻ y0 : ℝ, ∫⁻ y' : Fin d → ℝ, f' (y0, y') * g' (p.1 - y0, p.2 - y')) =
              ∫⁻ q : ℝ × (Fin d → ℝ), f' q * g' (p.1 - q.1, p.2 - q.2) ∂(volume.prod volume) := fun p =>
          (lintegral_prod _ (hm_inner.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
        simp_rw [h1]
        exact (hm_inner.lintegral_prod_right).pow_const α
      exact lintegral_prod _ hm_outer.aemeasurable
    -- Define 1D slice norms `u y0 = ‖f'(y0, ·)‖_{L^p}` and `v y0 = ‖g'(y0, ·)‖_{L^q}`
    set u : ℝ → ℝ≥0∞ := fun y0 => (∫⁻ y' : Fin d → ℝ, f' (y0, y') ^ p) ^ (1 / p)
    set v : ℝ → ℝ≥0∞ := fun y0 => (∫⁻ y' : Fin d → ℝ, g' (y0, y') ^ q) ^ (1 / q)
    have hu_meas : Measurable u := ((hf'.pow_const p).lintegral_prod_right).pow_const (1 / p)
    have hv_meas : Measurable v := ((hg'.pow_const q).lintegral_prod_right).pow_const (1 / q)
    set C1 : ℝ := youngConst p * youngConst q / youngConst α
    have hC1_nn : 0 ≤ C1 := div_nonneg (mul_nonneg (youngConst_pos hp).le (youngConst_pos hq).le)
      (youngConst_pos hα).le
    -- For each fixed `z0`, bound the `L^α(z')` norm using Minkowski + IH in `d` dimensions!
    have hslice : ∀ z0 : ℝ,
        (∫⁻ z' : Fin d → ℝ,
          (∫⁻ y0 : ℝ, ∫⁻ y' : Fin d → ℝ, f' (y0, y') * g' (z0 - y0, z' - y')) ^ α) ^ (1 / α) ≤
        ENNReal.ofReal (C1 ^ d) * ∫⁻ y0 : ℝ, u y0 * v (z0 - y0) := fun z0 => by
      let Fz : ℝ × (Fin d → ℝ) → ℝ≥0∞ := fun p =>
        ∫⁻ y' : Fin d → ℝ, f' (p.1, y') * g' (z0 - p.1, p.2 - y')
      have hFz_meas : Measurable Fz := by
        have hm : Measurable (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) =>
            f' (q.1.1, q.2) * g' (z0 - q.1.1, q.1.2 - q.2)) :=
          (hf'.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
            (hg'.comp ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
              ((measurable_snd.comp measurable_fst).sub measurable_snd)))
        exact hm.lintegral_prod_right
      have hmink := minkowski_integral_ennreal_measurable hα hFz_meas
      refine hmink.trans ?_
      have hih : ∀ y0 : ℝ,
          (∫⁻ z' : Fin d → ℝ, Fz (y0, z') ^ α) ^ (1 / α) ≤
            ENNReal.ofReal (C1 ^ d) * (u y0 * v (z0 - y0)) := fun y0 => by
        have hsy_d := sharp_young_nd_conv_measurable d hp hq hα hsum
          (f := fun y' => f' (y0, y')) (g := fun y' => g' (z0 - y0, y'))
          (hf'.comp (measurable_const.prodMk measurable_id))
          (hg'.comp (measurable_const.prodMk measurable_id))
        dsimp only [Fz, u, v, C1]
        rw [← mul_assoc]
        exact hsy_d
      refine (lintegral_mono hih).trans_eq ?_
      exact lintegral_const_mul _ (hu_meas.mul (hv_meas.comp (measurable_const.sub measurable_id)))
    -- Raise `hslice` to `α`, integrate over `z0`, and apply `sharp_young_1d_conv`!
    have hstep : ∫⁻ z0 : ℝ, ∫⁻ z' : Fin d → ℝ,
        (∫⁻ y0 : ℝ, ∫⁻ y' : Fin d → ℝ, f' (y0, y') * g' (z0 - y0, z' - y')) ^ α ≤
        ENNReal.ofReal (C1 ^ d) ^ α * ∫⁻ z0 : ℝ, (∫⁻ y0 : ℝ, u y0 * v (z0 - y0)) ^ α := by
      have hpt : ∀ z0 : ℝ,
          ∫⁻ z' : Fin d → ℝ,
            (∫⁻ y0 : ℝ, ∫⁻ y' : Fin d → ℝ, f' (y0, y') * g' (z0 - y0, z' - y')) ^ α ≤
          ENNReal.ofReal (C1 ^ d) ^ α * (∫⁻ y0 : ℝ, u y0 * v (z0 - y0)) ^ α := fun z0 => by
        have hpow := ENNReal.rpow_le_rpow (hslice z0) hα0.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hα0.ne', ENNReal.rpow_one,
          ENNReal.mul_rpow_of_nonneg _ _ hα0.le] at hpow
        exact hpow
      refine (lintegral_mono hpt).trans_eq ?_
      have hm_uv : Measurable (fun z0 : ℝ => (∫⁻ y0 : ℝ, u y0 * v (z0 - y0)) ^ α) := by
        have hm : Measurable (fun q : ℝ × ℝ => u q.2 * v (q.1 - q.2)) :=
          (hu_meas.comp measurable_snd).mul (hv_meas.comp (measurable_fst.sub measurable_snd))
        exact (hm.lintegral_prod_right).pow_const α
      exact lintegral_const_mul _ hm_uv
    rw [hlhs_eq]
    refine (ENNReal.rpow_le_rpow hstep (by positivity)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hα0.ne', ENNReal.rpow_one]
    have h1d := sharp_young_1d_conv hp hq hα hsum hu_meas.aemeasurable hv_meas.aemeasurable
    have hmul := mul_le_mul_right h1d (ENNReal.ofReal (C1 ^ d))
    refine hmul.trans_eq ?_
    have hu_norm : (∫⁻ x : ℝ, u x ^ p) ^ (1 / p) = (∫⁻ x : Fin (d + 1) → ℝ, f x ^ p) ^ (1 / p) := by
      congr 1
      have hu_p : ∀ x : ℝ, u x ^ p = ∫⁻ y' : Fin d → ℝ, f' (x, y') ^ p := fun x => by
        dsimp only [u]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      simp_rw [hu_p]
      rw [← lintegral_prod _ (hf'.pow_const p).aemeasurable]
      change (∫⁻ z : ℝ × (Fin d → ℝ), (fun x => f x ^ p) (e.symm z) ∂(volume.prod volume)) = _
      exact hmp_symm.lintegral_comp_emb e.symm.measurableEmbedding (fun x => f x ^ p)
    have hv_norm : (∫⁻ y : ℝ, v y ^ q) ^ (1 / q) = (∫⁻ y : Fin (d + 1) → ℝ, g y ^ q) ^ (1 / q) := by
      congr 1
      have hv_q : ∀ y : ℝ, v y ^ q = ∫⁻ y' : Fin d → ℝ, g' (y, y') ^ q := fun y => by
        dsimp only [v]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      simp_rw [hv_q]
      rw [← lintegral_prod _ (hg'.pow_const q).aemeasurable]
      change (∫⁻ z : ℝ × (Fin d → ℝ), (fun y => g y ^ q) (e.symm z) ∂(volume.prod volume)) = _
      exact hmp_symm.lintegral_comp_emb e.symm.measurableEmbedding (fun y => g y ^ q)
    rw [hu_norm, hv_norm, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hC1_nn d),
      ← pow_succ]

/-- `d`-dimensional Sharp Young convolution inequality in `ℝ≥0∞` for `AEMeasurable` functions. -/
theorem sharp_young_nd_conv {d : ℕ} {p q α : ℝ} (hp : 1 < p) (hq : 1 < q) (hα : 1 < α)
    (hsum : 1 / p + 1 / q = 1 + 1 / α)
    {f g : (Fin d → ℝ) → ℝ≥0∞} (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    (∫⁻ z : Fin d → ℝ, (∫⁻ y : Fin d → ℝ, f y * g (z - y)) ^ α) ^ (1 / α) ≤
      ENNReal.ofReal ((youngConst p * youngConst q / youngConst α) ^ d) *
      (∫⁻ x : Fin d → ℝ, f x ^ p) ^ (1 / p) * (∫⁻ y : Fin d → ℝ, g y ^ q) ^ (1 / q) := by
  let f₀ := hf.mk f
  let g₀ := hg.mk g
  have hf_eq : f =ᵐ[volume] f₀ := hf.ae_eq_mk
  have hg_eq : g =ᵐ[volume] g₀ := hg.ae_eq_mk
  have hconv_eq : ∀ z : Fin d → ℝ,
      (∫⁻ y : Fin d → ℝ, f y * g (z - y)) = ∫⁻ y : Fin d → ℝ, f₀ y * g₀ (z - y) := fun z => by
    refine lintegral_congr_ae ?_
    have hmp_sub : MeasurePreserving (fun y : Fin d → ℝ => z - y) volume volume := by
      have h1 := (measurePreserving_add_left (volume : Measure (Fin d → ℝ)) z).comp
        (Measure.measurePreserving_neg (volume : Measure (Fin d → ℝ)))
      simpa [Function.comp_def, sub_eq_add_neg] using h1
    have hg_sub : (fun y => g (z - y)) =ᵐ[volume] (fun y => g₀ (z - y)) :=
      hmp_sub.quasiMeasurePreserving.ae_eq_comp hg_eq
    filter_upwards [hf_eq, hg_sub] with y hy1 hy2
    rw [hy1, hy2]
  have hf_int : ∫⁻ x : Fin d → ℝ, f x ^ p = ∫⁻ x : Fin d → ℝ, f₀ x ^ p :=
    lintegral_congr_ae (hf_eq.mono fun x hx => by dsimp only; rw [hx])
  have hg_int : ∫⁻ y : Fin d → ℝ, g y ^ q = ∫⁻ y : Fin d → ℝ, g₀ y ^ q :=
    lintegral_congr_ae (hg_eq.mono fun y hy => by dsimp only; rw [hy])
  simp_rw [hconv_eq]
  rw [hf_int, hg_int]
  exact sharp_young_nd_conv_measurable d hp hq hα hsum hf.measurable_mk hg.measurable_mk

/-! ## Section 3: Exact constant identity and Hölder interpolation -/

/-- Exact identity relating the Beckner–Brascamp–Lieb constant `(C_p C_q / C_α)^{-2α/(α-1)}`
to the Ram–Sason–Li kernel `K_α(λ)`. -/
lemma youngConst_ratio_rpow_eq_kernelK {α lam : ℝ} (hα : 1 < α)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    let a := 1 - 1 / α
    let p := 1 / (1 - a * lam)
    let q := 1 / (1 - a * (1 - lam))
    (youngConst p * youngConst q / youngConst α) ^ (-(2 * α / (α - 1))) = kernelK α lam := by
  intro a p q
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have ha0 : 0 < a := aParam_pos hα
  have ha1 : a < 1 := aParam_lt_one hα
  have h1al : 0 < 1 - a * lam := one_sub_aParam_mul_pos hα hlam1.le
  have h1al1 : 0 < 1 - a * (1 - lam) := one_sub_aParam_mul_pos hα (by linarith)
  have hp : 1 < p := by dsimp only [p]; rw [one_lt_div h1al]; nlinarith
  have hq : 1 < q := by dsimp only [q]; rw [one_lt_div h1al1]; nlinarith
  have hC_pos : 0 < youngConst p * youngConst q / youngConst α :=
    div_pos (mul_pos (youngConst_pos hp) (youngConst_pos hq)) (youngConst_pos hα)
  have hlog_C : ∀ {s : ℝ}, 1 < s →
      Real.log (youngConst s) = (1 / 2) * ((1 / s) * Real.log s + (1 - 1 / s) * Real.log (1 - 1 / s)) := by
    intro s hs
    have hs0 : 0 < s := by linarith
    have hs1 : 0 < s - 1 := by linarith
    have hsp : 0 < s / (s - 1) := div_pos hs0 hs1
    have h1ms : 0 < 1 - 1 / s := by rw [sub_pos]; exact (div_lt_one hs0).mpr hs
    have h1ms_eq : 1 - 1 / s = (s - 1) / s := by field_simp [hs0.ne']
    have hsp_inv : (s / (s - 1))⁻¹ = 1 - 1 / s := by rw [h1ms_eq, inv_div]
    unfold youngConst
    rw [Real.log_rpow (div_pos (Real.rpow_pos_of_pos hs0 _) (Real.rpow_pos_of_pos hsp _)),
      Real.log_div (Real.rpow_pos_of_pos hs0 _).ne' (Real.rpow_pos_of_pos hsp _).ne',
      Real.log_rpow hs0, Real.log_rpow hsp]
    have hlog_sp : Real.log (s / (s - 1)) = -Real.log (1 - 1 / s) := by
      rw [← hsp_inv, Real.log_inv, neg_neg]
    have hexp_sp : 1 / (s / (s - 1)) = 1 - 1 / s := by rw [one_div, hsp_inv]
    rw [hlog_sp, hexp_sp]; ring
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (Real.rpow_pos_of_pos hC_pos _))
    (Set.mem_Ioi.2 (kernelK_pos α lam)) ?_
  rw [Real.log_rpow hC_pos, Real.log_div (mul_pos (youngConst_pos hp) (youngConst_pos hq)).ne' (youngConst_pos hα).ne',
    Real.log_mul (youngConst_pos hp).ne' (youngConst_pos hq).ne',
    hlog_C hp, hlog_C hq, hlog_C hα, log_kernelK]
  have hp_inv : 1 / p = 1 - a * lam := by dsimp only [p]; rw [one_div_one_div]
  have hq_inv : 1 / q = 1 - a * (1 - lam) := by dsimp only [q]; rw [one_div_one_div]
  have h1p : 1 - (1 - a * lam) = a * lam := by ring
  have h1q : 1 - (1 - a * (1 - lam)) = a * (1 - lam) := by ring
  have h1α : 1 - 1 / α = a := rfl
  have hα_inv : 1 / α = 1 - a := by dsimp only [a]; ring
  have hlog_p : Real.log p = -Real.log (1 - a * lam) := by
    dsimp only [p]; rw [one_div, Real.log_inv]
  have hlog_q : Real.log q = -Real.log (1 - a * (1 - lam)) := by
    dsimp only [q]; rw [one_div, Real.log_inv]
  have hlog_α : Real.log α = -Real.log (1 - a) := by
    have : 1 - a = α⁻¹ := by dsimp only [a]; rw [one_div]; ring
    rw [this, Real.log_inv, neg_neg]
  rw [hp_inv, hq_inv, h1p, h1q, h1α, hα_inv, hlog_p, hlog_q, hlog_α,
    Real.log_mul ha0.ne' hlam0.ne', Real.log_mul ha0.ne' (by linarith : 1 - lam ≠ 0)]
  have hfactor : -(2 * α / (α - 1)) = -(2 / a) := by
    dsimp only [a]; field_simp [hα0.ne', hα1.ne']
  rw [hfactor]
  unfold binEnt defectD gammaAux
  simp_rw [show 1 - 1 / α = a from rfl]
  simp only [mul_zero, sub_zero, Real.log_one, mul_zero, zero_add, mul_one]
  field_simp [ha0.ne']
  ring

/-- Hölder interpolation for a probability density `f`:
for `1 < p < α` with `p = 1 / (1 - a λ)` (`a = 1 - 1/α`, `λ ∈ (0, 1)`),
`(∫ f^p)^(1/p) ≤ (∫ f^α)^(λ/α)`. -/
lemma density_Lp_le_LAlpha_rpow {d : ℕ} {α lam : ℝ} (hα : 1 < α)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {f : Density d} (hf : HasFiniteRenyiEntropy α f) :
    let a := 1 - 1 / α
    let p := 1 / (1 - a * lam)
    (∫⁻ x : Fin d → ℝ, ENNReal.ofReal (f.pdf x) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal ((renyiLAlpha α f) ^ lam) := by
  intro a p
  have hα0 : 0 < α := by linarith
  have ha0 : 0 < a := aParam_pos hα
  have h1al : 0 < 1 - a * lam := one_sub_aParam_mul_pos hα hlam1.le
  have hp : 1 < p := by dsimp only [p]; rw [one_lt_div h1al]; nlinarith
  have hp0 : 0 < p := by linarith
  have hp_lt_α : p < α := by
    dsimp only [p]
    rw [div_lt_iff₀ h1al]
    have : 1 - a * lam = (1 - lam) + lam / α := by dsimp only [a]; field_simp [hα0.ne']; ring
    rw [this]; nlinarith [mul_pos (show 0 < 1 - lam by linarith) (show 0 < α - 1 by linarith),
      mul_div_cancel₀ lam hα0.ne']
  set θ := (p - 1) / (α - 1)
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1θ : 0 < 1 - θ := by linarith
  have hconj : (1 / (1 - θ)).HolderConjugate (1 / θ) := by
    refine Real.holderConjugate_iff.mpr ⟨(one_lt_div h1θ).mpr (by linarith), ?_⟩
    rw [one_div, inv_inv, one_div, inv_inv]; ring
  have hdecomp : ∀ x : Fin d → ℝ,
      ENNReal.ofReal (f.pdf x) ^ p =
        ENNReal.ofReal (f.pdf x) ^ (1 - θ) * ENNReal.ofReal (f.pdf x) ^ (α * θ) := fun x => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ h1θ.le (by positivity)]
    congr 1; dsimp only [θ]; field_simp [(by linarith : α - 1 ≠ 0)]; ring
  simp_rw [hdecomp]
  have hm1 : AEMeasurable (fun x : Fin d → ℝ => ENNReal.ofReal (f.pdf x) ^ (1 - θ)) volume :=
    f.integrable.aemeasurable.ennreal_ofReal.pow_const _
  have hm2 : AEMeasurable (fun x : Fin d → ℝ => ENNReal.ofReal (f.pdf x) ^ (α * θ)) volume :=
    f.integrable.aemeasurable.ennreal_ofReal.pow_const _
  have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure (Fin d → ℝ)) hconj hm1 hm2
  have h1_eq : (∫⁻ x : Fin d → ℝ, (ENNReal.ofReal (f.pdf x) ^ (1 - θ)) ^ (1 / (1 - θ))) = 1 := by
    have hsimp : ∀ x, (ENNReal.ofReal (f.pdf x) ^ (1 - θ)) ^ (1 / (1 - θ)) = ENNReal.ofReal (f.pdf x) :=
      fun x => by rw [← ENNReal.rpow_mul, mul_one_div_cancel h1θ.ne', ENNReal.rpow_one]
    simp_rw [hsimp]
    rw [← ofReal_integral_eq_lintegral_ofReal f.integrable (Eventually.of_forall f.nonneg),
      f.integral_one, ENNReal.ofReal_one]
  have h2_eq : (∫⁻ x : Fin d → ℝ, (ENNReal.ofReal (f.pdf x) ^ (α * θ)) ^ (1 / θ)) =
      ENNReal.ofReal (renyiNormPow α f) := by
    have hsimp : ∀ x, (ENNReal.ofReal (f.pdf x) ^ (α * θ)) ^ (1 / θ) = ENNReal.ofReal ((f.pdf x) ^ α) :=
      fun x => by
        rw [← ENNReal.rpow_mul, mul_assoc, mul_one_div_cancel hθ0.ne', mul_one,
          ENNReal.ofReal_rpow_of_nonneg (f.nonneg x) hα0.le]
    simp_rw [hsimp]
    rw [← ofReal_integral_eq_lintegral_ofReal hf
      (Eventually.of_forall fun x => Real.rpow_nonneg (f.nonneg x) α)]
    rfl
  rw [h1_eq, h2_eq, ENNReal.one_rpow, one_mul, one_div_one_div] at hhol
  refine (ENNReal.rpow_le_rpow hhol (by positivity)).trans_eq ?_
  rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (renyiNormPow_nonneg α f) (by positivity)]
  unfold renyiLAlpha
  rw [← Real.rpow_mul (renyiNormPow_nonneg α f)]
  congr 2
  have hθp : θ * (1 / p) = lam / α := by
    calc θ * (1 / p) = (1 - 1 / p) / (α - 1) := by
          dsimp only [θ]; field_simp [hp0.ne', (by linarith : α - 1 ≠ 0)]
      _ = (a * lam) / (α - 1) := by dsimp only [p]; rw [one_div_one_div]; ring
      _ = lam / α := by dsimp only [a]; field_simp [hα0.ne', (by linarith : α - 1 ≠ 0)]
  rw [hθp]; ring

/-- Strict Hölder interpolation for a continuous compactly supported probability density `f`
in `d ≥ 1` dimensions: `(∫ f^p)^(1/p) < (∫ f^α)^(λ/α)`. -/
lemma density_Lp_lt_LAlpha_rpow_of_continuous_hasCompactSupport {d : ℕ} (hd : 1 ≤ d)
    {α lam : ℝ} (hα : 1 < α) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {f : Density d} (hf : HasFiniteRenyiEntropy α f)
    (hfc : Continuous f.pdf) (hfcs : HasCompactSupport f.pdf) :
    let a := 1 - 1 / α
    let p := 1 / (1 - a * lam)
    (∫⁻ x : Fin d → ℝ, ENNReal.ofReal (f.pdf x) ^ p) ^ (1 / p) <
      ENNReal.ofReal ((renyiLAlpha α f) ^ lam) := by
  intro a p
  have hα0 : 0 < α := by linarith
  have ha0 : 0 < a := aParam_pos hα
  have h1al : 0 < 1 - a * lam := one_sub_aParam_mul_pos hα hlam1.le
  have hp : 1 < p := by dsimp only [p]; rw [one_lt_div h1al]; nlinarith
  have hp0 : 0 < p := by linarith
  have hp_lt_α : p < α := by
    dsimp only [p]
    rw [div_lt_iff₀ h1al]
    have : 1 - a * lam = (1 - lam) + lam / α := by dsimp only [a]; field_simp [hα0.ne']; ring
    rw [this]; nlinarith [mul_pos (show 0 < 1 - lam by linarith) (show 0 < α - 1 by linarith),
      mul_div_cancel₀ lam hα0.ne']
  set θ := (p - 1) / (α - 1)
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1θ : 0 < 1 - θ := by linarith
  -- By Young's inequality with strict convexity, for `c := (∫ f^α)^{1/(α-1)} > 0`:
  -- `f(x)^p ≤ (1 - θ) c^{p-1} f(x) + θ c^{p-α} f(x)^α`, with STRICT inequality whenever `f(x) > 0` and `f(x) ≠ c`!
  -- Integrating gives `∫ f^p ≤ (∫ f^α)^θ`, with strict inequality if `{x | 0 < f(x) ∧ f(x) ≠ c}` has positive measure!
  -- Since `f` is continuous with compact support and `∫ f = 1`, `f` attains a maximum `M > 0`, vanishes outside a ball,
  -- so by connectedness of `ℝ^d` (for `d ≥ 1`), `f` takes values strictly between `0` and `min(M, c)`, giving a nonempty open set!
  have hM_exists : ∃ x0 : Fin d → ℝ, 0 < f.pdf x0 := by
    by_contra hall
    push Not at hall
    have h0 : f.pdf = 0 := funext fun x => le_antisymm (hall x) (f.nonneg x)
    have : ∫ x : Fin d → ℝ, f.pdf x = 0 := by rw [h0]; simp
    linarith [f.integral_one]
  obtain ⟨x0, hx0⟩ := hM_exists
  have hzero_exists : ∃ x1 : Fin d → ℝ, f.pdf x1 = 0 := by
    have hbdd : Bornology.IsBounded (tsupport f.pdf) := hfcs.isBounded
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Fin d → ℝ)
    let x1 : Fin d → ℝ := fun _ => max R 0 + 1
    refine ⟨x1, ?_⟩
    by_contra hne
    have hmem : x1 ∈ Metric.closedBall (0 : Fin d → ℝ) R := hR (subset_tsupport f.pdf hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hi0 : (⟨0, hd⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
    have hnorm : ‖x1 ⟨0, hd⟩‖ ≤ ‖x1‖ := norm_le_pi_norm x1 ⟨0, hd⟩
    have hval : ‖x1 ⟨0, hd⟩‖ = max R 0 + 1 := by
      simp only [x1, Real.norm_eq_abs, abs_of_pos (by linarith [le_max_right R 0] : 0 < max R 0 + 1)]
    linarith [le_max_left R 0]
  obtain ⟨x1, hx1⟩ := hzero_exists
  set Iα := renyiNormPow α f
  have hIα_pos : 0 < Iα := renyiNormPow_pos hα0 hf
  set c := Iα ^ (1 / (α - 1))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hIα_pos _
  -- Pick target value `v ∈ (0, min (f.pdf x0) c)` so `0 < v < c` and `v ∈ Ioo (f.pdf x1) (f.pdf x0)`
  set v := min (f.pdf x0) c / 2
  have hv_pos : 0 < v := div_pos (lt_min hx0 hc_pos) (by norm_num)
  have hv_lt_c : v < c := by dsimp only [v]; linarith [min_le_right (f.pdf x0) c, hc_pos]
  have hv_lt_x0 : v < f.pdf x0 := by dsimp only [v]; linarith [min_le_left (f.pdf x0) c, hx0]
  -- By IVT along the segment `t ↦ (1 - t) • x1 + t • x0`, there is `x2` with `f.pdf x2 = v`!
  have hseg : ContinuousOn (fun t : ℝ => f.pdf ((1 - t) • x1 + t • x0)) (Icc 0 1) :=
    (hfc.comp (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))).continuousOn
  have hv_mem : v ∈ Icc (f.pdf ((1 - (0 : ℝ)) • x1 + (0 : ℝ) • x0))
      (f.pdf ((1 - (1 : ℝ)) • x1 + (1 : ℝ) • x0)) := by
    simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add, hx1]
    exact ⟨hv_pos.le, hv_lt_x0.le⟩
  obtain ⟨t2, _, ht2⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hseg hv_mem
  set x2 := (1 - t2) • x1 + t2 • x0
  -- Define the pointwise gap `δ(x) = (1 - θ) c^{p-1} f(x) + θ c^{p-α} f(x)^α - f(x)^p ≥ 0`
  let δ : (Fin d → ℝ) → ℝ := fun x =>
    (1 - θ) * c ^ (p - 1) * f.pdf x + θ * c ^ (p - α) * (f.pdf x) ^ α - (f.pdf x) ^ p
  have hδ_nn : ∀ x, 0 ≤ δ x := fun x => by
    dsimp only [δ]
    rcases eq_or_lt_of_le (f.nonneg x) with h0 | hpos
    · rw [← h0, Real.zero_rpow hα0.ne', Real.zero_rpow hp0.ne']; norm_num
    · have hy := Real.geom_mean_le_arith_mean2_weighted h1θ.le hθ0.le
        (show 0 ≤ c ^ (p - 1) * f.pdf x by positivity)
        (show 0 ≤ c ^ (p - α) * (f.pdf x) ^ α by positivity) (by ring)
      have hlhs : (c ^ (p - 1) * f.pdf x) ^ (1 - θ) * (c ^ (p - α) * (f.pdf x) ^ α) ^ θ = (f.pdf x) ^ p := by
        rw [Real.mul_rpow (by positivity) hpos.le, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hc_pos.le, ← Real.rpow_mul hc_pos.le, ← Real.rpow_mul hpos.le]
        have hcexp : (p - 1) * (1 - θ) + (p - α) * θ = 0 := by
          dsimp only [θ]; field_simp [(by linarith : α - 1 ≠ 0)]; ring
        have hfexp : (1 - θ) + α * θ = p := by
          dsimp only [θ]; field_simp [(by linarith : α - 1 ≠ 0)]; ring
        calc c ^ ((p - 1) * (1 - θ)) * (f.pdf x) ^ (1 - θ) * (c ^ ((p - α) * θ) * (f.pdf x) ^ (α * θ))
            = (c ^ ((p - 1) * (1 - θ)) * c ^ ((p - α) * θ)) * ((f.pdf x) ^ (1 - θ) * (f.pdf x) ^ (α * θ)) := by ring
          _ = c ^ ((p - 1) * (1 - θ) + (p - α) * θ) * (f.pdf x) ^ ((1 - θ) + α * θ) := by
              rw [← Real.rpow_add hc_pos, ← Real.rpow_add hpos]
          _ = (f.pdf x) ^ p := by rw [hcexp, hfexp, Real.rpow_zero, one_mul]
      linarith
  have hδ_pos_x2 : 0 < δ x2 := by
    dsimp only [δ]
    have ht2' : f.pdf x2 = v := ht2
    rw [ht2']
    -- Strictly positive since `v ≠ c` (i.e. `c^{p-1} v ≠ c^{p-α} v^α`)!
    have hneq : c ^ (p - 1) * v ≠ c ^ (p - α) * v ^ α := by
      intro heq
      have h1 : (v / c) ^ (α - 1) = 1 := by
        rw [Real.div_rpow hv_pos.le hc_pos.le, div_eq_one_iff_eq (Real.rpow_pos_of_pos hc_pos _).ne']
        have hmul1 : c ^ (p - 1) * v = c ^ (p - α) * c ^ (α - 1) * v := by
          rw [← Real.rpow_add hc_pos]; congr 2; ring
        have hmul2 : c ^ (p - α) * v ^ α = c ^ (p - α) * v ^ (α - 1) * v := by
          rw [mul_assoc, ← Real.rpow_add_one hv_pos.ne']; congr 2; ring
        rw [hmul1, hmul2] at heq
        have hcp : c ^ (p - α) ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
        nlinarith [mul_right_cancel₀ hv_pos.ne' heq, mul_left_cancel₀ hcp (mul_right_cancel₀ hv_pos.ne' heq)]
      have hlt1 : v / c < 1 := (div_lt_one hc_pos).mpr hv_lt_c
      have hlt_rpow : (v / c) ^ (α - 1) < 1 := Real.rpow_lt_one (div_pos hv_pos hc_pos).le hlt1 (by linarith)
      linarith
    have hy : (c ^ (p - 1) * v) ^ (1 - θ) * (c ^ (p - α) * v ^ α) ^ θ <
        (1 - θ) * (c ^ (p - 1) * v) + θ * (c ^ (p - α) * v ^ α) := by
      set A := c ^ (p - 1) * v
      set B := c ^ (p - α) * v ^ α
      have hA : 0 < A := by positivity
      have hB : 0 < B := by positivity
      set M := (1 - θ) * A + θ * B
      have hM : 0 < M := by positivity
      have hAM_ne : A / M ≠ 1 := by
        intro h1
        have hAM : A = M := (div_eq_one_iff_eq hM.ne').mp h1
        have : θ * (A - B) = 0 := by dsimp only [M] at hAM; linarith
        exact hneq (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hθ0.ne'))
      have hlogA := Real.log_lt_sub_one_of_pos (div_pos hA hM) hAM_ne
      have hlogB := Real.log_le_sub_one_of_pos (div_pos hB hM)
      rw [Real.log_div hA.ne' hM.ne'] at hlogA
      rw [Real.log_div hB.ne' hM.ne'] at hlogB
      have h1 := mul_lt_mul_of_pos_left hlogA h1θ
      have h2 := mul_le_mul_of_nonneg_left hlogB hθ0.le
      have hsum : (1 - θ) * (A / M - 1) + θ * (B / M - 1) = 0 := by
        dsimp only [M]; field_simp [hM.ne']; ring
      have hlog_lt : Real.log (A ^ (1 - θ) * B ^ θ) < Real.log M := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hA _).ne' (Real.rpow_pos_of_pos hB _).ne',
          Real.log_rpow hA, Real.log_rpow hB]
        linarith
      exact (Real.log_lt_log_iff (mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)) hM).mp hlog_lt
    have hlhs : (c ^ (p - 1) * v) ^ (1 - θ) * (c ^ (p - α) * v ^ α) ^ θ = v ^ p := by
      rw [Real.mul_rpow (by positivity) hv_pos.le, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hc_pos.le, ← Real.rpow_mul hc_pos.le, ← Real.rpow_mul hv_pos.le]
      have hcexp : (p - 1) * (1 - θ) + (p - α) * θ = 0 := by
        dsimp only [θ]; field_simp [(by linarith : α - 1 ≠ 0)]; ring
      have hfexp : (1 - θ) + α * θ = p := by
        dsimp only [θ]; field_simp [(by linarith : α - 1 ≠ 0)]; ring
      calc c ^ ((p - 1) * (1 - θ)) * v ^ (1 - θ) * (c ^ ((p - α) * θ) * v ^ (α * θ))
          = (c ^ ((p - 1) * (1 - θ)) * c ^ ((p - α) * θ)) * (v ^ (1 - θ) * v ^ (α * θ)) := by ring
        _ = c ^ ((p - 1) * (1 - θ) + (p - α) * θ) * v ^ ((1 - θ) + α * θ) := by
            rw [← Real.rpow_add hc_pos, ← Real.rpow_add hv_pos]
        _ = v ^ p := by rw [hcexp, hfexp, Real.rpow_zero, one_mul]
    linarith
  have hδ_cont : Continuous δ :=
    (((continuous_const.mul hfc).add (continuous_const.mul ((Real.continuous_rpow_const hα0.le).comp hfc))).sub
      ((Real.continuous_rpow_const hp0.le).comp hfc))
  have hfp_int : Integrable (fun x : Fin d → ℝ => (f.pdf x) ^ p) volume :=
    ((Real.continuous_rpow_const hp0.le).comp hfc).integrable_of_hasCompactSupport
      (hfcs.mono fun x hx => by
        rw [Function.mem_support] at hx ⊢
        intro h0; exact hx (by change (f.pdf x) ^ p = 0; rw [h0, Real.zero_rpow hp0.ne']))
  have hδ_int : Integrable δ volume :=
    ((f.integrable.const_mul _).add (hf.const_mul _)).sub hfp_int
  have hδ_int_pos : 0 < ∫ x : Fin d → ℝ, δ x := by
    have hU : IsOpen { x : Fin d → ℝ | δ x2 / 2 < δ x } := isOpen_lt continuous_const hδ_cont
    have hx2_mem : x2 ∈ { x : Fin d → ℝ | δ x2 / 2 < δ x } := by show δ x2 / 2 < δ x2; linarith
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x2 hx2_mem
    have hball_pos : 0 < volume (Metric.ball x2 r) := Metric.measure_ball_pos volume x2 hr_pos
    have hball_fin : volume (Metric.ball x2 r) < ⊤ := MeasureTheory.measure_ball_lt_top
    have hlb : (δ x2 / 2) * (volume (Metric.ball x2 r)).toReal ≤ ∫ x : Fin d → ℝ, δ x := by
      calc (δ x2 / 2) * (volume (Metric.ball x2 r)).toReal
          = ∫ _ in Metric.ball x2 r, (δ x2 / 2) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
        _ ≤ ∫ x in Metric.ball x2 r, δ x :=
            setIntegral_mono_on (integrableOn_const hball_fin.ne) hδ_int.integrableOn
              measurableSet_ball fun x hx => (hr_sub hx).le
        _ ≤ ∫ x : Fin d → ℝ, δ x :=
            setIntegral_le_integral hδ_int (Eventually.of_forall hδ_nn)
    exact lt_of_lt_of_le (mul_pos (by linarith) (ENNReal.toReal_pos hball_pos.ne' hball_fin.ne)) hlb
  have hδ_eval : ∫ x : Fin d → ℝ, δ x = Iα ^ θ - ∫ x : Fin d → ℝ, (f.pdf x) ^ p := by
    have h1 : Integrable (fun x : Fin d → ℝ => (1 - θ) * c ^ (p - 1) * f.pdf x) volume :=
      f.integrable.const_mul _
    have h2 : Integrable (fun x : Fin d → ℝ => θ * c ^ (p - α) * (f.pdf x) ^ α) volume :=
      hf.const_mul _
    have h12 : Integrable (fun x : Fin d → ℝ => (1 - θ) * c ^ (p - 1) * f.pdf x + θ * c ^ (p - α) * (f.pdf x) ^ α) volume :=
      h1.add h2
    change ∫ x : Fin d → ℝ, (((1 - θ) * c ^ (p - 1) * f.pdf x + θ * c ^ (p - α) * (f.pdf x) ^ α) - (f.pdf x) ^ p) = _
    rw [integral_sub h12 hfp_int, integral_add h1 h2,
      integral_const_mul, integral_const_mul, f.integral_one, mul_one]
    change (1 - θ) * c ^ (p - 1) + θ * c ^ (p - α) * Iα - _ = _
    have hc1 : c ^ (p - 1) = Iα ^ θ := by
      dsimp only [c]; rw [← Real.rpow_mul hIα_pos.le]; congr 1; dsimp only [θ]; ring
    have hc2 : c ^ (p - α) * Iα = Iα ^ θ := by
      dsimp only [c]
      rw [← Real.rpow_mul hIα_pos.le, ← Real.rpow_add_one hIα_pos.ne']
      congr 1; dsimp only [θ]; field_simp [(by linarith : α - 1 ≠ 0)]; ring
    rw [hc1, mul_assoc θ, hc2]; ring
  have hstrict_real : ∫ x : Fin d → ℝ, (f.pdf x) ^ p < Iα ^ θ := by linarith
  have hfp_nn : 0 ≤ ∫ x : Fin d → ℝ, (f.pdf x) ^ p :=
    integral_nonneg fun x => Real.rpow_nonneg (f.nonneg x) p
  have hstrict_rpow : (∫ x : Fin d → ℝ, (f.pdf x) ^ p) ^ (1 / p) < (renyiLAlpha α f) ^ lam := by
    have h1 := Real.rpow_lt_rpow hfp_nn hstrict_real (show 0 < 1 / p by positivity)
    refine h1.trans_eq ?_
    unfold renyiLAlpha
    dsimp only [Iα]
    rw [← Real.rpow_mul (renyiNormPow_nonneg α f), ← Real.rpow_mul (renyiNormPow_nonneg α f)]
    congr 1
    calc θ * (1 / p) = (1 - 1 / p) / (α - 1) := by
          dsimp only [θ]; field_simp [hp0.ne', (by linarith : α - 1 ≠ 0)]
      _ = (a * lam) / (α - 1) := by dsimp only [p]; rw [one_div_one_div]; ring
      _ = 1 / α * lam := by dsimp only [a]; field_simp [hα0.ne', (by linarith : α - 1 ≠ 0)]
  have hlhs_eq : (∫⁻ x : Fin d → ℝ, ENNReal.ofReal (f.pdf x) ^ p) ^ (1 / p) =
      ENNReal.ofReal ((∫ x : Fin d → ℝ, (f.pdf x) ^ p) ^ (1 / p)) := by
    have heq : (fun x : Fin d → ℝ => ENNReal.ofReal (f.pdf x) ^ p) =
        fun x => ENNReal.ofReal ((f.pdf x) ^ p) :=
      funext fun x => ENNReal.ofReal_rpow_of_nonneg (f.nonneg x) hp0.le
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hfp_int
      (Eventually.of_forall fun x => Real.rpow_nonneg (f.nonneg x) p),
      ENNReal.ofReal_rpow_of_nonneg hfp_nn (by positivity)]
  rw [hlhs_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hIα_pos _) _)).mpr hstrict_rpow

/-! ## Section 4: Proposition 1 (Young–Hölder R-EPI & strictness) -/

/-- **Proposition 1 (Part 1 — Master Young–Hölder R-EPI):**
For any `d ≥ 1`, `α > 1`, `λ ∈ (0, 1)`, and densities `f, g` on `ℝ^d` with finite Rényi entropy,
`kernelK α lam * N_α(f)^λ * N_α(g)^{1 - λ} ≤ N_α(f * g)`. -/
theorem prop_young_holder_kernel {d : ℕ} (hd : 1 ≤ d) {α lam : ℝ} (hα : 1 < α)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {f g : Density d}
    (hf : HasFiniteRenyiEntropy α f) (hg : HasFiniteRenyiEntropy α g) :
    kernelK α lam * (renyiPower α f) ^ lam * (renyiPower α g) ^ (1 - lam) ≤
      renyiPower α (convDensityD f g) := by
  have hα0 : 0 < α := by linarith
  have ha0 : 0 < 1 - 1 / α := aParam_pos hα
  set a := 1 - 1 / α
  set p := 1 / (1 - a * lam)
  set q := 1 / (1 - a * (1 - lam))
  have h1al : 0 < 1 - a * lam := one_sub_aParam_mul_pos hα hlam1.le
  have h1al1 : 0 < 1 - a * (1 - lam) := one_sub_aParam_mul_pos hα (by linarith)
  have hp : 1 < p := by dsimp only [p]; rw [one_lt_div h1al]; nlinarith
  have hq : 1 < q := by dsimp only [q]; rw [one_lt_div h1al1]; nlinarith
  have hsum : 1 / p + 1 / q = 1 + 1 / α := by
    dsimp only [p, q, a]; rw [one_div_one_div, one_div_one_div]; ring
  have hfg := (hasFiniteRenyiEntropy_conv hα hf hg).1
  have hsy := sharp_young_nd_conv hp hq hα hsum
    f.integrable.aemeasurable.ennreal_ofReal g.integrable.aemeasurable.ennreal_ofReal
  -- Identify LHS of `hsy` with `ENNReal.ofReal (renyiLAlpha α (convDensityD f g))`
  have hconv_pt : ∀ z : Fin d → ℝ,
      ENNReal.ofReal ((convDensityD f g).pdf z) ≤
        ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (f.pdf y) * ENNReal.ofReal (g.pdf (z - y)) := fun z => by
    change ENNReal.ofReal (∫ y : Fin d → ℝ, f.pdf y * g.pdf (z - y)) ≤ _
    have heq : (fun y : Fin d → ℝ => ENNReal.ofReal (f.pdf y) * ENNReal.ofReal (g.pdf (z - y))) =
        fun y => ENNReal.ofReal (f.pdf y * g.pdf (z - y)) :=
      funext fun y => (ENNReal.ofReal_mul (f.nonneg y)).symm
    rw [heq]
    by_cases hint : Integrable (fun y : Fin d → ℝ => f.pdf y * g.pdf (z - y)) volume
    · rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun y => mul_nonneg (f.nonneg y) (g.nonneg _))]
    · rw [integral_undef hint, ENNReal.ofReal_zero]; exact zero_le
  have hlhs_le : ENNReal.ofReal (renyiLAlpha α (convDensityD f g)) ≤
      (∫⁻ z : Fin d → ℝ, (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (f.pdf y) * ENNReal.ofReal (g.pdf (z - y))) ^ α) ^
        (1 / α) := by
    unfold renyiLAlpha
    rw [← ENNReal.ofReal_rpow_of_nonneg (renyiNormPow_nonneg α _) (by positivity)]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    unfold renyiNormPow
    rw [ofReal_integral_eq_lintegral_ofReal hfg
      (Eventually.of_forall fun z => Real.rpow_nonneg ((convDensityD f g).nonneg z) α)]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg ((convDensityD f g).nonneg z) hα0.le]
    exact ENNReal.rpow_le_rpow (hconv_pt z) hα0.le
  have hfp := density_Lp_le_LAlpha_rpow hα hlam0 hlam1 hf
  have hgq := density_Lp_le_LAlpha_rpow hα (show 0 < 1 - lam by linarith) (show 1 - lam < 1 by linarith) hg
  have hq_eq : 1 / (1 - a * (1 - lam)) = q := rfl
  have hC_pos : 0 < youngConst p * youngConst q / youngConst α :=
    div_pos (mul_pos (youngConst_pos hp) (youngConst_pos hq)) (youngConst_pos hα)
  have hbound_enn : ENNReal.ofReal (renyiLAlpha α (convDensityD f g)) ≤
      ENNReal.ofReal ((youngConst p * youngConst q / youngConst α) ^ d *
        (renyiLAlpha α f) ^ lam * (renyiLAlpha α g) ^ (1 - lam)) := by
    refine (hlhs_le.trans hsy).trans ?_
    have h1 := mul_le_mul_left
      (mul_le_mul_right hfp (ENNReal.ofReal ((youngConst p * youngConst q / youngConst α) ^ d)))
      ((∫⁻ y, ENNReal.ofReal (g.pdf y) ^ q) ^ (1 / q))
    have h2 := mul_le_mul_right hgq
      (ENNReal.ofReal ((youngConst p * youngConst q / youngConst α) ^ d) * ENNReal.ofReal ((renyiLAlpha α f) ^ lam))
    refine (h1.trans h2).trans_eq ?_
    have hLf_nn : 0 ≤ renyiLAlpha α f := Real.rpow_nonneg (renyiNormPow_nonneg α f) _
    rw [← ENNReal.ofReal_mul (pow_nonneg hC_pos.le d),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hC_pos.le d) (Real.rpow_nonneg hLf_nn _))]
  have hbound_real : renyiLAlpha α (convDensityD f g) ≤
      (youngConst p * youngConst q / youngConst α) ^ d *
        (renyiLAlpha α f) ^ lam * (renyiLAlpha α g) ^ (1 - lam) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (pow_nonneg hC_pos.le d)
      (Real.rpow_nonneg (Real.rpow_nonneg (renyiNormPow_nonneg α f) _) _))
      (Real.rpow_nonneg (Real.rpow_nonneg (renyiNormPow_nonneg α g) _) _))).mp hbound_enn
  -- Raise both sides to the negative power `-(2 * α / (d * (α - 1)))`!
  have hLf_pos : 0 < renyiLAlpha α f := Real.rpow_pos_of_pos (renyiNormPow_pos hα0 hf) _
  have hLg_pos : 0 < renyiLAlpha α g := Real.rpow_pos_of_pos (renyiNormPow_pos hα0 hg) _
  have hLfg_pos : 0 < renyiLAlpha α (convDensityD f g) := Real.rpow_pos_of_pos (renyiNormPow_pos hα0 hfg) _
  set e : ℝ := 2 * α / ((d : ℝ) * (α - 1))
  have he_pos : 0 < e := by
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  have hpow := inv_anti₀ (Real.rpow_pos_of_pos hLfg_pos e) (Real.rpow_le_rpow hLfg_pos.le hbound_real he_pos.le)
  rw [← Real.rpow_neg hLfg_pos.le, ← Real.rpow_neg (by positivity)] at hpow
  rw [renyiPower_eq_LAlpha_rpow hd hα hfg, renyiPower_eq_LAlpha_rpow hd hα hf, renyiPower_eq_LAlpha_rpow hd hα hg]
  refine le_trans ?_ hpow
  -- Match the RHS algebraically!
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast _ d, ← Real.rpow_mul hC_pos.le, ← Real.rpow_mul hLf_pos.le, ← Real.rpow_mul hLg_pos.le]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp_C : (d : ℝ) * -e = -(2 * α / (α - 1)) := by
    dsimp only [e]; field_simp [hd_ne, (by linarith : α - 1 ≠ 0)]
  rw [hexp_C, youngConst_ratio_rpow_eq_kernelK hα hlam0 hlam1,
    ← Real.rpow_mul hLf_pos.le, ← Real.rpow_mul hLg_pos.le]
  have hcomm1 : -e * lam = lam * -e := mul_comm _ _
  have hcomm2 : -e * (1 - lam) = (1 - lam) * -e := mul_comm _ _
  rw [hcomm1, hcomm2]

/-- **Proposition 1 (Part 2 — Strictness for continuous compactly supported densities):**
If `f` is continuous with compact support, then the Young–Hölder inequality is STRICT. -/
theorem prop_young_holder_kernel_strict {d : ℕ} (hd : 1 ≤ d) {α lam : ℝ} (hα : 1 < α)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {f g : Density d}
    (hf : HasFiniteRenyiEntropy α f) (hg : HasFiniteRenyiEntropy α g)
    (hfc : Continuous f.pdf) (hfcs : HasCompactSupport f.pdf) :
    kernelK α lam * (renyiPower α f) ^ lam * (renyiPower α g) ^ (1 - lam) <
      renyiPower α (convDensityD f g) := by
  have hα0 : 0 < α := by linarith
  set a := 1 - 1 / α
  set p := 1 / (1 - a * lam)
  set q := 1 / (1 - a * (1 - lam))
  have ha0 : 0 < a := aParam_pos hα
  have h1al : 0 < 1 - a * lam := one_sub_aParam_mul_pos hα hlam1.le
  have h1al1 : 0 < 1 - a * (1 - lam) := one_sub_aParam_mul_pos hα (by linarith)
  have hp : 1 < p := by dsimp only [p]; rw [one_lt_div h1al]; nlinarith
  have hq : 1 < q := by dsimp only [q]; rw [one_lt_div h1al1]; nlinarith
  have hsum : 1 / p + 1 / q = 1 + 1 / α := by
    dsimp only [p, q, a]; rw [one_div_one_div, one_div_one_div]; ring
  have hfg := (hasFiniteRenyiEntropy_conv hα hf hg).1
  have hsy := sharp_young_nd_conv hp hq hα hsum
    f.integrable.aemeasurable.ennreal_ofReal g.integrable.aemeasurable.ennreal_ofReal
  have hconv_pt : ∀ z : Fin d → ℝ,
      ENNReal.ofReal ((convDensityD f g).pdf z) ≤
        ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (f.pdf y) * ENNReal.ofReal (g.pdf (z - y)) := fun z => by
    change ENNReal.ofReal (∫ y : Fin d → ℝ, f.pdf y * g.pdf (z - y)) ≤ _
    have heq : (fun y : Fin d → ℝ => ENNReal.ofReal (f.pdf y) * ENNReal.ofReal (g.pdf (z - y))) =
        fun y => ENNReal.ofReal (f.pdf y * g.pdf (z - y)) :=
      funext fun y => (ENNReal.ofReal_mul (f.nonneg y)).symm
    rw [heq]
    by_cases hint : Integrable (fun y : Fin d → ℝ => f.pdf y * g.pdf (z - y)) volume
    · rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun y => mul_nonneg (f.nonneg y) (g.nonneg _))]
    · rw [integral_undef hint, ENNReal.ofReal_zero]; exact zero_le
  have hlhs_le : ENNReal.ofReal (renyiLAlpha α (convDensityD f g)) ≤
      (∫⁻ z : Fin d → ℝ, (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (f.pdf y) * ENNReal.ofReal (g.pdf (z - y))) ^ α) ^
        (1 / α) := by
    unfold renyiLAlpha
    rw [← ENNReal.ofReal_rpow_of_nonneg (renyiNormPow_nonneg α _) (by positivity)]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    unfold renyiNormPow
    rw [ofReal_integral_eq_lintegral_ofReal hfg
      (Eventually.of_forall fun z => Real.rpow_nonneg ((convDensityD f g).nonneg z) α)]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg ((convDensityD f g).nonneg z) hα0.le]
    exact ENNReal.rpow_le_rpow (hconv_pt z) hα0.le
  have hfp := density_Lp_lt_LAlpha_rpow_of_continuous_hasCompactSupport hd hα hlam0 hlam1 hf hfc hfcs
  have hgq := density_Lp_le_LAlpha_rpow hα (show 0 < 1 - lam by linarith) (show 1 - lam < 1 by linarith) hg
  have hC_pos : 0 < youngConst p * youngConst q / youngConst α :=
    div_pos (mul_pos (youngConst_pos hp) (youngConst_pos hq)) (youngConst_pos hα)
  have hLf_pos : 0 < renyiLAlpha α f := Real.rpow_pos_of_pos (renyiNormPow_pos hα0 hf) _
  have hLg_pos : 0 < renyiLAlpha α g := Real.rpow_pos_of_pos (renyiNormPow_pos hα0 hg) _
  have hLfg_pos : 0 < renyiLAlpha α (convDensityD f g) := Real.rpow_pos_of_pos (renyiNormPow_pos hα0 hfg) _
  have hgq_pos : 0 < (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (g.pdf y) ^ q) ^ (1 / q) := by
    by_contra h0
    push Not at h0
    have hq0 : 0 < q := by linarith
    have heq0 : ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (g.pdf y) ^ q = 0 := by
      by_contra hne
      have hpos : ∀ (htop : ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (g.pdf y) ^ q ≠ ⊤),
          0 < (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (g.pdf y) ^ q) ^ (1 / q) := fun htop =>
        ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne) htop
      by_cases htop : ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (g.pdf y) ^ q = ⊤
      · rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at h0; simp at h0
      · exact not_lt_of_ge h0 (hpos htop)
    have hae : (fun y : Fin d → ℝ => ENNReal.ofReal (g.pdf y) ^ q) =ᵐ[volume] 0 :=
      (lintegral_eq_zero_iff' (g.integrable.aemeasurable.ennreal_ofReal.pow_const q)).mp heq0
    have hg_ae : g.pdf =ᵐ[volume] 0 := by
      filter_upwards [hae] with y hy
      change ENNReal.ofReal (g.pdf y) ^ q = 0 at hy
      have h1 : ENNReal.ofReal (g.pdf y) = 0 := (ENNReal.rpow_eq_zero_iff.mp hy).resolve_right (fun h => by linarith) |>.1
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp h1) (g.nonneg y)
    have : ∫ y : Fin d → ℝ, g.pdf y = 0 := by rw [integral_congr_ae hg_ae]; simp
    linarith [g.integral_one]
  have hbound_enn : ENNReal.ofReal (renyiLAlpha α (convDensityD f g)) <
      ENNReal.ofReal ((youngConst p * youngConst q / youngConst α) ^ d *
        (renyiLAlpha α f) ^ lam * (renyiLAlpha α g) ^ (1 - lam)) := by
    have hC_ne0 : ENNReal.ofReal ((youngConst p * youngConst q / youngConst α) ^ d) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (pow_pos hC_pos d)).ne'
    have hC_netop : ENNReal.ofReal ((youngConst p * youngConst q / youngConst α) ^ d) ≠ ⊤ := ENNReal.ofReal_ne_top
    have h1 : ENNReal.ofReal ((youngConst p * youngConst q / youngConst α) ^ d) *
        (∫⁻ x : Fin d → ℝ, ENNReal.ofReal (f.pdf x) ^ p) ^ (1 / p) <
        ENNReal.ofReal ((youngConst p * youngConst q / youngConst α) ^ d) *
        ENNReal.ofReal ((renyiLAlpha α f) ^ lam) :=
      ENNReal.mul_lt_mul_right hC_ne0 hC_netop hfp
    have hgq_netop : (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (g.pdf y) ^ q) ^ (1 / q) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgq
    have h2 : ENNReal.ofReal ((youngConst p * youngConst q / youngConst α) ^ d) *
        (∫⁻ x : Fin d → ℝ, ENNReal.ofReal (f.pdf x) ^ p) ^ (1 / p) *
        (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (g.pdf y) ^ q) ^ (1 / q) <
        ENNReal.ofReal ((youngConst p * youngConst q / youngConst α) ^ d) *
        ENNReal.ofReal ((renyiLAlpha α f) ^ lam) *
        (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (g.pdf y) ^ q) ^ (1 / q) :=
      ENNReal.mul_lt_mul_left hgq_pos.ne' hgq_netop h1
    have h3 : ENNReal.ofReal ((youngConst p * youngConst q / youngConst α) ^ d) *
        ENNReal.ofReal ((renyiLAlpha α f) ^ lam) *
        (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (g.pdf y) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal ((youngConst p * youngConst q / youngConst α) ^ d *
          (renyiLAlpha α f) ^ lam * (renyiLAlpha α g) ^ (1 - lam)) := by
      refine (mul_le_mul_right hgq _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (pow_nonneg hC_pos.le d),
        ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hC_pos.le d) (Real.rpow_nonneg hLf_pos.le _))]
    exact lt_of_le_of_lt (hlhs_le.trans hsy) (lt_of_lt_of_le h2 h3)
  have hbound_real : renyiLAlpha α (convDensityD f g) <
      (youngConst p * youngConst q / youngConst α) ^ d *
        (renyiLAlpha α f) ^ lam * (renyiLAlpha α g) ^ (1 - lam) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hbound_enn
  set e : ℝ := 2 * α / ((d : ℝ) * (α - 1))
  have he_pos : 0 < e := by
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  have hpow := inv_strictAnti₀ (Real.rpow_pos_of_pos hLfg_pos e)
    (Real.rpow_lt_rpow hLfg_pos.le hbound_real he_pos)
  rw [← Real.rpow_neg hLfg_pos.le, ← Real.rpow_neg (by positivity)] at hpow
  rw [renyiPower_eq_LAlpha_rpow hd hα hfg, renyiPower_eq_LAlpha_rpow hd hα hf, renyiPower_eq_LAlpha_rpow hd hα hg]
  refine lt_of_eq_of_lt ?_ hpow
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast _ d, ← Real.rpow_mul hC_pos.le, ← Real.rpow_mul hLf_pos.le, ← Real.rpow_mul hLg_pos.le]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp_C : (d : ℝ) * -e = -(2 * α / (α - 1)) := by
    dsimp only [e]; field_simp [hd_ne, (by linarith : α - 1 ≠ 0)]
  rw [hexp_C, youngConst_ratio_rpow_eq_kernelK hα hlam0 hlam1,
    ← Real.rpow_mul hLf_pos.le, ← Real.rpow_mul hLg_pos.le,
    mul_comm (-e) lam, mul_comm (-e) (1 - lam)]

/-- **Proposition 1 (Part 3 — Ratio-dependent Ram–Sason bound and universal constant `c_*(α)`):**
For any `d ≥ 1`, `α > 1`, and densities `f, g` with finite Rényi entropy, letting
`t = min(N_α(f), N_α(g)) / max(N_α(f), N_α(g)) ∈ (0, 1]`, we have
`c_*(α) ≤ c_RS(α, t) ≤ R_1(f, g)`, with strict inequality `c_RS(α, t) < R_1(f, g)` when
`f` or `g` is continuous with compact support. -/
theorem prop_young_holder_ram_sason {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 1 < α)
    {f g : Density d} (hf : HasFiniteRenyiEntropy α f) (hg : HasFiniteRenyiEntropy α g) :
    let Nf := renyiPower α f
    let Ng := renyiPower α g
    let t := min Nf Ng / max Nf Ng
    cStar α ≤ cRS α t ∧ cRS α t ≤ repiRatio α 1 f g := by
  intro Nf Ng t
  have hNf : 0 < Nf := renyiPower_pos α f
  have hNg : 0 < Ng := renyiPower_pos α g
  have hmin_pos : 0 < min Nf Ng := lt_min hNf hNg
  have hmax_pos : 0 < max Nf Ng := lt_max_of_lt_left hNf
  have ht0 : 0 < t := div_pos hmin_pos hmax_pos
  have ht1 : t ≤ 1 := (div_le_one hmax_pos).mpr (min_le_max)
  have hmono := cRS_strictAnti_and_limits hα
  have hcStar_le : cStar α ≤ cRS α t := by
    rw [← hmono.2.1]
    rcases eq_or_lt_of_le ht1 with h1 | hlt
    · rw [h1]
    · exact (hmono.1 ⟨ht0, ht1⟩ ⟨zero_lt_one, le_rfl⟩ hlt).le
  have hcRS_le : cRS α t ≤ repiRatio α 1 f g := by
    rw [cRS_eq_at_radicalOptLam hα ht0 ht1]
    obtain ⟨⟨hlam_ge, hlam_lt⟩, _, _⟩ := radical_hyperplane_bijection hα ht0 ht1
    have hlam0 : 0 < radicalOptLam α t := by linarith
    set lam := radicalOptLam α t
    have h1t : 0 < 1 + t := by linarith
    -- Handle both `Nf ≥ Ng` and `Nf ≤ Ng` by symmetry
    rcases le_total Ng Nf with hle | hle
    · have ht_eq : t = Ng / Nf := by dsimp only [t]; rw [min_eq_right hle, max_eq_left hle]
      have hker := prop_young_holder_kernel hd hα hlam0 hlam_lt hf hg
      unfold repiRatio
      rw [powerMean_one hNf.le hNg.le, ht_eq, div_le_div_iff₀ (by linarith [div_pos hNg hNf]) (add_pos hNf hNg)]
      have halg : kernelK α lam * (Ng / Nf) ^ (1 - lam) * (Nf + Ng) =
          (kernelK α lam * Nf ^ lam * Ng ^ (1 - lam)) * (1 + Ng / Nf) := by
        have hNf_pow : Nf ^ lam * Nf ^ (1 - lam) = Nf := by
          rw [← Real.rpow_add hNf, add_sub_cancel, Real.rpow_one]
        have hNf_ne : Nf ^ (1 - lam) ≠ 0 := (Real.rpow_pos_of_pos hNf _).ne'
        have hdiv : Nf / Nf ^ (1 - lam) = Nf ^ lam := by rw [div_eq_iff hNf_ne]; exact hNf_pow.symm
        calc kernelK α lam * (Ng / Nf) ^ (1 - lam) * (Nf + Ng)
            = kernelK α lam * (Ng ^ (1 - lam) / Nf ^ (1 - lam)) * (Nf * (1 + Ng / Nf)) := by
              rw [Real.div_rpow hNg.le hNf.le]; field_simp [hNf.ne']
          _ = kernelK α lam * (Nf / Nf ^ (1 - lam)) * Ng ^ (1 - lam) * (1 + Ng / Nf) := by ring
          _ = (kernelK α lam * Nf ^ lam * Ng ^ (1 - lam)) * (1 + Ng / Nf) := by rw [hdiv]
      rw [halg]
      exact mul_le_mul_of_nonneg_right hker (by positivity)
    · have ht_eq : t = Nf / Ng := by dsimp only [t]; rw [min_eq_left hle, max_eq_right hle]
      have hker := prop_young_holder_kernel hd hα hlam0 hlam_lt hg hf
      rw [repiRatio_comm]
      unfold repiRatio
      rw [powerMean_one hNg.le hNf.le, ht_eq, div_le_div_iff₀ (by linarith [div_pos hNf hNg]) (add_pos hNg hNf)]
      have halg : kernelK α lam * (Nf / Ng) ^ (1 - lam) * (Ng + Nf) =
          (kernelK α lam * Ng ^ lam * Nf ^ (1 - lam)) * (1 + Nf / Ng) := by
        have hNg_pow : Ng ^ lam * Ng ^ (1 - lam) = Ng := by
          rw [← Real.rpow_add hNg, add_sub_cancel, Real.rpow_one]
        have hNg_ne : Ng ^ (1 - lam) ≠ 0 := (Real.rpow_pos_of_pos hNg _).ne'
        have hdiv : Ng / Ng ^ (1 - lam) = Ng ^ lam := by rw [div_eq_iff hNg_ne]; exact hNg_pow.symm
        calc kernelK α lam * (Nf / Ng) ^ (1 - lam) * (Ng + Nf)
            = kernelK α lam * (Nf ^ (1 - lam) / Ng ^ (1 - lam)) * (Ng * (1 + Nf / Ng)) := by
              rw [Real.div_rpow hNf.le hNg.le]; field_simp [hNg.ne']
          _ = kernelK α lam * (Ng / Ng ^ (1 - lam)) * Nf ^ (1 - lam) * (1 + Nf / Ng) := by ring
          _ = (kernelK α lam * Ng ^ lam * Nf ^ (1 - lam)) * (1 + Nf / Ng) := by rw [hdiv]
      rw [halg]
      exact mul_le_mul_of_nonneg_right hker (by positivity)
  exact ⟨hcStar_le, hcRS_le⟩

/-- **Proposition 1 (Part 4 — Strictness in the Ram–Sason bound):**
If `f` is continuous with compact support, then `c_*(α) ≤ c_RS(α, t) < R_1(f, g)`. -/
theorem prop_young_holder_ram_sason_strict {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 1 < α)
    {f g : Density d} (hf : HasFiniteRenyiEntropy α f) (hg : HasFiniteRenyiEntropy α g)
    (hfc : Continuous f.pdf) (hfcs : HasCompactSupport f.pdf) :
    let Nf := renyiPower α f
    let Ng := renyiPower α g
    let t := min Nf Ng / max Nf Ng
    cRS α t < repiRatio α 1 f g := by
  intro Nf Ng t
  have hNf : 0 < Nf := renyiPower_pos α f
  have hNg : 0 < Ng := renyiPower_pos α g
  have ht0 : 0 < t := div_pos (lt_min hNf hNg) (lt_max_of_lt_left hNf)
  have ht1 : t ≤ 1 := (div_le_one (lt_max_of_lt_left hNf)).mpr min_le_max
  rw [cRS_eq_at_radicalOptLam hα ht0 ht1]
  obtain ⟨⟨hlam_ge, hlam_lt⟩, _, _⟩ := radical_hyperplane_bijection hα ht0 ht1
  have hlam0 : 0 < radicalOptLam α t := by linarith
  set lam := radicalOptLam α t
  rcases le_total Ng Nf with hle | hle
  · have ht_eq : t = Ng / Nf := by dsimp only [t]; rw [min_eq_right hle, max_eq_left hle]
    have hker := prop_young_holder_kernel_strict hd hα hlam0 hlam_lt hf hg hfc hfcs
    unfold repiRatio
    rw [powerMean_one hNf.le hNg.le, ht_eq, div_lt_div_iff₀ (by linarith [div_pos hNg hNf]) (add_pos hNf hNg)]
    have halg : kernelK α lam * (Ng / Nf) ^ (1 - lam) * (Nf + Ng) =
        (kernelK α lam * Nf ^ lam * Ng ^ (1 - lam)) * (1 + Ng / Nf) := by
      have hNf_pow : Nf ^ lam * Nf ^ (1 - lam) = Nf := by
        rw [← Real.rpow_add hNf, add_sub_cancel, Real.rpow_one]
      have hNf_ne : Nf ^ (1 - lam) ≠ 0 := (Real.rpow_pos_of_pos hNf _).ne'
      have hdiv : Nf / Nf ^ (1 - lam) = Nf ^ lam := by rw [div_eq_iff hNf_ne]; exact hNf_pow.symm
      calc kernelK α lam * (Ng / Nf) ^ (1 - lam) * (Nf + Ng)
          = kernelK α lam * (Ng ^ (1 - lam) / Nf ^ (1 - lam)) * (Nf * (1 + Ng / Nf)) := by
            rw [Real.div_rpow hNg.le hNf.le]; field_simp [hNf.ne']
        _ = kernelK α lam * (Nf / Nf ^ (1 - lam)) * Ng ^ (1 - lam) * (1 + Ng / Nf) := by ring
        _ = (kernelK α lam * Nf ^ lam * Ng ^ (1 - lam)) * (1 + Ng / Nf) := by rw [hdiv]
    rw [halg]
    exact mul_lt_mul_of_pos_right hker (by positivity)
  · have ht_eq : t = Nf / Ng := by dsimp only [t]; rw [min_eq_left hle, max_eq_right hle]
    -- Apply strictness with `1 - lam` for `(f, g)`!
    have hker := prop_young_holder_kernel_strict hd hα (show 0 < 1 - lam by linarith)
      (show 1 - lam < 1 by linarith) hf hg hfc hfcs
    have hK_symm : kernelK α (1 - lam) = kernelK α lam := by
      unfold kernelK; rw [binEnt_symm, defectD_symm]
    rw [hK_symm, sub_sub_cancel] at hker
    unfold repiRatio
    rw [powerMean_one hNf.le hNg.le, ht_eq, div_lt_div_iff₀ (by linarith [div_pos hNf hNg]) (add_pos hNf hNg)]
    have halg : kernelK α lam * (Nf / Ng) ^ (1 - lam) * (Nf + Ng) =
        (kernelK α lam * Nf ^ (1 - lam) * Ng ^ lam) * (1 + Nf / Ng) := by
      have hNg_pow : Ng ^ lam * Ng ^ (1 - lam) = Ng := by
        rw [← Real.rpow_add hNg, add_sub_cancel, Real.rpow_one]
      have hNg_ne : Ng ^ (1 - lam) ≠ 0 := (Real.rpow_pos_of_pos hNg _).ne'
      have hdiv : Ng / Ng ^ (1 - lam) = Ng ^ lam := by rw [div_eq_iff hNg_ne]; exact hNg_pow.symm
      calc kernelK α lam * (Nf / Ng) ^ (1 - lam) * (Nf + Ng)
          = kernelK α lam * (Nf ^ (1 - lam) / Ng ^ (1 - lam)) * (Ng * (1 + Nf / Ng)) := by
            rw [Real.div_rpow hNf.le hNg.le]; field_simp [hNg.ne']; ring
        _ = kernelK α lam * (Ng / Ng ^ (1 - lam)) * Nf ^ (1 - lam) * (1 + Nf / Ng) := by ring
        _ = (kernelK α lam * Nf ^ (1 - lam) * Ng ^ lam) * (1 + Nf / Ng) := by rw [hdiv]; ring
    rw [halg]
    exact mul_lt_mul_of_pos_right hker (by positivity)

/-- Helper: If `binEnt lam / β ≤ Real.log (kernelK α lam)` at `lam = x^β / (x^β + y^β)`,
then `powerMean β x y ≤ kernelK α lam * x^lam * y^(1 - lam)` (and strict if the log bound is strict). -/
lemma powerMean_le_kernelK_mul {α β x y : ℝ} (hβ : 0 < β) (hx : 0 < x) (hy : 0 < y)
    (hlog : binEnt (x ^ β / (x ^ β + y ^ β)) / β ≤ Real.log (kernelK α (x ^ β / (x ^ β + y ^ β)))) :
    let lam := x ^ β / (x ^ β + y ^ β)
    powerMean β x y ≤ kernelK α lam * x ^ lam * y ^ (1 - lam) := by
  intro lam
  have hxb : 0 < x ^ β := Real.rpow_pos_of_pos hx β
  have hyb : 0 < y ^ β := Real.rpow_pos_of_pos hy β
  have hS : 0 < x ^ β + y ^ β := add_pos hxb hyb
  have hlam0 : 0 < lam := div_pos hxb hS
  have h1ml_eq : 1 - lam = y ^ β / (x ^ β + y ^ β) := by
    dsimp only [lam]; field_simp [hS.ne']; ring
  have h1ml0 : 0 < 1 - lam := by rw [h1ml_eq]; exact div_pos hyb hS
  have hrhs_pos : 0 < kernelK α lam * x ^ lam * y ^ (1 - lam) :=
    mul_pos (mul_pos (kernelK_pos α lam) (Real.rpow_pos_of_pos hx _)) (Real.rpow_pos_of_pos hy _)
  have hlhs_pos : 0 < powerMean β x y := powerMean_pos hx hy
  refine (Real.log_le_log_iff hlhs_pos hrhs_pos).mp ?_
  unfold powerMean
  rw [Real.log_rpow hS, Real.log_mul (mul_pos (kernelK_pos α lam) (Real.rpow_pos_of_pos hx _)).ne'
      (Real.rpow_pos_of_pos hy _).ne',
    Real.log_mul (kernelK_pos α lam).ne' (Real.rpow_pos_of_pos hx _).ne',
    Real.log_rpow hx, Real.log_rpow hy]
  -- Compute `binEnt lam / β` explicitly!
  have hbin : binEnt lam / β = (1 / β) * Real.log (x ^ β + y ^ β) - lam * Real.log x - (1 - lam) * Real.log y := by
    unfold binEnt
    have hlog_lam : Real.log lam = β * Real.log x - Real.log (x ^ β + y ^ β) := by
      dsimp only [lam]; rw [Real.log_div hxb.ne' hS.ne', Real.log_rpow hx, mul_comm]
    have hlog_1ml : Real.log (1 - lam) = β * Real.log y - Real.log (x ^ β + y ^ β) := by
      rw [h1ml_eq, Real.log_div hyb.ne' hS.ne', Real.log_rpow hy, mul_comm]
    rw [hlog_lam, hlog_1ml]
    field_simp [hβ.ne']; ring
  linarith [hlog, hbin]

/-- Strict version of `powerMean_le_kernelK_mul`. -/
lemma powerMean_lt_kernelK_mul {α β x y : ℝ} (hβ : 0 < β) (hx : 0 < x) (hy : 0 < y)
    (hlog : binEnt (x ^ β / (x ^ β + y ^ β)) / β < Real.log (kernelK α (x ^ β / (x ^ β + y ^ β)))) :
    let lam := x ^ β / (x ^ β + y ^ β)
    powerMean β x y < kernelK α lam * x ^ lam * y ^ (1 - lam) := by
  intro lam
  have hxb : 0 < x ^ β := Real.rpow_pos_of_pos hx β
  have hyb : 0 < y ^ β := Real.rpow_pos_of_pos hy β
  have hS : 0 < x ^ β + y ^ β := add_pos hxb hyb
  have hlam0 : 0 < lam := div_pos hxb hS
  have h1ml_eq : 1 - lam = y ^ β / (x ^ β + y ^ β) := by
    dsimp only [lam]; field_simp [hS.ne']; ring
  have h1ml0 : 0 < 1 - lam := by rw [h1ml_eq]; exact div_pos hyb hS
  have hrhs_pos : 0 < kernelK α lam * x ^ lam * y ^ (1 - lam) :=
    mul_pos (mul_pos (kernelK_pos α lam) (Real.rpow_pos_of_pos hx _)) (Real.rpow_pos_of_pos hy _)
  have hlhs_pos : 0 < powerMean β x y := powerMean_pos hx hy
  refine (Real.log_lt_log_iff hlhs_pos hrhs_pos).mp ?_
  unfold powerMean
  rw [Real.log_rpow hS, Real.log_mul (mul_pos (kernelK_pos α lam) (Real.rpow_pos_of_pos hx _)).ne'
      (Real.rpow_pos_of_pos hy _).ne',
    Real.log_mul (kernelK_pos α lam).ne' (Real.rpow_pos_of_pos hx _).ne',
    Real.log_rpow hx, Real.log_rpow hy]
  have hbin : binEnt lam / β = (1 / β) * Real.log (x ^ β + y ^ β) - lam * Real.log x - (1 - lam) * Real.log y := by
    unfold binEnt
    have hlog_lam : Real.log lam = β * Real.log x - Real.log (x ^ β + y ^ β) := by
      dsimp only [lam]; rw [Real.log_div hxb.ne' hS.ne', Real.log_rpow hx, mul_comm]
    have hlog_1ml : Real.log (1 - lam) = β * Real.log y - Real.log (x ^ β + y ^ β) := by
      rw [h1ml_eq, Real.log_div hyb.ne' hS.ne', Real.log_rpow hy, mul_comm]
    rw [hlog_lam, hlog_1ml]
    field_simp [hβ.ne']; ring
  linarith [hlog, hbin]

/-- **Proposition 1 (Part 5 — Li's dimension-free power-sum R-EPI):**
For any `d ≥ 1`, `α > 1`, and densities `f, g` with finite Rényi entropy,
`1 ≤ repiRatio α (betaL α) f g`. -/
theorem prop_young_holder_li_power {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 1 < α)
    {f g : Density d} (hf : HasFiniteRenyiEntropy α f) (hg : HasFiniteRenyiEntropy α g) :
    1 ≤ repiRatio α (betaL α) f g := by
  have hβL_gt1 : 1 < betaL α := betaL_gt_one hα
  have hβL0 : 0 < betaL α := by linarith
  set Nf := renyiPower α f
  set Ng := renyiPower α g
  have hNf : 0 < Nf := renyiPower_pos α f
  have hNg : 0 < Ng := renyiPower_pos α g
  set lam := Nf ^ (betaL α) / (Nf ^ (betaL α) + Ng ^ (betaL α))
  have hxb : 0 < Nf ^ (betaL α) := Real.rpow_pos_of_pos hNf _
  have hyb : 0 < Ng ^ (betaL α) := Real.rpow_pos_of_pos hNg _
  have hlam0 : 0 < lam := div_pos hxb (add_pos hxb hyb)
  have hlam1 : lam < 1 := (div_lt_one (add_pos hxb hyb)).mpr (by linarith)
  have hli := (lem_li_scalar_part1 hα).2.2.2.2 lam ⟨hlam0, hlam1⟩
  have hpm := powerMean_le_kernelK_mul hβL0 hNf hNg hli.2
  have hker := prop_young_holder_kernel hd hα hlam0 hlam1 hf hg
  unfold repiRatio
  exact (one_le_div (powerMean_pos hNf hNg)).mpr (hpm.trans hker)

/-! ## Section 5: Proposition 2 (Full tensorization double inequalities) -/

/-- **Proposition 2 (Full statement):**
For any `d ≥ 1`, `k ≥ 1`, and `α > 1`:
1. `c_*(α) ≤ c_{kd}(α) ≤ c_d(α) ≤ 1`,
2. `1 ≤ β_d(α) ≤ β_{kd}(α) ≤ β_L(α)`. -/
theorem prop_tensorization {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) {α : ℝ} (hα : 1 < α) :
    (cStar α ≤ optLinearConst (k * d) α ∧
      optLinearConst (k * d) α ≤ optLinearConst d α ∧
      optLinearConst d α ≤ 1) ∧
    (1 ≤ optPowerExp d α ∧
      optPowerExp d α ≤ optPowerExp (k * d) α ∧
      optPowerExp (k * d) α ≤ betaL α) := by
  have hkd : 1 ≤ k * d := Nat.mul_pos hk hd
  have hβL_gt1 : 1 < betaL α := betaL_gt_one hα
  -- Part 1: Linear constant chain
  have hc_low : cStar α ≤ optLinearConst (k * d) α := by
    have hne : { y : ℝ | ∃ (f g : Density (k * d)),
        HasFiniteRenyiEntropy α f ∧ HasFiniteRenyiEntropy α g ∧ y = repiRatio α 1 f g }.Nonempty := by
      have hG := hasFiniteRenyiEntropy_stdGaussianD (k * d) (show 0 < α by linarith)
      exact ⟨_, stdGaussianD (k * d), stdGaussianD (k * d), hG, hG, rfl⟩
    refine le_csInf hne ?_
    rintro y ⟨f, g, hf, hg, rfl⟩
    have h := prop_young_holder_ram_sason hkd hα hf hg
    exact h.1.trans h.2
  have hc_mid := prop_tensorization_inner hd hk hα
  have hc_top := optLinearConst_le_one hd hα
  -- Part 2: Power-sum exponent chain
  let S_d : Set ℝ := { β : ℝ | 0 < β ∧ ∀ (f g : Density d),
    HasFiniteRenyiEntropy α f → HasFiniteRenyiEntropy α g → 1 ≤ repiRatio α β f g }
  let S_kd : Set ℝ := { β : ℝ | 0 < β ∧ ∀ (f g : Density (k * d)),
    HasFiniteRenyiEntropy α f → HasFiniteRenyiEntropy α g → 1 ≤ repiRatio α β f g }
  have hβL_mem_kd : betaL α ∈ S_kd :=
    ⟨by linarith, fun f g hf hg => prop_young_holder_li_power hkd hα hf hg⟩
  have hS_kd_sub : S_kd ⊆ S_d := by
    rintro β ⟨hβ, hvalid⟩
    refine ⟨hβ, fun f g hf hg => ?_⟩
    rw [← repiRatio_tensor hd hk hα hf hg]
    exact hvalid (tensorDensity k f) (tensorDensity k g)
      (hasFiniteRenyiEntropy_tensor hf) (hasFiniteRenyiEntropy_tensor hg)
  have hS_d_bdd : ∀ β ∈ S_d, (1 : ℝ) ≤ β := by
    rintro β ⟨hβ, hvalid⟩
    -- Test on standard Gaussian: `N_α(G * G) = 2 N_α(G)`, `P_β(N_α(G), N_α(G)) = 2^{1/β} N_α(G)`,
    -- so `1 ≤ 2 / 2^{1/β}` implies `2^{1/β} ≤ 2`, i.e., `1/β ≤ 1`, i.e., `1 ≤ β`!
    have hG := hasFiniteRenyiEntropy_stdGaussianD d (show 0 < α by linarith)
    have h1 := hvalid (stdGaussianD d) (stdGaussianD d) hG hG
    unfold repiRatio at h1
    rw [renyiPower_congr_pdf (convDensityD_stdGaussianD d),
      renyiPower_dilate hd hα (Real.sqrt 2) (Real.sqrt_pos.mpr (by norm_num)) hG,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
    set N := renyiPower α (stdGaussianD d)
    have hN : 0 < N := renyiPower_pos α _
    have hpm : powerMean β N N = (2 : ℝ) ^ (1 / β) * N := by
      unfold powerMean
      rw [show N ^ β + N ^ β = 2 * N ^ β by ring,
        Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hN β).le,
        ← Real.rpow_mul hN.le, mul_one_div_cancel hβ.ne', Real.rpow_one]
    rw [hpm] at h1
    have hle : (2 : ℝ) ^ (1 / β) * N ≤ 2 * N := (one_le_div (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hN)).mp h1
    have h2le : (2 : ℝ) ^ (1 / β) ≤ 2 ^ (1 : ℝ) := by
      rw [Real.rpow_one]; exact le_of_mul_le_mul_right hle hN
    have hexp : 1 / β ≤ 1 := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h2le
    exact (div_le_one hβ).mp hexp
  have hβ_low : 1 ≤ optPowerExp d α :=
    le_csInf ⟨betaL α, hS_kd_sub hβL_mem_kd⟩ hS_d_bdd
  have hβ_mid : optPowerExp d α ≤ optPowerExp (k * d) α :=
    csInf_le_csInf ⟨1, hS_d_bdd⟩ ⟨betaL α, hβL_mem_kd⟩ hS_kd_sub
  have hβ_top : optPowerExp (k * d) α ≤ betaL α :=
    csInf_le ⟨1, fun β hβ => hS_d_bdd β (hS_kd_sub hβ)⟩ hβL_mem_kd
  exact ⟨⟨hc_low, hc_mid, hc_top⟩, ⟨hβ_low, hβ_mid, hβ_top⟩⟩

/-! ## Section 6: Lemma 3(2) (Endpoint-ratio exclusion for power-sum R-EPI) -/

/-- **Lemma 3(2) (Endpoint-ratio exclusion):**
For any `d ≥ 1`, `α > 1`, and `β₀ ∈ (1, β_L(α))`, there exists an explicit threshold
`τ ∈ (0, 1)` (depending only on `α` and `β₀`, independent of `d`) such that for ALL
densities `f, g` on `ℝ^d` with finite Rényi entropy satisfying
`min(N_α(f), N_α(g)) / max(N_α(f), N_α(g)) ≤ τ`, we have strictly `1 < repiRatio α β₀ f g`. -/
theorem lem_li_scalar_part2 {d : ℕ} (hd : 1 ≤ d) {α β₀ : ℝ} (hα : 1 < α)
    (hβ₀_gt1 : 1 < β₀) (_hβ₀_lt : β₀ < betaL α) :
    ∃ τ ∈ Ioo (0 : ℝ) 1, ∀ (f g : Density d),
      HasFiniteRenyiEntropy α f → HasFiniteRenyiEntropy α g →
      min (renyiPower α f) (renyiPower α g) / max (renyiPower α f) (renyiPower α g) ≤ τ →
      1 < repiRatio α β₀ f g := by
  have hβ₀_pos : 0 < β₀ := by linarith
  have hlim0 := (lem_li_scalar_part1 hα).2.2.1
  have htarget_pos : 0 < 1 - 1 / β₀ := by rw [sub_pos]; exact (div_lt_one hβ₀_pos).mpr hβ₀_gt1
  -- Since `defectD α lam / binEnt lam → 0` as `lam → 0+`, there exists `δ ∈ (0, 1/2)` such that
  -- `defectD α lam / binEnt lam < 1 - 1 / β₀` for all `lam ∈ (0, δ]`!
  have hev := (tendsto_order.mp hlim0).2 (1 - 1 / β₀) htarget_pos
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set δ := min (r / 2) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt_half : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsmall : ∀ lam ∈ Ioc (0 : ℝ) δ, defectD α lam / binEnt lam < 1 - 1 / β₀ := fun lam hlam => by
    have hdist : dist lam 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hlam.1]; exact lt_of_le_of_lt hlam.2 hδ_lt_r
    exact hr_sub ⟨hdist, hlam.1⟩
  -- Choose `τ = (δ / (1 - δ))^(1 / β₀) ∈ (0, 1)`: then `t ≤ τ` implies `t^β₀ / (1 + t^β₀) ≤ δ`!
  set τ := (δ / (1 - δ)) ^ (1 / β₀)
  have h1mδ : 0 < 1 - δ := by linarith
  have hδ_ratio_pos : 0 < δ / (1 - δ) := div_pos hδ0 h1mδ
  have hδ_ratio_lt1 : δ / (1 - δ) < 1 := (div_lt_one h1mδ).mpr (by linarith)
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hδ_ratio_pos _
  have hτ1 : τ < 1 := Real.rpow_lt_one hδ_ratio_pos.le hδ_ratio_lt1 (by positivity)
  refine ⟨τ, ⟨hτ0, hτ1⟩, fun f g hf hg ht_le => ?_⟩
  set Nf := renyiPower α f
  set Ng := renyiPower α g
  have hNf : 0 < Nf := renyiPower_pos α f
  have hNg : 0 < Ng := renyiPower_pos α g
  set lam := Nf ^ β₀ / (Nf ^ β₀ + Ng ^ β₀)
  have hxb : 0 < Nf ^ β₀ := Real.rpow_pos_of_pos hNf β₀
  have hyb : 0 < Ng ^ β₀ := Real.rpow_pos_of_pos hNg β₀
  have hlam0 : 0 < lam := div_pos hxb (add_pos hxb hyb)
  have hlam1 : lam < 1 := (div_lt_one (add_pos hxb hyb)).mpr (by linarith)
  have h1ml_eq : 1 - lam = Ng ^ β₀ / (Nf ^ β₀ + Ng ^ β₀) := by
    dsimp only [lam]; field_simp [(add_pos hxb hyb).ne']; ring
  -- Show `min lam (1 - lam) ≤ δ`!
  have hmin_lam : min lam (1 - lam) ≤ δ := by
    set t := min Nf Ng / max Nf Ng
    have ht0 : 0 < t := div_pos (lt_min hNf hNg) (lt_max_of_lt_left hNf)
    have ht_pow : t ^ β₀ ≤ δ / (1 - δ) := by
      have h1 := Real.rpow_le_rpow ht0.le ht_le hβ₀_pos.le
      refine h1.trans_eq ?_
      dsimp only [τ]; rw [← Real.rpow_mul hδ_ratio_pos.le, one_div_mul_cancel hβ₀_pos.ne', Real.rpow_one]
    have hfrac_le : t ^ β₀ / (1 + t ^ β₀) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : t ^ β₀ * (1 - δ) ≤ δ := (le_div_iff₀ h1mδ).mp ht_pow
      linarith
    have hmin_eq : min lam (1 - lam) = t ^ β₀ / (1 + t ^ β₀) := by
      rcases le_total Nf Ng with hle | hle
      · have hlam_le : lam ≤ 1 - lam := by
          rw [h1ml_eq]
          exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hNf.le hle hβ₀_pos.le) (add_pos hxb hyb).le
        rw [min_eq_left hlam_le]
        have ht_eq : t = Nf / Ng := by dsimp only [t]; rw [min_eq_left hle, max_eq_right hle]
        rw [ht_eq, Real.div_rpow hNf.le hNg.le]
        dsimp only [lam]; field_simp [hyb.ne', (add_pos hxb hyb).ne']; ring
      · have hlam_ge : 1 - lam ≤ lam := by
          rw [h1ml_eq]
          exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hNg.le hle hβ₀_pos.le) (add_pos hxb hyb).le
        rw [min_eq_right hlam_ge, h1ml_eq]
        have ht_eq : t = Ng / Nf := by dsimp only [t]; rw [min_eq_right hle, max_eq_left hle]
        rw [ht_eq, Real.div_rpow hNg.le hNf.le]
        field_simp [hxb.ne', (add_pos hxb hyb).ne']
    rw [hmin_eq]; exact hfrac_le
  -- Hence `defectD α lam / binEnt lam < 1 - 1 / β₀` (using symmetry if `1 - lam ≤ δ`)!
  have hratio_lt : defectD α lam / binEnt lam < 1 - 1 / β₀ := by
    rcases le_total lam (1 - lam) with hle | hle
    · rw [min_eq_left hle] at hmin_lam
      exact hsmall lam ⟨hlam0, hmin_lam⟩
    · rw [min_eq_right hle] at hmin_lam
      rw [← (lem_li_scalar_part1 hα).1 lam]
      exact hsmall (1 - lam) ⟨by linarith, hmin_lam⟩
  have hbin_pos : 0 < binEnt lam := binEnt_pos hlam0 hlam1
  have hlog_lt : binEnt lam / β₀ < Real.log (kernelK α lam) := by
    rw [log_kernelK]
    have h1 : defectD α lam < (1 - 1 / β₀) * binEnt lam := (div_lt_iff₀ hbin_pos).mp hratio_lt
    linarith [show (1 - 1 / β₀) * binEnt lam = binEnt lam - binEnt lam / β₀ by ring]
  have hpm := powerMean_lt_kernelK_mul hβ₀_pos hNf hNg hlog_lt
  have hker := prop_young_holder_kernel hd hα hlam0 hlam1 hf hg
  unfold repiRatio
  exact (one_lt_div (powerMean_pos hNf hNg)).mpr (lt_of_lt_of_le hpm hker)

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp
