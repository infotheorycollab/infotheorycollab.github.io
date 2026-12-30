import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.SteinerApprox
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Compactness
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.EulerLagrange
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.SharpYoung

/-!
# Fixed-Dimensional Linear Gap (`thm_linear_gap`, Theorem 2) and Power-Sum Gap (`thm_power_sum`, Theorem 4)

Assembles:
1. `thm_linear_gap` (Theorem 2): for every `d ≥ 1` and `α > 1`,
   `cStar α < optLinearConst d α < 1`, attainment of `optLinearConst d α` by a bounded,
   continuous, compactly supported, radially symmetric nonincreasing pair `(f, g)`, and strong
   `L¹ ∩ L^α` precompactness of every normalized radial nonincreasing minimizing sequence.
2. `thm_power_sum` (Theorem 4): for every `d ≥ 1` and `α > 1`,
   `1 < optPowerExp d α < betaL α`, and attainment of the power-sum R-EPI at `β = optPowerExp d α`
   by a bounded, continuous, compactly supported, radially symmetric nonincreasing pair `(f, g)`.
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

/-! ## Helper: Common Dilation Normalization `N_α(f) + N_α(g) = 1` -/

private lemma exists_dilate_norm_sum_one {d : ℕ} (hd : 1 ≤ d) {α β : ℝ}
    (hα : 1 < α) (hβ : 0 < β) {f g : Density d}
    (hf : HasFiniteRenyiEntropy α f) (hg : HasFiniteRenyiEntropy α g)
    (hf_rad : IsRadialNoninc f.pdf) (hg_rad : IsRadialNoninc g.pdf) :
    ∃ f' g' : Density d,
      IsRadialNoninc f'.pdf ∧ IsRadialNoninc g'.pdf ∧
      HasFiniteRenyiEntropy α f' ∧ HasFiniteRenyiEntropy α g' ∧
      renyiPower α f' + renyiPower α g' = 1 ∧
      repiRatio α β f' g' = repiRatio α β f g := by
  set S := renyiPower α f + renyiPower α g
  have hS_pos : 0 < S := add_pos (renyiPower_pos α f) (renyiPower_pos α g)
  set σ := (Real.sqrt S)⁻¹
  have hσ_pos : 0 < σ := inv_pos.mpr (Real.sqrt_pos.mpr hS_pos)
  let f' := dilateDensity σ hσ_pos f
  let g' := dilateDensity σ hσ_pos g
  have hrad_dil : ∀ (u : Density d), IsRadialNoninc u.pdf → IsRadialNoninc (dilateDensity σ hσ_pos u).pdf := by
    intro u hu x y hxy
    dsimp only [dilateDensity]
    refine mul_le_mul_of_nonneg_left (hu _ _ ?_) (by positivity)
    have hnorm_div : ∀ z : Fin d → ℝ, euclidNorm (fun i => z i / σ) = σ⁻¹ * euclidNorm z := fun z => by
      unfold euclidNorm euclidNormSq
      have hsq : (∑ i : Fin d, (z i / σ) ^ 2) = (σ⁻¹) ^ 2 * ∑ i : Fin d, (z i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hσ_pos.le)]
    rw [hnorm_div, hnorm_div]
    exact mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hσ_pos.le)
  have hf'_fin : HasFiniteRenyiEntropy α f' := hasFiniteRenyiEntropy_dilate σ hσ_pos hf
  have hg'_fin : HasFiniteRenyiEntropy α g' := hasFiniteRenyiEntropy_dilate σ hσ_pos hg
  have hsum1 : renyiPower α f' + renyiPower α g' = 1 := by
    rw [renyiPower_dilate hd hα σ hσ_pos hf, renyiPower_dilate hd hα σ hσ_pos hg, ← mul_add]
    have hsq : σ ^ 2 = S⁻¹ := by dsimp only [σ]; rw [inv_pow, Real.sq_sqrt hS_pos.le]
    rw [hsq, inv_mul_cancel₀ hS_pos.ne']
  exact ⟨f', g', hrad_dil f hf_rad, hrad_dil g hg_rad, hf'_fin, hg'_fin, hsum1,
    repiRatio_dilate hd hα hβ.ne' σ hσ_pos hf hg⟩

private lemma renyiPower_congr_ae {d : ℕ} {α : ℝ} {f g : Density d}
    (h : f.pdf =ᵐ[volume] g.pdf) :
    renyiPower α f = renyiPower α g := by
  unfold renyiPower InfoTheory.Problems.RenyiEntropyPowerSharp.renyiEntropyPower
    InfoTheory.renyiDiffEntropy
  have hint : ∫ x, (f.pdf x) ^ α = ∫ x, (g.pdf x) ^ α :=
    integral_congr_ae (h.mono fun x hx => by dsimp only; rw [hx])
  rw [hint]

private lemma convDensityD_congr_ae_pt {d : ℕ} {f1 f2 g1 g2 : Density d}
    (hf : f1.pdf =ᵐ[volume] f2.pdf) (hg : g1.pdf =ᵐ[volume] g2.pdf) :
    ∀ x, (convDensityD f1 g1).pdf x = (convDensityD f2 g2).pdf x := fun x => by
  dsimp only [convDensityD]
  have hsub : (fun y : Fin d → ℝ => g1.pdf (x - y)) =ᵐ[volume] (fun y => g2.pdf (x - y)) :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hg
  exact integral_congr_ae (hf.mp (hsub.mono fun y hgy hfy => by dsimp only at hgy ⊢; rw [hfy, hgy]))

private lemma optLinearConst_lt_one_aux {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 1 < α)
    (hc_le_repi : ∀ (f g : Density d), HasFiniteRenyiEntropy α f → HasFiniteRenyiEntropy α g →
      optLinearConst d α ≤ repiRatio α 1 f g) :
    optLinearConst d α < 1 := by
  have hα0 : 0 < α := by linarith
  refine lt_of_le_of_ne (optLinearConst_le_one hd hα) ?_
  intro heq
  have hG := hasFiniteRenyiEntropy_stdGaussianD d hα0
  have hmin_G : ∀ f' g' : Density d, HasFiniteRenyiEntropy α f' → HasFiniteRenyiEntropy α g' →
      repiRatio α 1 (stdGaussianD d) (stdGaussianD d) ≤ repiRatio α 1 f' g' := fun f' g' hf' hg' =>
    calc repiRatio α 1 (stdGaussianD d) (stdGaussianD d)
        = 1 := repiRatio_one_stdGaussianD hd hα
      _ = optLinearConst d α := heq.symm
      _ ≤ repiRatio α 1 f' g' := hc_le_repi f' g' hf' hg'
  obtain ⟨f_rep, _, hfae, _, _, _, hf_cs, _, _, _, _, _, _, _⟩ :=
    thm_el hd hα zero_lt_one hG hG hmin_G
  obtain ⟨R, hR⟩ := hf_cs.isCompact.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let box : Set (Fin d → ℝ) := Set.univ.pi fun _ => Ioo (max R 0 + 1) (max R 0 + 2)
  have hbox_open : IsOpen box := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hbox_ne : box.Nonempty := ⟨fun _ => max R 0 + 3 / 2, fun _ _ => ⟨by linarith, by linarith⟩⟩
  have hbox_pos : 0 < volume box := hbox_open.measure_pos volume hbox_ne
  have hbox_sub : box ⊆ { x : Fin d → ℝ | f_rep.pdf x ≠ (stdGaussianD d).pdf x } := fun x hx => by
    have hf0 : f_rep.pdf x = 0 := by
      by_contra hne
      have hmem : x ∈ Metric.closedBall (0 : Fin d → ℝ) R := hR (subset_tsupport _ (Function.mem_support.mpr hne))
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have h0 := hx ⟨0, hd⟩ (Set.mem_univ _)
      have hle : |x ⟨0, hd⟩| ≤ ‖x‖ := by
        have := norm_le_pi_norm x ⟨0, hd⟩
        rwa [Real.norm_eq_abs] at this
      have hpos : 0 < x ⟨0, hd⟩ := by linarith [le_max_right R 0, h0.1]
      rw [abs_of_pos hpos] at hle
      linarith [le_max_left R 0, h0.1]
    have hGpos : 0 < (stdGaussianD d).pdf x := by
      dsimp only [stdGaussianD, gaussianPdf1D]
      exact Finset.prod_pos fun _ _ =>
        mul_pos (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
    show f_rep.pdf x ≠ (stdGaussianD d).pdf x
    rw [hf0]; exact hGpos.ne
  have hnull : volume { x : Fin d → ℝ | f_rep.pdf x ≠ (stdGaussianD d).pdf x } = 0 := ae_iff.mp hfae
  exact hbox_pos.ne' (measure_mono_null hbox_sub hnull)

/-! ## Theorem 2: Attainment, Precompactness, and Strict Fixed-Dimensional Linear Gap -/

/-- **Theorem 2 (`thm:linear-gap`):**
For every dimension `d ≥ 1` and every Rényi order `α ∈ (1, ∞)`:
1. `cStar α < optLinearConst d α < 1`.
2. `optLinearConst d α` is attained by a pair `(f, g)` of bounded, continuous, compactly supported,
   radially symmetric nonincreasing densities with `HasFiniteRenyiEntropy α`.
3. Every radially symmetric nonincreasing minimizing sequence `(f_j, g_j)` normalized by
   `N_α(f_j) + N_α(g_j) = 1` admits a subsequence converging strongly in `L¹ ∩ L^α` in each factor
   to a minimizing pair. -/
theorem thm_linear_gap {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 1 < α) :
    (cStar α < optLinearConst d α ∧ optLinearConst d α < 1) ∧
    (∃ (f g : Density d),
      HasFiniteRenyiEntropy α f ∧ HasFiniteRenyiEntropy α g ∧
      Continuous f.pdf ∧ Continuous g.pdf ∧
      HasCompactSupport f.pdf ∧ HasCompactSupport g.pdf ∧
      (∃ Bf : ℝ, ∀ x, f.pdf x ≤ Bf) ∧ (∃ Bg : ℝ, ∀ x, g.pdf x ≤ Bg) ∧
      IsRadialNoninc f.pdf ∧ IsRadialNoninc g.pdf ∧
      repiRatio α 1 f g = optLinearConst d α) ∧
    (∀ (f_seq g_seq : ℕ → Density d),
      (∀ j, IsRadialNoninc (f_seq j).pdf) → (∀ j, IsRadialNoninc (g_seq j).pdf) →
      (∀ j, HasFiniteRenyiEntropy α (f_seq j)) → (∀ j, HasFiniteRenyiEntropy α (g_seq j)) →
      (∀ j, renyiPower α (f_seq j) + renyiPower α (g_seq j) = 1) →
      Tendsto (fun j => repiRatio α 1 (f_seq j) (g_seq j)) atTop (𝓝 (optLinearConst d α)) →
      ∃ (σ : ℕ → ℕ) (f g : Density d),
        StrictMono σ ∧
        HasFiniteRenyiEntropy α f ∧ HasFiniteRenyiEntropy α g ∧
        repiRatio α 1 f g = optLinearConst d α ∧
        Tendsto (fun j => ∫ x, |(f_seq (σ j)).pdf x - f.pdf x|) atTop (𝓝 0) ∧
        Tendsto (fun j => ∫ x, |(g_seq (σ j)).pdf x - g.pdf x|) atTop (𝓝 0) ∧
        Tendsto (fun j => ∫ x, |(f_seq (σ j)).pdf x - f.pdf x| ^ α) atTop (𝓝 0) ∧
        Tendsto (fun j => ∫ x, |(g_seq (σ j)).pdf x - g.pdf x| ^ α) atTop (𝓝 0)) := by
  have hα0 : 0 < α := by linarith
  -- Step 1: `1 / 2 ≤ optLinearConst d α < 1` (Gaussian cannot be a minimizer by `thm_el`!).
  have hc_ge_half : (1 / 2 : ℝ) ≤ optLinearConst d α := by
    have hG := hasFiniteRenyiEntropy_stdGaussianD d hα0
    refine le_csInf ⟨_, stdGaussianD d, stdGaussianD d, hG, hG, rfl⟩ ?_
    rintro y ⟨f, g, hf, hg, rfl⟩
    exact repiRatio_one_ge_half hd hα hf hg
  have hc_le_one : optLinearConst d α ≤ 1 := optLinearConst_le_one hd hα
  have hc_le_repi : ∀ (f g : Density d), HasFiniteRenyiEntropy α f → HasFiniteRenyiEntropy α g →
      optLinearConst d α ≤ repiRatio α 1 f g := fun f g hf hg => by
    refine csInf_le ⟨1 / 2, ?_⟩ ⟨f, g, hf, hg, rfl⟩
    rintro y ⟨f', g', hf', hg', rfl⟩
    exact repiRatio_one_ge_half hd hα hf' hg'
  have hc_lt_one : optLinearConst d α < 1 := optLinearConst_lt_one_aux hd hα hc_le_repi
  -- Step 2: Prove Part 3 (precompactness of any normalized radial minimizing sequence)!
  have hprecomp : ∀ (f_seq g_seq : ℕ → Density d),
      (∀ j, IsRadialNoninc (f_seq j).pdf) → (∀ j, IsRadialNoninc (g_seq j).pdf) →
      (∀ j, HasFiniteRenyiEntropy α (f_seq j)) → (∀ j, HasFiniteRenyiEntropy α (g_seq j)) →
      (∀ j, renyiPower α (f_seq j) + renyiPower α (g_seq j) = 1) →
      Tendsto (fun j => repiRatio α 1 (f_seq j) (g_seq j)) atTop (𝓝 (optLinearConst d α)) →
      ∃ (σ : ℕ → ℕ) (f0 g0 : (Fin d → ℝ) → ℝ) (f_tilde g_tilde : Density d),
        StrictMono σ ∧
        (∀ x, 0 ≤ f0 x) ∧ (∀ x, 0 ≤ g0 x) ∧
        IsRadialNonincPos f0 ∧ IsRadialNonincPos g0 ∧
        (∀ x, f_tilde.pdf x = f0 x) ∧ (∀ x, g_tilde.pdf x = g0 x) ∧
        HasFiniteRenyiEntropy α f_tilde ∧ HasFiniteRenyiEntropy α g_tilde ∧
        repiRatio α 1 f_tilde g_tilde = optLinearConst d α ∧
        Tendsto (fun j => ∫ x, |(f_seq (σ j)).pdf x - f_tilde.pdf x|) atTop (𝓝 0) ∧
        Tendsto (fun j => ∫ x, |(g_seq (σ j)).pdf x - g_tilde.pdf x|) atTop (𝓝 0) ∧
        Tendsto (fun j => ∫ x, |(f_seq (σ j)).pdf x - f_tilde.pdf x| ^ α) atTop (𝓝 0) ∧
        Tendsto (fun j => ∫ x, |(g_seq (σ j)).pdf x - g_tilde.pdf x| ^ α) atTop (𝓝 0) := by
    intro f_seq g_seq hf_rad hg_rad hf_fin hg_fin hnorm hlim
    -- `A_j = N_α(f_j) ∈ [0, 1]`, extract subsequence `τ` with `A_{τ j} → A`!
    have hA_mem : ∀ j, renyiPower α (f_seq j) ∈ Icc (0 : ℝ) 1 := fun j =>
      ⟨(renyiPower_pos α _).le, by linarith [hnorm j, renyiPower_pos α (g_seq j)]⟩
    obtain ⟨A, _hA_mem, τ, hτ_mono, hA_lim⟩ := isCompact_Icc.tendsto_subseq hA_mem
    have hB_lim : Tendsto (fun j => renyiPower α (g_seq (τ j))) atTop (𝓝 (1 - A)) := by
      have heq : (fun j => renyiPower α (g_seq (τ j))) = fun j => 1 - renyiPower α (f_seq (τ j)) := by
        funext j; linarith [hnorm (τ j)]
      rw [heq]; exact tendsto_const_nhds.sub hA_lim
    -- Show `A > 0` and `1 - A > 0` using `max(A_j, 1 - A_j) ≤ R_1(f_j, g_j) → c_d(α) < 1`!
    have hmax_le : ∀ j, max (renyiPower α (f_seq (τ j))) (renyiPower α (g_seq (τ j))) ≤
        repiRatio α 1 (f_seq (τ j)) (g_seq (τ j)) := fun j => by
      unfold repiRatio
      rw [powerMean_one (renyiPower_pos α _).le (renyiPower_pos α _).le, hnorm (τ j), div_one]
      exact renyiPower_conv_ge_max hd hα (hf_fin (τ j)) (hg_fin (τ j))
    have hA_le : A ≤ optLinearConst d α :=
      le_of_tendsto_of_tendsto hA_lim (hlim.comp hτ_mono.tendsto_atTop)
        (Eventually.of_forall fun j => (le_max_left _ _).trans (hmax_le j))
    have hB_le : 1 - A ≤ optLinearConst d α :=
      le_of_tendsto_of_tendsto hB_lim (hlim.comp hτ_mono.tendsto_atTop)
        (Eventually.of_forall fun j => (le_max_right _ _).trans (hmax_le j))
    have hA_pos : 0 < A := by linarith
    have hB_pos : 0 < 1 - A := by linarith
    -- Apply `lem_compactness`!
    obtain ⟨σ0, f0, g0, f_tilde, g_tilde, hσ0_mono, hf0_rad, hg0_rad, hf0_nn, hg0_nn,
      _, _, _, _, _, _, _, _, hf_tilde_eq, hg_tilde_eq, hf_tilde_fin, hg_tilde_fin,
      _, _, _, _, _, hpart3⟩ :=
      lem_compactness hd hα (fun j => f_seq (τ j)) (fun j => g_seq (τ j))
        (fun j => hf_rad (τ j)) (fun j => hg_rad (τ j))
        (fun j => hf_fin (τ j)) (fun j => hg_fin (τ j))
        (fun j => hnorm (τ j)) hA_pos hB_pos zero_lt_one (by linarith : 0 < optLinearConst d α)
        (fun _ => 1) (fun _ => zero_lt_one) hA_lim hB_lim tendsto_const_nhds (hlim.comp hτ_mono.tendsto_atTop)
    have hge := hc_le_repi f_tilde g_tilde hf_tilde_fin hg_tilde_fin
    obtain ⟨hm1, hn1, hratio_eq, hL1f, hL1g, hLαf, hLαg⟩ := hpart3 hge
    have hft_eq : ∀ x, f_tilde.pdf x = f0 x := fun x => by rw [hf_tilde_eq x, hm1, div_one]
    have hgt_eq : ∀ x, g_tilde.pdf x = g0 x := fun x => by rw [hg_tilde_eq x, hn1, div_one]
    refine ⟨τ ∘ σ0, f0, g0, f_tilde, g_tilde, hτ_mono.comp hσ0_mono, hf0_nn, hg0_nn,
      hf0_rad, hg0_rad, hft_eq, hgt_eq, hf_tilde_fin, hg_tilde_fin, hratio_eq, ?_, ?_, ?_, ?_⟩
    · simpa [hft_eq] using hL1f
    · simpa [hgt_eq] using hL1g
    · simpa [hft_eq] using hLαf
    · simpa [hgt_eq] using hLαg
  -- Step 3: Build a normalized radial minimizing sequence using `exists_radial_le_repiRatio_approx` + dilation!
  have hseq_ex : ∀ j : ℕ, ∃ f g : Density d,
      IsRadialNoninc f.pdf ∧ IsRadialNoninc g.pdf ∧
      HasFiniteRenyiEntropy α f ∧ HasFiniteRenyiEntropy α g ∧
      renyiPower α f + renyiPower α g = 1 ∧
      repiRatio α 1 f g < optLinearConst d α + 1 / ((j : ℝ) + 1) := fun j => by
    have hε : (0 : ℝ) < 1 / (2 * ((j : ℝ) + 1)) := by positivity
    have hne : { y : ℝ | ∃ (f g : Density d),
        HasFiniteRenyiEntropy α f ∧ HasFiniteRenyiEntropy α g ∧ y = repiRatio α 1 f g }.Nonempty :=
      ⟨_, stdGaussianD d, stdGaussianD d, hasFiniteRenyiEntropy_stdGaussianD d hα0,
        hasFiniteRenyiEntropy_stdGaussianD d hα0, rfl⟩
    obtain ⟨y, ⟨f0, g0, hf0, hg0, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hne (by linarith : optLinearConst d α < optLinearConst d α + 1 / (2 * ((j : ℝ) + 1)))
    obtain ⟨fr, gr, hfr_rad, hgr_rad, hfr_fin, hgr_fin, hr_le⟩ :=
      exists_radial_le_repiRatio_approx hd hα zero_lt_one hf0 hg0 hε
    obtain ⟨fn, gn, hfn_rad, hgn_rad, hfn_fin, hgn_fin, hfn_sum, hfn_rat⟩ :=
      exists_dilate_norm_sum_one hd hα zero_lt_one hfr_fin hgr_fin hfr_rad hgr_rad
    refine ⟨fn, gn, hfn_rad, hgn_rad, hfn_fin, hgn_fin, hfn_sum, ?_⟩
    rw [hfn_rat]
    have h2 : 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) = 1 / ((j : ℝ) + 1) := by
      have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      field_simp [hpos.ne']; ring
    linarith
  let f_min : ℕ → Density d := fun j => (hseq_ex j).choose
  let g_min : ℕ → Density d := fun j => (hseq_ex j).choose_spec.choose
  have hf_min_rad : ∀ j, IsRadialNoninc (f_min j).pdf := fun j => (hseq_ex j).choose_spec.choose_spec.1
  have hg_min_rad : ∀ j, IsRadialNoninc (g_min j).pdf := fun j => (hseq_ex j).choose_spec.choose_spec.2.1
  have hf_min_fin : ∀ j, HasFiniteRenyiEntropy α (f_min j) := fun j => (hseq_ex j).choose_spec.choose_spec.2.2.1
  have hg_min_fin : ∀ j, HasFiniteRenyiEntropy α (g_min j) := fun j => (hseq_ex j).choose_spec.choose_spec.2.2.2.1
  have hmin_norm : ∀ j, renyiPower α (f_min j) + renyiPower α (g_min j) = 1 :=
    fun j => (hseq_ex j).choose_spec.choose_spec.2.2.2.2.1
  have hmin_lim : Tendsto (fun j => repiRatio α 1 (f_min j) (g_min j)) atTop (𝓝 (optLinearConst d α)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun j => hc_le_repi (f_min j) (g_min j) (hf_min_fin j) (hg_min_fin j))
      (fun j => ((hseq_ex j).choose_spec.choose_spec.2.2.2.2.2).le)
  -- Apply `hprecomp` + `thm_el` to get a bounded continuous compactly supported radial minimizer `(f_rep, g_rep)`!
  obtain ⟨_, f0, g0, f_tilde, g_tilde, _, hf0_nn, hg0_nn, hf0_rad, hg0_rad, hft_eq, hgt_eq,
    hf_tilde_fin, hg_tilde_fin, htilde_rat, _, _, _, _⟩ :=
    hprecomp f_min g_min hf_min_rad hg_min_rad hf_min_fin hg_min_fin hmin_norm hmin_lim
  have htilde_min : ∀ f' g' : Density d, HasFiniteRenyiEntropy α f' → HasFiniteRenyiEntropy α g' →
      repiRatio α 1 f_tilde g_tilde ≤ repiRatio α 1 f' g' := fun f' g' hf' hg' => by
    rw [htilde_rat]; exact hc_le_repi f' g' hf' hg'
  obtain ⟨f_rep, g_rep, hfae, hgae, hf_cont, hg_cont, hf_cs, hg_cs, hf_bdd, hg_bdd,
    hf_rep_fin, hg_rep_fin, _, hrad_part⟩ :=
    thm_el hd hα zero_lt_one hf_tilde_fin hg_tilde_fin htilde_min
  obtain ⟨hf_rep_rad, hg_rep_rad, _, _⟩ := hrad_part f0 g0 hf0_nn hg0_nn hf0_rad hg0_rad
    (Eventually.of_forall hft_eq) (Eventually.of_forall hgt_eq)
  have hrep_rat : repiRatio α 1 f_rep g_rep = optLinearConst d α := by
    have hsame : repiRatio α 1 f_rep g_rep = repiRatio α 1 f_tilde g_tilde := by
      unfold repiRatio
      rw [renyiPower_congr_ae hfae, renyiPower_congr_ae hgae,
        renyiPower_congr_pdf (convDensityD_congr_ae_pt hfae hgae)]
    exact hsame.trans htilde_rat
  -- Step 4: Strict inequality `cStar α < optLinearConst d α` from `prop_young_holder_ram_sason_strict`!
  have hc_gt_cStar : cStar α < optLinearConst d α := by
    rw [← hrep_rat]
    have h1 := (prop_young_holder_ram_sason hd hα hf_rep_fin hg_rep_fin).1
    have h2 := prop_young_holder_ram_sason_strict hd hα hf_rep_fin hg_rep_fin hf_cont hf_cs
    exact lt_of_le_of_lt h1 h2
  refine ⟨⟨hc_gt_cStar, hc_lt_one⟩,
    ⟨f_rep, g_rep, hf_rep_fin, hg_rep_fin, hf_cont, hg_cont, hf_cs, hg_cs, hf_bdd, hg_bdd,
      hf_rep_rad, hg_rep_rad, hrep_rat⟩,
    fun f_seq g_seq h1 h2 h3 h4 h5 h6 => ?_⟩
  obtain ⟨σ, _, _, ft, gt, hσ, _, _, _, _, _, _, hft_fin, hgt_fin, hrat, hL1f, hL1g, hLαf, hLαg⟩ :=
    hprecomp f_seq g_seq h1 h2 h3 h4 h5 h6
  exact ⟨σ, ft, gt, hσ, hft_fin, hgt_fin, hrat, hL1f, hL1g, hLαf, hLαg⟩

/-! ## Theorem 4: Fixed-Dimensional Attainment and Strict Improvement of Power-Sum Exponents -/

private lemma powerMean_strictAnti_pos {a b β β1 : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hβ : 0 < β) (hlt : β < β1) :
    powerMean β1 a b < powerMean β a b := by
  have hβ1 : 0 < β1 := lt_trans hβ hlt
  set P := powerMean β a b
  have hP_pos : 0 < P := powerMean_pos ha hb
  have hP_pow : P ^ β = a ^ β + b ^ β := by
    dsimp only [P, powerMean]
    rw [← Real.rpow_mul (add_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _)),
      one_div_mul_cancel hβ.ne', Real.rpow_one]
  have haP_lt : a / P < 1 := by
    rw [div_lt_one hP_pos]
    have hlt_pow : a ^ β < P ^ β := by rw [hP_pow]; linarith [Real.rpow_pos_of_pos hb β]
    by_contra hge; push Not at hge
    exact hlt_pow.not_ge (Real.rpow_le_rpow hP_pos.le hge hβ.le)
  have hbP_lt : b / P < 1 := by
    rw [div_lt_one hP_pos]
    have hlt_pow : b ^ β < P ^ β := by rw [hP_pow]; linarith [Real.rpow_pos_of_pos ha β]
    by_contra hge; push Not at hge
    exact hlt_pow.not_ge (Real.rpow_le_rpow hP_pos.le hge hβ.le)
  have hsum_lt : (a / P) ^ β1 + (b / P) ^ β1 < 1 := by
    have ha1 : (a / P) ^ β1 < (a / P) ^ β :=
      Real.rpow_lt_rpow_of_exponent_gt (div_pos ha hP_pos) haP_lt hlt
    have hb1 : (b / P) ^ β1 < (b / P) ^ β :=
      Real.rpow_lt_rpow_of_exponent_gt (div_pos hb hP_pos) hbP_lt hlt
    have hsum1 : (a / P) ^ β + (b / P) ^ β = 1 := by
      rw [Real.div_rpow ha.le hP_pos.le, Real.div_rpow hb.le hP_pos.le, ← add_div, ← hP_pow,
        div_self (Real.rpow_pos_of_pos hP_pos β).ne']
    linarith
  have hpow_lt : a ^ β1 + b ^ β1 < P ^ β1 := by
    have hP1 : 0 < P ^ β1 := Real.rpow_pos_of_pos hP_pos β1
    have h1 := mul_lt_mul_of_pos_right hsum_lt hP1
    rw [one_mul, add_mul, Real.div_rpow ha.le hP_pos.le, Real.div_rpow hb.le hP_pos.le,
      div_mul_cancel₀ _ hP1.ne', div_mul_cancel₀ _ hP1.ne'] at h1
    exact h1
  unfold powerMean
  have h2 := Real.rpow_lt_rpow (add_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _))
    hpow_lt (one_div_pos.mpr hβ1)
  rwa [← Real.rpow_mul hP_pos.le, mul_one_div_cancel hβ1.ne', Real.rpow_one] at h2

/-- **Theorem 4 (`thm:power-sum`):**
For every dimension `d ≥ 1` and every Rényi order `α ∈ (1, ∞)`:
1. `1 < optPowerExp d α < betaL α`.
2. The power-sum R-EPI at `β = optPowerExp d α` is attained with equality (`repiRatio α β f g = 1`)
   by a pair `(f, g)` of bounded, continuous, compactly supported, radially symmetric nonincreasing
   densities with `HasFiniteRenyiEntropy α`. -/
theorem thm_power_sum {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 1 < α) :
    (1 < optPowerExp d α ∧ optPowerExp d α < betaL α) ∧
    (∃ (f g : Density d),
      HasFiniteRenyiEntropy α f ∧ HasFiniteRenyiEntropy α g ∧
      Continuous f.pdf ∧ Continuous g.pdf ∧
      HasCompactSupport f.pdf ∧ HasCompactSupport g.pdf ∧
      (∃ Bf : ℝ, ∀ x, f.pdf x ≤ Bf) ∧ (∃ Bg : ℝ, ∀ x, g.pdf x ≤ Bg) ∧
      IsRadialNoninc f.pdf ∧ IsRadialNoninc g.pdf ∧
      repiRatio α (optPowerExp d α) f g = 1) := by
  have hα0 : 0 < α := by linarith
  have hβL_gt1 : 1 < betaL α := betaL_gt_one hα
  let V : Set ℝ := { β : ℝ | 0 < β ∧ ∀ f g : Density d,
    HasFiniteRenyiEntropy α f → HasFiniteRenyiEntropy α g → 1 ≤ repiRatio α β f g }
  have hβL_mem : betaL α ∈ V := ⟨by linarith, fun f g hf hg =>
    prop_young_holder_li_power hd hα hf hg⟩
  have hV_bdd : BddBelow V := ⟨0, fun β hβ => hβ.1.le⟩
  have hβd_le_βL : optPowerExp d α ≤ betaL α := csInf_le hV_bdd hβL_mem
  -- Step 1: `1 < optPowerExp d α` (from `c_d(α) < 1` + continuity of `β ↦ R_β(f₀, g₀)` at `β = 1`)!
  obtain ⟨⟨_, hc_lt_one⟩, ⟨f0, g0, hf0_fin, hg0_fin, _, _, _, _, _, _, _, _, hrat0⟩, _⟩ :=
    thm_linear_gap hd hα
  have hβ_cont : ContinuousAt (fun β : ℝ => repiRatio α β f0 g0) 1 := by
    unfold repiRatio powerMean
    have hA : 0 < renyiPower α f0 := renyiPower_pos α f0
    have hB : 0 < renyiPower α g0 := renyiPower_pos α g0
    have h1 : ContinuousAt (fun β : ℝ => (renyiPower α f0) ^ β + (renyiPower α g0) ^ β) 1 :=
      (continuousAt_const.rpow continuousAt_id (Or.inl hA.ne')).add
        (continuousAt_const.rpow continuousAt_id (Or.inl hB.ne'))
    have hsum_pos : 0 < (renyiPower α f0) ^ (1 : ℝ) + (renyiPower α g0) ^ (1 : ℝ) := by
      simp [Real.rpow_one]; linarith
    have hden : ContinuousAt (fun β : ℝ => ((renyiPower α f0) ^ β + (renyiPower α g0) ^ β) ^ (1 / β)) 1 :=
      h1.rpow (continuousAt_const.div continuousAt_id one_ne_zero) (Or.inl hsum_pos.ne')
    have hden_pos : 0 < ((renyiPower α f0) ^ (1 : ℝ) + (renyiPower α g0) ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) :=
      Real.rpow_pos_of_pos hsum_pos _
    exact continuousAt_const.div hden hden_pos.ne'
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hβ_cont ((1 - optLinearConst d α) / 2) (by linarith)
  set β1 := 1 + δ / 2
  have hβ1_gt1 : 1 < β1 := by dsimp only [β1]; linarith
  have hrat_β1_lt1 : repiRatio α β1 f0 g0 < 1 := by
    have hd1 : dist β1 1 < δ := by
      rw [Real.dist_eq]; dsimp only [β1]; rw [add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]; linarith
    have h1 := hδ hd1
    rw [Real.dist_eq, hrat0] at h1
    linarith [(abs_lt.mp h1).2]
  have hβ1_le_βd : β1 ≤ optPowerExp d α := by
    refine le_csInf ⟨betaL α, hβL_mem⟩ fun β hβ => ?_
    by_contra hlt; push Not at hlt
    have hge1 := hβ.2 f0 g0 hf0_fin hg0_fin
    -- Since `β < β1`, `P_β1 < P_β`, so `R_β < R_β1 < 1`, contradiction!
    have hP_lt : powerMean β1 (renyiPower α f0) (renyiPower α g0) <
        powerMean β (renyiPower α f0) (renyiPower α g0) :=
      powerMean_strictAnti_pos (renyiPower_pos α f0) (renyiPower_pos α g0) hβ.1 hlt
    have hR_lt : repiRatio α β f0 g0 < repiRatio α β1 f0 g0 := by
      unfold repiRatio
      exact div_lt_div_of_pos_left (renyiPower_pos α _) (powerMean_pos (renyiPower_pos α f0) (renyiPower_pos α g0)) hP_lt
    linarith
  have hβd_gt1 : 1 < optPowerExp d α := lt_of_lt_of_le hβ1_gt1 hβ1_le_βd
  -- Step 2: `optPowerExp d α ∈ V` (by continuity of `β ↦ R_β(f, g)` for fixed `f, g`)!
  have hβd_mem : optPowerExp d α ∈ V := by
    refine ⟨by linarith, fun f g hf hg => ?_⟩
    -- For every `ε > 0`, there is `β ∈ V` with `β < β_d + ε`, hence `R_β(f, g) ≥ 1`, and `β ↦ R_β(f, g)` is continuous!
    have hcont_fg : ContinuousAt (fun β : ℝ => repiRatio α β f g) (optPowerExp d α) := by
      unfold repiRatio powerMean
      have hA : 0 < renyiPower α f := renyiPower_pos α f
      have hB : 0 < renyiPower α g := renyiPower_pos α g
      have h1 : ContinuousAt (fun β : ℝ => (renyiPower α f) ^ β + (renyiPower α g) ^ β) (optPowerExp d α) :=
        (continuousAt_const.rpow continuousAt_id (Or.inl hA.ne')).add
          (continuousAt_const.rpow continuousAt_id (Or.inl hB.ne'))
      have hsum_pos : 0 < (renyiPower α f) ^ (optPowerExp d α) + (renyiPower α g) ^ (optPowerExp d α) :=
        add_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)
      have hden : ContinuousAt (fun β : ℝ => ((renyiPower α f) ^ β + (renyiPower α g) ^ β) ^ (1 / β)) (optPowerExp d α) :=
        h1.rpow (continuousAt_const.div continuousAt_id (by linarith)) (Or.inl hsum_pos.ne')
      have hden_pos : 0 < ((renyiPower α f) ^ (optPowerExp d α) + (renyiPower α g) ^ (optPowerExp d α)) ^ (1 / optPowerExp d α) :=
        Real.rpow_pos_of_pos hsum_pos _
      exact continuousAt_const.div hden hden_pos.ne'
    by_contra hlt; push Not at hlt
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont_fg ((1 - repiRatio α (optPowerExp d α) f g) / 2) (by linarith)
    obtain ⟨β, hβV, hβ_lt⟩ := exists_lt_of_csInf_lt ⟨betaL α, hβL_mem⟩ (by linarith : optPowerExp d α < optPowerExp d α + η)
    have hβ_ge : optPowerExp d α ≤ β := csInf_le hV_bdd hβV
    have hd_β : dist β (optPowerExp d α) < η := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    have hclose := hη hd_β
    rw [Real.dist_eq] at hclose
    have hge1 := hβV.2 f g hf hg
    linarith [(abs_lt.mp hclose).2]
  -- Step 3: Take `β_j ↑ β_d(α)` with `β_j ∈ [β_0, β_d(α))`, where `β_0 = (1 + β_d(α)) / 2 > 1`!
  set β0 := (1 + optPowerExp d α) / 2
  have hβ0_gt1 : 1 < β0 := by dsimp only [β0]; linarith
  have hβ0_lt : β0 < optPowerExp d α := by dsimp only [β0]; linarith
  let β_seq : ℕ → ℝ := fun j => optPowerExp d α - (optPowerExp d α - β0) / ((j : ℝ) + 2)
  have hβ_ge0 : ∀ j, β0 ≤ β_seq j := fun j => by
    dsimp only [β_seq]
    have h1 : (optPowerExp d α - β0) / ((j : ℝ) + 2) ≤ optPowerExp d α - β0 :=
      div_le_self (by linarith) (by linarith)
    linarith
  have hβ_lt_d : ∀ j, β_seq j < optPowerExp d α := fun j => by
    dsimp only [β_seq]
    have : (0 : ℝ) < (optPowerExp d α - β0) / ((j : ℝ) + 2) := div_pos (by linarith) (by positivity)
    linarith
  have hβ_lim : Tendsto β_seq atTop (𝓝 (optPowerExp d α)) := by
    have h1 : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) := by
      have heq1 : (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2)) =
          (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun j : ℕ => j + 1) := by
        funext j; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      rw [heq1]
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    have h0 : Tendsto (fun j : ℕ => (optPowerExp d α - β0) * (1 / ((j : ℝ) + 2))) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul h1
    have heq : β_seq = fun j : ℕ => optPowerExp d α - (optPowerExp d α - β0) * (1 / ((j : ℝ) + 2)) := by
      funext j; dsimp only [β_seq]; ring
    rw [heq]
    simpa [sub_zero] using tendsto_const_nhds.sub h0
  -- For each `j`, since `β_seq j < optPowerExp d α`, `β_seq j ∉ V`, so ∃ `(f_j, g_j)` with `R_{β_j}(f_j, g_j) < 1`;
  -- by `exists_radial_le_repiRatio_approx` + dilation, take `f_j, g_j` radial nonincreasing with `N_α(f_j) + N_α(g_j) = 1`!
  have hseq_ex : ∀ j : ℕ, ∃ f g : Density d,
      IsRadialNoninc f.pdf ∧ IsRadialNoninc g.pdf ∧
      HasFiniteRenyiEntropy α f ∧ HasFiniteRenyiEntropy α g ∧
      renyiPower α f + renyiPower α g = 1 ∧
      repiRatio α (β_seq j) f g < 1 := fun j => by
    have hnotV : β_seq j ∉ V := fun hmem => not_le.mpr (hβ_lt_d j) (csInf_le hV_bdd hmem)
    have hpos_j : 0 < β_seq j := lt_trans zero_lt_one (lt_of_lt_of_le hβ0_gt1 (hβ_ge0 j))
    have hex : ∃ f g : Density d, HasFiniteRenyiEntropy α f ∧ HasFiniteRenyiEntropy α g ∧ repiRatio α (β_seq j) f g < 1 := by
      by_contra hall; push Not at hall
      exact hnotV ⟨hpos_j, hall⟩
    obtain ⟨f1, g1, hf1, hg1, hlt1⟩ := hex
    obtain ⟨fr, gr, hfr_rad, hgr_rad, hfr_fin, hgr_fin, hr_le⟩ :=
      exists_radial_le_repiRatio_approx hd hα hpos_j hf1 hg1 (show 0 < (1 - repiRatio α (β_seq j) f1 g1) / 2 by linarith)
    obtain ⟨fn, gn, hfn_rad, hgn_rad, hfn_fin, hgn_fin, hfn_sum, hfn_rat⟩ :=
      exists_dilate_norm_sum_one hd hα hpos_j hfr_fin hgr_fin hfr_rad hgr_rad
    exact ⟨fn, gn, hfn_rad, hgn_rad, hfn_fin, hgn_fin, hfn_sum, by rw [hfn_rat]; linarith⟩
  let f_seq : ℕ → Density d := fun j => (hseq_ex j).choose
  let g_seq : ℕ → Density d := fun j => (hseq_ex j).choose_spec.choose
  have hf_rad : ∀ j, IsRadialNoninc (f_seq j).pdf := fun j => (hseq_ex j).choose_spec.choose_spec.1
  have hg_rad : ∀ j, IsRadialNoninc (g_seq j).pdf := fun j => (hseq_ex j).choose_spec.choose_spec.2.1
  have hf_fin : ∀ j, HasFiniteRenyiEntropy α (f_seq j) := fun j => (hseq_ex j).choose_spec.choose_spec.2.2.1
  have hg_fin : ∀ j, HasFiniteRenyiEntropy α (g_seq j) := fun j => (hseq_ex j).choose_spec.choose_spec.2.2.2.1
  have hnorm : ∀ j, renyiPower α (f_seq j) + renyiPower α (g_seq j) = 1 :=
    fun j => (hseq_ex j).choose_spec.choose_spec.2.2.2.2.1
  have hlt1 : ∀ j, repiRatio α (β_seq j) (f_seq j) (g_seq j) < 1 :=
    fun j => (hseq_ex j).choose_spec.choose_spec.2.2.2.2.2
  -- Endpoint-ratio exclusion (`lem_li_scalar_part2`): `min(A_j, B_j) / max(A_j, B_j) > τ > 0`, so `A_j, B_j ≥ τ / (1 + τ) > 0`!
  obtain ⟨τ, ⟨hτ_pos, _hτ_lt1⟩, hτ_excl⟩ :=
    lem_li_scalar_part2 hd hα hβ0_gt1 (lt_of_lt_of_le hβ0_lt hβd_le_βL)
  have hAB_lb : ∀ j, τ / (1 + τ) ≤ renyiPower α (f_seq j) ∧ τ / (1 + τ) ≤ renyiPower α (g_seq j) := fun j => by
    have hgt : τ < min (renyiPower α (f_seq j)) (renyiPower α (g_seq j)) /
        max (renyiPower α (f_seq j)) (renyiPower α (g_seq j)) := by
      by_contra hle; push Not at hle
      have hgt1 := hτ_excl (f_seq j) (g_seq j) (hf_fin j) (hg_fin j) hle
      have hR_le : repiRatio α β0 (f_seq j) (g_seq j) ≤ repiRatio α (β_seq j) (f_seq j) (g_seq j) := by
        rcases eq_or_lt_of_le (hβ_ge0 j) with heq | hlt_β
        · rw [heq]
        · unfold repiRatio
          exact (div_lt_div_of_pos_left (renyiPower_pos α _)
            (powerMean_pos (renyiPower_pos α _) (renyiPower_pos α _))
            (powerMean_strictAnti_pos (renyiPower_pos α _) (renyiPower_pos α _) (by linarith) hlt_β)).le
      linarith [hlt1 j]
    have hmax_pos : 0 < max (renyiPower α (f_seq j)) (renyiPower α (g_seq j)) :=
      lt_of_lt_of_le (renyiPower_pos α _) (le_max_left _ _)
    have hmin_gt : τ * max (renyiPower α (f_seq j)) (renyiPower α (g_seq j)) <
        min (renyiPower α (f_seq j)) (renyiPower α (g_seq j)) := (lt_div_iff₀ hmax_pos).mp hgt
    have hsum_eq : min (renyiPower α (f_seq j)) (renyiPower α (g_seq j)) +
        max (renyiPower α (f_seq j)) (renyiPower α (g_seq j)) = 1 := by
      rw [min_add_max]; exact hnorm j
    have hmin_ge : τ / (1 + τ) ≤ min (renyiPower α (f_seq j)) (renyiPower α (g_seq j)) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    exact ⟨hmin_ge.trans (min_le_left _ _), hmin_ge.trans (min_le_right _ _)⟩
  -- Lower bound `R_{β_j}(f_j, g_j) ≥ 2^(-1/β0) > 0` via ordinary Young's inequality!
  have hR_lb : ∀ j, (2 : ℝ) ^ (-(1 / β0)) ≤ repiRatio α (β_seq j) (f_seq j) (g_seq j) := fun j => by
    unfold repiRatio
    have hmax := renyiPower_conv_ge_max hd hα (hf_fin j) (hg_fin j)
    have hP_le : powerMean (β_seq j) (renyiPower α (f_seq j)) (renyiPower α (g_seq j)) ≤
        (2 : ℝ) ^ (1 / β0) * max (renyiPower α (f_seq j)) (renyiPower α (g_seq j)) := by
      have h1 : powerMean (β_seq j) (renyiPower α (f_seq j)) (renyiPower α (g_seq j)) ≤
          powerMean β0 (renyiPower α (f_seq j)) (renyiPower α (g_seq j)) := by
        rcases eq_or_lt_of_le (hβ_ge0 j) with heq | hlt
        · rw [heq]
        · exact (powerMean_strictAnti_pos (renyiPower_pos α _) (renyiPower_pos α _) (by linarith) hlt).le
      refine h1.trans ?_
      unfold powerMean
      set M := max (renyiPower α (f_seq j)) (renyiPower α (g_seq j))
      have hM_pos : 0 < M := lt_of_lt_of_le (renyiPower_pos α _) (le_max_left _ _)
      have hsum_le : (renyiPower α (f_seq j)) ^ β0 + (renyiPower α (g_seq j)) ^ β0 ≤ 2 * M ^ β0 := by
        have hA := Real.rpow_le_rpow (renyiPower_pos α (f_seq j)).le
          (le_max_left (renyiPower α (f_seq j)) (renyiPower α (g_seq j))) (by linarith : 0 ≤ β0)
        have hB := Real.rpow_le_rpow (renyiPower_pos α (g_seq j)).le
          (le_max_right (renyiPower α (f_seq j)) (renyiPower α (g_seq j))) (by linarith : 0 ≤ β0)
        linarith
      calc ((renyiPower α (f_seq j)) ^ β0 + (renyiPower α (g_seq j)) ^ β0) ^ (1 / β0)
          ≤ (2 * M ^ β0) ^ (1 / β0) :=
            Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (renyiPower_pos α _).le _) (Real.rpow_nonneg (renyiPower_pos α _).le _))
              hsum_le (by positivity)
        _ = 2 ^ (1 / β0) * M := by
            rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hM_pos.le _), ← Real.rpow_mul hM_pos.le,
              mul_one_div_cancel (by linarith), Real.rpow_one]
    have hP_pos : 0 < powerMean (β_seq j) (renyiPower α (f_seq j)) (renyiPower α (g_seq j)) :=
      powerMean_pos (renyiPower_pos α _) (renyiPower_pos α _)
    have hM_pos : 0 < max (renyiPower α (f_seq j)) (renyiPower α (g_seq j)) :=
      lt_of_lt_of_le (renyiPower_pos α _) (le_max_left _ _)
    rw [le_div_iff₀ hP_pos]
    calc (2 : ℝ) ^ (-(1 / β0)) * powerMean (β_seq j) (renyiPower α (f_seq j)) (renyiPower α (g_seq j))
        ≤ (2 : ℝ) ^ (-(1 / β0)) * ((2 : ℝ) ^ (1 / β0) * max (renyiPower α (f_seq j)) (renyiPower α (g_seq j))) :=
          mul_le_mul_of_nonneg_left hP_le (Real.rpow_nonneg (by norm_num) _)
      _ = max (renyiPower α (f_seq j)) (renyiPower α (g_seq j)) := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ renyiPower α (convDensityD (f_seq j) (g_seq j)) := hmax
  -- Extract a subsequence along which `A_j → A ≥ τ/(1+τ) > 0`, `B_j → 1 - A ≥ τ/(1+τ) > 0`, and `R_{β_j} → L ∈ [2^(-1/β0), 1]`!
  obtain ⟨A, hA_mem, τ1, hτ1_mono, hA_lim⟩ := isCompact_Icc.tendsto_subseq
    (show ∀ j, renyiPower α (f_seq j) ∈ Icc (τ / (1 + τ)) (1 - τ / (1 + τ)) from fun j =>
      ⟨(hAB_lb j).1, by linarith [(hAB_lb j).2, hnorm j]⟩)
  obtain ⟨L, hL_mem, τ2, hτ2_mono, hL_lim⟩ := isCompact_Icc.tendsto_subseq
    (show ∀ j, repiRatio α (β_seq (τ1 j)) (f_seq (τ1 j)) (g_seq (τ1 j)) ∈ Icc ((2 : ℝ) ^ (-(1 / β0))) 1 from
      fun j => ⟨hR_lb (τ1 j), (hlt1 (τ1 j)).le⟩)
  let τ_sub := τ1 ∘ τ2
  have hτ_mono : StrictMono τ_sub := hτ1_mono.comp hτ2_mono
  have hA_lim' : Tendsto (fun j => renyiPower α (f_seq (τ_sub j))) atTop (𝓝 A) :=
    hA_lim.comp hτ2_mono.tendsto_atTop
  have hB_lim' : Tendsto (fun j => renyiPower α (g_seq (τ_sub j))) atTop (𝓝 (1 - A)) := by
    have heq : (fun j => renyiPower α (g_seq (τ_sub j))) = fun j => 1 - renyiPower α (f_seq (τ_sub j)) := by
      funext j; linarith [hnorm (τ_sub j)]
    rw [heq]; exact tendsto_const_nhds.sub hA_lim'
  have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hA_mem.1
  have hB_pos : 0 < 1 - A := by
    have : τ / (1 + τ) > 0 := by positivity
    linarith [hA_mem.2]
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hL_mem.1
  -- Apply `lem_compactness`!
  obtain ⟨_, f0, g0, f_tilde, g_tilde, _, hf0_rad, hg0_rad, hf0_nn, hg0_nn,
    _, _, _, _, _, _, _, _, hf_tilde_eq, hg_tilde_eq, hf_tilde_fin, hg_tilde_fin,
    _, _, _, _, hpart2, _⟩ :=
    lem_compactness hd hα (fun j => f_seq (τ_sub j)) (fun j => g_seq (τ_sub j))
      (fun j => hf_rad (τ_sub j)) (fun j => hg_rad (τ_sub j))
      (fun j => hf_fin (τ_sub j)) (fun j => hg_fin (τ_sub j))
      (fun j => hnorm (τ_sub j)) hA_pos hB_pos (by linarith) hL_pos
      (fun j => β_seq (τ_sub j))
      (fun j => lt_trans zero_lt_one (lt_of_lt_of_le hβ0_gt1 (hβ_ge0 (τ_sub j))))
      hA_lim' hB_lim' (hβ_lim.comp hτ_mono.tendsto_atTop) hL_lim
  have htilde_le_L : repiRatio α (optPowerExp d α) f_tilde g_tilde ≤ L := by
    obtain ⟨h1, h2, h3, _, _⟩ := hpart2
    linarith
  have htilde_ge1 : 1 ≤ repiRatio α (optPowerExp d α) f_tilde g_tilde :=
    hβd_mem.2 f_tilde g_tilde hf_tilde_fin hg_tilde_fin
  have htilde_eq1 : repiRatio α (optPowerExp d α) f_tilde g_tilde = 1 :=
    le_antisymm (htilde_le_L.trans hL_mem.2) htilde_ge1
  have htilde_min : ∀ f' g' : Density d, HasFiniteRenyiEntropy α f' → HasFiniteRenyiEntropy α g' →
      repiRatio α (optPowerExp d α) f_tilde g_tilde ≤ repiRatio α (optPowerExp d α) f' g' := fun f' g' hf' hg' => by
    rw [htilde_eq1]; exact hβd_mem.2 f' g' hf' hg'
  -- Apply `thm_el` to get bounded continuous compactly supported radial nonincreasing `(f_rep, g_rep)`!
  obtain ⟨f_rep, g_rep, hfae, hgae, hf_cont, hg_cont, hf_cs, hg_cs, hf_bdd, hg_bdd,
    hf_rep_fin, hg_rep_fin, _, hrad_part⟩ :=
    thm_el hd hα (by linarith) hf_tilde_fin hg_tilde_fin htilde_min
  -- Since `f_tilde.pdf x = f0 x / m` with `m > 0`, `f_tilde.pdf` is `IsRadialNonincPos`!
  have hft_radpos : IsRadialNonincPos f_tilde.pdf := fun x y hx hxy => by
    rw [hf_tilde_eq x, hf_tilde_eq y]
    exact div_le_div_of_nonneg_right (hf0_rad x y hx hxy) (integral_nonneg hf0_nn)
  have hgt_radpos : IsRadialNonincPos g_tilde.pdf := fun x y hx hxy => by
    rw [hg_tilde_eq x, hg_tilde_eq y]
    exact div_le_div_of_nonneg_right (hg0_rad x y hx hxy) (integral_nonneg hg0_nn)
  obtain ⟨hf_rep_rad, hg_rep_rad, _, _⟩ := hrad_part f_tilde.pdf g_tilde.pdf f_tilde.nonneg g_tilde.nonneg
    hft_radpos hgt_radpos EventuallyEq.rfl EventuallyEq.rfl
  have hrep_eq1 : repiRatio α (optPowerExp d α) f_rep g_rep = 1 := by
    have hsame : repiRatio α (optPowerExp d α) f_rep g_rep = repiRatio α (optPowerExp d α) f_tilde g_tilde := by
      unfold repiRatio
      rw [renyiPower_congr_ae hfae, renyiPower_congr_ae hgae,
        renyiPower_congr_pdf (convDensityD_congr_ae_pt hfae hgae)]
    exact hsame.trans htilde_eq1
  -- Step 4: Strict inequality `optPowerExp d α < betaL α` via `prop_young_holder_kernel_strict`!
  have hβd_lt_βL : optPowerExp d α < betaL α := by
    refine lt_of_le_of_ne hβd_le_βL ?_
    intro heq
    rw [heq] at hrep_eq1
    set A := renyiPower α f_rep
    set B := renyiPower α g_rep
    have hA_pos : 0 < A := renyiPower_pos α f_rep
    have hB_pos : 0 < B := renyiPower_pos α g_rep
    set lam := A ^ (betaL α) / (A ^ (betaL α) + B ^ (betaL α))
    have hlam0 : 0 < lam := div_pos (Real.rpow_pos_of_pos hA_pos _)
      (add_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _))
    have hlam1 : lam < 1 := (div_lt_one (add_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _))).mpr
      (by linarith [Real.rpow_pos_of_pos hB_pos (betaL α)])
    have hstrict := prop_young_holder_kernel_strict hd hα hlam0 hlam1 hf_rep_fin hg_rep_fin
      hf_cont hf_cs
    have hli_scalar := (lem_li_scalar_part1 hα).2.2.2.2 lam ⟨hlam0, hlam1⟩
    -- `log P_βL(A, B) = lam log A + (1 - lam) log B + binEnt lam / betaL α`!
    have hlogP : Real.log (powerMean (betaL α) A B) =
        lam * Real.log A + (1 - lam) * Real.log B + binEnt lam / betaL α := by
      have h1 : powerMean (betaL α) A B = A ^ lam * B ^ (1 - lam) * Real.exp (binEnt lam / betaL α) := by
        unfold powerMean binEnt
        set S := A ^ (betaL α) + B ^ (betaL α)
        have hS_pos : 0 < S := add_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)
        have h1m : 1 - lam = B ^ (betaL α) / S := by
          dsimp only [lam, S]; field_simp [hS_pos.ne']; ring
        have hA_eq : A = (lam * S) ^ (1 / betaL α) := by
          have : lam * S = A ^ (betaL α) := div_mul_cancel₀ _ hS_pos.ne'
          rw [this, ← Real.rpow_mul hA_pos.le, mul_one_div_cancel (by linarith), Real.rpow_one]
        have hB_eq : B = ((1 - lam) * S) ^ (1 / betaL α) := by
          have : (1 - lam) * S = B ^ (betaL α) := by rw [h1m]; exact div_mul_cancel₀ _ hS_pos.ne'
          rw [this, ← Real.rpow_mul hB_pos.le, mul_one_div_cancel (by linarith), Real.rpow_one]
        have hlog_eq : Real.log (S ^ (1 / betaL α)) = Real.log (A ^ lam * B ^ (1 - lam) *
            Real.exp ((-lam * Real.log lam - (1 - lam) * Real.log (1 - lam)) / betaL α)) := by
          rw [Real.log_rpow hS_pos,
            Real.log_mul (mul_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)).ne' (Real.exp_pos _).ne',
            Real.log_mul (Real.rpow_pos_of_pos hA_pos _).ne' (Real.rpow_pos_of_pos hB_pos _).ne',
            Real.log_rpow hA_pos, Real.log_rpow hB_pos, Real.log_exp]
          have hlogA : Real.log A = (Real.log lam + Real.log S) / betaL α := by
            conv_lhs => rw [hA_eq]
            rw [Real.log_rpow (mul_pos hlam0 hS_pos), Real.log_mul hlam0.ne' hS_pos.ne']; ring
          have hlogB : Real.log B = (Real.log (1 - lam) + Real.log S) / betaL α := by
            conv_lhs => rw [hB_eq]
            rw [Real.log_rpow (mul_pos (by linarith) hS_pos), Real.log_mul (by linarith) hS_pos.ne']; ring
          rw [hlogA, hlogB]; ring
        exact Real.log_injOn_pos (Real.rpow_pos_of_pos hS_pos _)
          (mul_pos (mul_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)) (Real.exp_pos _)) hlog_eq
      rw [h1, Real.log_mul (mul_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)).ne' (Real.exp_pos _).ne',
        Real.log_mul (Real.rpow_pos_of_pos hA_pos _).ne' (Real.rpow_pos_of_pos hB_pos _).ne',
        Real.log_rpow hA_pos, Real.log_rpow hB_pos, Real.log_exp]
    have hlog_gt : Real.log (powerMean (betaL α) A B) < Real.log (renyiPower α (convDensityD f_rep g_rep)) := by
      have hK_pos : 0 < kernelK α lam := kernelK_pos α lam
      have hlog_strict := Real.log_lt_log
        (mul_pos (mul_pos hK_pos (Real.rpow_pos_of_pos hA_pos _)) (Real.rpow_pos_of_pos hB_pos _)) hstrict
      rw [Real.log_mul (mul_pos hK_pos (Real.rpow_pos_of_pos hA_pos _)).ne' (Real.rpow_pos_of_pos hB_pos _).ne',
        Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hA_pos _).ne',
        Real.log_rpow hA_pos, Real.log_rpow hB_pos] at hlog_strict
      linarith [hli_scalar.2, hlogP, hlog_strict]
    have hgt1 : 1 < repiRatio α (betaL α) f_rep g_rep := by
      unfold repiRatio
      rw [one_lt_div (powerMean_pos hA_pos hB_pos)]
      exact (Real.log_lt_log_iff (powerMean_pos hA_pos hB_pos) (renyiPower_pos α _)).mp hlog_gt
    linarith
  exact ⟨⟨hβd_gt1, hβd_lt_βL⟩,
    ⟨f_rep, g_rep, hf_rep_fin, hg_rep_fin, hf_cont, hg_cont, hf_cs, hg_cs, hf_bdd, hg_bdd,
      hf_rep_rad, hg_rep_rad, hrep_eq1⟩⟩

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp
