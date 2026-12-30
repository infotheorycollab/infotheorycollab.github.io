import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.LowSnrAnalyticBranch
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.LowSnrLocalization
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.CapacitySymmetry

/-! Theorem 5: Low-SNR unique antipodal pair and real-analytic signaling direction. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
  (normalPdf normalCdf normalPdf_pos hasDerivAt_normalCdf normalCdf_pos)
open scoped Topology ENNReal

variable {n r : ℕ}

private theorem inputPower_smul_eq' (t : ℝ) (x : Fin n → ℝ) :
    inputPower (t • x) = t ^ 2 * inputPower x := by
  simp only [inputPower, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem isCompact_unitSphere' (n : ℕ) :
    IsCompact {u : Fin n → ℝ | inputPower u = 1} := by
  have hclosed : IsClosed {u : Fin n → ℝ | inputPower u = 1} := by
    have hc : Continuous (inputPower (n := n)) := by unfold inputPower; fun_prop
    exact isClosed_eq hc continuous_const
  have hbd : Bornology.IsBounded {u : Fin n → ℝ | inputPower u = 1} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
    refine ⟨1, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [Real.norm_eq_abs]
    have hsq : u j ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun k => u k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (le_of_eq hu)
    nlinarith [sq_abs (u j), abs_nonneg (u j)]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbd

private theorem normalCdf_strictMono' : StrictMono normalCdf :=
  strictMono_of_deriv_pos fun t => by rw [(hasDerivAt_normalCdf t).deriv]; exact normalPdf_pos t

private theorem gaussianAntipodalInput_neg (x : Fin n → ℝ) :
    gaussianAntipodalInput (-x) = gaussianAntipodalInput x := by
  apply Subtype.ext
  ext s hs
  change (∑ b : Bool, ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (if b then -x else -(-x))) s =
    (∑ b : Bool, ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (if b then x else -x)) s
  rw [← Measure.sum_fintype, ← Measure.sum_fintype,
    Measure.sum_apply _ hs, Measure.sum_apply _ hs, tsum_fintype, tsum_fintype,
    Fintype.sum_bool, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, add_comm]

private theorem gaussianAntipodalInput_feasible {P : ℝ} (hP : 0 ≤ P) {x : Fin n → ℝ}
    (hx : inputPower x ≤ P) : gaussianAntipodalInput x ∈ powerFeasible n P := by
  rw [powerFeasible_iff hP]
  refine ⟨?_, ?_⟩
  · unfold gaussianAntipodalInput
    exact atomicInput_integrable _ _ _ _ _
  · rw [gaussianAntipodalInput_power]
    exact hx

private theorem measure_compl_eq_zero_of_support_subset {μ : Measure (Fin n → ℝ)}
    [IsFiniteMeasure μ] {S : Set (Fin n → ℝ)} (hsub : μ.support ⊆ S) :
    μ Sᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr hsub) Measure.measure_compl_support

private theorem integral_eq_const_of_support_subset_level {μ : ProbabilityMeasure (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {c : ℝ}
    (hsub : ∀ x ∈ μ.toMeasure.support, f x = c) :
    (∫ x, f x ∂μ.toMeasure) = c := by
  have hzero : μ.toMeasure {x : Fin n → ℝ | f x = c}ᶜ = 0 :=
    measure_compl_eq_zero_of_support_subset hsub
  have hae : f =ᵐ[μ.toMeasure] fun _ => c := by
    rw [Filter.EventuallyEq, ae_iff]
    exact hzero
  rw [integral_congr_ae hae, integral_const]
  simp

private theorem probMeasure_eq_antipodal_of_support_subset {μ : ProbabilityMeasure (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ≠ -x₀) (hsub : μ.toMeasure.support ⊆ {x₀, -x₀})
    (hweight : (μ.toMeasure {x₀}).toReal = 1 / 2) :
    μ = gaussianAntipodalInput x₀ := by
  classical
  have hS_closed : IsClosed ({x₀, -x₀} : Set (Fin n → ℝ)) :=
    isClosed_singleton.union isClosed_singleton
  have hcompl : μ.toMeasure ({x₀, -x₀} : Set (Fin n → ℝ))ᶜ = 0 :=
    measure_compl_eq_zero_of_support_subset hsub
  have hmeas_decomp : ∀ s : Set (Fin n → ℝ), MeasurableSet s →
      μ.toMeasure s = (if x₀ ∈ s then μ.toMeasure {x₀} else 0) +
        (if -x₀ ∈ s then μ.toMeasure {-x₀} else 0) := by
    intro s hs
    have h1 : μ.toMeasure s = μ.toMeasure (s ∩ {x₀, -x₀}) := by
      have hunion : s = (s ∩ {x₀, -x₀}) ∪ (s ∩ ({x₀, -x₀} : Set (Fin n → ℝ))ᶜ) := by
        ext x; by_cases hx : x ∈ ({x₀, -x₀} : Set (Fin n → ℝ)) <;> simp
      conv_lhs => rw [hunion]
      have hdisj : Disjoint (s ∩ ({x₀, -x₀} : Set (Fin n → ℝ)))
          (s ∩ ({x₀, -x₀} : Set (Fin n → ℝ))ᶜ) :=
        Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right
      rw [measure_union hdisj (hs.inter hS_closed.isOpen_compl.measurableSet)]
      have h0 : μ.toMeasure (s ∩ ({x₀, -x₀} : Set (Fin n → ℝ))ᶜ) = 0 :=
        measure_mono_null Set.inter_subset_right hcompl
      rw [h0, add_zero]
    rw [h1]
    have h2 : s ∩ {x₀, -x₀} = (s ∩ {x₀}) ∪ (s ∩ {-x₀}) := by
      ext x; simp [and_or_left]
    rw [h2, measure_union]
    · congr 1
      · by_cases hx : x₀ ∈ s
        · rw [ite_eq_left hx]; congr 1; ext y; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩
        · rw [ite_eq_right hx]
          have hempty : s ∩ {x₀} = ∅ := by
            ext y; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              iff_false, not_and]; rintro h rfl; exact hx h
          rw [hempty, measure_empty]
      · by_cases hx : -x₀ ∈ s
        · rw [ite_eq_left hx]; congr 1; ext y; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩
        · rw [ite_eq_right hx]
          have hempty : s ∩ {-x₀} = ∅ := by
            ext y; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              iff_false, not_and]; rintro h rfl; exact hx h
          rw [hempty, measure_empty]
    · rw [Set.disjoint_left]
      intro y hy1 hy2
      exact hx₀ (hy1.2.symm.trans hy2.2)
    · exact hs.inter (measurableSet_singleton (-x₀))
  have hm1 : μ.toMeasure {x₀} = ENNReal.ofReal (1 / 2) := by
    rw [← hweight, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hm2 : μ.toMeasure {-x₀} = ENNReal.ofReal (1 / 2) := by
    have huniv := hmeas_decomp Set.univ MeasurableSet.univ
    simp only [measure_univ, Set.mem_univ, ite_true, hm1] at huniv
    have hsum_real : (1 : ℝ) = (1 / 2 : ℝ) + (μ.toMeasure {-x₀}).toReal := by
      have := congrArg ENNReal.toReal huniv
      rw [ENNReal.toReal_one, ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
        ENNReal.toReal_ofReal (by norm_num)] at this
      exact this
    have h2 : (μ.toMeasure {-x₀}).toReal = 1 / 2 := by linarith
    rw [← h2, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply Subtype.ext
  ext s hs
  change μ.toMeasure s = (gaussianAntipodalInput x₀).toMeasure s
  rw [hmeas_decomp s hs, hm1, hm2]
  change (if x₀ ∈ s then ENNReal.ofReal (1 / 2) else 0) +
      (if -x₀ ∈ s then ENNReal.ofReal (1 / 2) else 0) =
    (∑ b : Bool, ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (if b then x₀ else -x₀)) s
  rw [← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs, Set.indicator]
  split_ifs <;> simp

private theorem gaussianMimoOutputMass_of_support_pair (H : Fin r → Fin n → ℝ)
    {μ : ProbabilityMeasure (Fin n → ℝ)} {x₀ : Fin n → ℝ} (hx₀ : x₀ ≠ -x₀)
    (hsub : μ.toMeasure.support ⊆ {x₀, -x₀}) (y : Fin r → Bool) :
    gaussianMimoOutputMass H μ y =
      (μ.toMeasure {x₀}).toReal * gaussianMimoMass H x₀ y +
        (1 - (μ.toMeasure {x₀}).toReal) * gaussianMimoMass H (-x₀) y := by
  have hS_closed : IsClosed ({x₀, -x₀} : Set (Fin n → ℝ)) :=
    isClosed_singleton.union isClosed_singleton
  have hcompl : μ.toMeasure ({x₀, -x₀} : Set (Fin n → ℝ))ᶜ = 0 :=
    measure_compl_eq_zero_of_support_subset hsub
  have hsum1 : (μ.toMeasure {x₀}).toReal + (μ.toMeasure {-x₀}).toReal = 1 := by
    have hunion : ({x₀, -x₀} : Set (Fin n → ℝ)) = {x₀} ∪ {-x₀} := rfl
    have htot : μ.toMeasure {x₀, -x₀} = 1 := by
      have := measure_add_measure_compl (μ := μ.toMeasure) hS_closed.measurableSet
      rw [hcompl, add_zero, measure_univ] at this
      exact this
    rw [hunion, measure_union (Set.disjoint_singleton.mpr hx₀) (measurableSet_singleton (-x₀))] at htot
    have := congrArg ENNReal.toReal htot
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
    exact this
  have hm2 : (μ.toMeasure {-x₀}).toReal = 1 - (μ.toMeasure {x₀}).toReal := by linarith
  unfold gaussianMimoOutputMass
  have hrestrict : μ.toMeasure.restrict ({x₀, -x₀} : Set (Fin n → ℝ)) = μ.toMeasure :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hcompl)
  have h1 : ∫ x, gaussianMimoMass H x y ∂μ.toMeasure =
      ∫ x in ({x₀, -x₀} : Set (Fin n → ℝ)), gaussianMimoMass H x y ∂μ.toMeasure := by
    rw [hrestrict]
  rw [h1]
  have hunion : ({x₀, -x₀} : Set (Fin n → ℝ)) = {x₀} ∪ {-x₀} := rfl
  rw [hunion, setIntegral_union (Set.disjoint_singleton.mpr hx₀) (measurableSet_singleton (-x₀))
    (gaussianMimoMass_integrable H μ y).integrableOn
    (gaussianMimoMass_integrable H μ y).integrableOn]
  simp only [integral_singleton, smul_eq_mul, Measure.real, hm2]

private theorem gaussianMimoMass_strict_gt_reverse (H : Fin r → Fin n → ℝ)
    {x : Fin n → ℝ} (hx : ∃ i, rowReadout (H i) x ≠ 0) :
    ∃ y : Fin r → Bool, gaussianMimoMass H x (reverseSigns y) < gaussianMimoMass H x y := by
  obtain ⟨i₀, hi₀⟩ := hx
  let y : Fin r → Bool := fun i => decide (0 ≤ rowReadout (H i) x)
  let fR : Fin r → ℝ := fun i =>
    gaussianPlus (if reverseSigns y i then rowReadout (H i) x else -rowReadout (H i) x)
  let fY : Fin r → ℝ := fun i =>
    gaussianPlus (if y i then rowReadout (H i) x else -rowReadout (H i) x)
  have hle : ∀ i : Fin r, fR i ≤ fY i := by
    intro i
    dsimp only [fR, fY, reverseSigns, Equiv.coe_fn_mk, y]
    by_cases h : 0 ≤ rowReadout (H i) x
    · simp only [decide_eq_true h, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      rw [gaussianPlus_eq_normalCdf, gaussianPlus_eq_normalCdf]
      exact normalCdf_strictMono'.monotone (by linarith)
    · push Not at h
      simp only [decide_eq_false (not_le.mpr h), Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
      rw [gaussianPlus_eq_normalCdf, gaussianPlus_eq_normalCdf]
      exact normalCdf_strictMono'.monotone (by linarith)
  have hlt : fR i₀ < fY i₀ := by
    dsimp only [fR, fY, reverseSigns, Equiv.coe_fn_mk, y]
    rcases lt_or_gt_of_ne hi₀ with h | h
    · simp only [decide_eq_false (not_le.mpr h), Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
      rw [gaussianPlus_eq_normalCdf, gaussianPlus_eq_normalCdf]
      exact normalCdf_strictMono' (by linarith)
    · simp only [decide_eq_true h.le, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      rw [gaussianPlus_eq_normalCdf, gaussianPlus_eq_normalCdf]
      exact normalCdf_strictMono' (by linarith)
  have hposR : ∀ i : Fin r, 0 < fR i := by
    intro i; dsimp only [fR]; rw [gaussianPlus_eq_normalCdf]; exact normalCdf_pos _
  refine ⟨y, ?_⟩
  unfold gaussianMimoMass
  change (∏ i, fR i) < ∏ i, fY i
  rw [← Finset.mul_prod_erase Finset.univ fR (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ fY (Finset.mem_univ i₀)]
  have hprod_le : (∏ i ∈ Finset.univ.erase i₀, fR i) ≤ ∏ i ∈ Finset.univ.erase i₀, fY i := by
    gcongr with i _
    · intro j _; exact (hposR j).le
    · exact hle i
  have hprod_pos : 0 < ∏ i ∈ Finset.univ.erase i₀, fR i :=
    Finset.prod_pos fun i _ => hposR i
  calc fR i₀ * ∏ i ∈ Finset.univ.erase i₀, fR i
      < fY i₀ * ∏ i ∈ Finset.univ.erase i₀, fR i := mul_lt_mul_of_pos_right hlt hprod_pos
    _ ≤ fY i₀ * ∏ i ∈ Finset.univ.erase i₀, fY i :=
        mul_le_mul_of_nonneg_left hprod_le (by linarith [hposR i₀, hlt])

private theorem uniform_radius_of_sphere_eventually {P : ℝ × (Fin n → ℝ) → Prop}
    {v₁ : Fin n → ℝ} (hv₁ : inputPower v₁ = 1)
    (hP : ∀ u₀ : Fin n → ℝ, ∀ᶠ p : ℝ × (Fin n → ℝ) in 𝓝 (0, u₀), P p) :
    ∃ t₀ > 0, ∀ t : ℝ, |t| ≤ t₀ → ∀ u : Fin n → ℝ, inputPower u = 1 → P (t, u) := by
  let S : Set (Fin n → ℝ) := {u | inputPower u = 1}
  have hopen : ∀ u ∈ S, ∃ τ > 0, ∃ V_u ∈ 𝓝 u,
      ∀ t : ℝ, |t| < τ → ∀ u' ∈ V_u, P (t, u') := by
    intro u _
    have hmem : {p : ℝ × (Fin n → ℝ) | P p} ∈ 𝓝 (0, u) := hP u
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨T_u, hT_u, V_u, hV_u, hsub⟩ := hmem
    obtain ⟨τ, hτ, hτ_sub⟩ := Metric.mem_nhds_iff.mp hT_u
    refine ⟨τ, hτ, V_u, hV_u, fun t ht u' hu' => hsub ⟨hτ_sub ?_, hu'⟩⟩
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  choose τ hτ V_u hV_u hprop using hopen
  have hcov : S ⊆ ⋃ u : S, interior (V_u u.1 u.2) := fun u hu =>
    Set.mem_iUnion.mpr ⟨⟨u, hu⟩, mem_interior_iff_mem_nhds.mpr (hV_u u hu)⟩
  obtain ⟨F, hF⟩ := (isCompact_unitSphere' n).elim_finite_subcover
    (fun u : S => interior (V_u u.1 u.2)) (fun _ => isOpen_interior) hcov
  have hF_ne : F.Nonempty := by
    obtain ⟨u₀, hu₀F, _⟩ := Set.mem_iUnion₂.mp (hF (show v₁ ∈ S from hv₁))
    exact ⟨u₀, hu₀F⟩
  let τmin := F.inf' hF_ne (fun u => τ u.1 u.2)
  have hτmin_pos : 0 < τmin := (Finset.lt_inf'_iff hF_ne).mpr fun u _ => hτ u.1 u.2
  refine ⟨τmin / 2, half_pos hτmin_pos, fun t ht u hu => ?_⟩
  obtain ⟨u₀, hu₀F, huV⟩ := Set.mem_iUnion₂.mp (hF hu)
  have ht_lt : |t| < τ u₀.1 u₀.2 :=
    ht.trans_lt ((half_lt_self hτmin_pos).trans_le (Finset.inf'_le (fun u : S => τ u.1 u.2) hu₀F))
  exact hprop u₀.1 u₀.2 t ht_lt u (interior_subset huV)

set_option maxHeartbeats 400000 in
/-- Theorem 5 (Low-SNR Uniqueness and Real-Analytic Signaling Direction):
Whenever the largest singular value `σ₁ > 0` of `H` is simple with unit right singular vector `v₁`,
there exist `P₀ > 0` and a real-analytic signaling direction `uStar : ℝ → (Fin n → ℝ)` on a
neighborhood of `P = 0` with `uStar 0 = v₁` such that for every `P ∈ (0, P₀]`:
(1) `uStar P` is a unit vector (`inputPower (uStar P) = 1`),
(2) `gaussianAntipodalInput (√P • uStar P)` is the unique capacity-achieving Borel input law
    under average power constraint `P`. -/
theorem gaussianMimo_lowSnr_theorem (H : Fin r → Fin n → ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (hH : ∀ x, (∑ i, rowReadout (H i) x ^ 2) ≤ σ₁ ^ 2 * inputPower x)
    {v₁ : Fin n → ℝ} (hv₁ : inputPower v₁ = 1)
    (htop : (∑ i, rowReadout (H i) v₁ ^ 2) = σ₁ ^ 2)
    (hsimple : ∀ u, inputPower u = 1 → (∑ i, rowReadout (H i) u ^ 2) = σ₁ ^ 2 → u = v₁ ∨ u = -v₁) :
    ∃ (P₀ : ℝ) (uStar : ℝ → (Fin n → ℝ)),
      0 < P₀ ∧
      AnalyticAt ℝ uStar 0 ∧
      uStar 0 = v₁ ∧
      ∀ P ∈ Ioc (0 : ℝ) P₀,
        inputPower (uStar P) = 1 ∧
        gaussianAntipodalInput (Real.sqrt P • uStar P) ∈ powerFeasible n P ∧
        gaussianMimoInformation H (gaussianAntipodalInput (Real.sqrt P • uStar P)) =
          gaussianMimoCapacity H P ∧
        ∀ μ : ProbabilityMeasure (Fin n → ℝ), μ ∈ powerFeasible n P →
          gaussianMimoInformation H μ = gaussianMimoCapacity H P →
          μ = gaussianAntipodalInput (Real.sqrt P • uStar P) := by
  let ρ : ℝ := σ₁ ^ 2 / π
  have hρ : 0 < ρ := div_pos (sq_pos_of_pos hσ₁) Real.pi_pos
  have hH' : ∀ x, (∑ i, rowReadout (H i) x ^ 2) ≤ π * ρ * inputPower x := fun x => by
    dsimp only [ρ]; rw [mul_div_cancel₀ _ Real.pi_ne_zero]; exact hH x
  have htop' : (∑ i, rowReadout (H i) v₁ ^ 2) = π * ρ := by
    dsimp only [ρ]; rw [mul_div_cancel₀ _ Real.pi_ne_zero]; exact htop
  -- Step 1: Desingularized payoffs B and Bpair
  obtain ⟨B, Bpair, hB_ana, hBp_ana, hB_even, hBp_even, hB_base, hBp_base, hB_ds, hIdent⟩ :=
    lowSnr_desingularized_payoffs H
  obtain ⟨t₀, ht₀_pos, ht₀_prop⟩ := uniform_radius_of_sphere_eventually hv₁ hIdent
  -- Step 2: Sphere-maximizer branch uHat for B, and radial strict concavity
  obtain ⟨uHat, huHat_ana, huHat0, huHat_ev⟩ :=
    analytic_sphere_maximizer_branch H hσ₁ hH hv₁ htop hsimple hB_ana hB_even hB_base
  have huHat_unit_ev : ∀ᶠ p in 𝓝 (0, uniformSignDist r), inputPower (uHat p) = 1 :=
    huHat_ev.mono fun _ h => h.1
  obtain ⟨δ₂, hδ₂_pos, U₂, hU₂, hconc⟩ :=
    lowSnr_radial_strictConcave H hσ₁ hH hv₁ htop hB_ana hB_base (hB_ds v₁)
      huHat_ana huHat0 huHat_unit_ev
  -- Also ensure H (uHat (s, R)) ≠ 0 near (0, U)
  have hHuHat_ne0 : ∀ᶠ p in 𝓝 (0, uniformSignDist r),
      0 < ∑ i, rowReadout (H i) (uHat p) ^ 2 := by
    have hcont : ContinuousAt (fun p => ∑ i, rowReadout (H i) (uHat p) ^ 2) (0, uniformSignDist r) :=
      (by unfold rowReadout; fun_prop : Continuous (fun u : Fin n → ℝ => ∑ i, rowReadout (H i) u ^ 2)).continuousAt.comp
        huHat_ana.continuousAt
    have h0 : 0 < ∑ i, rowReadout (H i) (uHat (0, uniformSignDist r)) ^ 2 := by
      rw [huHat0, htop]; exact sq_pos_of_pos hσ₁
    exact hcont.preimage_mem_nhds (Ioi_mem_nhds h0)
  have hB_nhds : {p : ℝ × ((Fin r → Bool) → ℝ) |
      (inputPower (uHat p) = 1 ∧
        (∀ u : Fin n → ℝ, inputPower u = 1 → B (p, u) ≤ B (p, uHat p)) ∧
        (∀ u : Fin n → ℝ, inputPower u = 1 → B (p, u) = B (p, uHat p) →
          u = uHat p ∨ u = -uHat p)) ∧
      0 < ∑ i, rowReadout (H i) (uHat p) ^ 2} ∈ 𝓝 (0, uniformSignDist r) :=
    huHat_ev.and hHuHat_ne0
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hB_nhds
  obtain ⟨S₁, hS₁, U₁, hU₁, hSU₁⟩ := hB_nhds
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hS₁
  -- Step 3: Sphere-maximizer branch uStar for Bpair
  obtain ⟨uStar, huStar_ana, huStar0, huStar_ev⟩ :=
    analytic_sphere_maximizer_branch H hσ₁ hH hv₁ htop hsimple hBp_ana hBp_even hBp_base
  obtain ⟨δ₃, hδ₃_pos, hδ₃_sub⟩ := Metric.mem_nhds_iff.mp huStar_ev
  -- Step 4: Combine neighborhoods for ε and P₀
  let ε := min (t₀ ^ 2 / 2) (min (δ₁ / 2) (min δ₂ (δ₃ / 2)))
  have hε_pos : 0 < ε := lt_min (half_pos (sq_pos_of_pos ht₀_pos))
    (lt_min (half_pos hδ₁_pos) (lt_min hδ₂_pos (half_pos hδ₃_pos)))
  have hε_t0 : ε ≤ t₀ ^ 2 := (min_le_left _ _).trans (half_le_self (sq_nonneg t₀))
  have hε_d1 : ε < δ₁ := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hδ₁_pos))
  have hε_d2 : ε ≤ δ₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_d3 : ε < δ₃ := (min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₃_pos)))
  -- Support collapse below ε
  have hcoll := gaussianMimo_lowSnr_support_collapse H hρ hH' v₁ hv₁ htop' hε_pos
  rw [eventually_nhdsWithin_iff] at hcoll
  obtain ⟨P₁, hP₁_pos, hP₁_sub⟩ := Metric.mem_nhds_iff.mp hcoll
  -- Positive price bound
  obtain ⟨P₂, hP₂_pos, K, hK_pos, hprice_bd⟩ :=
    gaussianMimoCapacity_lowSnr_price_bounds H hρ hH' v₁ hv₁ htop'
  -- Output mass inside U₁ ∩ U₂
  obtain ⟨η_U, hη_U_pos, hη_U_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
  obtain ⟨A₀, hA₀⟩ := (gaussianMimoCapacity_lowSnr_isBigO H hρ hH' v₁ hv₁ htop').bound
  rw [eventually_nhdsWithin_iff] at hA₀
  obtain ⟨P₃, hP₃_pos, hP₃_sub⟩ := Metric.mem_nhds_iff.mp hA₀
  let A := max 1 A₀
  have hA_pos : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  let P₄ := η_U / (2 * Real.sqrt (2 * A))
  have hP₄_pos : 0 < P₄ := div_pos hη_U_pos (by positivity)
  let P₀ := min (ε / 2) (min (P₁ / 2) (min (P₂ / 2) (min (ρ / (4 * K)) (min (P₃ / 2) P₄))))
  have hP₀_pos : 0 < P₀ := lt_min (half_pos hε_pos)
    (lt_min (half_pos hP₁_pos) (lt_min (half_pos hP₂_pos)
      (lt_min (div_pos hρ (by positivity)) (lt_min (half_pos hP₃_pos) hP₄_pos))))
  refine ⟨P₀, uStar, hP₀_pos, huStar_ana, huStar0, fun P hP => ?_⟩
  have hP_pos : 0 < P := hP.1
  have hP_le : P ≤ P₀ := hP.2
  have hP_lt_ε : P < ε := hP_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε_pos))
  have hP_lt_P1 : P < P₁ := hP_le.trans_lt ((min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hP₁_pos)))
  have hP_lt_P2 : P < P₂ := hP_le.trans_lt ((min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hP₂_pos))))
  have hP_lt_K : P < ρ / (2 * K) := by
    have h1 : P ≤ ρ / (4 * K) := hP_le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have h2 : ρ / (4 * K) < ρ / (2 * K) := by
      apply div_lt_div_of_pos_left hρ (by positivity)
      linarith
    exact h1.trans_lt h2
  have hP_lt_P3 : P < P₃ := hP_le.trans_lt ((min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
      ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hP₃_pos))))))
  have hP_le_P4 : P ≤ P₄ := hP_le.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))
  -- Properties of uStar P
  have huStar_P : inputPower (uStar P) = 1 ∧
      (∀ u : Fin n → ℝ, inputPower u = 1 → Bpair (P, u) ≤ Bpair (P, uStar P)) ∧
      (∀ u : Fin n → ℝ, inputPower u = 1 → Bpair (P, u) = Bpair (P, uStar P) →
        u = uStar P ∨ u = -uStar P) := by
    apply hδ₃_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hP_pos]
    exact hP_lt_ε.trans hε_d3
  -- Prove that EVERY capacity-achieving μ equals gaussianAntipodalInput (√P • uStar P)
  have huniq : ∀ μ : ProbabilityMeasure (Fin n → ℝ), μ ∈ powerFeasible n P →
      gaussianMimoInformation H μ = gaussianMimoCapacity H P →
      μ = gaussianAntipodalInput (Real.sqrt P • uStar P) := by
    intro μ hμ hC
    -- 1. Support collapse: ∀ x ∈ support μ, inputPower x < ε
    have hsupp_lt : ∀ x ∈ μ.toMeasure.support, inputPower x < ε := by
      have hmem : P ∈ Metric.ball (0 : ℝ) P₁ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hP_pos]; exact hP_lt_P1
      exact hP₁_sub hmem hP_pos μ hμ hC
    -- 2. Supergradient price > 0
    obtain ⟨price, hp0, hprice⟩ := gaussianMimoCapacity_has_supergradient H hP_pos
    obtain ⟨hpl, _⟩ := hprice_bd P ⟨hP_pos, hP_lt_P2⟩ price hprice
    have hprice_pos : 0 < price := by
      have hKP : K * P < ρ / 2 := by
        have h := mul_lt_mul_of_pos_left hP_lt_K hK_pos
        have heq : K * (ρ / (2 * K)) = ρ / 2 := by field_simp [hK_pos.ne']
        linarith
      linarith
    -- 3. Output mass R := gaussianMimoOutputMass H μ ∈ U₁ ∩ U₂
    let R := gaussianMimoOutputMass H μ
    have hR_mem : R ∈ U₁ ∩ U₂ := by
      apply hη_U_sub
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hη_U_pos]
      intro y
      rw [Real.norm_eq_abs]
      have hdef := gaussianSignOutputDeficit_le_quadratic_gap H hρ hH' hP_pos.le hμ
      rw [hC] at hdef
      have hgap : ρ * P - gaussianMimoCapacity H P ≤ A * P ^ 2 := by
        have hmem3 : P ∈ Metric.ball (0 : ℝ) P₃ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hP_pos]; exact hP_lt_P3
        have hbd := hP₃_sub hmem3 hP_pos
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg P), abs_sub_comm] at hbd
        exact (le_abs_self _).trans (hbd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg P)))
      have hsq := gaussianMimoOutputMass_sub_uniform_sq_le H μ y
      have hsq' : (R y - uniformSignDist r y) ^ 2 ≤ 2 * A * P ^ 2 := by
        dsimp only [R, uniformSignDist]; linarith
      have habs : |R y - uniformSignDist r y| ≤ Real.sqrt (2 * A) * P := by
        rw [← Real.sqrt_sq_eq_abs]
        calc Real.sqrt ((R y - uniformSignDist r y) ^ 2)
            ≤ Real.sqrt (2 * A * P ^ 2) := Real.sqrt_le_sqrt hsq'
          _ = Real.sqrt (2 * A) * Real.sqrt (P ^ 2) := Real.sqrt_mul (by positivity) _
          _ = Real.sqrt (2 * A) * P := by rw [Real.sqrt_sq hP_pos.le]
      have hP4_bound : Real.sqrt (2 * A) * P ≤ η_U / 2 := by
        have := mul_le_mul_of_nonneg_left hP_le_P4 (Real.sqrt_nonneg (2 * A))
        dsimp only [P₄] at this
        have hsq_pos : 0 < Real.sqrt (2 * A) := Real.sqrt_pos.mpr (by positivity)
        have heq : Real.sqrt (2 * A) * (η_U / (2 * Real.sqrt (2 * A))) = η_U / 2 := by
          field_simp [hsq_pos.ne']
        linarith
      rw [Pi.sub_apply]
      linarith
    have hR_pos : ∀ y, 0 < R y := gaussianMimoOutputMass_pos H μ
    have hR_symm : ∀ y, R (fun i => !(y i)) = R y := fun y =>
      gaussianMimoOutput_symmetric H hP_pos.le hμ hC y
    -- 4. Radial payoff hR(s) := s * B ((s, R), uHat (s, R)) - price * s is strictly concave on [0, ε]
    let hR_fn : ℝ → ℝ := fun s => s * B ((s, R), uHat (s, R)) - price * s
    have hR_conc : StrictConcaveOn ℝ (Icc 0 ε) hR_fn := by
      have h1 : StrictConcaveOn ℝ (Icc 0 ε) (fun s => s * B ((s, R), uHat (s, R))) :=
        (hconc R hR_mem.2).subset (Icc_subset_Icc_right hε_d2) (convex_Icc 0 ε)
      have h2 : ConcaveOn ℝ (Icc 0 ε) (fun s => -(price * s)) :=
        ((convexOn_id (convex_Icc 0 ε)).smul hprice_pos.le).neg
      exact h1.add_concaveOn h2
    -- 5. Upper bound hR_fn s ≤ M for all s ∈ [0, ε) where M := C(P) - price * P + ∑ 2^{-r} log (R y * 2^r)
    let C_shift := ∑ y, ((2 : ℝ) ^ r)⁻¹ * log (R y * (2 : ℝ) ^ r)
    let M := gaussianMimoCapacity H P - price * P + C_shift
    have hR_le_M : ∀ s ∈ Ico (0 : ℝ) ε, hR_fn s ≤ M := by
      intro s hs
      have hs_S1 : s ∈ S₁ := hδ₁_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact hs.2.trans hε_d1)
      have hu_unit : inputPower (uHat (s, R)) = 1 := (hSU₁ ⟨hs_S1, hR_mem.1⟩).1.1
      let x := Real.sqrt s • uHat (s, R)
      have hx_pow : inputPower x = s := by
        dsimp only [x]; rw [inputPower_smul_eq', Real.sq_sqrt hs.1, hu_unit, mul_one]
      have ht_le : |Real.sqrt s| ≤ t₀ := by
        rw [abs_of_nonneg (Real.sqrt_nonneg s)]
        calc Real.sqrt s ≤ Real.sqrt (t₀ ^ 2) := Real.sqrt_le_sqrt (hs.2.le.trans hε_t0)
          _ = t₀ := Real.sqrt_sq ht₀_pos.le
      have hkkt := gaussianMimo_kkt_upper H hP_pos.le hp0 hprice hμ hC x
      rw [gaussianMimoConditionalKl_eq_uniform_cross, ← gaussianSignAmplitude_eq_entropy_deficit] at hkkt
      have hid := (ht₀_prop (Real.sqrt s) ht_le (uHat (s, R)) hu_unit).1 R hR_pos hR_symm
      rw [Real.sq_sqrt hs.1] at hid
      dsimp only [hR_fn, M, C_shift, x] at hkkt hid ⊢
      rw [hx_pow] at hkkt
      linarith
    -- 6. For every x ∈ support μ, hR_fn (inputPower x) = M
    have hsupp_eq_M : ∀ x ∈ μ.toMeasure.support, hR_fn (inputPower x) = M := by
      intro x hx
      have hx_lt : inputPower x < ε := hsupp_lt x hx
      have hx_nn : 0 ≤ inputPower x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hs_S1 : inputPower x ∈ S₁ := hδ₁_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx_nn]
        exact hx_lt.trans hε_d1)
      have hkkt := gaussianMimo_kkt_support H hP_pos.le hp0 hprice hμ hC hx
      rw [gaussianMimoConditionalKl_eq_uniform_cross, ← gaussianSignAmplitude_eq_entropy_deficit] at hkkt
      by_cases hx0 : x = 0
      · subst hx0
        have hpow0 : inputPower (0 : Fin n → ℝ) = 0 := by simp [inputPower]
        have ht0 : |(0 : ℝ)| ≤ t₀ := by simp [ht₀_pos.le]
        have hid := (ht₀_prop 0 ht0 v₁ hv₁).1 R hR_pos hR_symm
        simp only [zero_smul, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero] at hid
        dsimp only [hR_fn, M, C_shift]
        rw [hpow0] at hkkt ⊢
        linarith
      · have hx_pos : 0 < inputPower x := by
          have hne_j : ∃ j, x j ≠ 0 := by by_contra h; push Not at h; exact hx0 (funext h)
          obtain ⟨j, hj⟩ := hne_j
          exact lt_of_lt_of_le (sq_pos_of_ne_zero hj)
            (Finset.single_le_sum (f := fun k => x k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
        let u := (Real.sqrt (inputPower x))⁻¹ • x
        have hu_unit : inputPower u = 1 := by
          dsimp only [u]
          rw [inputPower_smul_eq', inv_pow, Real.sq_sqrt hx_pos.le, inv_mul_cancel₀ hx_pos.ne']
        have hx_eq : x = Real.sqrt (inputPower x) • u := by
          dsimp only [u]
          rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hx_pos).ne', one_smul]
        have ht_le : |Real.sqrt (inputPower x)| ≤ t₀ := by
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          calc Real.sqrt (inputPower x) ≤ Real.sqrt (t₀ ^ 2) :=
                Real.sqrt_le_sqrt (hx_lt.le.trans hε_t0)
            _ = t₀ := Real.sqrt_sq ht₀_pos.le
        have hid := (ht₀_prop (Real.sqrt (inputPower x)) ht_le u hu_unit).1 R hR_pos hR_symm
        rw [← hx_eq, Real.sq_sqrt hx_pos.le] at hid
        have hB_le : B ((inputPower x, R), u) ≤ B ((inputPower x, R), uHat (inputPower x, R)) :=
          (hSU₁ ⟨hs_S1, hR_mem.1⟩).1.2.1 u hu_unit
        have hge : M ≤ hR_fn (inputPower x) := by
          dsimp only [hR_fn, M, C_shift]
          have := mul_le_mul_of_nonneg_left hB_le hx_pos.le
          linarith
        exact le_antisymm (hR_le_M (inputPower x) ⟨hx_nn, hx_lt⟩) hge
    -- 7. Strict concavity forces a single squared radius s* on support μ
    have hsupp_ne : μ.toMeasure.support.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have h0 : μ.toMeasure Set.univ = 0 := by
        have := measure_compl_eq_zero_of_support_subset (μ := μ.toMeasure)
          (by rw [h] : μ.toMeasure.support ⊆ ∅)
        simp at this
      simp at h0
    obtain ⟨x_ref, hx_ref⟩ := hsupp_ne
    let sStar := inputPower x_ref
    have hsingle_radius : ∀ x ∈ μ.toMeasure.support, inputPower x = sStar := by
      intro x hx
      by_contra hne
      have hs1 : inputPower x ∈ Icc (0 : ℝ) ε :=
        ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, (hsupp_lt x hx).le⟩
      have hs2 : sStar ∈ Icc (0 : ℝ) ε :=
        ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, (hsupp_lt x_ref hx_ref).le⟩
      have hmid_mem : (1 / 2 : ℝ) * inputPower x + (1 / 2 : ℝ) * sStar ∈ Ico (0 : ℝ) ε :=
        ⟨by linarith [hs1.1, hs2.1], by linarith [hsupp_lt x hx, hsupp_lt x_ref hx_ref]⟩
      have hstrict := hR_conc.2 hs1 hs2 hne (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hstrict
      rw [hsupp_eq_M x hx, hsupp_eq_M x_ref hx_ref] at hstrict
      have hle := hR_le_M _ hmid_mem
      linarith
    -- 8. Positive price forces s* = P
    have hsStar_eq_P : sStar = P := by
      have hint_eq : (∫ x, inputPower x ∂μ.toMeasure) = sStar :=
        integral_eq_const_of_support_subset_level hsingle_radius
      have hle_P : sStar ≤ P := by
        rw [← hint_eq]
        exact ((powerFeasible_iff hP_pos.le μ).mp hμ).2
      have hge_P : P ≤ sStar := by
        have hsStar_nn : 0 ≤ sStar := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hfeas_s : μ ∈ powerFeasible n sStar := by
          rw [powerFeasible_iff hsStar_nn]
          exact ⟨((powerFeasible_iff hP_pos.le μ).mp hμ).1, le_of_eq hint_eq⟩
        have hC_le : gaussianMimoCapacity H P ≤ gaussianMimoCapacity H sStar := by
          rw [← hC]
          exact le_csSup
            ((isCompact_powerFeasible hsStar_nn).image (continuous_gaussianMimoInformation H)).bddAbove
            ⟨μ, hfeas_s, rfl⟩
        have hsup := hprice sStar hsStar_nn
        nlinarith
      exact le_antisymm hle_P hge_P
    -- 9. Every support point is ± x₀ where x₀ := √P • uHat (P, R)
    let x₀ := Real.sqrt P • uHat (P, R)
    have hP_S1 : P ∈ S₁ := hδ₁_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hP_pos]
      exact hP_lt_ε.trans hε_d1)
    have hsupp_pair : μ.toMeasure.support ⊆ {x₀, -x₀} := by
      intro x hx
      have hx_pow : inputPower x = P := (hsingle_radius x hx).trans hsStar_eq_P
      let u := (Real.sqrt P)⁻¹ • x
      have hu_unit : inputPower u = 1 := by
        dsimp only [u]
        rw [inputPower_smul_eq', hx_pow, inv_pow, Real.sq_sqrt hP_pos.le, inv_mul_cancel₀ hP_pos.ne']
      have hx_eq : x = Real.sqrt P • u := by
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hP_pos).ne', one_smul]
      have ht_le : |Real.sqrt P| ≤ t₀ := by
        rw [abs_of_nonneg (Real.sqrt_nonneg P)]
        calc Real.sqrt P ≤ Real.sqrt (t₀ ^ 2) := Real.sqrt_le_sqrt (hP_lt_ε.le.trans hε_t0)
          _ = t₀ := Real.sqrt_sq ht₀_pos.le
      have hkkt := gaussianMimo_kkt_support H hP_pos.le hp0 hprice hμ hC hx
      rw [gaussianMimoConditionalKl_eq_uniform_cross, ← gaussianSignAmplitude_eq_entropy_deficit] at hkkt
      have hid := (ht₀_prop (Real.sqrt P) ht_le u hu_unit).1 R hR_pos hR_symm
      rw [← hx_eq, Real.sq_sqrt hP_pos.le] at hid
      have hM_eq := hsupp_eq_M x hx
      rw [hx_pow] at hM_eq hkkt
      have hB_eq : B ((P, R), u) = B ((P, R), uHat (P, R)) := by
        dsimp only [hR_fn, M, C_shift] at hM_eq
        have hmul_eq : P * B ((P, R), u) = P * B ((P, R), uHat (P, R)) := by linarith
        exact mul_left_cancel₀ hP_pos.ne' hmul_eq
      rcases (hSU₁ ⟨hP_S1, hR_mem.1⟩).1.2.2 u hu_unit hB_eq with h1 | h2
      · left; rw [hx_eq, h1]
      · right; rw [Set.mem_singleton_iff, hx_eq, h2, smul_neg]
    -- 10. Equal weights 1/2, 1/2 from central symmetry of R and H x₀ ≠ 0
    have hx₀_pow : inputPower x₀ = P := by
      dsimp only [x₀]
      rw [inputPower_smul_eq', Real.sq_sqrt hP_pos.le, (hSU₁ ⟨hP_S1, hR_mem.1⟩).1.1, mul_one]
    have hx₀_ne : x₀ ≠ -x₀ := by
      intro heq
      have h0 : x₀ = 0 := by
        ext j
        have hj := congrFun heq j
        simp only [Pi.neg_apply, Pi.zero_apply] at hj ⊢
        linarith
      rw [h0] at hx₀_pow
      simp [inputPower] at hx₀_pow
      linarith
    have hHx₀_ne0 : ∃ i, rowReadout (H i) x₀ ≠ 0 := by
      have hpos : 0 < ∑ i, rowReadout (H i) (uHat (P, R)) ^ 2 := (hSU₁ ⟨hP_S1, hR_mem.1⟩).2
      have hne : ∃ i, rowReadout (H i) (uHat (P, R)) ≠ 0 := by
        by_contra h; push Not at h
        have h0 : ∑ i, rowReadout (H i) (uHat (P, R)) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [h i]; simp
        linarith
      obtain ⟨i, hi⟩ := hne
      refine ⟨i, ?_⟩
      dsimp only [x₀]
      rw [rowReadout_smul]
      exact mul_ne_zero (Real.sqrt_pos.mpr hP_pos).ne' hi
    obtain ⟨y₀, hy₀⟩ := gaussianMimoMass_strict_gt_reverse H hHx₀_ne0
    have hw_half : (μ.toMeasure {x₀}).toReal = 1 / 2 := by
      have h1 := gaussianMimoOutputMass_of_support_pair H hx₀_ne hsupp_pair y₀
      have h2 := gaussianMimoOutputMass_of_support_pair H hx₀_ne hsupp_pair (reverseSigns y₀)
      have hsym : gaussianMimoOutputMass H μ (reverseSigns y₀) = gaussianMimoOutputMass H μ y₀ :=
        gaussianMimoOutput_symmetric H hP_pos.le hμ hC y₀
      have hneg1 : gaussianMimoMass H (-x₀) y₀ = gaussianMimoMass H x₀ (reverseSigns y₀) := by
        unfold gaussianMimoMass; apply Finset.prod_congr rfl; intro i _
        rw [rowReadout_neg]; cases hy : y₀ i <;> simp [reverseSigns, hy]
      have hneg2 : gaussianMimoMass H (-x₀) (reverseSigns y₀) = gaussianMimoMass H x₀ y₀ := by
        unfold gaussianMimoMass; apply Finset.prod_congr rfl; intro i _
        rw [rowReadout_neg]; cases hy : y₀ i <;> simp [reverseSigns, hy]
      rw [hneg1] at h1
      rw [hneg2, hsym] at h2
      nlinarith
    have hμ_eq_hat : μ = gaussianAntipodalInput x₀ :=
      probMeasure_eq_antipodal_of_support_subset hx₀_ne hsupp_pair hw_half
    -- 11. Identify uHat (P, R) = ± uStar P via Bpair maximization
    have ht_le : |Real.sqrt P| ≤ t₀ := by
      rw [abs_of_nonneg (Real.sqrt_nonneg P)]
      calc Real.sqrt P ≤ Real.sqrt (t₀ ^ 2) := Real.sqrt_le_sqrt (hP_lt_ε.le.trans hε_t0)
        _ = t₀ := Real.sqrt_sq ht₀_pos.le
    have huHat_unit : inputPower (uHat (P, R)) = 1 := (hSU₁ ⟨hP_S1, hR_mem.1⟩).1.1
    have hBp_max : Bpair (P, uHat (P, R)) = Bpair (P, uStar P) := by
      have hle : Bpair (P, uHat (P, R)) ≤ Bpair (P, uStar P) :=
        huStar_P.2.1 (uHat (P, R)) huHat_unit
      have hge : Bpair (P, uStar P) ≤ Bpair (P, uHat (P, R)) := by
        have hfeas_star : gaussianAntipodalInput (Real.sqrt P • uStar P) ∈ powerFeasible n P :=
          gaussianAntipodalInput_feasible hP_pos.le (by
            rw [inputPower_smul_eq', Real.sq_sqrt hP_pos.le, huStar_P.1, mul_one])
        have hI_le : gaussianMimoInformation H (gaussianAntipodalInput (Real.sqrt P • uStar P)) ≤
            gaussianMimoCapacity H P :=
          le_csSup
            ((isCompact_powerFeasible hP_pos.le).image (continuous_gaussianMimoInformation H)).bddAbove
            ⟨_, hfeas_star, rfl⟩
        rw [← hC, hμ_eq_hat] at hI_le
        have h1 := (ht₀_prop (Real.sqrt P) ht_le (uStar P) huStar_P.1).2
        have h2 := (ht₀_prop (Real.sqrt P) ht_le (uHat (P, R)) huHat_unit).2
        rw [Real.sq_sqrt hP_pos.le] at h1 h2
        dsimp only [x₀] at hI_le
        rw [h1, h2] at hI_le
        exact le_of_mul_le_mul_left hI_le hP_pos
      exact le_antisymm hle hge
    rcases huStar_P.2.2 (uHat (P, R)) huHat_unit hBp_max with h1 | h2
    · rw [hμ_eq_hat]; dsimp only [x₀]; rw [h1]
    · rw [hμ_eq_hat]; dsimp only [x₀]; rw [h2, smul_neg, gaussianAntipodalInput_neg]
  -- Existence of capacity-achieving μ implies uStar P achieves C(P) and is unique
  obtain ⟨μOpt, hμOpt_feas, hμOpt_C⟩ := gaussianMimoCapacity_attained H hP_pos.le
  have hμOpt_eq := huniq μOpt hμOpt_feas hμOpt_C
  rw [hμOpt_eq] at hμOpt_feas hμOpt_C
  exact ⟨huStar_P.1, hμOpt_feas, hμOpt_C, huniq⟩

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  let result := ``gaussianMimo_lowSnr_theorem
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
