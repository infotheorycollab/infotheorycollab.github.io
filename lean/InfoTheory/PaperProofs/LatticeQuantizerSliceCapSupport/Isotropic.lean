import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Bootstrap

/-! Proposition 1 (isotropy of near-minimizers) and Corollary 1.

`Glat d` is the infimum of `G(Λ) = (1/d) ∫_{V(Λ)} |x|²` over full-rank lattices of covolume `1`
(eq. (gd-def) after the scale normalization of Section II).  A volume-preserving stretch
`x ↦ t x + (s - t) ⟪u, x⟫ u` with `s t^{d-1} = 1` shows that every lattice whose normalized second
moment is close enough to `Glat d` has all directional second moments above any `g_lo < Glat d`. -/

open Set MeasureTheory Module Filter Topology
open scoped InnerProductSpace Pointwise

namespace InfoTheory.PaperProofs.LatticeQuantizerSliceCap

noncomputable section

variable {d : ℕ}

/-- Normalized second moments of full-rank lattices of covolume `1`. -/
def nsmSet (d : ℕ) : Set ℝ :=
  {G | ∃ (Λ : Submodule ℤ (Sp d)) (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ),
    ZLattice.covolume Λ = 1 ∧ G = (∫ x in voronoi Λ, ‖x‖ ^ 2) / d}

/-- `G_d^lat`, the minimal normalized second moment of a lattice quantizer in `ℝ^d`. -/
def Glat (d : ℕ) : ℝ := sInf (nsmSet d)

theorem covolume_eq_one_iff (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ZLattice.covolume Λ = 1 ↔ volume (voronoi Λ) = 1 := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ volume (voronoi_isAddFundamentalDomain Λ),
    Measure.real, ENNReal.toReal_eq_one_iff]

theorem nsmSet_nonempty (d : ℕ) : (nsmSet d).Nonempty := by
  classical
  let ob := EuclideanSpace.basisFun (Fin d) ℝ
  let b := ob.toBasis
  refine ⟨_, Submodule.span ℤ (Set.range b), inferInstance, inferInstance, ?_, rfl⟩
  have hpar : volume (parallelepiped b) = 1 := by
    simp only [b, OrthonormalBasis.coe_toBasis]
    exact ob.volume_parallelepiped
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume (ZSpan.isAddFundamentalDomain b volume),
    Measure.real, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b volume), hpar,
    ENNReal.toReal_one]

theorem nsmSet_bddBelow (d : ℕ) : BddBelow (nsmSet d) :=
  ⟨0, by
    rintro _ ⟨Λ, _, _, _, rfl⟩
    exact div_nonneg (integral_nonneg fun _ => by positivity) (Nat.cast_nonneg _)⟩

theorem infDist_lattice_of_mem_voronoi (Λ : Submodule ℤ (Sp d)) {x : Sp d}
    (hx : x ∈ voronoi Λ) : Metric.infDist x (Λ : Set (Sp d)) = ‖x‖ := by
  apply le_antisymm
  · simpa using Metric.infDist_le_dist_of_mem (x := x) Λ.zero_mem
  · exact (Metric.le_infDist ⟨0, Λ.zero_mem⟩).mpr fun y hy => by
      rw [dist_eq_norm]; exact hx y hy

theorem infDist_lattice_add (Λ : Submodule ℤ (Sp d)) {g : Sp d} (hg : g ∈ Λ) (x : Sp d) :
    Metric.infDist (g + x) (Λ : Set (Sp d)) = Metric.infDist x (Λ : Set (Sp d)) := by
  have key : ∀ g ∈ Λ, ∀ x : Sp d,
      Metric.infDist (g + x) (Λ : Set (Sp d)) ≤ Metric.infDist x (Λ : Set (Sp d)) := by
    intro g hg x
    refine (Metric.le_infDist ⟨0, Λ.zero_mem⟩).mpr fun y hy => ?_
    calc Metric.infDist (g + x) (Λ : Set (Sp d)) ≤ dist (g + x) (g + y) :=
          Metric.infDist_le_dist_of_mem (Λ.add_mem hg hy)
      _ = dist x y := dist_add_left g x y
  apply le_antisymm (key g hg x)
  have := key (-g) (Λ.neg_mem hg) (g + x)
  rwa [neg_add_cancel_left] at this

/-- The Voronoi cell minimizes the second moment among compact fundamental domains. -/
theorem voronoi_secondMoment_le (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {F : Set (Sp d)} (hF : IsAddFundamentalDomain Λ F volume) (hFc : IsCompact F) :
    ∫ x in voronoi Λ, ‖x‖ ^ 2 ≤ ∫ x in F, ‖x‖ ^ 2 := by
  have : MeasurableVAdd Λ (Sp d) := (inferInstance : MeasurableVAdd Λ.toAddSubgroup (Sp d))
  have : VAddInvariantMeasure Λ (Sp d) volume :=
    (inferInstance : VAddInvariantMeasure Λ.toAddSubgroup (Sp d) volume)
  set f : Sp d → ℝ := fun x => Metric.infDist x (Λ : Set (Sp d)) ^ 2 with hf
  have hfc : Continuous f := (Metric.continuous_infDist_pt _).pow 2
  have h1 : ∫ x in voronoi Λ, ‖x‖ ^ 2 = ∫ x in voronoi Λ, f x :=
    setIntegral_congr_fun (voronoi_isClosed Λ).measurableSet fun x hx => by
      simp only [f, infDist_lattice_of_mem_voronoi Λ hx]
  have h2 : ∫ x in voronoi Λ, f x = ∫ x in F, f x :=
    (voronoi_isAddFundamentalDomain Λ).setIntegral_eq hF fun g x => by
      simp only [f]
      rw [show g +ᵥ x = (g : Sp d) + x from rfl, infDist_lattice_add Λ g.2]
  rw [h1, h2]
  refine setIntegral_mono_on (hfc.continuousOn.integrableOn_compact hFc)
    ((continuous_norm.pow 2).continuousOn.integrableOn_compact hFc) hFc.isClosed.measurableSet
    fun x _ => ?_
  have a := Metric.infDist_le_dist_of_mem (x := x) (show (0 : Sp d) ∈ (Λ : Set (Sp d)) from Λ.zero_mem)
  rw [dist_zero_right] at a
  exact pow_le_pow_left₀ Metric.infDist_nonneg a 2

/-! ### Volume-preserving stretches -/

/-- The stretch `x ↦ t x + (s - t) ⟪u, x⟫ u`. -/
def stretch (u : Sp d) (s t : ℝ) : Sp d →ₗ[ℝ] Sp d :=
  t • LinearMap.id + (s - t) • (innerₛₗ ℝ u).smulRight u

theorem stretch_apply (u : Sp d) (s t : ℝ) (x : Sp d) :
    stretch u s t x = t • x + ((s - t) * ⟪u, x⟫_ℝ) • u := by
  simp [stretch, LinearMap.smulRight_apply, innerₛₗ_apply_apply, smul_smul]

theorem stretch_stretch {u : Sp d} (hu : ‖u‖ = 1) (s t s' t' : ℝ) (x : Sp d) :
    stretch u s t (stretch u s' t' x) = stretch u (s * s') (t * t') x := by
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  simp only [stretch_apply, inner_add_right, real_inner_smul_right, huu]
  rw [smul_add, smul_smul, smul_smul]
  module

theorem stretch_one (u : Sp d) (x : Sp d) : stretch u 1 1 x = x := by
  simp [stretch_apply]

theorem norm_stretch_sq {u : Sp d} (hu : ‖u‖ = 1) (s t : ℝ) (x : Sp d) :
    ‖stretch u s t x‖ ^ 2 = t ^ 2 * ‖x‖ ^ 2 + (s ^ 2 - t ^ 2) * ⟪u, x⟫_ℝ ^ 2 := by
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rw [stretch_apply, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, huu,
    real_inner_comm x u]
  ring

theorem det_stretch (hd : 1 ≤ d) {u : Sp d} (hu : ‖u‖ = 1) (s : ℝ) {t : ℝ} (ht : t ≠ 0) :
    LinearMap.det (stretch u s t) = t ^ (d - 1) * s := by
  classical
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hM : LinearMap.toMatrix b b (stretch u s t) =
      t • (1 + Matrix.replicateCol (Fin 1) (fun i => (s - t) / t * u i) *
        Matrix.replicateRow (Fin 1) (fun j => u j)) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [b, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_apply, PiLp.basisFun_repr,
      stretch_apply, EuclideanSpace.inner_single_right, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.ofLp_single, Pi.single_apply, one_mul, conj_trivial]
    split_ifs <;> first | (field_simp; ring) | field_simp | ring
  have huu : ∑ j, u j * u j = 1 := by
    have : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    rw [← this, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => by simp [sq]
  have key : Matrix.det (1 + Matrix.replicateCol (Fin 1) (fun i => (s - t) / t * u i) *
      Matrix.replicateRow (Fin 1) (fun j => u j)) =
      1 + (fun j => u j) ⬝ᵥ (fun i => (s - t) / t * u i) := by
    convert Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1)
      (fun i => (s - t) / t * u i) (fun j => u j)
  rw [hM, Matrix.det_smul, key, Fintype.card_fin]
  have hdot : (fun j => u j) ⬝ᵥ (fun i => (s - t) / t * u i) = (s - t) / t := by
    simp only [dotProduct]
    calc ∑ j, u j * ((s - t) / t * u j) = (s - t) / t * ∑ j, u j * u j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = (s - t) / t := by rw [huu, mul_one]
  rw [hdot]
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  field_simp
  ring

theorem measurePreserving_of_det_one (f : Sp d →ₗ[ℝ] Sp d) (hf : LinearMap.det f = 1) :
    MeasurePreserving f volume volume := by
  refine ⟨(LinearMap.continuous_of_finiteDimensional f).measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hf]; exact one_ne_zero), hf]
  simp

/-- The stretch as a continuous linear equivalence. -/
def stretchEquiv {u : Sp d} (hu : ‖u‖ = 1) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    Sp d ≃L[ℝ] Sp d :=
  (LinearEquiv.ofLinear (stretch u s t) (stretch u s⁻¹ t⁻¹)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, stretch_stretch hu, mul_inv_cancel₀ hs, mul_inv_cancel₀ ht,
        stretch_one]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, stretch_stretch hu, inv_mul_cancel₀ hs, inv_mul_cancel₀ ht,
        stretch_one]; rfl)).toContinuousLinearEquiv

/-- One stretch step: `G_d^lat ≤ (t² D + (s² - t²) σ_u) / d` with `s = t^{-(d-1)}`. -/
theorem stretch_bound (hd : 1 ≤ d) (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hV1 : volume (voronoi Λ) = 1) {u : Sp d} (hu : ‖u‖ = 1) {t : ℝ} (ht0 : 0 < t) :
    Glat d ≤ (t ^ 2 * (∫ x in voronoi Λ, ‖x‖ ^ 2) +
      (((t ^ (d - 1))⁻¹) ^ 2 - t ^ 2) * ∫ x in voronoi Λ, ⟪u, x⟫_ℝ ^ 2) / d := by
  set s : ℝ := (t ^ (d - 1))⁻¹ with hs_def
  have ht : t ≠ 0 := ht0.ne'
  have hs : s ≠ 0 := inv_ne_zero (pow_ne_zero _ ht)
  have hdet : LinearMap.det (stretch u s t) = 1 := by
    rw [det_stretch hd hu s ht, hs_def, mul_inv_cancel₀ (pow_ne_zero _ ht)]
  have hdet' : LinearMap.det (stretch u s⁻¹ t⁻¹) = 1 := by
    rw [det_stretch hd hu s⁻¹ (inv_ne_zero ht), hs_def, inv_inv, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ ht)]
  set W := stretchEquiv hu hs ht with hW
  have hWx : ∀ x, W x = stretch u s t x := fun _ => rfl
  have hWsx : ∀ x, W.symm x = stretch u s⁻¹ t⁻¹ x := fun _ => rfl
  have hMP : MeasurePreserving W volume volume := by
    have := measurePreserving_of_det_one _ hdet
    exact this
  have hMPs : MeasurePreserving W.symm volume volume := by
    have := measurePreserving_of_det_one _ hdet'
    exact this
  let Λ' := ZLattice.comap ℝ Λ W.symm.toLinearMap
  have hmem : ∀ y, y ∈ Λ' ↔ W.symm y ∈ Λ := fun y => Iff.rfl
  set F := W.symm ⁻¹' voronoi Λ with hF
  have hFD : IsAddFundamentalDomain Λ' F volume := by
    refine (voronoi_isAddFundamentalDomain Λ).preimage_of_equiv hMPs.quasiMeasurePreserving
      (e := fun g : Λ => (⟨W g, (hmem _).mpr (by rw [W.symm_apply_apply]; exact g.2)⟩ : Λ'))
      ⟨fun a b h => Subtype.ext (W.injective (congrArg Subtype.val h)), fun y =>
        ⟨⟨W.symm y, (hmem y).mp y.2⟩, Subtype.ext (W.apply_symm_apply _)⟩⟩ fun g x => ?_
    show W.symm (W g + x) = (g : Sp d) + W.symm x
    rw [map_add, W.symm_apply_apply]
  have hFc : IsCompact F := W.symm.toHomeomorph.isCompact_preimage.mpr (voronoi_isCompact Λ)
  have hvolF : volume (voronoi Λ') = 1 := by
    have : MeasurableVAdd Λ' (Sp d) := (inferInstance : MeasurableVAdd Λ'.toAddSubgroup (Sp d))
    have : VAddInvariantMeasure Λ' (Sp d) volume :=
      (inferInstance : VAddInvariantMeasure Λ'.toAddSubgroup (Sp d) volume)
    rw [(voronoi_isAddFundamentalDomain Λ').measure_eq hFD, hF,
      hMPs.measure_preimage (voronoi_isClosed Λ).measurableSet.nullMeasurableSet, hV1]
  have hmemG : (∫ x in voronoi Λ', ‖x‖ ^ 2) / d ∈ nsmSet d :=
    ⟨Λ', inferInstance, inferInstance, (covolume_eq_one_iff Λ').mpr hvolF, rfl⟩
  have h1 := csInf_le (nsmSet_bddBelow d) hmemG
  have h2 := voronoi_secondMoment_le Λ' hFD hFc
  have h3 : ∫ y in F, ‖y‖ ^ 2 = ∫ x in voronoi Λ, ‖W x‖ ^ 2 := by
    have := hMPs.setIntegral_preimage_emb W.symm.toHomeomorph.measurableEmbedding
      (fun z => ‖W z‖ ^ 2) (voronoi Λ)
    simpa only [W.apply_symm_apply] using this
  have hK := voronoi_isCompact Λ
  have hi1 : Integrable (fun x : Sp d => ‖x‖ ^ 2) (volume.restrict (voronoi Λ)) :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact hK
  have hi2 : Integrable (fun x : Sp d => ⟪u, x⟫_ℝ ^ 2) (volume.restrict (voronoi Λ)) :=
    ((continuous_const.inner continuous_id).pow 2).continuousOn.integrableOn_compact hK
  have h4 : ∫ x in voronoi Λ, ‖W x‖ ^ 2 = t ^ 2 * (∫ x in voronoi Λ, ‖x‖ ^ 2) +
      (s ^ 2 - t ^ 2) * ∫ x in voronoi Λ, ⟪u, x⟫_ℝ ^ 2 := by
    simp only [hWx, norm_stretch_sq hu]
    rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul]
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  calc Glat d ≤ (∫ x in voronoi Λ', ‖x‖ ^ 2) / d := h1
    _ ≤ (∫ y in F, ‖y‖ ^ 2) / d := div_le_div_of_nonneg_right h2 hdR.le
    _ = _ := by rw [h3, h4]

/-- **Proposition 1** (isotropy of near-minimizers): for every `g_lo < G_d^lat` there is `ε > 0`
such that every covolume-one lattice with `G(Λ) < G_d^lat + ε` has `E⟪u, X⟫² > g_lo` for every
unit vector `u`. -/
theorem isotropic_near_min (hd : 1 ≤ d) {glo : ℝ} (hglo : glo < Glat d) :
    ∃ ε > 0, ∀ (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
      volume (voronoi Λ) = 1 → (∫ x in voronoi Λ, ‖x‖ ^ 2) / d < Glat d + ε →
      ∀ u : Sp d, ‖u‖ = 1 → glo < ∫ x in voronoi Λ, ⟪u, x⟫_ℝ ^ 2 := by
  set g := Glat d with hg
  rcases le_or_gt g 0 with hg0 | hg0
  · refine ⟨1, one_pos, fun Λ _ _ _ _ u _ => ?_⟩
    have : 0 ≤ ∫ x in voronoi Λ, ⟪u, x⟫_ℝ ^ 2 := integral_nonneg fun _ => by positivity
    linarith
  set c := max glo (g / 2) with hc
  have hcg : c < g := max_lt hglo (by linarith)
  have hc0 : 0 < c := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set n := 2 * m with hn
  let f : ℝ → ℝ := fun x => (1 - x) ^ 2 * g + (((1 - x) ^ n)⁻¹ - (1 - x) ^ 2) * (c / ((m : ℝ) + 1))
  have hl : HasDerivAt (fun x : ℝ => 1 - x) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
  have hA := hl.pow 2
  have hB := hl.pow n
  have hBi := hB.inv (by norm_num)
  have hf := (hA.mul_const g).add ((hBi.sub hA).mul_const (c / ((m : ℝ) + 1)))
  have hf' : HasDerivAt f (-2 * g + 2 * c) 0 := by
    convert hf using 1
    simp only [hn]
    norm_num
    field_simp
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), x⁻¹ • (f (0 + x) - f 0) < 0 :=
    hf'.tendsto_slope_zero_right.eventually_lt_const (by linarith)
  obtain ⟨δ, hδ1, hδ2⟩ := (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have hf0 : f 0 = g := by simp [f]
  have hfδ : f δ < g := by
    rw [zero_add, smul_eq_mul] at hδ1
    by_contra hcon
    push Not at hcon
    have := mul_nonneg (inv_nonneg.mpr hδ2.1.le) (show 0 ≤ f δ - f 0 by linarith)
    linarith
  set t := 1 - δ with ht
  have ht0 : 0 < t := by linarith [hδ2.2]
  have ht1 : t ≤ 1 := by linarith [hδ2.1]
  refine ⟨(g - f δ) / 2, by linarith, fun Λ _ _ hV1 hnear u hu => ?_⟩
  by_contra hcon
  push Not at hcon
  have hb := stretch_bound (by omega) Λ hV1 hu ht0
  simp only [Nat.add_sub_cancel] at hb hnear
  set D := ∫ x in voronoi Λ, ‖x‖ ^ 2
  set σ := ∫ x in voronoi Λ, ⟪u, x⟫_ℝ ^ 2
  push_cast at hb hnear
  have hs2 : ((t ^ m)⁻¹) ^ 2 = (t ^ n)⁻¹ := by rw [inv_pow, ← pow_mul, hn, mul_comm]
  have hsge : t ^ 2 ≤ (t ^ n)⁻¹ := by
    have h1 : t ^ n ≤ 1 := pow_le_one₀ ht0.le ht1
    have h2 : 1 ≤ (t ^ n)⁻¹ := (one_le_inv₀ (pow_pos ht0 _)).mpr h1
    have h3 : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht1
    linarith
  rw [hs2] at hb
  have hσ0 : 0 ≤ σ := integral_nonneg fun _ => by positivity
  have hD : D < ((m : ℝ) + 1) * (g + (g - f δ) / 2) := by
    rwa [div_lt_iff₀ hm1, mul_comm] at hnear
  have hfδ' : f δ = t ^ 2 * g + ((t ^ n)⁻¹ - t ^ 2) * (c / ((m : ℝ) + 1)) := rfl
  have key : (t ^ 2 * D + ((t ^ n)⁻¹ - t ^ 2) * σ) / ((m : ℝ) + 1) < g := by
    rw [div_lt_iff₀ hm1]
    have e1 : ((t ^ n)⁻¹ - t ^ 2) * σ ≤ ((t ^ n)⁻¹ - t ^ 2) * c :=
      mul_le_mul_of_nonneg_left (hcon.trans (le_max_left _ _)) (by linarith)
    have e2 : t ^ 2 * D ≤ t ^ 2 * (((m : ℝ) + 1) * (g + (g - f δ) / 2)) :=
      mul_le_mul_of_nonneg_left hD.le (by positivity)
    have e3 : t ^ 2 * ((g - f δ) / 2) ≤ (g - f δ) / 2 := by
      have : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht1
      nlinarith
    have e4 : ((m : ℝ) + 1) * f δ = t ^ 2 * g * ((m : ℝ) + 1) + ((t ^ n)⁻¹ - t ^ 2) * c := by
      rw [hfδ']; field_simp
    nlinarith
  linarith

/-- **Corollary 1** (coupled slice-and-cap bootstrap criterion), given the cited
`BrunnSlices` and `PolarFacetAveraging`. -/
theorem corollary1 (hB : BrunnSlices) (hPF : PolarFacetAveraging) (hd : 2 ≤ d)
    {glo gtarget Dhi L b R q e : ℝ} (hglo : glo < Glat d)
    (hDhi : (d : ℝ) * gtarget < Dhi)
    (hL : 0 < L) (hb : 0 < b) (hR : 0 < R) (hq : 0 ≤ q) (he : 0 ≤ e)
    (hc : R ^ 2 ≤ (d : ℝ) * L) (hcb : (d : ℝ) * L < b ^ 2) (hbL : b ^ 2 < ((d : ℝ) + 2) * L)
    (henv : ∀ h ∈ Ioc (0 : ℝ) b, Hd d (kappa (d - 1)) L b h - DeltaT d (kappa (d - 1)) R q h -
        q * max (4 * R ^ 2 - Dhi - 4 * h ^ 2 + 4 * h * Kslice d glo h) 0 ≤ e)
    (hgain : gtarget < L - Mtot d L b R q * ((d : ℝ) * kappa d) - Nd d * e +
        2 * q * (4 * R ^ 2 - Dhi)) :
    gtarget < Glat d := by
  by_contra hcon
  push Not at hcon
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨ε, hε, hiso⟩ := isotropic_near_min (by omega) hglo
  set B := L - Mtot d L b R q * ((d : ℝ) * kappa d) - Nd d * e + 2 * q * (4 * R ^ 2 - Dhi)
  have hDd : Glat d < Dhi / d := by
    rw [lt_div_iff₀ hdR]; nlinarith
  have hm : Glat d < min (min (Glat d + ε) (Dhi / d)) B :=
    lt_min (lt_min (by linarith) hDd) (by linarith)
  have hne := nsmSet_nonempty d
  obtain ⟨G, ⟨Λ, i1, i2, hcov, rfl⟩, hGlt⟩ := exists_lt_of_csInf_lt hne hm
  have hV1 := (covolume_eq_one_iff Λ).mp hcov
  simp only [lt_min_iff] at hGlt
  obtain ⟨⟨hG1, hG2⟩, hG3⟩ := hGlt
  have hD : ∫ x in voronoi Λ, ‖x‖ ^ 2 < Dhi := by
    rwa [div_lt_div_iff_of_pos_right hdR] at hG2
  have hbound := bootstrap_lattice hB hPF hd Λ hV1 (fun _ => hiso Λ hV1 hG1) hD hL hb hR hq he hc hcb hbL henv
  linarith

/-- **Corollary 1 at `q = 0`** (the facet-count circular-cone bound in the form used for the
baseline of Theorem 3): no isotropy input is needed. -/
theorem corollary1_q0 (hB : BrunnSlices) (hPF : PolarFacetAveraging) (hd : 2 ≤ d)
    {gtarget L b e : ℝ} (hL : 0 < L) (hb : 0 < b) (he : 0 ≤ e)
    (hcb : (d : ℝ) * L < b ^ 2) (hbL : b ^ 2 < ((d : ℝ) + 2) * L)
    (henv : ∀ h ∈ Ioc (0 : ℝ) b, Hd d (kappa (d - 1)) L b h ≤ e)
    (hgain : gtarget < L - Meff d L b * ((d : ℝ) * kappa d) - Nd d * e) :
    gtarget < Glat d := by
  by_contra hcon
  push Not at hcon
  have hdL : 0 < (d : ℝ) * L := by positivity
  obtain ⟨G, ⟨Λ, i1, i2, hcov, rfl⟩, hGlt⟩ :=
    exists_lt_of_csInf_lt (nsmSet_nonempty d) (lt_of_le_of_lt hcon hgain)
  have hV1 := (covolume_eq_one_iff Λ).mp hcov
  set R := √((d : ℝ) * L) with hR
  have hR0 : 0 < R := Real.sqrt_pos.mpr hdL
  have hc : R ^ 2 ≤ (d : ℝ) * L := by rw [hR, Real.sq_sqrt hdL.le]
  have hbound := bootstrap_lattice (glo := 0) (q := 0) hB hPF hd Λ hV1
    (fun h => absurd h (lt_irrefl 0)) (lt_add_one _) hL hb hR0 le_rfl he hc hcb hbL
    (fun h hh => by simpa [DeltaT] using henv h hh)
  simp only [Mtot, mul_zero, zero_mul, zero_div, add_zero] at hbound
  linarith

end

end InfoTheory.PaperProofs.LatticeQuantizerSliceCap
