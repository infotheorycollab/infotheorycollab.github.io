import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Lattice
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Parity

/-! Proposition 2: the exact doubled-cell parity-class inequality.

The translates `V + s` of the Voronoi cell over a parity residue system `S` tile a fundamental
domain of `2Λ`; the `2Λ`-periodic ramp `(T - dist(·, 2Λ)²)_+` therefore integrates over it to its
integral over `V(2Λ) = 2V`, which is `2^d ∫_V (T - 4|y|²)_+`. -/

open Set MeasureTheory Module
open scoped InnerProductSpace Pointwise

namespace InfoTheory.PaperProofs.LatticeQuantizerSliceCap

noncomputable section

variable {d : ℕ}

/-- The doubled lattice `2Λ`. -/
def dbl (Λ : Submodule ℤ (Sp d)) : Submodule ℤ (Sp d) := Λ.map ((2 : ℤ) • LinearMap.id)

theorem mem_dbl {Λ : Submodule ℤ (Sp d)} {y : Sp d} : y ∈ dbl Λ ↔ ∃ w ∈ Λ, y = (2 : ℝ) • w := by
  simp only [dbl, Submodule.mem_map, LinearMap.smul_apply, LinearMap.id_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, by rw [two_smul, two_smul]⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, by rw [two_smul, two_smul]⟩

theorem dbl_le (Λ : Submodule ℤ (Sp d)) : dbl Λ ≤ Λ := fun y hy => by
  obtain ⟨w, hw, rfl⟩ := mem_dbl.mp hy
  exact two_smul_mem hw

theorem dbl_discrete (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ] : DiscreteTopology (dbl Λ) :=
  DiscreteTopology.of_continuous_injective (f := fun y : dbl Λ => (⟨y.1, dbl_le Λ y.2⟩ : Λ))
    (continuous_subtype_val.subtype_mk _) (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

theorem coe_dbl (Λ : Submodule ℤ (Sp d)) :
    ((dbl Λ : Submodule ℤ (Sp d)) : Set (Sp d)) = doubledLattice Λ.toAddSubgroup := by
  ext y
  rw [SetLike.mem_coe, mem_dbl]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩

theorem mem_voronoi_dbl (Λ : Submodule ℤ (Sp d)) (x : Sp d) :
    x ∈ voronoi (dbl Λ) ↔ (2⁻¹ : ℝ) • x ∈ voronoi Λ := by
  have e : ∀ w : Sp d, (2⁻¹ : ℝ) • x - w = (2⁻¹ : ℝ) • (x - (2 : ℝ) • w) := fun w => by
    rw [smul_sub, smul_smul]; norm_num
  constructor
  · intro hx w hw
    have := hx _ (mem_dbl.mpr ⟨w, hw, rfl⟩)
    rw [e, norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  · intro hx y hy
    obtain ⟨w, hw, rfl⟩ := mem_dbl.mp hy
    have := hx w hw
    rw [e, norm_smul, norm_smul] at this
    exact le_of_mul_le_mul_left this (by norm_num)

/-- `V(2Λ) = 2 V(Λ)`. -/
theorem voronoi_dbl_eq (Λ : Submodule ℤ (Sp d)) : voronoi (dbl Λ) = (2 : ℝ) • voronoi Λ := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ two_ne_zero, mem_voronoi_dbl]

theorem infDist_dbl_of_mem (Λ : Submodule ℤ (Sp d)) {x : Sp d} (hx : x ∈ voronoi (dbl Λ)) :
    Metric.infDist x (dbl Λ : Set (Sp d)) = ‖x‖ := by
  apply le_antisymm
  · simpa using Metric.infDist_le_dist_of_mem (x := x) (dbl Λ).zero_mem
  · exact (Metric.le_infDist ⟨0, (dbl Λ).zero_mem⟩).mpr fun y hy => by
      rw [dist_eq_norm]; exact hx y hy

theorem infDist_add_dbl (Λ : Submodule ℤ (Sp d)) {g : Sp d} (hg : g ∈ dbl Λ) (x : Sp d) :
    Metric.infDist (g + x) (dbl Λ : Set (Sp d)) = Metric.infDist x (dbl Λ : Set (Sp d)) := by
  have key : ∀ g ∈ dbl Λ, ∀ x : Sp d,
      Metric.infDist (g + x) (dbl Λ : Set (Sp d)) ≤ Metric.infDist x (dbl Λ : Set (Sp d)) := by
    intro g hg x
    refine (Metric.le_infDist ⟨0, (dbl Λ).zero_mem⟩).mpr fun y hy => ?_
    calc Metric.infDist (g + x) (dbl Λ : Set (Sp d)) ≤ dist (g + x) (g + y) :=
          Metric.infDist_le_dist_of_mem ((dbl Λ).add_mem hg hy)
      _ = dist x y := dist_add_left g x y
  apply le_antisymm (key g hg x)
  have := key (-g) ((dbl Λ).neg_mem hg) (g + x)
  rwa [neg_add_cancel_left] at this

/-- The union of the translates `s + V`, `s ∈ S`. -/
def parityDomain (Λ : Submodule ℤ (Sp d)) (S : Finset (Sp d)) : Set (Sp d) :=
  ⋃ s : S, (s : Sp d) +ᵥ voronoi Λ

theorem voronoi_translate_aedisjoint (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ] {a b : Sp d}
    (ha : a ∈ Λ) (hb : b ∈ Λ) (hab : a ≠ b) :
    AEDisjoint volume (a +ᵥ voronoi Λ) (b +ᵥ voronoi Λ) := by
  have := (voronoi_isAddFundamentalDomain Λ).aedisjoint
    (show (⟨a, ha⟩ : Λ) ≠ ⟨b, hb⟩ from fun h => hab (congrArg Subtype.val h))
  exact this

theorem parityDomain_isAddFundamentalDomain (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ]
    {S : Finset (Sp d)} (hS : IsResidueSys Λ S) :
    IsAddFundamentalDomain (dbl Λ) (parityDomain Λ S) volume where
  nullMeasurableSet := by
    refine (MeasurableSet.iUnion fun s => ?_).nullMeasurableSet
    exact (voronoi_isClosed Λ).measurableSet.const_vadd _
  ae_covers := by
    filter_upwards [(voronoi_isAddFundamentalDomain Λ).ae_covers] with x hx
    obtain ⟨⟨l, hl⟩, hlx⟩ := hx
    obtain ⟨s, hs, w, hw, e⟩ := hS.2.1 (-l) (Λ.neg_mem hl)
    refine ⟨⟨(2 : ℝ) • -w, mem_dbl.mpr ⟨-w, Λ.neg_mem hw, rfl⟩⟩, ?_⟩
    refine Set.mem_iUnion.mpr ⟨⟨s, hs⟩, ?_⟩
    refine Set.mem_vadd_set.mpr ⟨l + x, hlx, ?_⟩
    show s + (l + x) = (2 : ℝ) • -w + x
    have : l = -(s + (2 : ℝ) • w) := by rw [← e, neg_neg]
    rw [this, smul_neg]
    abel
  aedisjoint := by
    intro g g' hgg'
    change volume ((g +ᵥ parityDomain Λ S) ∩ (g' +ᵥ parityDomain Λ S)) = 0
    have hsub : (g +ᵥ parityDomain Λ S) ∩ (g' +ᵥ parityDomain Λ S) ⊆
        ⋃ i : S, ⋃ j : S,
          (((g : Sp d) + i) +ᵥ voronoi Λ) ∩ (((g' : Sp d) + j) +ᵥ voronoi Λ) := by
      rintro y ⟨hy, hy'⟩
      rw [Set.mem_vadd_set] at hy hy'
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨z', hz', hzz⟩ := hy'
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz'
      rw [Set.mem_vadd_set] at hi hj
      obtain ⟨a, ha, rfl⟩ := hi
      obtain ⟨b, hb, rfl⟩ := hj
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, ?_, ?_⟩⟩
      · refine Set.mem_vadd_set.mpr ⟨a, ha, ?_⟩
        show ((g : Sp d) + i) + a = (g : Sp d) + ((i : Sp d) + a)
        abel
      · refine Set.mem_vadd_set.mpr ⟨b, hb, ?_⟩
        rw [← hzz]
        show ((g' : Sp d) + j) + b = (g' : Sp d) + ((j : Sp d) + b)
        abel
    refine measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun j => ?_)
    apply voronoi_translate_aedisjoint Λ (Λ.add_mem (dbl_le Λ g.2) (hS.1 _ i.2))
      (Λ.add_mem (dbl_le Λ g'.2) (hS.1 _ j.2))
    intro heq
    obtain ⟨w, hw, hwe⟩ := mem_dbl.mp ((dbl Λ).sub_mem g'.2 g.2)
    have hi : (i : Sp d) = j + (2 : ℝ) • w := by
      rw [← hwe]
      calc (i : Sp d) = ((g : Sp d) + i) - g := by abel
        _ = ((g' : Sp d) + j) - g := by rw [heq]
        _ = j + ((g' : Sp d) - g) := by abel
    have hij := hS.2.2 _ i.2 _ j.2 w hw hi
    apply hgg'
    apply Subtype.ext
    rw [hij] at heq
    exact add_right_cancel heq

/-- The `2Λ`-periodic ramp `(T - dist(x, 2Λ)²)_+`. -/
def rampDist (Λ : Submodule ℤ (Sp d)) (T : ℝ) (x : Sp d) : ℝ :=
  max (T - Metric.infDist x (dbl Λ : Set (Sp d)) ^ 2) 0

theorem rampDist_continuous (Λ : Submodule ℤ (Sp d)) (T : ℝ) : Continuous (rampDist Λ T) :=
  (continuous_const.sub ((Metric.continuous_infDist_pt _).pow 2)).max continuous_const

/-- The exact doubled-cell identity (eq. (doubled-tile)). -/
theorem doubled_tile (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {S : Finset (Sp d)} (hS : IsResidueSys Λ S) (T : ℝ) :
    ∑ s ∈ S, ∫ x in voronoi Λ, rampDist Λ T (x + s) =
      2 ^ d * ∫ y in voronoi Λ, max (T - 4 * ‖y‖ ^ 2) 0 := by
  have := dbl_discrete Λ
  have : Countable (dbl Λ) := Function.Injective.countable
    (f := fun y : dbl Λ => (⟨y.1, dbl_le Λ y.2⟩ : Λ)) (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  have : MeasurableVAdd (dbl Λ) (Sp d) :=
    (inferInstance : MeasurableVAdd (dbl Λ).toAddSubgroup (Sp d))
  have : VAddInvariantMeasure (dbl Λ) (Sp d) volume :=
    (inferInstance : VAddInvariantMeasure (dbl Λ).toAddSubgroup (Sp d) volume)
  have hF := parityDomain_isAddFundamentalDomain Λ hS
  have hV2 := voronoi_isAddFundamentalDomain (dbl Λ)
  have hinv : ∀ (g : dbl Λ) (x : Sp d), rampDist Λ T (g +ᵥ x) = rampDist Λ T x := fun g x => by
    simp only [rampDist]
    rw [show g +ᵥ x = (g : Sp d) + x from rfl, infDist_add_dbl Λ g.2 x]
  have h1 := hF.setIntegral_eq hV2 hinv
  have hcomp : ∀ i : S, IsCompact ((i : Sp d) +ᵥ voronoi Λ) := fun i => by
    rw [← Set.image_vadd]
    exact (voronoi_isCompact Λ).image (continuous_const.add continuous_id)
  have hU : ∫ x in parityDomain Λ S, rampDist Λ T x =
      ∑ s ∈ S, ∫ x in voronoi Λ, rampDist Λ T (x + s) := by
    unfold parityDomain
    rw [integral_iUnion_ae (fun i => (hcomp i).isClosed.measurableSet.nullMeasurableSet) ?_ ?_]
    · rw [tsum_fintype, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Set.image_vadd, (measurePreserving_vadd (i : Sp d) volume).setIntegral_image_emb
        (measurableEmbedding_const_vadd _)]
      simp only [vadd_eq_add, add_comm]
    · intro i j hij
      exact voronoi_translate_aedisjoint Λ (hS.1 _ i.2) (hS.1 _ j.2) (fun h => hij (Subtype.ext h))
    · rw [integrableOn_finite_iUnion]
      exact fun i => (rampDist_continuous Λ T).continuousOn.integrableOn_compact (hcomp i)
  have h2 : ∫ x in voronoi (dbl Λ), rampDist Λ T x =
      ∫ x in voronoi (dbl Λ), max (T - ‖x‖ ^ 2) 0 :=
    setIntegral_congr_fun (voronoi_isClosed _).measurableSet
      (fun x hx => by simp only [rampDist, infDist_dbl_of_mem Λ hx])
  have hf2 : ∀ x : Sp d, max (T - ‖(2 : ℝ) • x‖ ^ 2) 0 = max (T - 4 * ‖x‖ ^ 2) 0 := fun x => by
    congr 2
    rw [norm_smul, Real.norm_two, mul_pow]
    norm_num
  have h3 := Measure.setIntegral_comp_smul_of_pos volume
    (fun x : Sp d => max (T - ‖x‖ ^ 2) 0) (voronoi Λ) (two_pos : (0 : ℝ) < 2)
  simp only [hf2, finrank_euclideanSpace_fin, smul_eq_mul] at h3
  rw [← hU, h1, h2, voronoi_dbl_eq, h3, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- **Proposition 2** (exact doubled-cell parity-class inequality).  For a lattice whose Voronoi
cell has volume `1`, a parity residue system `S ∋ 0` with arbitrary representatives `v_c`, and
every `T`, with `D = ∫_V |x|²`:
`Σ_{c ≠ 0} (T - D - |v_c|² + 2 E|⟪v_c, X⟫|)_+ ≤ 2^d ∫_V (T - 4|y|²)_+ dy - (T - D)`. -/
theorem parity_exact (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hV1 : volume (voronoi Λ) = 1) {S : Finset (Sp d)} (hS : IsResidueSys Λ S)
    (h0 : (0 : Sp d) ∈ S) (T : ℝ) :
    ∑ s ∈ S.erase 0, max (T - (∫ x in voronoi Λ, ‖x‖ ^ 2) - ‖s‖ ^ 2 +
        2 * ∫ x in voronoi Λ, |⟪s, x⟫_ℝ|) 0 ≤
      2 ^ d * (∫ y in voronoi Λ, max (T - 4 * ‖y‖ ^ 2) 0) - (T - ∫ x in voronoi Λ, ‖x‖ ^ 2) := by
  have : IsProbabilityMeasure (volume.restrict (voronoi Λ)) :=
    ⟨by rw [Measure.restrict_apply_univ, hV1]⟩
  have hK := voronoi_isCompact Λ
  have hint2 : Integrable (fun x : Sp d => ‖x‖ ^ 2) (volume.restrict (voronoi Λ)) :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact hK
  have hterm : ∀ s ∈ Λ, max (T - (∫ x in voronoi Λ, ‖x‖ ^ 2) - ‖s‖ ^ 2 +
      2 * ∫ x in voronoi Λ, |⟪s, x⟫_ℝ|) 0 ≤ ∫ x in voronoi Λ, rampDist Λ T (x + s) := by
    intro s hs
    have := parity_two_candidate_expected Λ.toAddSubgroup (volume.restrict (voronoi Λ)) s hs T
      hint2 ((continuous_const.inner continuous_id).abs.continuousOn.integrableOn_compact hK)
    simpa only [rampDist, coe_dbl] using this
  have hzero : T - ∫ x in voronoi Λ, ‖x‖ ^ 2 ≤ ∫ x in voronoi Λ, rampDist Λ T (x + 0) := by
    have hle : ∀ x : Sp d, T - ‖x‖ ^ 2 ≤ rampDist Λ T (x + 0) := fun x => by
      rw [add_zero]
      simp only [rampDist]
      have h1 : Metric.infDist x (dbl Λ : Set (Sp d)) ≤ ‖x‖ := by
        simpa using Metric.infDist_le_dist_of_mem (x := x) (dbl Λ).zero_mem
      have h2 : 0 ≤ Metric.infDist x (dbl Λ : Set (Sp d)) := Metric.infDist_nonneg
      exact le_max_of_le_left (by nlinarith)
    have hc : ∫ x in voronoi Λ, (T - ‖x‖ ^ 2) = T - ∫ x in voronoi Λ, ‖x‖ ^ 2 := by
      rw [integral_sub (integrable_const T) hint2, setIntegral_const]
      simp [Measure.real, hV1]
    rw [← hc]
    exact integral_mono ((integrable_const T).sub hint2)
      (((rampDist_continuous Λ T).comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact hK)
      hle
  have htile := doubled_tile Λ hS T
  rw [← Finset.add_sum_erase S _ h0] at htile
  have hsum := Finset.sum_le_sum fun s (hs : s ∈ S.erase 0) =>
    hterm s (hS.1 s (Finset.mem_of_mem_erase hs))
  linarith

end

end InfoTheory.PaperProofs.LatticeQuantizerSliceCap
