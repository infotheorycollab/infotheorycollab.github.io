import Mathlib

/-! Voronoi cells, relevant vectors and parity cosets (Lemma 1).

`Sp d` is Euclidean `ℝ^d`; a full-rank lattice is a `Submodule ℤ (Sp d)` with
`[DiscreteTopology Λ] [IsZLattice ℝ Λ]`. -/

open Set MeasureTheory
open scoped InnerProductSpace Pointwise

namespace InfoTheory.PaperProofs.LatticeQuantizerSliceCap

noncomputable section

/-- Euclidean space `ℝ^d`. -/
abbrev Sp (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The Voronoi cell of eq. (voronoi-def). -/
def voronoi (Λ : Submodule ℤ (Sp d)) : Set (Sp d) := {x | ∀ v ∈ Λ, ‖x‖ ≤ ‖x - v‖}

/-- `v` is a nonzero lattice vector such that `±v` are the unique shortest vectors of its parity
coset `v + 2Λ` (Lemma 1(1)). -/
def IsRel (Λ : Submodule ℤ (Sp d)) (v : Sp d) : Prop :=
  v ∈ Λ ∧ v ≠ 0 ∧ ∀ w ∈ Λ, v - (2 : ℝ) • w ≠ v → v - (2 : ℝ) • w ≠ -v → ‖v‖ < ‖v - (2 : ℝ) • w‖

theorem norm_le_norm_sub_iff (x v : Sp d) : ‖x‖ ≤ ‖x - v‖ ↔ ⟪x, v⟫_ℝ ≤ ‖v‖ ^ 2 / 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real]
  constructor <;> intro h <;> linarith

theorem mem_voronoi_iff (Λ : Submodule ℤ (Sp d)) (x : Sp d) :
    x ∈ voronoi Λ ↔ ∀ v ∈ Λ, ⟪x, v⟫_ℝ ≤ ‖v‖ ^ 2 / 2 :=
  forall₂_congr fun v _ => norm_le_norm_sub_iff x v

theorem zero_mem_voronoi (Λ : Submodule ℤ (Sp d)) : (0 : Sp d) ∈ voronoi Λ := fun v _ => by simp

theorem neg_mem_voronoi {Λ : Submodule ℤ (Sp d)} {x : Sp d} (hx : x ∈ voronoi Λ) :
    -x ∈ voronoi Λ := by
  intro v hv
  have := hx (-v) (Λ.neg_mem hv)
  rw [norm_neg, show -x - v = -(x - -v) by abel, norm_neg]
  exact this

theorem voronoi_convex (Λ : Submodule ℤ (Sp d)) : Convex ℝ (voronoi Λ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_voronoi_iff] at hx hy ⊢
  intro v hv
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith [mul_le_mul_of_nonneg_left (hx v hv) ha, mul_le_mul_of_nonneg_left (hy v hv) hb]

theorem voronoi_isClosed (Λ : Submodule ℤ (Sp d)) : IsClosed (voronoi Λ) := by
  have : voronoi Λ = ⋂ v ∈ Λ, {x : Sp d | ‖x‖ ≤ ‖x - v‖} := by
    ext x; simp [voronoi]
  rw [this]
  exact isClosed_biInter fun v _ =>
    isClosed_le continuous_norm (continuous_id.sub continuous_const).norm

/-- The slab constraint of Lemma 1(3). -/
theorem voronoi_slab {Λ : Submodule ℤ (Sp d)} {x : Sp d} (hx : x ∈ voronoi Λ) {v : Sp d}
    (hv : v ∈ Λ) : |⟪v, x⟫_ℝ| ≤ ‖v‖ ^ 2 / 2 := by
  rw [mem_voronoi_iff] at hx
  have h1 := hx v hv
  have h2 := hx (-v) (Λ.neg_mem hv)
  rw [inner_neg_right, norm_neg] at h2
  rw [real_inner_comm, abs_le]
  constructor <;> linarith

theorem lattice_finite_inter (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ] {K : Set (Sp d)}
    (hK : Bornology.IsBounded K) : (K ∩ (Λ : Set (Sp d))).Finite := by
  haveI : DiscreteTopology Λ.toAddSubgroup := inferInstanceAs (DiscreteTopology Λ)
  refine Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hK ?_
  rw [← Submodule.coe_toAddSubgroup]
  exact AddSubgroup.isClosed_of_discreteTopology

/-- Voronoi's theorem: the relevant vectors define the Voronoi cell (Lemma 1). -/
theorem voronoi_of_rel (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ] {x : Sp d}
    (hx : ∀ v, IsRel Λ v → ⟪x, v⟫_ℝ ≤ ‖v‖ ^ 2 / 2) : x ∈ voronoi Λ := by
  classical
  rw [mem_voronoi_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨w₀, hw₀, hlt₀⟩ := hcon
  set B : Set (Sp d) := Metric.closedBall 0 ‖w₀‖ ∩ {w | w ∈ Λ ∧ ‖w‖ ^ 2 / 2 < ⟪x, w⟫_ℝ} with hB
  have hBfin : B.Finite :=
    (lattice_finite_inter Λ (Metric.isBounded_closedBall (x := (0 : Sp d)) (r := ‖w₀‖))).subset
      (fun w hw => ⟨hw.1, hw.2.1⟩)
  have hBne : hBfin.toFinset.Nonempty := ⟨w₀, by
    rw [Set.Finite.mem_toFinset]
    exact ⟨by simp, hw₀, hlt₀⟩⟩
  obtain ⟨w, hwB, hmin⟩ := hBfin.toFinset.exists_min_image (fun w => ‖w‖) hBne
  rw [Set.Finite.mem_toFinset] at hwB
  obtain ⟨hwball, hwΛ, hwlt⟩ := hwB
  have hsmall : ∀ w' ∈ Λ, ‖w'‖ < ‖w‖ → ⟪x, w'⟫_ℝ ≤ ‖w'‖ ^ 2 / 2 := by
    intro w' hw' hlt
    by_contra hc
    push Not at hc
    have hmem : w' ∈ hBfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨?_, hw', hc⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hwball ⊢
      linarith
    have := hmin w' hmem
    linarith
  have hw0 : w ≠ 0 := by
    rintro rfl; simp at hwlt
  have hnrel : ¬ IsRel Λ w := fun hr => by linarith [hx w hr]
  have hex : ∃ y ∈ Λ, w - (2 : ℝ) • y ≠ w ∧ w - (2 : ℝ) • y ≠ -w ∧ ‖w - (2 : ℝ) • y‖ ≤ ‖w‖ := by
    by_contra hc
    push Not at hc
    exact hnrel ⟨hwΛ, hw0, fun y hy h1 h2 => hc y hy h1 h2⟩
  obtain ⟨y, hy, hne1, hne2, hle⟩ := hex
  have hy1 : y ≠ 0 := by rintro rfl; simp at hne1
  have ha : w - y ≠ 0 := by
    intro h
    have e : w = y := sub_eq_zero.mp h
    apply hne2
    rw [← e, two_smul]
    abel
  have hpar : ‖w - y‖ ^ 2 + ‖y‖ ^ 2 = (‖w‖ ^ 2 + ‖w - (2 : ℝ) • y‖ ^ 2) / 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_two]
    ring
  have hz2 : ‖w - (2 : ℝ) • y‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy1
  have hap : 0 < ‖w - y‖ := norm_pos_iff.mpr ha
  have hlt1 : ‖w - y‖ < ‖w‖ := by
    have : ‖w - y‖ ^ 2 < ‖w‖ ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this
  have hlt2 : ‖y‖ < ‖w‖ := by
    have : ‖y‖ ^ 2 < ‖w‖ ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this
  have h1 := hsmall (w - y) (Λ.sub_mem hwΛ hy) hlt1
  have h2 := hsmall y hy hlt2
  have hsplit : ⟪x, w⟫_ℝ = ⟪x, w - y⟫_ℝ + ⟪x, y⟫_ℝ := by rw [inner_sub_right]; ring
  linarith

theorem IsRel.neg {Λ : Submodule ℤ (Sp d)} {v : Sp d} (h : IsRel Λ v) : IsRel Λ (-v) := by
  refine ⟨Λ.neg_mem h.1, neg_ne_zero.mpr h.2.1, fun w hw h1 h2 => ?_⟩
  have e : v - (2 : ℝ) • -w = -(-v - (2 : ℝ) • w) := by rw [smul_neg]; abel
  have := h.2.2 (-w) (Λ.neg_mem hw)
    (by rw [e]; intro h'; exact h1 (neg_eq_iff_eq_neg.mp h'))
    (by rw [e]; intro h'; exact h2 (neg_eq_iff_eq_neg.mp h'))
  rw [e, norm_neg] at this
  rw [norm_neg]
  exact this

theorem IsRel.not_two {Λ : Submodule ℤ (Sp d)} {v : Sp d} (h : IsRel Λ v) {w : Sp d}
    (hw : w ∈ Λ) : v ≠ (2 : ℝ) • w := by
  intro e
  have hz : v - (2 : ℝ) • w = 0 := by rw [e, sub_self]
  have := h.2.2 w hw (by rw [hz]; exact fun h0 => h.2.1 h0.symm)
    (by rw [hz]; intro h0; exact h.2.1 (neg_eq_zero.mp h0.symm))
  rw [hz, norm_zero] at this
  linarith [norm_nonneg v]

/-- The foot `v/2` of a relevant vector lies in the Voronoi cell (Lemma 1(3)). -/
theorem IsRel.foot {Λ : Submodule ℤ (Sp d)} {v : Sp d} (h : IsRel Λ v) :
    (2⁻¹ : ℝ) • v ∈ voronoi Λ := by
  intro w hw
  have key : ‖v‖ ≤ ‖v - (2 : ℝ) • w‖ := by
    by_cases h1 : v - (2 : ℝ) • w = v
    · rw [h1]
    by_cases h2 : v - (2 : ℝ) • w = -v
    · rw [h2, norm_neg]
    exact (h.2.2 w hw h1 h2).le
  have e : (2⁻¹ : ℝ) • v - w = (2⁻¹ : ℝ) • (v - (2 : ℝ) • w) := by
    rw [smul_sub, smul_smul]; norm_num
  rw [e, norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left key (norm_nonneg _)

/-- Two relevant vectors in the same parity coset agree up to sign (Lemma 1(1)). -/
theorem IsRel.pair {Λ : Submodule ℤ (Sp d)} {v w : Sp d} (hv : IsRel Λ v) (hw : IsRel Λ w)
    {y : Sp d} (hy : y ∈ Λ) (hwv : w = v - (2 : ℝ) • y) : w = v ∨ w = -v := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have a := hv.2.2 y hy (by rw [← hwv]; exact h1) (by rw [← hwv]; exact h2)
  have hvw : v = w - (2 : ℝ) • -y := by rw [hwv, smul_neg]; abel
  have b := hw.2.2 (-y) (Λ.neg_mem hy) (by rw [← hvw]; exact fun e => h1 e.symm)
    (by rw [← hvw]; intro e; apply h2; rw [e, neg_neg])
  rw [← hwv] at a
  rw [← hvw] at b
  linarith

/-! ### The Voronoi cell is a bounded fundamental domain -/

theorem voronoi_isBounded (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    Bornology.IsBounded (voronoi Λ) := by
  have := ZLattice.module_free ℝ Λ
  have := ZLattice.module_finite ℝ Λ
  let bZ := Module.Free.chooseBasis ℤ Λ
  let b := bZ.ofZLatticeBasis ℝ Λ
  have hspan : Submodule.span ℤ (Set.range b) = Λ := bZ.ofZLatticeBasis_span ℝ
  refine (Metric.isBounded_closedBall (x := (0 : Sp d)) (r := ∑ i, ‖b i‖)).subset fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsub : ∀ y ∈ Submodule.span ℤ (Set.range b), y ∈ Λ := fun y hy => by
    rw [← hspan]; exact hy
  have hfl : ((ZSpan.floor b x : Sp d)) ∈ Λ := hsub _ (ZSpan.floor b x).2
  calc ‖x‖ ≤ ‖x - ZSpan.floor b x‖ := hx _ hfl
    _ = ‖ZSpan.fract b x‖ := by rw [ZSpan.fract_apply]
    _ ≤ ∑ i, ‖b i‖ := ZSpan.norm_fract_le b x

theorem voronoi_isCompact (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    IsCompact (voronoi Λ) :=
  (voronoi_isBounded Λ).isCompact_closure.of_isClosed_subset (voronoi_isClosed Λ) subset_closure

theorem volume_hyperplane {n : Sp d} (hn : n ≠ 0) (c : ℝ) :
    volume {y : Sp d | ⟪y, n⟫_ℝ = c} = 0 := by
  let K : Submodule ℝ (Sp d) := (ℝ ∙ n)ᗮ
  let p : Sp d := (c / ‖n‖ ^ 2) • n
  have hn2 : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  have hK : K ≠ ⊤ := by
    intro h
    have : n ∈ K := h ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    exact hn (inner_self_eq_zero.mp this)
  have hset : {y : Sp d | ⟪y, n⟫_ℝ = c} = (AffineSubspace.mk' p K : Set (Sp d)) := by
    ext y
    change ⟪y, n⟫_ℝ = c ↔ y ∈ AffineSubspace.mk' p K
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ c hn2, sub_eq_zero, real_inner_comm]
  rw [hset]
  apply Measure.addHaar_affineSubspace
  intro htop
  apply hK
  rw [← AffineSubspace.direction_mk' p K, htop, AffineSubspace.direction_top]

/-- The Voronoi cell is a fundamental domain of the lattice. -/
theorem voronoi_isAddFundamentalDomain (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ] :
    IsAddFundamentalDomain Λ (voronoi Λ) volume where
  nullMeasurableSet := (voronoi_isClosed Λ).measurableSet.nullMeasurableSet
  ae_covers := by
    classical
    refine Filter.Eventually.of_forall fun x => ?_
    set F : Set (Sp d) := Metric.closedBall x ‖x‖ ∩ (Λ : Set (Sp d)) with hF
    have hFfin : F.Finite := lattice_finite_inter Λ Metric.isBounded_closedBall
    have hFne : hFfin.toFinset.Nonempty := ⟨0, by
      rw [Set.Finite.mem_toFinset]
      exact ⟨by simp [dist_comm], Λ.zero_mem⟩⟩
    obtain ⟨l, hlF, hmin⟩ := hFfin.toFinset.exists_min_image (fun l => ‖x - l‖) hFne
    rw [Set.Finite.mem_toFinset] at hlF
    have hl0 : ‖x - l‖ ≤ ‖x‖ := by
      have := hmin 0 (by rw [Set.Finite.mem_toFinset]; exact ⟨by simp [dist_comm], Λ.zero_mem⟩)
      simpa using this
    refine ⟨⟨-l, Λ.neg_mem hlF.2⟩, ?_⟩
    show -l + x ∈ voronoi Λ
    rw [show -l + x = x - l by abel]
    intro v hv
    by_cases hmem : l + v ∈ F
    · have := hmin (l + v) (by rw [Set.Finite.mem_toFinset]; exact hmem)
      rw [show x - l - v = x - (l + v) by abel]
      exact this
    · have hlv : l + v ∈ (Λ : Set (Sp d)) := Λ.add_mem hlF.2 hv
      have : ¬ (l + v ∈ Metric.closedBall x ‖x‖) := fun h => hmem ⟨h, hlv⟩
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at this
      rw [show x - l - v = x - (l + v) by abel]
      linarith
  aedisjoint := by
    intro g g' hgg'
    change volume ((g +ᵥ voronoi Λ) ∩ (g' +ᵥ voronoi Λ)) = 0
    have hn : ((g' : Sp d) - g) ≠ 0 := by
      intro h; exact hgg' (Subtype.ext (sub_eq_zero.mp h).symm)
    refine measure_mono_null (fun y hy => ?_)
      (volume_hyperplane hn ((‖(g' : Sp d)‖ ^ 2 - ‖(g : Sp d)‖ ^ 2) / 2))
    obtain ⟨h1, h2⟩ := hy
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, Submodule.vadd_def, vadd_eq_add] at h1 h2
    have a := h1 ((g' : Sp d) - g) (Λ.sub_mem g'.2 g.2)
    have b := h2 ((g : Sp d) - g') (Λ.sub_mem g.2 g'.2)
    simp only [Submodule.coe_neg] at a b
    rw [show -(g : Sp d) + y - (g' - g) = y - g' by abel, show -(g : Sp d) + y = y - g by abel] at a
    rw [show -(g' : Sp d) + y - (g - g') = y - g by abel, show -(g' : Sp d) + y = y - g' by abel] at b
    have heq : ‖y - g‖ ^ 2 = ‖y - g'‖ ^ 2 := by rw [le_antisymm a b]
    rw [norm_sub_sq_real, norm_sub_sq_real] at heq
    simp only [Set.mem_ofPred_eq, inner_sub_right]
    linarith

/-! ### Parity residue systems -/

/-- A finite complete system of representatives of `Λ / 2Λ`. -/
def IsResidueSys (Λ : Submodule ℤ (Sp d)) (S : Finset (Sp d)) : Prop :=
  (∀ s ∈ S, s ∈ Λ) ∧ (∀ x ∈ Λ, ∃ s ∈ S, ∃ w ∈ Λ, x = s + (2 : ℝ) • w) ∧
    ∀ s ∈ S, ∀ s' ∈ S, ∀ w ∈ Λ, s = s' + (2 : ℝ) • w → s = s'

theorem two_smul_mem {Λ : Submodule ℤ (Sp d)} {w : Sp d} (hw : w ∈ Λ) : (2 : ℝ) • w ∈ Λ := by
  rw [two_smul]; exact Λ.add_mem hw hw

theorem exists_residueSys (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ S : Finset (Sp d), IsResidueSys Λ S ∧ (0 : Sp d) ∈ S ∧ S.card ≤ 2 ^ d := by
  classical
  have := ZLattice.module_free ℝ Λ
  have := ZLattice.module_finite ℝ Λ
  let ι := Module.Free.ChooseBasisIndex ℤ Λ
  let bZ : Module.Basis ι ℤ Λ := Module.Free.chooseBasis ℤ Λ
  have hcard : Fintype.card ι = d := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ Λ, finrank_euclideanSpace_fin]
  let f : (ι → Fin 2) → Sp d := fun ε => ((∑ i, ((ε i : ℕ) : ℤ) • bZ i : Λ) : Sp d)
  have hcoe2 : ∀ W : Λ, (((2 : ℤ) • W : Λ) : Sp d) = (2 : ℝ) • (W : Sp d) := by
    intro W; rw [Submodule.coe_smul, two_smul, two_smul]
  refine ⟨Finset.univ.image f, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro s hs
    obtain ⟨ε, _, rfl⟩ := Finset.mem_image.mp hs
    exact (∑ i, ((ε i : ℕ) : ℤ) • bZ i : Λ).2
  · intro x hx
    let X : Λ := ⟨x, hx⟩
    let ε : ι → Fin 2 := fun i => if bZ.repr X i % 2 = 0 then 0 else 1
    have hε : ∀ i, ((ε i : ℕ) : ℤ) = bZ.repr X i % 2 := by
      intro i
      rcases Int.emod_two_eq_zero_or_one (bZ.repr X i) with h | h
      · simp only [ε, h, ↓reduceIte]; rfl
      · simp only [ε, h, one_ne_zero, ↓reduceIte]; rfl
    let W : Λ := ∑ i, (bZ.repr X i / 2) • bZ i
    refine ⟨f ε, Finset.mem_image.mpr ⟨ε, Finset.mem_univ _, rfl⟩, W, W.2, ?_⟩
    have hX : X = (∑ i, ((ε i : ℕ) : ℤ) • bZ i) + (2 : ℤ) • W := by
      conv_lhs => rw [← bZ.sum_repr X]
      rw [show W = ∑ i, (bZ.repr X i / 2) • bZ i from rfl, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← add_smul, hε]
      congr 1
      omega
    have := congrArg (fun z : Λ => (z : Sp d)) hX
    simp only [Submodule.coe_add, hcoe2] at this
    exact this
  · intro s hs s' hs' w hw hss'
    obtain ⟨ε, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨ε', _, rfl⟩ := Finset.mem_image.mp hs'
    let W : Λ := ⟨w, hw⟩
    have hΛ : (∑ i, ((ε i : ℕ) : ℤ) • bZ i : Λ) = (∑ i, ((ε' i : ℕ) : ℤ) • bZ i) + (2 : ℤ) • W := by
      apply Subtype.ext
      rw [Submodule.coe_add, hcoe2]
      exact hss'
    have hcoord : ∀ i, ((ε i : ℕ) : ℤ) = ((ε' i : ℕ) : ℤ) + 2 * bZ.repr W i := by
      intro i
      have := congrArg (fun z => bZ.repr z i) hΛ
      simpa [Module.Basis.repr_sum_self, map_add, map_zsmul, Finsupp.single_apply,
        Finset.sum_ite_eq, Finset.sum_ite_eq'] using this
    have hεε : ε = ε' := by
      funext i
      have := hcoord i
      have h1 := (ε i).isLt
      have h2 := (ε' i).isLt
      apply Fin.ext
      omega
    rw [hεε]
  · exact Finset.mem_image.mpr ⟨fun _ => 0, Finset.mem_univ _, by simp [f]⟩
  · calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (ι → Fin 2)).card :=
        Finset.card_image_le
      _ = 2 ^ d := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard]

/-- A parity residue system in which every relevant vector or its negative is a representative. -/
theorem exists_residueSys_rel (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ S : Finset (Sp d), IsResidueSys Λ S ∧ (0 : Sp d) ∈ S ∧ S.card ≤ 2 ^ d ∧
      ∀ v, IsRel Λ v → v ∈ S ∨ -v ∈ S := by
  classical
  obtain ⟨S₀, ⟨hmem, hcov, hirr⟩, h0, hcard⟩ := exists_residueSys Λ
  let P : Sp d → Prop := fun s => ∃ v, IsRel Λ v ∧ ∃ w ∈ Λ, v = s + (2 : ℝ) • w
  let g : Sp d → Sp d := fun s => if h : P s then h.choose else s
  have hg : ∀ s, ∃ w ∈ Λ, g s = s + (2 : ℝ) • w := by
    intro s
    by_cases h : P s
    · obtain ⟨_, w, hw, e⟩ := h.choose_spec
      exact ⟨w, hw, by simp only [g, dif_pos h]; exact e⟩
    · exact ⟨0, Λ.zero_mem, by simp [g, dif_neg h]⟩
  have hgrel : ∀ s, P s → IsRel Λ (g s) := by
    intro s h
    simp only [g, dif_pos h]
    exact h.choose_spec.1
  refine ⟨S₀.image g, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨w, hw, e⟩ := hg s
    rw [e]; exact Λ.add_mem (hmem s hs) (two_smul_mem hw)
  · intro x hx
    obtain ⟨s, hs, w, hw, e⟩ := hcov x hx
    obtain ⟨w', hw', e'⟩ := hg s
    refine ⟨g s, Finset.mem_image.mpr ⟨s, hs, rfl⟩, w - w', Λ.sub_mem hw hw', ?_⟩
    rw [e', e, smul_sub]; abel
  · intro t ht t' ht' w hw e
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp ht'
    obtain ⟨a, ha, ea⟩ := hg s
    obtain ⟨a', ha', ea'⟩ := hg s'
    have : s = s' := hirr s hs s' hs' (a' + w - a) (Λ.sub_mem (Λ.add_mem ha' hw) ha) (by
      rw [ea, ea'] at e
      calc s = (s + (2 : ℝ) • a) - (2 : ℝ) • a := by abel
        _ = (s' + (2 : ℝ) • a' + (2 : ℝ) • w) - (2 : ℝ) • a := by rw [e]
        _ = s' + (2 : ℝ) • (a' + w - a) := by rw [smul_sub, smul_add]; abel)
    rw [this]
  · refine Finset.mem_image.mpr ⟨0, h0, ?_⟩
    have hP : ¬ P 0 := by
      rintro ⟨v, hv, w, hw, e⟩
      exact hv.not_two hw (by rw [e, zero_add])
    simp [g, dif_neg hP]
  · exact Finset.card_image_le.trans hcard
  · intro v hv
    obtain ⟨s, hs, w, hw, e⟩ := hcov v hv.1
    have hPs : P s := ⟨v, hv, w, hw, e⟩
    obtain ⟨w', hw', e'⟩ := hg s
    have hpair := (hgrel s hPs).pair hv (y := w' - w) (Λ.sub_mem hw' hw) (by
      rw [e', e, smul_sub]; abel)
    rcases hpair with h | h
    · left; rw [h]; exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
    · right
      have : -v = g s := by rw [h, neg_neg]
      rw [this]; exact Finset.mem_image.mpr ⟨s, hs, rfl⟩

/-- Lemma 1(2): summing an even nonnegative weight over relevant vectors costs at most twice the
sum over nonzero representatives. -/
theorem rel_sum_le {Λ : Submodule ℤ (Sp d)} (S : Finset (Sp d))
    (hS : ∀ v, IsRel Λ v → v ∈ S ∨ -v ∈ S) (R : Finset (Sp d)) (hR : ∀ v ∈ R, IsRel Λ v)
    (P : Sp d → ℝ) (hP : ∀ v, 0 ≤ P v) (hPn : ∀ v, P (-v) = P v) :
    ∑ v ∈ R, P v ≤ 2 * ∑ s ∈ S.erase 0, P s := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not R (fun v => v ∈ S)]
  have h1 : ∑ v ∈ R.filter (fun v => v ∈ S), P v ≤ ∑ s ∈ S.erase 0, P s := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro v hv
      rw [Finset.mem_filter] at hv
      exact Finset.mem_erase.mpr ⟨(hR v hv.1).2.1, hv.2⟩
    · intro s _ _; exact hP s
  have h2 : ∑ v ∈ R.filter (fun v => v ∉ S), P v ≤ ∑ s ∈ S.erase 0, P s := by
    have e : ∑ v ∈ R.filter (fun v => v ∉ S), P v =
        ∑ v ∈ (R.filter (fun v => v ∉ S)).image Neg.neg, P v := by
      rw [Finset.sum_image (fun x _ y _ h => neg_injective h)]
      exact Finset.sum_congr rfl fun v _ => (hPn v).symm
    rw [e]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      rw [Finset.mem_filter] at hv
      have hrel := hR v hv.1
      refine Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hrel.2.1, ?_⟩
      exact (hS v hrel).resolve_left hv.2
    · intro s _ _; exact hP s
  linarith

/-- The relevant vectors form a finite set. -/
theorem exists_relFinset (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ R : Finset (Sp d), ∀ v, v ∈ R ↔ IsRel Λ v := by
  classical
  obtain ⟨S, _, _, _, hS⟩ := exists_residueSys_rel Λ
  have hfin : {v | IsRel Λ v}.Finite :=
    ((S ∪ S.image Neg.neg : Finset (Sp d)) : Set (Sp d)).toFinite.subset fun v hv => by
      rcases hS v hv with h | h
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _ h)
      · exact Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨-v, h, neg_neg v⟩))
  exact ⟨hfin.toFinset, fun v => by rw [Set.Finite.mem_toFinset]; rfl⟩

/-- Voronoi's theorem in finite form: the Voronoi cell is cut out by the relevant vectors. -/
theorem voronoi_eq_rel (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ] (R : Finset (Sp d))
    (hR : ∀ v, v ∈ R ↔ IsRel Λ v) :
    voronoi Λ = {x | ∀ v ∈ R, ⟪x, v⟫_ℝ ≤ ‖v‖ ^ 2 / 2} := by
  ext x
  constructor
  · intro hx v hv
    exact (mem_voronoi_iff Λ x).mp hx v ((hR v).mp hv).1
  · intro hx
    exact voronoi_of_rel Λ fun v hv => hx v ((hR v).mpr hv)

end

end InfoTheory.PaperProofs.LatticeQuantizerSliceCap
