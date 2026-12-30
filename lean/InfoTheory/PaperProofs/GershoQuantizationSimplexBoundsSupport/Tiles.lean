import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Enlarge

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open Metric Module MeasureTheory
variable {d : ℕ}

/-- Representatives of the large-period translations in the old period lattice. -/
structure Reps (b c : PeriodBasis d) where
  pts : Set (Source d)
  fin : pts.Finite
  ne : pts.Nonempty
  sub : periodGroup c ≤ periodGroup b
  spans : sites c pts = (periodGroup b : Set (Source d))
  sep : ∀ x ∈ pts, ∀ y ∈ pts, x-y ∈ periodGroup c → x = y

theorem reps_exist (b c : PeriodBasis d) (h : periodGroup c ≤ periodGroup b) :
    Nonempty (Reps b c) := by
  obtain ⟨Y,hf,hn,hs,he⟩ := period_reps b c h {0} (Set.finite_singleton _) (Set.singleton_nonempty _)
  have eq : sites b {0} = (periodGroup b : Set (Source d)) := by ext; simp [sites]
  exact ⟨⟨Y,hf,hn,h,hs.trans eq,he⟩⟩

variable {b c : PeriodBasis d} (r : Reps b c)

theorem Reps.mem (z : r.pts) : z.val ∈ periodGroup b := by
  change z.val ∈ (periodGroup b : Set (Source d))
  rw [← r.spans]
  exact ⟨z,z.property,by simp⟩

noncomputable def tile (z : r.pts) : Set (Source d) :=
  (fun y => z.val + y) '' ZSpan.fundamentalDomain b

theorem tile_floor (z : r.pts) (x : Source d) :
    x ∈ tile r z ↔ (ZSpan.floor b x : Source d) = z.val := by
  have hf : x - z.val ∈ ZSpan.fundamentalDomain b ↔ (ZSpan.floor b x : Source d) = z.val := by
    rw [← ZSpan.fract_eq_self, sub_eq_add_neg, ZSpan.fract_add_ZSpan b _ ((periodGroup b).neg_mem (r.mem z)),
      ZSpan.fract_apply, sub_eq_add_neg, add_right_inj, neg_inj]
  rw [← hf]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · exact fun hy => ⟨_,hy,by abel⟩

theorem tile_measurable (z : r.pts) : MeasurableSet (tile r z) := by
  change MeasurableSet ((Homeomorph.addLeft z.val) '' ZSpan.fundamentalDomain b)
  exact (Homeomorph.addLeft z.val).measurableEmbedding.measurableSet_image'
    (ZSpan.fundamentalDomain_measurableSet b)

theorem tile_fundamental :
    IsAddFundamentalDomain (periodGroup c) (⋃ z : r.pts, tile r z) volume := by
  let := r.fin.fintype
  refine IsAddFundamentalDomain.mk' (MeasurableSet.nullMeasurableSet
    (MeasurableSet.iUnion (tile_measurable r))) ?_
  intro x
  let p := (ZSpan.floor b x : Source d)
  have hp : p ∈ sites c r.pts := by rw [r.spans]; exact (ZSpan.floor b x).property
  obtain ⟨z,hz,hp⟩ := hp
  have eq (v : periodGroup c) : (ZSpan.floor b (v +ᵥ x) : Source d) = p + v.val := by
    change (ZSpan.floor b (v.val+x) : Source d) = _
    have h := ZSpan.fract_zSpan_add b x (r.sub v.property)
    rw [ZSpan.fract_apply, ZSpan.fract_apply] at h
    unfold p
    calc
      _ = (v.val+x) - ((v.val+x)-(ZSpan.floor b (v.val+x) : Source d)) := by abel
      _ = _ := by rw [h]; abel
  refine ⟨⟨z-p, by simpa using (periodGroup c).neg_mem hp⟩,?_,?_⟩
  · exact Set.mem_iUnion.mpr ⟨⟨z,hz⟩,(tile_floor _ _ _).mpr (by rw [eq]; simp)⟩
  · intro v hv
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp hv
    have h := (tile_floor r w _).mp hw
    rw [eq] at h
    have hwz : w.val = z := r.sep w w.property z hz (by
      rw [← h, add_comm, add_sub_assoc]
      exact (periodGroup c).add_mem v.property hp)
    apply Subtype.ext
    change v.val = z - p
    rw [← hwz, ← h]
    abel


theorem mass_index (f : Source d → ℝ) (hf : Continuous f)
    (per : ∀ z ∈ periodGroup b, ∀ x, f (z+x) = f x) :
    (∫ x in ZSpan.fundamentalDomain c, f x) =
      (r.pts.ncard : ℝ) * ∫ x in ZSpan.fundamentalDomain b, f x := by
  let := r.fin.fintype
  have dj : Pairwise (fun i j : r.pts => Disjoint (tile r i) (tile r j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun {x} hi hj =>
      hij (Subtype.ext (((tile_floor r i x).mp hi).symm.trans ((tile_floor r j x).mp hj)))
  have hint (i : r.pts) : IntegrableOn f (tile r i) volume := by
    have hc := (isCompact_of_isClosed_isBounded isClosed_closure
      (ZSpan.fundamentalDomain_isBounded b).closure).image (show Continuous (fun x => i.val+x) by fun_prop)
    exact (hf.continuousOn.integrableOn_compact hc).mono_set (Set.image_mono subset_closure)
  have val (i : r.pts) : (∫ x in tile r i, f x) = ∫ x in ZSpan.fundamentalDomain b, f x := by
    unfold tile
    rw [(measurePreserving_add_left volume i.val).setIntegral_image_emb
      (Homeomorph.addLeft i.val).measurableEmbedding]
    simp_rw [per _ (r.mem i)]
  have : VAddInvariantMeasure (periodGroup c) (Source d) volume :=
    inferInstanceAs (VAddInvariantMeasure (periodGroup c).toAddSubgroup (Source d) volume)
  have eq := (ZSpan.isAddFundamentalDomain c volume).setIntegral_eq
    (tile_fundamental r) (f := f) (fun g x => per _ (r.sub g.property) x)
  rw [eq, integral_iUnion_fintype (tile_measurable r) dj hint]
  simp [val, ← Nat.card_eq_fintype_card]

noncomputable def detVol (b : PeriodBasis d) := volume.real (ZSpan.fundamentalDomain b)
noncomputable def spatialMean (b : PeriodBasis d) (S : Set (Source d)) :=
  (∫ x in ZSpan.fundamentalDomain b, (infDist x S)^2) / detVol b

include r in
theorem volume_index : detVol c = (r.pts.ncard : ℝ) * detVol b := by
  simpa [setIntegral_const,detVol] using mass_index r (fun _ => 1) continuous_const
    (fun _ _ _ => rfl)

theorem site_period (X : Set (Source d)) (z : Source d) (hz : z ∈ periodGroup b) :
    (fun x => z+x) '' sites b X = sites b X := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,⟨a,ha,hx⟩,rfl⟩
    exact ⟨a,ha,by rw [add_sub_assoc]; exact (periodGroup b).add_mem hz hx⟩
  · rintro y ⟨a,ha,hy⟩
    refine ⟨y-z,⟨a,ha,?_⟩,by abel⟩
    rw [sub_right_comm]
    exact (periodGroup b).sub_mem hy hz

include r in
theorem mean_index (X : Set (Source d)) : spatialMean c (sites b X) = spatialMean b (sites b X) := by
  have per (z : Source d) (hz : z ∈ periodGroup b) (x : Source d) :
      infDist (z+x) (sites b X)^2 = infDist x (sites b X)^2 := by
    have h := infDist_image (x := x) (t := sites b X) (isometry_add_left z)
    rw [site_period X z hz] at h
    rw [h]
  have pos : 0 < (r.pts.ncard : ℝ) := by exact_mod_cast (Set.ncard_pos r.fin).mpr r.ne
  unfold spatialMean
  rw [mass_index r (fun x => infDist x (sites b X)^2) ((continuous_infDist_pt _).pow 2) per, volume_index r,
    mul_div_mul_left _ _ pos.ne']

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
