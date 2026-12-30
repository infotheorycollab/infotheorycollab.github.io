import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Domains

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open MeasureTheory Metric Module Set

variable {d : ℕ}

theorem patch_integral (b : PeriodBasis d) {X : Set (Source d)}
    [Fintype X] (hn : X.Nonempty) (hs : Separated b X) (f : Source d → ℝ)
    (hf : Continuous f) (per : ∀ z ∈ periodGroup b, ∀ x, f (z+x) = f x) :
    (∫ x in ZSpan.fundamentalDomain b, f x) =
      ∑ p : X, ∫ x in cell (sites b X) p.val, f x := by
  have hx : X.Finite := Set.toFinite _
  have pc : IsCompact (patch b X) := isCompact_iUnion fun p =>
    (periodic_voronoi b hx hn p.val).2.2.2.1
  have hm (p : X) : NullMeasurableSet (cell (sites b X) p.val) volume :=
    (cell_closed _ _).measurableSet.nullMeasurableSet
  have hd : Pairwise (fun p q : X =>
      AEDisjoint volume (cell (sites b X) p.val) (cell (sites b X) q.val)) := by
    intro p q h
    exact cells_disjoint ⟨p.val,p.property,by simp⟩ ⟨q.val,q.property,by simp⟩
      (fun e => h (Subtype.ext e))
  have : VAddInvariantMeasure (periodGroup b) (Source d) volume :=
    inferInstanceAs (VAddInvariantMeasure (periodGroup b).toAddSubgroup (Source d) volume)
  rw [(ZSpan.isAddFundamentalDomain b volume).setIntegral_eq
    (patch_fundamental b hx hn hs) (f := f) (fun g x => per _ g.property x)]
  exact (hasSum_integral_iUnion_ae hm hd (hf.continuousOn.integrableOn_compact pc)).unique
    (hasSum_fintype _)

noncomputable def cellDefect (S : Set (Source d)) (p : Source d) (a : ℝ) :=
  (∫ x in cell S p, (dist x p)^2-1) + a

theorem cell_partition (b : PeriodBasis d) {X : Set (Source d)}
    [Fintype X] (hn : X.Nonempty) (hs : Separated b X) (a : ℝ) :
    detVol b * (spatialMean b (sites b X) - 1 + density b X * a) =
      ∑ p : X, cellDefect (sites b X) p.val a := by
  let S := sites b X
  let D := ZSpan.fundamentalDomain b
  have f : Continuous (fun x => infDist x S ^ 2) := (continuous_infDist_pt _).pow 2
  have per (z : Source d) (hz : z ∈ periodGroup b) (x : Source d) :
      infDist (z+x) S^2 - 1 = infDist x S^2 - 1 := by
    have h := infDist_image (x := x) (t := sites b X) (isometry_add_left z)
    rw [site_period X z hz] at h
    rw [h]
  have hd : IsCompact (closure D) := isCompact_of_isClosed_isBounded isClosed_closure
    (ZSpan.fundamentalDomain_isBounded b).closure
  have k := patch_integral b hn hs (fun x => infDist x S^2 - 1) (f.sub continuous_const) per
  have h1 : IntegrableOn (fun x => infDist x S ^ 2) D volume :=
    (f.continuousOn.integrableOn_compact hd).mono_set subset_closure
  have h2 : IntegrableOn (fun _ => (1:ℝ)) D volume :=
    (continuousOn_const.integrableOn_compact hd).mono_set subset_closure
  have eq (p : X) : (∫ x in cell S p.val, infDist x S^2 - 1) =
      ∫ x in cell S p.val, dist x p.val ^ 2 - 1 := by
    apply setIntegral_congr_fun (cell_closed _ _).measurableSet
    intro x hx
    have hp : p.val ∈ S := ⟨p.val,p.property,by simp⟩
    have he : infDist x S = dist x p.val := (infDist_le_dist_of_mem hp).antisymm
      ((le_infDist ⟨p.val,hp⟩).mpr hx)
    simp only [he]
  rw [integral_sub h1 h2,setIntegral_const,smul_eq_mul,mul_one] at k
  have h : 0 < detVol b := detVol_pos b
  unfold cellDefect
  rw [Finset.sum_add_distrib]
  unfold S at eq k
  simp_rw [← eq]
  rw [← k,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold spatialMean density
  rw [show X.ncard = Fintype.card X by exact Nat.card_eq_fintype_card]
  change detVol b * ((_ / detVol b - 1) + _ / detVol b * a) = _ - detVol b + _
  field_simp
  <;> ring

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
