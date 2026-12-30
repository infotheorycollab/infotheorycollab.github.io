import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Cube
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Density

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Metric MeasureTheory Filter Topology

/-- Finite unions of translates of the image of the integer lattice by an
invertible real-linear map. -/
def Periodic {n : ℕ} (C : Set (E n)) :=
  ∃ (T : E n ≃ₗ[ℝ] E n) (S : Finset (E n)),
    C = {x | ∃ (z : Fin n → ℤ) (y : E n), y ∈ S ∧ x = T (cell n 1 z) + y}

def periodicDelta (n : ℕ) := sSup (densities n Periodic)

def repeatSet {n : ℕ} (S : Finset (E n)) (L : ℝ) :=
  {x | ∃ z y, y ∈ S ∧ x = cell n L z + y}

variable {n : ℕ} {L r : ℝ} {S : Finset (E n)}

theorem repeat_periodic (S : Finset (E n)) (hL : 0 < L) :
    Periodic (repeatSet S L) := by
  let T : E n ≃ₗ[ℝ] E n :=
    { toFun := fun x => L • x
      invFun := fun x => L⁻¹ • x
      left_inv := fun x => inv_smul_smul₀ hL.ne' x
      right_inv := fun x => smul_inv_smul₀ hL.ne' x
      map_add' := fun x y => smul_add L x y
      map_smul' := fun a x => smul_comm L a x }
  have he (z : Fin n → ℤ) : T (cell n 1 z) = cell n L z := by
    ext i
    change L * ((z i:ℝ)*1) = (z i:ℝ)*L
    ring
  exact ⟨T,S,by simp only [he,repeatSet]⟩

theorem cell_dist (hL : 0 < L) {x y : E n} (hx : x ∈ cube n L) (hy : y ∈ cube n L)
    (hr : 0 < r) {z w : Fin n → ℤ} (hne : z ≠ w) :
    2*r ≤ dist (cell n (L+2*r) z + x) (cell n (L+2*r) w + y) := by
  obtain ⟨i,hi⟩ := cell_gap (by positivity : 0 < L+2*r) hne
  apply le_trans _ (PiLp.dist_apply_le _ _ i)
  rw [Real.dist_eq]
  change 2*r ≤ |(cell n (L+2*r) z i + x i) - (cell n (L+2*r) w i + y i)|
  obtain ⟨hx₁,hx₂⟩ := hx i
  obtain ⟨hy₁,hy₂⟩ := hy i
  rcases le_abs.mp hi with h|h
  · exact le_abs.mpr (Or.inl (by linarith))
  · exact le_abs.mpr (Or.inr (by linarith))

theorem repeat_sep (hL : 0 < L) (hr : 0 < r) (hu : (S:Set (E n)) ⊆ cube n L)
    (hs : Sep r (S:Set (E n))) : Sep r (repeatSet S (L+2*r)) := by
  rintro _ ⟨z,x,hx,rfl⟩ _ ⟨w,y,hy,rfl⟩ hn
  by_cases he : z = w
  · subst w
    rw [dist_add_left]
    exact hs hx hy (by intro h; subst y; exact hn rfl)
  · exact cell_dist hL (hu hx) (hu hy) hr he

theorem cells_cover [NeZero n] (hL : 0 < L) {R : ℝ} (hR : 0 < R) :
    ∃ F : Finset (E n), (∀ z ∈ F, z ∈ Set.range (cell n L) ∧ ‖z‖ ≤ R+√n*L) ∧
      R^n*v n ≤ F.card*L^n := by
  let A := Set.range (cell n L) ∩ closedBall 0 (R+√n*L)
  have hs : Sep (L/2) A := by
    rintro x ⟨⟨z,rfl⟩,-⟩ y ⟨⟨w,rfl⟩,-⟩ hn
    obtain ⟨i,hi⟩ := cell_gap hL (show z ≠ w from fun h => hn (congrArg _ h))
    rw [show 2*(L/2)=L by ring]
    apply le_trans _ (PiLp.dist_apply_le _ _ i)
    rw [Real.dist_eq]
    exact hi
  obtain ⟨_,hb⟩ := covered_bound (isCompact_closedBall (0:E n) (R+√n*L)) (half_pos hL)
  have hf := (hb A Set.inter_subset_right hs).1
  let F := hf.toFinset
  let U := fun z : E n => (fun x => x-z) ⁻¹' cube n L
  have he (z : E n) : volume (U z) = volume (cube n L) :=
    by simp [U,sub_eq_add_neg]
  have hcov : ball (0:E n) R ⊆ ⋃ z ∈ F, U z := by
    intro x hx
    rw [mem_ball, dist_zero_right] at hx
    obtain ⟨z,hz⟩ := cube_cover hL x
    refine Set.mem_iUnion₂.mpr ⟨cell n L z,hf.mem_toFinset.mpr ⟨⟨z,rfl⟩,?_⟩,hz⟩
    rw [mem_closedBall,dist_zero_right]
    have hu := cube_bound hz
    rw [abs_of_pos hL] at hu
    have ht := norm_sub_le x (x-cell n L z)
    rw [sub_sub_cancel] at ht
    linarith
  have hfin : volume (⋃ z ∈ F, U z) ≠ ⊤ := (measure_biUnion_lt_top (f:=U)
    F.finite_toSet (fun z _ => by rw [he]; exact (cube_compact n L).measure_lt_top)).ne
  have hu := (measureReal_mono hcov hfin).trans (measureReal_biUnion_finset_le F U)
  have hr (z : E n) : volume.real (U z) = L^n := by
    rw [Measure.real, he]; exact cube_volume n hL.le
  rw [volume_ball n _ hR.le] at hu
  refine ⟨F, ?_, by simpa [hr] using hu⟩
  intro z hz
  have hz' := hf.mem_toFinset.mp hz
  exact ⟨hz'.1, by simpa using hz'.2⟩

theorem tile_count [NeZero n] (hL : 0 < L) (hr : 0 < r)
    (hu : (S:Set (E n)) ⊆ cube n L) (hs : Sep r (S:Set (E n)))
    {R : ℝ} (hR : 0 < R) :
    let P := L+2*r
    let b := √n*P+√n*L+r
    S.card * (r^n*v n) / P^n * (R/(R+b))^n ≤ fraction (repeatSet S P) r (R+b) := by
  classical
  intro P b
  have hp : 0 < P := by unfold P; positivity
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨T,hT,hc⟩ := cells_cover (n:=n) hp hR
  let f := fun p : E n × E n => p.1+p.2
  let Q := (T ×ˢ S).image f
  have hi : Set.InjOn f (T ×ˢ S : Finset _) := by
    rintro ⟨x,y⟩ hx ⟨u,w⟩ hu' he
    obtain ⟨hx',hy⟩ := Finset.mem_product.mp hx
    obtain ⟨hu'',hw⟩ := Finset.mem_product.mp hu'
    obtain ⟨z,rfl⟩ := (hT x hx').1
    obtain ⟨v',rfl⟩ := (hT u hu'').1
    change cell n P z + y = cell n P v' + w at he
    by_cases h : z = v'
    · subst v'
      rw [add_left_cancel he]
    · have hd := cell_dist hL (hu hy) (hu hw) hr h
      change 2*r ≤ dist (cell n P z + y) (cell n P v' + w) at hd
      rw [he, dist_self] at hd
      linarith
  have hm : ∀ x ∈ Q, x ∈ repeatSet S P ∧ ‖x‖ ≤ R+b-r := by
    intro x hx
    obtain ⟨⟨z,y⟩,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hz,hy'⟩ := Finset.mem_product.mp hy
    obtain ⟨⟨w,hw⟩,hz'⟩ := hT z hz
    refine ⟨⟨w,y,hy',by simp [f,hw]⟩,?_⟩
    change ‖z+y‖ ≤ R+b-r
    have hh := cube_bound (hu hy')
    rw [abs_of_pos hL] at hh
    unfold b
    linarith [norm_add_le z y]
  have hq : Sep r (Q:Set (E n)) :=
    fun _ hx _ hy => repeat_sep hL hr hu hs (hm _ hx).1 (hm _ hy).1
  have hsub : occupied (Q:Set (E n)) r ⊆ occupied (repeatSet S P) r ∩ ball 0 (R+b) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp hx
    refine ⟨Set.mem_iUnion₂.mpr ⟨y,(hm y hy).1,hxy⟩,?_⟩
    rw [mem_ball,dist_zero_right]
    rw [mem_ball,dist_eq_norm] at hxy
    linarith [(hm y hy).2, norm_le_norm_sub_add x y]
  have hv := measureReal_mono (μ:=volume) hsub (measure_ne_top_of_subset Set.inter_subset_right measure_ball_lt_top.ne)
  have hcard : Q.card = T.card*S.card := by
    unfold Q; rw [Finset.card_image_of_injOn hi, Finset.card_product]
  rw [occupied_volume Q hr hq,hcard,Nat.cast_mul] at hv
  unfold fraction
  rw [volume_ball n _ (by positivity)]
  have hn := v_pos n
  rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ (S.card:ℝ)*(r^n*v n)*(R+b)^n),
    mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ P^n*(R+b)^n)]

theorem tile_density [NeZero n] (hL : 0 < L) (hr : 0 < r)
    (hu : (S:Set (E n)) ⊆ cube n L) (hs : Sep r (S:Set (E n))) :
    S.card * (r^n*v n) / (L+2*r)^n ≤ periodicDelta n := by
  let P := L+2*r
  let b := √n*P+√n*L+r
  let A := S.card * (r^n*v n) / P^n
  have hp : 0 < P := by unfold P; positivity
  have he : density (repeatSet S P) r ∈ densities n Periodic :=
    ⟨_,r,hr,repeat_sep hL hr hu hs,repeat_periodic S hp,rfl⟩
  apply le_trans _ (le_csSup (densities_bdd _) he)
  have hu' := (eventually_gt_atTop (0:ℝ)).mono fun _ h => fraction_bound (repeatSet S P) r h
  apply le_limsup_of_le (isBoundedUnder_of_eventually_le hu')
  intro c hc
  have hh := (tendsto_atTop_add_const_right _ b
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually hc
  have ht := ((tendsto_natCast_div_add_atTop b).pow n).const_mul A
  rw [one_pow, mul_one] at ht
  apply le_of_tendsto ht
  filter_upwards [hh,eventually_gt_atTop (0:ℕ)] with k hk hk'
  exact (tile_count hL hr hu hs (by positivity : (0:ℝ)<k)).trans hk

open Lean in
run_cmd do
  for result in [``repeat_periodic, ``cell_dist, ``repeat_sep, ``cells_cover, ``tile_count, ``tile_density] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
