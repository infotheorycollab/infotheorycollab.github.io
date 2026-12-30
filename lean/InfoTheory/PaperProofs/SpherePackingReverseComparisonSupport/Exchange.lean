import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Periodization

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Metric MeasureTheory Filter Topology

variable {n : ℕ} {r L : ℝ} {S P : Finset (E n)}

theorem exchange (hr : 0 < r) (hP : (P : Set (E n)) ⊆ cube n L)
    (hp : Sep r (P : Set (E n))) (hmax : P.card = maxCount (cube n L) r)
    (hs : Sep r (S : Set (E n))) {x : E n}
    (hx : ∀ y ∈ S, x+y ∈ cube n L) :
    (S.card : ℝ) ≤ countAt P (occupied (S : Set (E n)) (2*r)) x := by
  classical
  let U := occupied (S : Set (E n)) (2*r)
  let A := hits P U x
  let R := P \ A
  let T := S.image (x+·)
  have hc (y : E n) (hy : y ∈ R) (z : E n) (hz : z ∈ T) : 2*r ≤ dist y z := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hy
    by_contra! h
    apply h₂
    apply Finset.mem_filter.mpr
    refine ⟨h₁, Set.mem_iUnion₂.mpr ⟨w,hw,?_⟩⟩
    rw [mem_ball, dist_eq_norm, sub_sub]
    rwa [dist_eq_norm] at h
  have hd : Disjoint R T := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    have hh := hc y hy y hz
    rw [dist_self] at hh
    linarith
  have hi : (↑(R ∪ T) : Set (E n)) ⊆ cube n L := by
    intro y hy
    rcases Finset.mem_union.mp hy with h|h
    · exact hP (Finset.mem_sdiff.mp h).1
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact hx z hz
  have hu : Sep r (↑R ∪ ↑T : Set (E n)) := by
    intro y hy z hz hne
    rcases hy with hy|hy <;> rcases hz with hz|hz
    · exact hp (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hz).1 hne
    · exact hc y hy z hz
    · rw [dist_comm]
      exact hc z hz y hy
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      rw [dist_add_left]
      exact hs hu hw (by intro h; subst w; exact hne rfl)
  have hu' : Sep r (↑(R ∪ T) : Set (E n)) := by simpa using hu
  have hm := count_le (cube_compact n L) hr hi hu'
  have ht : T.card = S.card := Finset.card_image_of_injective S (add_right_injective x)
  have ha : R.card+A.card=P.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  rw [← hmax, Finset.card_union_of_disjoint hd, ht] at hm
  change (S.card:ℝ) ≤ (A.card:ℝ)
  exact_mod_cast (show S.card ≤ A.card by omega)

theorem finite_eviction [NeZero n] (hr : 0 < r) (hL : 0 < L)
    (hs : Sep r (S : Set (E n))) (hb : ∀ y ∈ S, ‖y‖ ≤ 1) :
    let U := occupied (S:Set (E n)) (2*r)
    S.card*(r^n*v n)*(L/(L+(2+2*r)))^n ≤ periodicDelta n * volume.real U := by
  intro U
  let u : E n := WithLp.toLp 2 fun _ => 1
  let W := (fun x => x-u) ⁻¹' cube n L
  have hw : MeasurableSet W := (cube_compact _ _).measurableSet.preimage
    (measurable_id.sub measurable_const)
  have he : volume W = volume (cube n L) := by simp [W,sub_eq_add_neg]
  have hf : volume W ≠ ⊤ := by rw [he]; exact (cube_compact n L).measure_lt_top.ne
  have hv : volume.real W = L^n := by rw [Measure.real, he]; exact cube_volume n hL.le
  have hU : MeasurableSet U := (isOpen_biUnion fun _ _ => isOpen_ball).measurableSet
  have hfin : volume U ≠ ⊤ := (measure_biUnion_lt_top (f:=fun x => ball x (2*r))
    S.finite_toSet (fun _ _ => measure_ball_lt_top)).ne
  obtain ⟨P,hP,hp,hm⟩ := count_max (cube_compact n (L+2)) hr
  have hx (x : E n) (h : x ∈ W) (y : E n) (hy : y ∈ S) : x+y ∈ cube n (L+2) := by
    intro i
    have hi : 0 ≤ x i - 1 ∧ x i - 1 ≤ L := h i
    have h₁ := (PiLp.norm_apply_le y i).trans (hb y hy)
    rw [Real.norm_eq_abs, abs_le] at h₁
    change 0 ≤ x i + y i ∧ x i + y i ≤ L+2
    constructor <;> linarith
  have ha := averaging_lower P hU hfin hw hf
    (fun x h => exchange hr hP hp hm hs (hx x h))
  rw [hv] at ha
  have ht := tile_density (by positivity : 0 < L+2) hr hP hp
  rw [add_assoc L 2 (2*r), div_le_iff₀ (by positivity)] at ht
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hn := v_pos n
  nlinarith only [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ r^n*v n),
    mul_le_mul_of_nonneg_right ht (show 0 ≤ volume.real U from measureReal_nonneg)]

theorem eviction [NeZero n] (hr : 0 < r)
    (hs : Sep r (S : Set (E n))) (hb : ∀ y ∈ S, ‖y‖ ≤ 1) :
    S.card*(r^n*v n) ≤ Delta n * volume.real (occupied (S:Set (E n)) (2*r)) := by
  rw [← periodic_eq]
  have ht := ((tendsto_natCast_div_add_atTop (2+2*r)).pow n).const_mul
    ((S.card:ℝ)*(r^n*v n))
  rw [one_pow, mul_one] at ht
  apply le_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  exact finite_eviction hr (by positivity : (0:ℝ)<k) hs hb

theorem minkowski_density [NeZero n] : (1:ℝ)/2 ≤ D n := by
  let S : Finset (E n) := {0}
  have he := eviction (r:=1) (S:=S) one_pos (by simp [S,Sep]) (by simp [S])
  have ht : occupied (S:Set (E n)) (2*1) = ball 0 2 := by simp [occupied,S]
  rw [ht, volume_ball n _ (by norm_num)] at he
  simp only [S,Finset.card_singleton,Nat.cast_one, one_pow, one_mul] at he
  have hn := v_pos n
  have hp : (1/2:ℝ)^n ≤ Delta n := by
    rw [div_pow,one_pow,div_le_iff₀ (by positivity)]
    exact le_of_mul_le_mul_right (by linarith) hn
  have hh := Real.rpow_le_rpow (by positivity) hp (by positivity : 0 ≤ (n⁻¹:ℝ))
  rw [Real.pow_rpow_inv_natCast (by norm_num) (NeZero.ne n)] at hh
  exact hh

open Lean in
run_cmd do
  for result in [``exchange, ``finite_eviction, ``eviction, ``minkowski_density] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
