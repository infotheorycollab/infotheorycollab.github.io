import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Average

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Metric MeasureTheory Filter Topology

variable {n : ℕ} {C : Set (E n)} {r : ℝ}

def fraction (C : Set (E n)) (r L : ℝ) :=
  volume.real (occupied C r ∩ ball 0 L) / volume.real (ball (0:E n) L)

def density (C : Set (E n)) (r : ℝ) := limsup (fraction C r) atTop

def densities (n : ℕ) (P : Set (E n) → Prop) :=
  {x | ∃ (C : Set (E n)) (r : ℝ), 0 < r ∧ Sep r C ∧ P C ∧ density C r = x}

def Delta (n : ℕ) := sSup (densities n (fun _ => True))
def D (n : ℕ) := (Delta n) ^ (n⁻¹:ℝ)

theorem fraction_pos (C : Set (E n)) (r L : ℝ) : 0 ≤ fraction C r L :=
  div_nonneg measureReal_nonneg measureReal_nonneg

variable [NeZero n]

theorem fraction_bound (C : Set (E n)) (r : ℝ) {L : ℝ} (hL : 0 < L) :
    fraction C r L ≤ 1 := by
  have hp : 0 < volume.real (ball (0:E n) L) := by
    rw [volume_ball n _ hL.le]
    exact mul_pos (pow_pos hL _) (v_pos _)
  exact (div_le_one hp).mpr (measureReal_mono Set.inter_subset_right measure_ball_lt_top.ne)

theorem density_interval (C : Set (E n)) (r : ℝ) :
    0 ≤ density C r ∧ density C r ≤ 1 := by
  have hl := Eventually.of_forall (f:=atTop) (fraction_pos C r)
  have hu := (eventually_gt_atTop (0:ℝ)).mono fun _ h => fraction_bound C r h
  exact ⟨le_limsup_of_le (isBoundedUnder_of_eventually_le hu)
    (fun _ h => by obtain ⟨_,h₁,h₂⟩ := (hl.and h).exists; exact h₁.trans h₂),
    limsup_le_of_le (isBoundedUnder_of_eventually_ge hl).isCoboundedUnder_le hu⟩

theorem densities_bdd (P : Set (E n) → Prop) : BddAbove (densities n P) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨C,r,_,_,_,rfl⟩
  exact (density_interval C r).2

theorem local_count (hr : 0 < r) (hs : Sep r C) {L : ℝ} (hl : 0 < L) :
    ∃ S : Finset (E n), Sep r (S : Set (E n)) ∧ (∀ x ∈ S, ‖x‖ ≤ L+r) ∧
      fraction C r L * L^n ≤ (S.card:ℝ) * r^n := by
  obtain ⟨_,hb⟩ := covered_bound (isCompact_closedBall (0:E n) (L+r)) hr
  have hp : Sep r (C ∩ closedBall 0 (L+r)) := fun _ hx _ hy => hs hx.1 hy.1
  have hf := (hb _ Set.inter_subset_right hp).1
  let S := hf.toFinset
  have he : (S:Set (E n)) = C ∩ closedBall 0 (L+r) := hf.coe_toFinset
  have hs' : Sep r (S : Set (E n)) := he.symm ▸ hp
  refine ⟨S,hs',?_,?_⟩
  · intro x hx
    have hx' := (hf.mem_toFinset.mp hx).2
    simpa using hx'
  · have hu : occupied C r ∩ ball 0 L ⊆ occupied (S:Set (E n)) r := by
      rintro y ⟨hy,hL⟩
      obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp hy
      apply Set.mem_iUnion₂.mpr
      refine ⟨x,hf.mem_toFinset.mpr ⟨hx,?_⟩,hxy⟩
      rw [mem_closedBall]
      rw [mem_ball] at hxy hL
      linarith [dist_triangle_left x 0 y]
    have hfin : volume (occupied (S:Set (E n)) r) ≠ ⊤ := by
      exact (measure_biUnion_lt_top (f:=fun x => ball x r) S.finite_toSet (fun _ _ => measure_ball_lt_top)).ne
    have hv := measureReal_mono hu hfin
    rw [occupied_volume S hr hs'] at hv
    unfold fraction
    rw [volume_ball n _ hl.le, div_mul_eq_mul_div, div_le_iff₀
      (mul_pos (pow_pos hl _) (v_pos n))]
    nlinarith only [mul_le_mul_of_nonneg_right hv (pow_pos hl n).le]


theorem density_upper (hr : 0 < r) (hs : Sep r C) {U : Set (E n)} {b K : ℝ}
    (hu : MeasurableSet U) (hf : volume U ≠ ⊤) (hv : 0 < volume.real U)
    (hb : 0 < b) (hU : ∀ z ∈ U, ‖z‖ ≤ b)
    (hK : ∀ S : Finset (E n), Sep r (S : Set (E n)) → ∀ x, countAt S U x ≤ K) :
    density C r ≤ K * v n * r^n / volume.real U := by
  let A := K * v n * r^n / volume.real U
  let g := fun L : ℝ => A * (1 + (r+b+1)/L)^n
  have hgt : Tendsto g atTop (𝓝 A) := by
    have hh : Tendsto (fun L : ℝ => (r+b+1)/L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [g] using (((hh.const_add 1).pow n).const_mul A)
  have he : ∀ᶠ L in atTop, fraction C r L ≤ g L := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    obtain ⟨S, hS, hL', hc⟩ := local_count hr hs hL
    have hw : ∀ y ∈ S, ∀ z ∈ U, y-z ∈ ball (0:E n) (L+r+b+1) := by
      intro y hy z hz
      rw [mem_ball, dist_zero_right]
      linarith [norm_sub_le y z, hL' y hy, hU z hz]
    have ha := averaging_upper S hu hf measurableSet_ball measure_ball_lt_top.ne hw (hK S hS)
    rw [volume_ball n _ (by positivity)] at ha
    unfold g A
    rw [show 1 + (r+b+1)/L = (L+r+b+1)/L by field_simp; ring, div_pow,
      div_mul_div_comm, le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hc hv.le,
      mul_le_mul_of_nonneg_right ha (pow_pos hr n).le]
  exact (limsup_le_limsup he (isBoundedUnder_of_eventually_ge
    (Eventually.of_forall (fraction_pos C r))).isCoboundedUnder_le
      hgt.isBoundedUnder_le).trans_eq hgt.limsup_eq

open Lean in
run_cmd do
  for result in [``fraction_pos, ``fraction_bound, ``density_interval, ``densities_bdd, ``local_count, ``density_upper] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
