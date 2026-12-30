import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Fubini

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Metric MeasureTheory Real

def cube (n : ℕ) (L : ℝ) := {x : E n | ∀ i, 0 ≤ x i ∧ x i ≤ L}
def cell (n : ℕ) (L : ℝ) (z : Fin n → ℤ) : E n := WithLp.toLp 2 fun i => (z i:ℝ)*L

variable {n : ℕ} {L : ℝ}

theorem cube_compact (n : ℕ) (L : ℝ) : IsCompact (cube n L) := by
  have he : cube n L = (@WithLp.toLp 2 (Fin n → ℝ)) ''
      Set.Icc (fun _ => 0) (fun _ => L) := by
    ext x
    constructor
    · intro hx
      exact ⟨x.ofLp, ⟨fun i => (hx i).1,fun i => (hx i).2⟩,rfl⟩
    · rintro ⟨y,hy,rfl⟩ i
      exact ⟨hy.1 i,hy.2 i⟩
  rw [he]
  exact isCompact_Icc.image (PiLp.continuous_toLp _ _)

theorem cube_volume (n : ℕ) (hL : 0 ≤ L) : volume.real (cube n L) = L^n := by
  rw [Measure.real, ← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    (cube_compact n L).measurableSet.nullMeasurableSet]
  have he : (@WithLp.toLp 2 (Fin n → ℝ)) ⁻¹' cube n L =
      Set.Icc (fun _ => 0) (fun _ => L) := by
    ext x
    exact ⟨fun hx => ⟨fun i => (hx i).1,fun i => (hx i).2⟩,fun h i => ⟨h.1 i,h.2 i⟩⟩
  rw [he, Real.volume_Icc_pi_toReal (fun _ => hL)]
  simp

theorem cube_bound {x : E n} (hx : x ∈ cube n L) : ‖x‖ ≤ √n*|L| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, sq_sqrt (by positivity),
    sq_abs, EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin n, L^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.norm_eq_abs,sq_abs]
      exact pow_le_pow_left₀ (hx i).1 (hx i).2 _
    _ = _ := by simp

theorem cube_cover (hL : 0 < L) (x : E n) :
    ∃ z, x - cell n L z ∈ cube n L := by
  refine ⟨fun i => ⌊x i/L⌋, fun i => ?_⟩
  change 0 ≤ x i - (⌊x i/L⌋:ℝ)*L ∧ x i - (⌊x i/L⌋:ℝ)*L ≤ L
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ hL).mp (Int.floor_le _))
  · linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x i/L))]

theorem cell_gap (hL : 0 < L) {z w : Fin n → ℤ} (hne : z ≠ w) :
    ∃ i, L ≤ |cell n L z i - cell n L w i| := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  refine ⟨i, ?_⟩
  change L ≤ |(z i:ℝ)*L - (w i:ℝ)*L|
  rw [← sub_mul, abs_mul, abs_of_pos hL]
  have h : (1:ℝ) ≤ |(z i:ℝ) - (w i:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |z i - w i| by have := abs_pos.mpr (sub_ne_zero.mpr hi); omega)
  nlinarith

open Lean in
run_cmd do
  for result in [``cube_compact, ``cube_volume, ``cube_bound, ``cube_cover, ``cell_gap] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
