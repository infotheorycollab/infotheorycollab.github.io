import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Geometry
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Round

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real MeasureTheory Filter Topology

def lune (m : ℕ) (a R : ℝ) := volume.real (luneSet m a R) / v (m+1)

theorem lune_subset (m : ℕ) (a R : ℝ) : luneSet m a R ⊆ round m 0 1 := by
  intro p hp
  simp only [round, Set.mem_ofPred_eq, sub_zero, one_pow]
  exact hp.1

theorem lune_le (m : ℕ) (a R : ℝ) : lune m a R ≤ 1 := by
  have h := measureReal_mono (lune_subset m a R) (round_finite m 0 one_pos)
  rw [round_volume m 0 zero_le_one, one_pow, one_mul] at h
  exact (div_le_one (v_pos _)).2 h

theorem lune_anti (m : ℕ) (a : ℝ) {R S : ℝ} (hr : 0 ≤ R) (hs : R ≤ S) :
    lune m a S ≤ lune m a R := by
  apply div_le_div_of_nonneg_right _ (v_pos _).le
  apply measureReal_mono _ (measure_ne_top_of_subset (lune_subset m a R)
    (round_finite m 0 one_pos))
  exact fun _ hp => ⟨hp.1, (pow_le_pow_left₀ hr hs 2).trans_lt hp.2⟩

theorem negative_window {a R : ℝ} (ha : 0 < a) (hr : R^2 < 1+4*a^2) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ m, 1-r^(m+1) ≤ lune m a R := by
  obtain ⟨h, hp, hh⟩ := exists_between (lt_min one_pos (lt_min
    (by positivity : 0 < 1/(2*a)) (by exact div_pos (sub_pos.mpr hr) (by positivity : 0 < 4*a))))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hh
  obtain ⟨h3,h4⟩ := lt_min_iff.mp h2
  rw [lt_div_iff₀ (by positivity)] at h3 h4
  let r := √(1-h^2)
  have he : r^2 = 1-h^2 := sq_sqrt (by nlinarith)
  have hr' : 0 < r := sqrt_pos_of_pos (by nlinarith)
  refine ⟨r, hr', by nlinarith, fun m => ?_⟩
  have hu : round m 0 1 ⊆ luneSet m a R ∪ round m (-h) r := by
    intro p hq
    simp only [round, Set.mem_ofPred_eq, sub_zero, one_pow] at hq
    by_cases hx : R^2 < (1+2*a*p.1)^2 + (2*a)^2*‖p.2‖^2
    · exact Or.inl ⟨hq,hx⟩
    right
    change (p.1 - -h)^2 + ‖p.2‖^2 < r^2
    rw [he]
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*a)
    have hw : 0 < 2*a-4*a^2*h := by nlinarith [mul_lt_mul_of_pos_left h3 ha]
    have hle := le_of_not_gt hx
    linear_combination h * hle + (2*a-4*a^2*h) * hq + h * h4
  have hl := measureReal_mono hu (measure_union_lt_top
    (lt_of_le_of_lt (measure_mono (lune_subset m a R)) (round_finite m 0 one_pos).lt_top)
    (round_finite m (-h) hr').lt_top).ne
  have hb := hl.trans (measureReal_union_le _ _)
  rw [round_volume m 0 zero_le_one, round_volume m (-h) hr'.le, one_pow, one_mul] at hb
  rw [Nat.succ_eq_add_one] at hb
  exact (le_div_iff₀ (v_pos _)).2 (by linarith)

theorem negative_limit {a R : ℝ} (ha : 0 < a) (hr : R^2 < 1+4*a^2) :
    Tendsto (fun m => lune m a R) atTop (𝓝 1) := by
  obtain ⟨r, hp, hh, he⟩ := negative_window ha hr
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hh).comp
    (tendsto_add_atTop_nat 1)
  have hl := (tendsto_const_nhds (x:=(1:ℝ))).sub h
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds he (fun m => lune_le m a R)

open Lean in
run_cmd do
  for result in [``lune_subset, ``lune_le, ``lune_anti, ``negative_window, ``negative_limit] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
