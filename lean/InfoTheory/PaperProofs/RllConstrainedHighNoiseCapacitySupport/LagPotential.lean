import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DeficitSlope

/-! Discrete geometric-to-integral comparison, including the perturbation
term ε times the lag profile. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Set
noncomputable section

def lagPotential (q ε : ℝ) (k : ℕ) :=
  ((∫ x in (0:ℝ)..(1-q)^k, deficit x/x) + ε*(1-q)^k)/q

lemma lagPotential_nonneg {q ε : ℝ} (hq : 0 < q) (hu : q < 1) (he : 0 < ε) (k : ℕ) :
    0 ≤ lagPotential q ε k := by
  have hx := sub_pos.mpr hu
  apply div_nonneg _ hq.le
  refine add_nonneg ?_ (by positivity)
  exact intervalIntegral.integral_nonneg (by positivity)
    fun x hx => div_nonneg (profile_bec.nonneg _) hx.1

lemma lagPotential_step {q ε : ℝ} (hq : 0 < q) (hu : q < 1) (he : 0 < ε) (k : ℕ) :
    deficit ((1-q)^(k+1)) + ε*(1-q)^(k+1) ≤
      lagPotential q ε k - lagPotential q ε (k+1) := by
  let x := (1-q)^k
  let y := (1-q)^(k+1)
  have ha := sub_pos.mpr hu
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hu' : x ≤ 1 := pow_le_one₀ ha.le (by linarith)
  have heq : y = x*(1-q) := pow_succ _ k
  have hxy : y ≤ x := by nlinarith
  have hi {a b : ℝ} (h1 : 0 ≤ a) (h2 : a ≤ b) (h3 : b ≤ 1) :
      IntervalIntegrable (fun z => deficit z/z) volume a b := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le h2]
    exact deficit_slope_mono.mono (Icc_subset_Icc h1 h3)
  have h : (x-y)*(deficit y/y) ≤ ∫ z in y..x, deficit z/z := by
    rw [← smul_eq_mul,← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on hxy intervalIntegrable_const (hi hy.le hxy hu')
    exact fun z hz => deficit_slope_mono ⟨hy.le,hxy.trans hu'⟩
      ⟨hy.le.trans hz.1,hz.2.trans hu'⟩ hz.1
  have h1 : q*deficit y ≤ (x-y)*(deficit y/y) := by
    rw [← mul_div_assoc,le_div_iff₀ hy]
    have h0 : q*y ≤ x-y := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h0 (profile_bec.nonneg y)]
  unfold lagPotential
  rw [← sub_div,le_div_iff₀ hq]
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hi le_rfl hy.le (hxy.trans hu')) (hi hy.le hxy hu')
  change (deficit y + ε*y)*q ≤
    ((∫ z in (0:ℝ)..x, deficit z/z)+ε*x)-((∫ z in (0:ℝ)..y, deficit z/z)+ε*y)
  linarith only [h1,h,h2,mul_le_mul_of_nonneg_left
    (show q*y ≤ x-y by nlinarith) he.le]

end
run_cmd do
  for result in #[``lagPotential_nonneg, ``lagPotential_step] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
