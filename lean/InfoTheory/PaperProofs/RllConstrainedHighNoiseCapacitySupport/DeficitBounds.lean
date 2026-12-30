import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DeficitSeries
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.StableProfile

/-! Global quartic bound, binary deficit curvature and the two profile
inequalities. The twice-differentiable domain is the open interval. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Set
noncomputable section

lemma deficit_tail_sum {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ => deficitTerm (n+1) x) (deficit x-x^2/2) := by
  have he := (hasSum_nat_add_iff' 1).mpr (deficit_series hx)
  simpa [deficitTerm] using he

theorem deficit_global {x : ℝ} (hx : |x| ≤ 1) :
    x^2/2 ≤ deficit x ∧ deficit x ≤ x^2/2+(Real.log 2-1/2)*x^4 ∧
    x^2/2+(Real.log 2-1/2)*x^4 ≤ x^2*Real.log 2 := by
  have hl := stable_bec.separation (b := 0) le_rfl hx (Or.inr rfl)
  rw [profile_bec.zero,zero_add,sub_zero] at hl
  have hu : deficit 1 = Real.log 2 := by simp [deficit]
  have he := (deficit_tail_sum (x := 1) (by norm_num)).mul_right (x^4)
  rw [hu,one_pow] at he
  refine ⟨hl,?_,?_⟩
  · rw [← sub_le_iff_le_add']
    refine hasSum_le (fun n => ?_) (deficit_tail_sum hx) he
    rw [deficitTerm,deficitTerm,one_pow,div_mul_eq_mul_div,one_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (le_abs_self _).trans
    have h4 : |x|^4 = x^4 := by rw [show 4 = 2*2 by decide,pow_mul,pow_mul,sq_abs]
    rw [abs_pow,← h4]
    exact pow_le_pow_of_le_one (abs_nonneg _) hx (by omega)
  have hh : x^4 ≤ x^2 := by
    rw [show 4 = 2*2 by decide,pow_mul]
    exact pow_le_of_le_one (sq_nonneg _) (by nlinarith [sq_abs x,abs_nonneg x]) (by decide)
  linarith only [mul_le_mul_of_nonneg_left hh
    (show 0 ≤ Real.log 2-1/2 by linarith [Real.log_two_gt_d9])]

theorem deficit_convex : ConvexOn ℝ (Icc (-1:ℝ) 1) deficit := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have hf := Real.strictConcave_binEntropy.concaveOn.2
    (show (1-x)/2 ∈ Icc (0:ℝ) 1 by constructor <;> linarith [hx.1,hx.2])
    (show (1-y)/2 ∈ Icc (0:ℝ) 1 by constructor <;> linarith [hy.1,hy.2]) ha hb hab
  simp only [smul_eq_mul,deficit] at hf ⊢
  rw [show (1-(a*x+b*y))/2 = a*((1-x)/2)+b*((1-y)/2) by linarith only [hab]]
  linarith only [hf,congrArg (fun z => z*Real.log 2) hab]

theorem deficit_strict : StrictMonoOn deficit (Icc 0 1) := by
  intro x hx y hy h
  exact sub_lt_sub_left (Real.binEntropy_strictMonoOn
    (show (1-y)/2 ∈ Icc (0:ℝ) 2⁻¹ by constructor <;> linarith [hy.1,hy.2])
    (show (1-x)/2 ∈ Icc (0:ℝ) 2⁻¹ by constructor <;> linarith [hx.1,hx.2])
    (by linarith)) _

lemma deficit_deriv_open {x : ℝ} (hx : |x| < 1) :
    HasDerivAt deficit (1/2*(Real.log (1+x)-Real.log (1-x))) x := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  have h := ((hasDerivAt_id' x).const_sub (1:ℝ)).div_const 2
  have hb := Real.hasDerivAt_binEntropy (p := (1-x)/2) (by linarith) (by linarith)
  convert (hb.comp x h).const_sub (Real.log 2) using 1
  · rfl
  rw [show 1-(1-x)/2 = (1+x)/2 by ring,
    Real.log_div (by linarith : 1+x ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
    Real.log_div (by linarith : 1-x ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  ring

theorem deficit_second {x : ℝ} (hx : |x| < 1) :
    deriv (deriv deficit) x = 1/(1-x^2) ∧ 1 ≤ 1/(1-x^2) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  have ha : 0 < 1+x := by linarith
  have hb : 0 < 1-x := by linarith
  have hc : 0 < 1-x^2 := by nlinarith
  refine ⟨?_,(le_div_iff₀ hc).mpr (by nlinarith [sq_nonneg x])⟩
  have he := ((((hasDerivAt_id' x).const_add (1:ℝ)).log ha.ne').sub
    (((hasDerivAt_id' x).const_sub (1:ℝ)).log hb.ne')).const_mul (1/2:ℝ)
  have hh := he.congr_of_eventuallyEq (f₁ := deriv deficit) (by
    filter_upwards [Ioo_mem_nhds hl hu] with y hy
    exact (deficit_deriv_open (abs_lt.mpr hy)).deriv)
  rw [hh.deriv]
  field_simp
  ring

end
run_cmd do
  for result in #[``deficit_tail_sum, ``deficit_global, ``deficit_convex, ``deficit_strict,
      ``deficit_deriv_open, ``deficit_second] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
