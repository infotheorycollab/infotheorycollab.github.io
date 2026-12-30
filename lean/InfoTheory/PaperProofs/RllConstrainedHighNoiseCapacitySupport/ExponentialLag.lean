import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CountParity
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SharpControl
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.GeometricApprox

/-! Uniform convergence on compact lag intervals for near-optimal
short-memory inputs. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
open scoped Topology
noncomputable section

lemma pair_exponent_error {s q a B x : ℝ} (hs : 0 < s) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hu : x ≤ B) :
    let n := ⌊s*x⌋₊/2
    (n:ℝ) ≤ s*B ∧ |(n:ℝ)*(2*q)-2*a*x| ≤ 2*q+B*|s*q-2*a| := by
  intro n
  have hn : 2*(n:ℝ) ≤ ⌊s*x⌋₊ := by unfold n; exact_mod_cast (Nat.mul_div_le _ _)
  have ht : (⌊s*x⌋₊:ℝ) ≤ 2*(n:ℝ)+1 := by
    unfold n
    exact_mod_cast (show ⌊s*x⌋₊ ≤ 2*(⌊s*x⌋₊/2)+1 by omega)
  have h1 := hn.trans (Nat.floor_le (mul_nonneg hs.le hx))
  have h2 : s*x ≤ 2*(n:ℝ)+2 := by linarith only [ht,Nat.lt_floor_add_one (s*x)]
  refine ⟨by linarith only [h1,mul_le_mul_of_nonneg_left hu hs.le,Nat.cast_nonneg (α := ℝ) n],?_⟩
  have he : |(n:ℝ)*(2*q)-x*(s*q)| ≤ 2*q := by
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right h1 hq,mul_le_mul_of_nonneg_right h2 hq,hq]
  have hh : |x*(s*q)-2*a*x| ≤ B*|s*q-2*a| := by
    rw [show x*(s*q)-2*a*x=x*(s*q-2*a) by ring,abs_mul,abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  exact (abs_sub_le _ _ _).trans (add_le_add he hh)

lemma exponential_lag_estimate {μ : ProbabilityMeasure Paths} (hμ : ShiftStationary μ)
    (hl : LegalPaths μ) {s q a B x e : ℝ} (h : PairControl μ q e)
    (hs : 0 < s) (ha : 0 < a) (hq : 2*q ≤ 1) (hx : 0 ≤ x) (hu : x ≤ B) :
    |(fromPaths μ hμ).r ⌊s*x⌋₊ - Real.exp (-(2*a*x))| ≤
      2*(4*B*(s*e)+(fromPaths μ hμ).bias)+4*B*(s*q)*q+(2*q+B*|s*q-2*a|) := by
  let n := ⌊s*x⌋₊/2
  obtain ⟨hn,hh⟩ := pair_exponent_error (a := a) hs h.prob.1 hx hu
  have he : 0 ≤ e := measureReal_nonneg.trans (h.both 0)
  have hq0 : 0 ≤ 2*q := mul_nonneg (by norm_num) h.prob.1
  have hf := count_corr_bound hμ hl h ⌊s*x⌋₊
  have hg := geometric_exp hq0 hq n
  rw [neg_mul] at hg
  have hv := (exp_negative_lipschitz (mul_nonneg (Nat.cast_nonneg n) hq0)
    (show 0 ≤ 2*a*x by positivity)).trans hh
  have hw := ((abs_sub_le _ _ _).trans (add_le_add hf hg))
  apply ((abs_sub_le _ _ _).trans (add_le_add hw hv)).trans
  apply add_le_add _ le_rfl
  unfold n
  linarith only [mul_le_mul_of_nonneg_right hn he,mul_le_mul_of_nonneg_right hn (sq_nonneg q)]

variable {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure Paths}
    {hs : ∀ i, ShiftStationary (μ i)} {s q e : ι → ℝ} {a : ℝ}

theorem RarePairs.profile (h : RarePairs l μ hs s q e a) (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ Set.Icc (0:ℝ) B,
      |(fromPaths (μ i) (hs i)).r ⌊s i*x⌋₊ - Real.exp (-(2*a*x))| < ε := by
  have ht := ((((h.slack.const_mul (4*B)).add h.bias).const_mul 2).add
    ((h.rate.const_mul (4*B)).mul h.small)).add
    ((h.small.const_mul 2).add ((h.rate.sub_const (2*a)).abs.const_mul B))
  simp only [zero_mul,mul_zero,sub_self,abs_zero,add_zero] at ht
  filter_upwards [h.valid,h.scale.eventually (eventually_gt_atTop 0),
    (h.small.const_mul 2).eventually (gt_mem_nhds (show (2:ℝ)*0 < 1 by norm_num)),
    ht.eventually (gt_mem_nhds he)] with i hi hs' hq hv
  intro x hx
  exact lt_of_le_of_lt
    (exponential_lag_estimate (hs i) hi.1 hi.2 hs' h.positive (le_of_lt hq) hx.1 hx.2) hv

end
run_cmd do
  for result in #[``pair_exponent_error, ``exponential_lag_estimate, ``RarePairs.profile] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
