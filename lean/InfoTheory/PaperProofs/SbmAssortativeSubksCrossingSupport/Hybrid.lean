import Mathlib.Tactic.LinearCombination
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.HybridKL

/-! Pairwise quantitative hybrid deficit and finite subadditivity for arbitrary
posterior probability laws with uniform barycenter. Only the new observation
in each Bayes update requires permutation symmetry. -/

open MeasureTheory Finset
noncomputable section
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

variable {q : ℕ} {μ ν : Measure (Posterior q)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {c : ℝ}

def chiInfo (μ : Measure (Posterior q)) := twiceChi μ / 2
def hybridInfo (c : ℝ) (μ : Measure (Posterior q)) := kInfo μ + c * chiInfo μ

theorem chiInfo_nonneg (hq : 2 ≤ q) (μ : Measure (Posterior q)) [IsProbabilityMeasure μ] :
    0 ≤ chiInfo μ := by
  have hi : 0 ≤ ∫ p, (q:ℝ) * sqNorm p - 1 ∂μ := by
    refine integral_nonneg fun p => ?_
    apply nonneg_of_mul_nonneg_right _ (show 0 < (q:ℝ) by positivity)
    rw [← centered_sq_sum]
    exact sum_nonneg fun i _ => sq_nonneg _
  rw [integral_sub (hybrid_int (continuous_const.fun_mul continuous_sqNorm)) (integrable_const _),
    integral_const_mul, integral_const] at hi
  simp only [probReal_univ, one_smul] at hi
  exact div_nonneg hi (by norm_num)

theorem hybrid_deficit (hq : 2 ≤ q) (hm : UniformMean μ) (hn : UniformMean ν)
    (hs : ColorSymmetric ν) (hc : 0 ≤ c) :
    4 * (alphaKL q / (q-1) - c/2) * chiInfo μ * chiInfo ν ≤
      hybridInfo c μ + hybridInfo c ν - hybridInfo c (jointLaw μ ν) := by
  have h := hybrid_kl_slack hq hm hn hs
  have he := mul_le_mul_of_nonneg_left (channel_submult (μ := μ) hs) hc
  unfold hybridInfo chiInfo twiceChi
  unfold twiceChi at h
  linear_combination h + he/2

theorem hybrid_coefficient_pos (hc : c < cSym q) :
    0 < 4 * (alphaKL q / (q-1) - c/2) := by
  rw [cSym, mul_div_assoc] at hc
  linarith

theorem hybrid_pair (hq : 2 ≤ q) (hm : UniformMean μ) (hn : UniformMean ν)
    (hs : ColorSymmetric ν) (hc : 0 ≤ c) (hcap : c ≤ cSym q) :
    hybridInfo c (jointLaw μ ν) ≤ hybridInfo c μ + hybridInfo c ν := by
  rw [cSym, mul_div_assoc] at hcap
  exact sub_nonneg.mp ((mul_nonneg (mul_nonneg (show
    0 ≤ 4 * (alphaKL q / (q-1) - c/2) by linarith) (chiInfo_nonneg hq μ))
    (chiInfo_nonneg hq ν)).trans (hybrid_deficit hq hm hn hs hc))

theorem hybrid_subadd (hq : 2 ≤ q) (hm : UniformMean μ)
    (hc : 0 ≤ c) (hcap : c ≤ cSym q) (L : List (Measure (Posterior q)))
    (hL : ∀ ν ∈ L, IsProbabilityMeasure ν ∧ UniformMean ν ∧ ColorSymmetric ν) :
    hybridInfo c (L.foldl jointLaw μ) ≤ hybridInfo c μ + (L.map (hybridInfo c)).sum := by
  induction L generalizing μ with
  | nil => simp
  | cons ν L ih =>
    obtain ⟨hν, hn, hs⟩ := hL ν (by simp)
    haveI := isProbabilityMeasure_jointLaw (by omega) hm hn
    have hi := ih (uniformMean_jointLaw (by omega) hm hn)
      (fun r hr => hL r (List.mem_cons_of_mem _ hr))
    rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
    exact hi.trans (add_le_add_left (hybrid_pair hq hm hn hs hc hcap) _)


run_cmd do
  for result in #[``chiInfo_nonneg, ``hybrid_deficit, ``hybrid_coefficient_pos, ``hybrid_pair, ``hybrid_subadd] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
