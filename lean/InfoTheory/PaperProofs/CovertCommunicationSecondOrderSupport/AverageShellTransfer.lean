import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageExactShell
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.BinaryApproximation

/-! A common-null KL continuity estimate for two different padding fractions.
Only second moments of the unpadded densities are needed. -/
open InfoTheory InfoTheory.Bridge Finset Real Filter
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder
noncomputable section

variable {Ω : Type*} [Fintype Ω] {μ ν : ℝ}

theorem paddedLaw_ratio (N F : ProbDist Ω) (hN : ∀ z, 0 < N.pmf z)
    (hm : μ ∈ Set.Icc (0:ℝ) 1) (z : Ω) :
    (paddedLaw N F hm).pmf z / N.pmf z = 1-μ+μ*(F.pmf z / N.pmf z) := by
  change ((1-μ)*N.pmf z + μ*F.pmf z)/N.pmf z = _
  rw [add_div, mul_div_cancel_right₀ _ (hN z).ne', mul_div_assoc]

theorem paddedLaw_second (N : ProbDist Ω) (f : Ω → ℝ) {B : ℝ}
    (hf : nullNorm N f ≤ B) :
    (∑ z, N.pmf z * (f z)^2) ≤ B^2 := by
  have h : nullNorm N f ^ 2 ≤ B^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hf 2
  rw [nullNorm, Real.sq_sqrt (sum_nonneg fun z _ =>
    mul_nonneg (N.nonneg z) (sq_nonneg (f z)))] at h
  exact h

theorem paddedLaw_nullNorm (N F : ProbDist Ω) (hN : ∀ z, 0 < N.pmf z)
    (hm : μ ∈ Set.Icc (0:ℝ) 1) {B : ℝ}
    (hf : nullNorm N (fun z => F.pmf z / N.pmf z) ≤ B) :
    nullNorm N (fun z => (paddedLaw N F hm).pmf z / N.pmf z) ≤ √(1+B^2) := by
  let f (z : Ω) := F.pmf z / N.pmf z
  have hi (z : Ω) : (1-μ+μ*f z)^2 ≤ 1+(f z)^2 := by
    have hx := mul_nonneg (mul_nonneg hm.1 (sub_nonneg.mpr hm.2)) (sq_nonneg (1-f z))
    nlinarith only [hx, hm.1, mul_nonneg (sub_nonneg.mpr hm.2) (sq_nonneg (f z))]
  unfold nullNorm
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ z, N.pmf z * (1+(f z)^2) := by
      apply sum_le_sum
      intro z _
      simp only [paddedLaw_ratio N F hN hm]
      exact mul_le_mul_of_nonneg_left (hi z) (N.nonneg z)
    _ = 1+∑ z, N.pmf z * (f z)^2 := by simp only [mul_add, mul_one, sum_add_distrib, N.sum_one]
    _ ≤ _ := add_le_add_right (paddedLaw_second N f hf) _

theorem paddedLaw_l2 (F G N : ProbDist Ω) (hN : ∀ z, 0 < N.pmf z)
    (hv : ν ∈ Set.Icc (0:ℝ) 1) (hm : μ ∈ Set.Icc (0:ℝ) 1) {B E : ℝ}
    (hg : nullNorm N (fun z => G.pmf z/N.pmf z) ≤ B)
    (he : nullNorm N (fun z => F.pmf z/N.pmf z - G.pmf z/N.pmf z) ≤ E) :
    nullNorm N (fun z => (paddedLaw N F hv).pmf z/N.pmf z -
      (paddedLaw N G hm).pmf z/N.pmf z) ≤ √(2*E^2+2*(ν-μ)^2*(1+B^2)) := by
  let f (z : Ω) := F.pmf z / N.pmf z
  let g (z : Ω) := G.pmf z / N.pmf z
  have hi (z : Ω) :
      (1-ν+ν*f z - (1-μ+μ*g z))^2 ≤ 2*(f z-g z)^2+2*(ν-μ)^2*(1+(g z)^2) := by
    have h1 := mul_le_of_le_one_left (sq_nonneg (f z-g z)) (pow_le_one₀ hv.1 hv.2 (n := 2))
    have hz : 0 ≤ g z := div_nonneg (G.nonneg z) (hN z).le
    have h2 := mul_nonneg (sq_nonneg (ν-μ)) hz
    nlinarith only [h1, h2, sq_nonneg (ν*(f z-g z)-(ν-μ)*(g z-1))]
  unfold nullNorm
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ z, N.pmf z * (2*(f z-g z)^2+2*(ν-μ)^2*(1+(g z)^2)) := by
      apply sum_le_sum
      intro z _
      simp only [paddedLaw_ratio N F hN hv, paddedLaw_ratio N G hN hm]
      exact mul_le_mul_of_nonneg_left (hi z) (N.nonneg z)
    _ = 2*(∑ z, N.pmf z * (f z-g z)^2) + 2*(ν-μ)^2*(1+∑ z, N.pmf z*(g z)^2) := by
      have ht (z : Ω) : N.pmf z * (2*(f z-g z)^2+2*(ν-μ)^2*(1+(g z)^2)) =
          2*(N.pmf z*(f z-g z)^2)+2*(ν-μ)^2*(N.pmf z+N.pmf z*(g z)^2) := by ring
      simp only [ht, sum_add_distrib, ← mul_sum, N.sum_one]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
      (paddedLaw_second N (fun z => f z-g z) he) (by norm_num))
      (mul_le_mul_of_nonneg_left (add_le_add_right (paddedLaw_second N g hg) _) (by positivity))

def paddedModulus (B E d : ℝ) : ℝ :=
  let u := √(2*E^2+2*d^2*(1+B^2))
  4 / exp 1 * u ^ (3/4 : ℝ) + u * (√(1+B^2)+√(1+B^2)) / 2

theorem paddedLaw_dist (F G N : ProbDist Ω) (hN : ∀ z, 0 < N.pmf z)
    (hv : ν ∈ Set.Icc (0:ℝ) 1) (hm : μ ∈ Set.Icc (0:ℝ) 1) {B E : ℝ}
    (hB : nullNorm N (fun z => F.pmf z/N.pmf z) + nullNorm N (fun z => G.pmf z/N.pmf z) ≤ B)
    (hE : nullNorm N (fun z => F.pmf z/N.pmf z - G.pmf z/N.pmf z) ≤ E) :
    |klNats (paddedLaw N F hv) N - klNats (paddedLaw N G hm) N| ≤ paddedModulus B E (ν-μ) := by
  have hf : nullNorm N (fun z => F.pmf z/N.pmf z) ≤ B :=
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hB
  have hg : nullNorm N (fun z => G.pmf z/N.pmf z) ≤ B :=
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hB
  have hd := paddedLaw_l2 F G N hN hv hm hg hE
  have hfg := add_le_add (paddedLaw_nullNorm N F hN hv hf) (paddedLaw_nullNorm N G hN hm hg)
  exact (kl_l2_continuity _ _ _ hN).trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.sqrt_nonneg _) hd (by norm_num))
      (by positivity)) (div_le_div_of_nonneg_right
        (mul_le_mul hd hfg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)) (by norm_num)))

theorem paddedModulus_limit (B : ℝ) {E d : ℕ → ℝ}
    (he : Tendsto E atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => paddedModulus B (E n) (d n)) atTop (𝓝 0) := by
  have hc : Continuous (fun p : ℝ × ℝ => paddedModulus B p.1 p.2) := by
    unfold paddedModulus
    fun_prop (disch := norm_num)
  simpa [Function.comp_def, paddedModulus, Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0)] using
    (hc.tendsto (0,0)).comp (he.prodMk_nhds hd)

end
open Lean in
run_cmd do
  for decl in #[``paddedLaw_ratio, ``paddedLaw_second, ``paddedLaw_nullNorm, ``paddedLaw_l2,
      ``paddedLaw_dist, ``paddedModulus_limit] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
