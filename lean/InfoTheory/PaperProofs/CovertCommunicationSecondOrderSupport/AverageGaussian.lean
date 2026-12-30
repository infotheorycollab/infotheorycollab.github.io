import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageExactShell
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageLayer
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageRatioCDF
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.BinaryApproximation

/-! The Gaussian-mixture KL limit for sparse physical product outputs. -/
open InfoTheory InfoTheory.Bridge Finset Real Filter MeasureTheory
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder
noncomputable section

variable {Ω : Type*} [Fintype Ω] {μ : ℝ}

theorem averageTail_exp (P : ProbDist Ω) (f : Ω → ℝ) {t : ℝ} (ht : 0 < t) :
    averageTail P (fun z => exp (f z)) t = 1 - scoreCDF P f (log t) := by
  rw [eq_sub_iff_add_eq, averageTail, scoreCDF, ← sum_add_distrib, ← P.sum_one]
  apply sum_congr rfl
  intro z _
  simp only [← log_lt_iff_lt_exp ht]
  by_cases h : log t < f z
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h]

theorem paddedLaw_kl_split (N G : ProbDist Ω) (hn : ∀ z, 0 < N.pmf z)
    (hm : μ ∈ Set.Ioo (0:ℝ) 1) :
    let g := fun z => log (1-μ+μ*(G.pmf z/N.pmf z))
    klNats (paddedLaw N G (μ := μ) ⟨hm.1.le, hm.2.le⟩) N =
      (1-μ) * finiteMean N g + μ * finiteMean G g := by
  intro g
  let P := paddedLaw N G (μ := μ) ⟨hm.1.le, hm.2.le⟩
  rw [klNats_eq_sum, finiteMean, finiteMean, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  have hp : 0 < P.pmf z := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hm.2) (hn z))
    (mul_nonneg hm.1.le (G.nonneg _))
  have he : P.pmf z / N.pmf z = 1-μ+μ*(G.pmf z/N.pmf z) := by
    change ((1-μ)*N.pmf z + μ*G.pmf z) / N.pmf z = _
    rw [add_div, mul_div_cancel_right₀ _ (hn z).ne', mul_div_assoc]
  rw [ite_eq_right (not_le.mpr hp), he]
  change ((1-μ)*N.pmf z+μ*G.pmf z)*g z = _
  ring

universe u
variable {Z : Type u} [Fintype Z]

theorem averageProduct_ratio (P Q : ProbDist Z) (hp : ∀ z, 0 < P.pmf z)
    (n w : ℕ) (hs : ∀ z, |referenceScore P (fun _ : Unit => Q) n (fun _ => w) z| ≤ 1/2)
    (x : Fin n → Z) :
    exp (averageProductLog P Q n w x) =
      (averageProduct P Q hp n w).pmf x / (iidDist P n).pmf x := by
  rw [averageProduct, dite_eq_left hs, averageProductLog, ← referenceLogLikelihood_eq P _ hp n _ hs]
  apply exp_log
  apply div_pos
  · change 0 < ∏ i, P.pmf (x i) * (1 + referenceScore P (fun _ : Unit => Q) n (fun _ => w) (x i))
    exact Finset.prod_pos fun i _ => mul_pos (hp (x i)) (by linarith [(abs_le.mp (hs (x i))).1])
  · exact Finset.prod_pos (s := univ) fun i _ => hp (x i)

theorem averageProduct_kl (hBE : PetrovBerryEsseenFiniteIID.{u})
    (P Q : ProbDist Z) (hp : ∀ z, 0 < P.pmf z)
    (w : ℕ → ℕ) {a C : ℝ} (ha : 0 < a) (hm : μ ∈ Set.Ioo (0:ℝ) 1)
    (hw : ∀ n, w n ≤ n)
    (hc : ∀ᶠ n : ℕ in atTop, (w n : ℝ) ≤ C * √n)
    (hr : Tendsto (fun n => (w n : ℝ) * √(chiSqDivergence Q P / n)) atTop (𝓝 a)) :
    Tendsto (fun n => klNats (paddedLaw (iidDist P n) (averageProduct P Q hp n (w n))
      (μ := μ) ⟨hm.1.le, hm.2.le⟩) (iidDist P n)) atTop (𝓝 (phiMu μ a)) := by
  let N := iidDist P
  let G (n : ℕ) := averageProduct P Q hp n (w n)
  let f (n : ℕ) (x : Fin n → Z) := exp (averageProductLog P Q n (w n) x)
  have hf (n : ℕ) (x : Fin n → Z) : 0 ≤ f n x := (exp_pos _).le
  have hn (n : ℕ) (x : Fin n → Z) : 0 < (N n).pmf x := Finset.prod_pos (s := univ) fun i _ => hp (x i)
  have hs := (averageProduct_cdf hBE P Q hp w ha hr 0).1
  have he : ∀ᶠ n in atTop, ∀ x, f n x = (G n).pmf x / (N n).pmf x :=
    hs.mono fun n h => averageProduct_ratio P Q hp n (w n) h
  have hN : ∀ᶠ n in atTop, finiteMean (N n) (f n) ≤ 1 := by
    filter_upwards [he] with n h
    simp only [finiteMean, h, mul_div_cancel₀ _ (hn n _).ne', (G n).sum_one, le_refl]
  let B := 2 * √(exp (chiSqDivergence Q P * C^2))
  have hG : ∀ᶠ n in atTop, finiteMean (G n) (f n) ≤ B^2 := by
    filter_upwards [he, hs, hc, eventually_gt_atTop 0] with n h ht hC hn'
    have hub : nullNorm (N n) (f n) ≤ B := by
      have hu := (binary_shell_l2 P Q hp hn' (hw n) hC ht).2.1
      rw [funext h]
      simp only [G, averageProduct, dite_eq_left ht]
      exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hu
    have hmom : finiteMean (G n) (f n) = nullNorm (N n) (f n) ^ 2 := by
      rw [nullNorm, Real.sq_sqrt (sum_nonneg fun z _ =>
        mul_nonneg ((N n).nonneg z) (sq_nonneg (f n z)))]
      apply sum_congr rfl
      intro x _
      rw [sq, ← mul_assoc, h, mul_div_cancel₀ _ (hn n x).ne']
    rw [hmom]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hub _
  have h0 := averageLog_limit N f hm hf hN a 0 (by
    intro t ht
    rw [averageGaussian_tail ha ht, sub_zero]
    simp only [f, averageTail_exp _ _ ht]
    exact ((averageProduct_cdf hBE P Q hp w ha hr (log t)).2.1).const_sub 1)
  have h1 := averageLog_limit G f hm hf hG a a (by
    intro t ht
    rw [averageGaussian_tail ha ht]
    simp only [f, averageTail_exp _ _ ht]
    exact ((averageProduct_cdf hBE P Q hp w ha hr (log t)).2.2).const_sub 1)
  simp only [add_zero] at h0
  rw [average_phi_split hm]
  refine ((h0.const_mul (1-μ)).add (h1.const_mul μ)).congr' ?_
  filter_upwards [he] with n h
  rw [paddedLaw_kl_split (N n) (G n) (hn n) hm]
  simp only [h]

end
open Lean in
run_cmd do
  for decl in #[``averageTail_exp, ``paddedLaw_kl_split, ``averageProduct_ratio,
      ``averageProduct_kl] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
