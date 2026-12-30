import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageDV
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceCDF

/-! Pointwise limits for the two physical likelihood CDFs. -/
open InfoTheory InfoTheory.Bridge Finset Real Filter MeasureTheory
open InfoTheory.Problems.CovertCommunicationSecondOrder (stdNormalCDF)
open scoped Topology ENNReal
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder
noncomputable section

private abbrev averagePhi := stdNormalCDF

private theorem averagePhi_strictMono : StrictMono averagePhi := by
  intro a b hab
  have h := (normalCDF_increment_bounds hab.le (K := |a| + |b|)
    (by linarith [neg_abs_le a, abs_nonneg b]) (by linarith [le_abs_self b, abs_nonneg a])).1
  exact sub_pos.mp ((mul_pos (gaussianPdf1D_pos (by norm_num) _) (sub_pos.mpr hab)).trans_le h)

private theorem averagePhi_continuous : Continuous averagePhi := by
  have hLip : LipschitzWith 1 averagePhi := LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr (averagePhi_strictMono.monotone hab)),
        abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]
      exact (normalCDF_increment_bounds hab (K := |a| + |b|)
        (by linarith [neg_abs_le a, abs_nonneg b]) (by linarith [le_abs_self b, abs_nonneg a])).2
    · rw [abs_of_nonneg (sub_nonneg.mpr (averagePhi_strictMono.monotone hba)),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      exact (normalCDF_increment_bounds hba (K := |a| + |b|)
        (by linarith [neg_abs_le b, abs_nonneg a]) (by linarith [le_abs_self a, abs_nonneg b])).2
  exact hLip.continuous

private theorem averagePhi_eq_cdf (t : ℝ) :
    averagePhi t = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t := by
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
    ProbabilityTheory.gaussianReal_apply_eq_integral _ (by norm_num)]
  have hf : gaussianPdf1D 1 = ProbabilityTheory.gaussianPDFReal 0 1 :=
    funext (gaussianPdf1D_eq_gaussianPDFReal (by norm_num))
  change (∫ x, (Set.Iic t).indicator (gaussianPdf1D 1) x) = _
  rw [integral_indicator measurableSet_Iic, hf, ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x

theorem averageGaussian_tail {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (b : ℝ) :
    nullNormal.real {x | t < shiftRatio a (x+b)} =
      1 - stdNormalCDF ((log t + a^2/2)/a - b) := by
  have he : {x | t < shiftRatio a (x+b)} = (Set.Iic ((log t + a^2/2)/a - b))ᶜ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_Iic, not_le,
      shiftRatio, ← log_lt_iff_lt_exp ht, sub_lt_iff_lt_add, div_lt_iff₀ ha]
    constructor <;> intro h <;> linarith
  rw [he, probReal_compl_eq_one_sub measurableSet_Iic]
  exact congrArg (fun z : ℝ => 1-z)
    ((averagePhi_eq_cdf _).trans (ProbabilityTheory.cdf_eq_real _ _)).symm

theorem average_cdf_squeeze {x y : ℕ → ℝ} {b C : ℝ}
    (hy : Tendsto y atTop (𝓝 b))
    (h : ∀ᶠ n in atTop, |x n - y n| ≤ C / √n) :
    Tendsto x atTop (𝓝 b) := by
  have ht : Tendsto (fun n : ℕ => C / √n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n => y n - C / √n) atTop (𝓝 b) by simpa using hy.sub ht)
    (show Tendsto (fun n => y n + C / √n) atTop (𝓝 b) by simpa using hy.add ht) ?_ ?_
  · filter_upwards [h] with n hn
    linarith [(abs_le.mp hn).1]
  · filter_upwards [h] with n hn
    linarith [(abs_le.mp hn).2]

universe u
variable {Z : Type u} [Fintype Z]

/-- The log reference likelihood on the actual output alphabet. -/
def averageProductLog (P Q : ProbDist Z) (n w : ℕ) (x : Fin n → Z) :=
  ∑ i, log (1 + referenceScore P (fun _ : Unit => Q) n (fun _ => w) (x i))

/-- G_n, with a harmless total extension outside the small-score regime. -/
def averageProduct (P Q : ProbDist Z) (hp : ∀ z, 0 < P.pmf z) (n w : ℕ) :
    ProbDist (Fin n → Z) := by
  classical
  exact if hs : ∀ z, |referenceScore P (fun _ : Unit => Q) n (fun _ => w) z| ≤ 1/2
    then iidDist (referenceMarginal P (fun _ : Unit => Q) hp n (fun _ => w) hs) n
    else iidDist P n

theorem averageProduct_cdf (hBE : PetrovBerryEsseenFiniteIID.{u})
    (P Q : ProbDist Z) (hp : ∀ z, 0 < P.pmf z)
    (w : ℕ → ℕ) {a : ℝ} (ha : 0 < a)
    (hr : Tendsto (fun n => (w n : ℝ) * √(chiSqDivergence Q P / n)) atTop (𝓝 a)) (t : ℝ) :
    (∀ᶠ n : ℕ in atTop, ∀ z, |referenceScore P (fun _ : Unit => Q) n (fun _ => w n) z| ≤ 1/2) ∧
    Tendsto (fun n => scoreCDF (iidDist P n) (averageProductLog P Q n (w n)) t)
      atTop (𝓝 (stdNormalCDF ((t+a^2/2)/a))) ∧
    Tendsto (fun n => scoreCDF (averageProduct P Q hp n (w n))
      (averageProductLog P Q n (w n)) t) atTop (𝓝 (stdNormalCDF ((t+a^2/2)/a-a))) := by
  let r (n : ℕ) := (w n : ℝ) * √(chiSqDivergence Q P / n)
  let v (n : ℕ) := (t + (r n)^2/2) / r n
  change Tendsto r atTop (𝓝 a) at hr
  have hv : Tendsto v atTop (𝓝 ((t+a^2/2)/a)) :=
    (tendsto_const_nhds.add ((hr.pow 2).div_const 2)).div hr ha.ne'
  let U := |(t+a^2/2)/a| * a + 1
  obtain ⟨C, _, N, _, h⟩ := referenceCDF_uniform hBE P (fun _ : Unit => Q)
    hp (show 0 < a+1 by positivity) (show 0 ≤ U by unfold U; positivity)
  have he : ∀ᶠ n : ℕ in atTop,
      (∀ z, |referenceScore P (fun _ : Unit => Q) n (fun _ => w n) z| ≤ 1/2) ∧
      |scoreCDF (iidDist P n) (averageProductLog P Q n (w n)) t -
        averagePhi (v n)| ≤ C / √n ∧
      |scoreCDF (averageProduct P Q hp n (w n)) (averageProductLog P Q n (w n)) t -
        averagePhi (v n-r n)| ≤ C / √n := by
    filter_upwards [eventually_ge_atTop N, hr.eventually (lt_mem_nhds ha),
      hr.eventually (gt_mem_nhds (show a < a+1 by linarith)),
      (hv.abs.mul hr).eventually (gt_mem_nhds (show |(t+a^2/2)/a| * a < U by unfold U; linarith))]
      with n hn hpos hmax hu
    have hrad : referenceRadius P (fun _ : Unit => Q) n (fun _ => w n) = r n := by
      simpa [r, referenceRadius, Fin.sum_univ_one] using referenceRadius_binary P Q hp n (w n)
    have href := h n hn (fun _ => w n)
    dsimp only at href
    rw [hrad] at href
    obtain ⟨hs, hh⟩ := href hpos hmax.le
    obtain ⟨hN, _, hG, _⟩ := hh (v n) hu.le
    have ht : r n * v n - (r n)^2/2 = t := by
      unfold v
      rw [mul_div_cancel₀ _ hpos.ne', add_sub_cancel_right]
    rw [ht] at hN hG
    refine ⟨hs, hN, ?_⟩
    rw [averageProduct, dif_pos hs]
    exact hG
  exact ⟨he.mono fun _ h => h.1,
    average_cdf_squeeze (averagePhi_continuous.continuousAt.tendsto.comp hv)
      (he.mono fun _ h => h.2.1),
    average_cdf_squeeze (averagePhi_continuous.continuousAt.tendsto.comp (hv.sub hr))
      (he.mono fun _ h => h.2.2)⟩

end
open Lean in
run_cmd do
  for decl in #[``averageGaussian_tail, ``average_cdf_squeeze, ``averageProduct_cdf] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
