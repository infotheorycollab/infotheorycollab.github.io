import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.CenteredQuantization
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.GaussianMixtureCoupling

/-! The single-summand coupling with its internal finite partitions constructed from L². -/

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open InformationTheory MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

/-- The cited finite-support I-projection theorem, available for each
finite weighted configuration to which the argument applies. -/
def FiniteCsiszarInput (d : ℕ) (r : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (pts : ι → Euc d) (w : ι → ℝ) (v : ℝ),
    (∀ i, 0 < w i) → (∑ i, w i = 1) → (∑ i, w i • pts i = 0) →
    0 < v → (∑ i, w i * ‖pts i‖^2 = (d:ℝ)*v) →
    CsiszarIProjectionProp d ι pts w v r

/-- For a centered law with finite positive second moment, the finite
conditional-mean partitions required by the entropy-coupling proof
can be obtained from simple-function approximation in L². -/
theorem theorem_1_single_summand_coupling_from_l2 {d : ℕ} (hd : 1 ≤ d)
    (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    (hSq : Integrable (fun x : Euc d => ‖x‖^2) μ)
    (hMean : (∫ x : Euc d, x ∂μ) = 0)
    {v r : ℝ} (hv : 0 < v) (hr0 : 0 < r) (hr1 : r < 1)
    (hMoment : (∫ x : Euc d, ‖x‖^2 ∂μ) = (d:ℝ)*v)
    (hCsiszar : FiniteCsiszarInput d r)
    (hWeak : WeakLimitCouplingProp μ (r * (d : ℝ) * v) ((d : ℝ) * gaussianRate r)) :
    ∃ Q : Measure (Euc d × Euc d),
      IsCoupling μ μ Q ∧ Q.map Prod.swap = Q ∧
      (∫ z : Euc d × Euc d, ⟪z.1, z.2⟫_ℝ ∂Q) = r * (d : ℝ) * v ∧
      klDiv Q (μ.prod μ) ≤ ENNReal.ofReal ((d : ℝ) * gaussianRate r) := by
  have hLp : MemLp (fun x : Euc d => x) 2 μ :=
    (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).2 hSq
  have hInt := hLp.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  refine theorem_1_single_summand_coupling hd μ hInt hv hr0 hr1 ?_ hWeak
  intro m
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast hd
  let T := (d:ℝ)*v
  let ε := min (T/2) (1/((m:ℝ)+1))
  have hT : 0 < T := mul_pos hdpos hv
  have hε : 0 < ε := lt_min (half_pos hT) (by positivity)
  obtain ⟨ι,hFinite,A,pts,w,hMeas,hDisj,hAll,hw,hMass,hSum,hCell,hMeanCell,hLo,hHi⟩ :=
    exists_centered_centroid_partition μ hInt hSq hMean hε
  letI : Fintype ι := hFinite
  let F := ∑ i, w i * ‖pts i‖^2
  let vm := F/(d:ℝ)
  rw [hMoment] at hLo hHi
  have hF : 0 < F := by
    have h := hHi.trans_le (min_le_left (T/2) (1/((m:ℝ)+1)))
    change T-F < T/2 at h
    linarith
  have hvm : 0 < vm := div_pos hF hdpos
  have hvmEq : F = (d:ℝ)*vm := by
    dsimp [vm]
    field_simp [hdpos.ne']
  refine ⟨ι,hFinite,A,pts,w,vm,hMeas,hDisj,hAll,hw,hMass,hSum,hCell,hMeanCell,hvm,hvmEq,?_,
    hCsiszar ι pts w vm hw hSum hMeanCell hvm hvmEq⟩
  have hGap : 0 ≤ T-F := hLo
  have hNear : T-F < 1/((m:ℝ)+1) :=
    hHi.trans_le (min_le_right (T/2) (1/((m:ℝ)+1)))
  change |r*(d:ℝ)*vm-r*(d:ℝ)*v| ≤ _
  rw [mul_assoc,mul_assoc,← hvmEq,← show T = (d:ℝ)*v by rfl,← mul_sub,abs_mul,
    abs_of_pos hr0,abs_of_nonpos (by linarith : F-T ≤ 0)]
  have he : -(F-T) = T-F := by ring
  rw [he]
  exact (mul_le_of_le_one_left hGap hr1.le).trans hNear.le

open Lean in
run_cmd do
  for ax in ← collectAxioms ``theorem_1_single_summand_coupling_from_l2 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in the single-summand L2 coupling"

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
