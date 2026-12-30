import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationBarrierContinuity

/-! # Relative openness and coordinates of the two-by-three projective cone -/

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

/-- The mass in the third column of a two-by-three chart. -/
def barrierColumnMass (w : Fin 2 × Fin 3 → ℝ) : ℝ :=
  w (0, 2) + w (1, 2)

/-- Normalize the unchanged two-column face by its remaining mass. -/
noncomputable def normalizedBarrierFace (w : Fin 2 × Fin 3 → ℝ) (uv : Fin 2 × Fin 2) : ℝ :=
  w (uv.1, uv.2.castSucc) / (1 - barrierColumnMass w)

/-- Below the positive secant height, the projective cone over an open face
neighborhood is relatively open in the chart simplex. -/
theorem isOpen_barrierChart {B : Set (Fin 2 × Fin 2 → ℝ)} (hB : IsOpen B) {δ₀ : ℝ} (hδ₀ : δ₀ ≤ 1) :
    IsOpen {w : ChartLaw (Fin 2 × Fin 3) | barrierColumnMass w.val < δ₀ ∧ normalizedBarrierFace w.val ∈ B} := by
  have hMass : Continuous (fun w : ChartLaw (Fin 2 × Fin 3) => barrierColumnMass w.val) :=
    ((continuous_apply (0, 2)).comp continuous_subtype_val).add
      ((continuous_apply (1, 2)).comp continuous_subtype_val)
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have hlt : barrierColumnMass w.val < δ₀ := hw.1
  have hn : 0 < 1 - barrierColumnMass w.val := sub_pos.mpr (hlt.trans_le hδ₀)
  have hNorm : ContinuousAt (fun v : ChartLaw (Fin 2 × Fin 3) => normalizedBarrierFace v.val) w := by
    apply continuousAt_pi.2
    intro uv
    exact ((continuous_apply (uv.1, uv.2.castSucc)).comp continuous_subtype_val).continuousAt.div
      (continuousAt_const.sub hMass.continuousAt) hn.ne'
  exact inter_mem ((hMass.continuousAt).preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
    (hNorm.preimage_mem_nhds (hB.mem_nhds hw.2))

/-- Every chart law below total third-column mass one has the actual law
decomposition used in the barrier, including the zero-column case. -/
theorem barrierChart_decompose (Q : ProbDist (Fin 2 × Fin 3))
    (h₁ : barrierColumnMass Q.pmf < 1) :
    ∃ (P : ProbDist (Fin 2 × Fin 2)) (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1),
      P.pmf = normalizedBarrierFace Q.pmf ∧
      ∃ hδ : 0 ≤ barrierColumnMass Q.pmf,
        Q = Bridge.probMix (1 - barrierColumnMass Q.pmf) (by linarith) (by linarith [hδ])
          (barrierFaceLaw P) (barrierAddedColumnLaw a ha₀ ha₁) := by
  let δ := barrierColumnMass Q.pmf
  have hδ : 0 ≤ δ := add_nonneg (Q.nonneg _) (Q.nonneg _)
  have hDen : 0 < 1 - δ := sub_pos.mpr h₁
  have hQ := Q.sum_one
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three] at hQ
  have hOld : ∑ uv : Fin 2 × Fin 2, Q.pmf (uv.1, uv.2.castSucc) = 1 - δ := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    change Q.pmf (0, 0) + Q.pmf (0, 1) + (Q.pmf (1, 0) + Q.pmf (1, 1)) =
      1 - (Q.pmf (0, 2) + Q.pmf (1, 2))
    linarith only [hQ]
  let P : ProbDist (Fin 2 × Fin 2) :=
    { pmf := normalizedBarrierFace Q.pmf
      nonneg := fun _ => div_nonneg (Q.nonneg _) hDen.le
      sum_one := by
        simp only [normalizedBarrierFace, ← Finset.sum_div, hOld]
        exact div_self hDen.ne' }
  let a := if δ = 0 then 0 else Q.pmf (0, 2) / δ
  have ha₀ : 0 ≤ a := by
    unfold a
    split_ifs
    · exact le_rfl
    · exact div_nonneg (Q.nonneg _) hδ
  have hLe : Q.pmf (0, 2) ≤ δ := le_add_of_nonneg_right (Q.nonneg _)
  have ha₁ : a ≤ 1 := by
    unfold a
    split_ifs with h
    · exact zero_le_one
    · have hne : δ ≠ 0 := h
      exact (div_le_one (lt_of_le_of_ne hδ hne.symm)).mpr hLe
  refine ⟨P, a, ha₀, ha₁, rfl, hδ, ?_⟩
  obtain ⟨hFace, hZeroFace, hColumn⟩ := bssc_productFace_barrier_weights P a ha₀ ha₁
  refine probDist_eq_of_pmf_eq ?_
  rintro ⟨u, v⟩
  simp only [Bridge.probMix, show 1 - (1 - barrierColumnMass Q.pmf) = barrierColumnMass Q.pmf by ring]
  rw [show (barrierAddedColumnLaw a ha₀ ha₁).pmf (u, v) = barrierThirdColumn a (u, v) from
    congrFun hColumn _]
  fin_cases v
  · change Q.pmf (u, 0) = (1 - δ) * (barrierFaceLaw P).pmf (u, 0) + δ * barrierThirdColumn a (u, 0)
    rw [show (barrierFaceLaw P).pmf (u, (0 : Fin 3)) = P.pmf (u, (0 : Fin 2)) from hFace u 0]
    simp only [P, normalizedBarrierFace, barrierThirdColumn, show (0 : Fin 3) ≠ 2 by decide,
      ite_false, mul_zero, add_zero]
    change Q.pmf (u, 0) = (1 - δ) * (Q.pmf (u, 0) / (1 - δ))
    field_simp [hDen.ne']
  · change Q.pmf (u, 1) = (1 - δ) * (barrierFaceLaw P).pmf (u, 1) + δ * barrierThirdColumn a (u, 1)
    rw [show (barrierFaceLaw P).pmf (u, (1 : Fin 3)) = P.pmf (u, (1 : Fin 2)) from hFace u 1]
    simp only [P, normalizedBarrierFace, barrierThirdColumn, show (1 : Fin 3) ≠ 2 by decide,
      ite_false, mul_zero, add_zero]
    change Q.pmf (u, 1) = (1 - δ) * (Q.pmf (u, 1) / (1 - δ))
    field_simp [hDen.ne']
  · change Q.pmf (u, 2) = (1 - δ) * (barrierFaceLaw P).pmf (u, 2) + δ * barrierThirdColumn a (u, 2)
    rw [hZeroFace]
    simp only [barrierThirdColumn, mul_zero, zero_add, ite_eq_left rfl]
    change Q.pmf (u, 2) = δ * (if u = 0 then a else 1 - a)
    by_cases h : δ = 0
    · have hL : Q.pmf (0, 2) = 0 := by linarith only [hLe, h, Q.nonneg (0, 2)]
      have hR : Q.pmf (1, 2) = 0 := by
        change Q.pmf (0, 2) + Q.pmf (1, 2) = 0 at h
        linarith only [h, hL]
      fin_cases u <;> simp [h, hL, hR]
    · have hEq : a = Q.pmf (0, 2) / δ := by simp [a, h]
      rw [hEq]
      fin_cases u <;> norm_num <;> field_simp [h] <;> dsimp [δ, barrierColumnMass] <;> ring

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.isOpen_barrierChart,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.barrierChart_decompose] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
