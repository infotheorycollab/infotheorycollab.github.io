import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ChoiPerturbation
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.CitedInputs
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.CompactLinearFixedPoint

/-! A concrete Perron fixed effect for the completely positive Doeblin map. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped BigOperators Matrix CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

private lemma krausAdjoint_trace_pair (operators : K → Matrix I I ℂ) (G P : Matrix I I ℂ) :
    (krausLinear (fun k => (operators k)ᴴ) G * P).trace =
      (G * krausLinear operators P).trace := by
  simp only [krausLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.trace_sum, Matrix.conjTranspose_conjTranspose]
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa only [Matrix.mul_assoc] using
    Matrix.trace_mul_comm (operators k)ᴴ (G * operators k * P)

private lemma krausLinear_pos (operators : K → Matrix I I ℂ)
    {G : Matrix I I ℂ} (hG : G.PosSemidef) :
    (krausLinear operators G).PosSemidef :=
  posSemidef_sum Finset.univ _ fun k _ => hG.mul_mul_conjTranspose_same (operators k)

private lemma perron_scalar_identity_pos {v : ℝ} (hv : 0 ≤ v) :
    (v • (1 : Matrix I I ℂ)).PosSemidef :=
  Matrix.PosSemidef.one.smul hv

private lemma perron_rank_one_trace (G : Matrix I I ℂ) (u : I → ℂ) :
    (G * Matrix.vecMulVec u (star u)).trace = star u ⬝ᵥ G.mulVec u := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

private lemma perron_real_trace_smul (G : Matrix I I ℂ) (v : ℝ) :
    (v • G).trace.re = v * G.trace.re := by
  rw [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

/-- The Perron effect of a completely positive map satisfying the Doeblin sandwich.
Its construction by compact orbit averages supplies the exact two-sided operator bound
used in Theorem 5(3). -/
theorem perron_of_kraus_doeblin
    (operators : K → Matrix I I ℂ) {σ : Matrix I I ℂ} (hσtrace : σ.trace = 1)
    (hfixed : krausLinear operators σ = σ) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1)
    (hlo : ∀ {P}, P.PosSemidef →
      (krausLinear operators P - (v * P.trace.re) • σ).PosSemidef)
    (hhi : ∀ {P}, P.PosSemidef →
      ((v⁻¹ * P.trace.re) • σ - krausLinear operators P).PosSemidef) :
    Nonempty (PerronFixedPointHyp (krausLinear operators) σ v) := by
  let lo : Matrix I I ℂ := v • 1
  let hi : Matrix I I ℂ := v⁻¹ • 1
  let D := krausLinear (fun k => (operators k)ᴴ)
  let S : Set (Matrix I I ℂ) :=
    {G | (G - lo).PosSemidef ∧ (hi - G).PosSemidef ∧ (G * σ).trace = 1}
  have hv_inv : 0 ≤ v⁻¹ := inv_nonneg.mpr hv.le
  have hS_pos {G : Matrix I I ℂ} (hG : G ∈ S) : G.PosSemidef := by
    rw [← sub_add_cancel G lo]
    exact hG.1.add (perron_scalar_identity_pos hv.le)
  have hClosed : IsClosed S := by
    have hlow : IsClosed {G : Matrix I I ℂ | (G - lo).PosSemidef} :=
      isClosed_setOfPred_posSemidef.preimage (continuous_id.sub continuous_const)
    have hhigh : IsClosed {G : Matrix I I ℂ | (hi - G).PosSemidef} :=
      isClosed_setOfPred_posSemidef.preimage (continuous_const.sub continuous_id)
    let traceAgainst : Matrix I I ℂ →ₗ[ℂ] ℂ :=
      (Matrix.traceLinearMap I ℂ ℂ).comp (LinearMap.mulRight ℂ σ)
    have htrace : IsClosed {G : Matrix I I ℂ | (G * σ).trace = 1} :=
      isClosed_singleton.preimage traceAgainst.continuous_of_finiteDimensional
    exact hlow.inter (hhigh.inter htrace)
  have hBounded : Bornology.IsBounded S := by
    refine isBounded_iff_forall_norm_le.2 ⟨v⁻¹, fun G hG => ?_⟩
    apply (CStarAlgebra.norm_le_iff_le_algebraMap G hv_inv (hS_pos hG).nonneg).2
    rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one]
    exact hG.2.1
  have hCompact := Metric.isCompact_of_isClosed_isBounded hClosed hBounded
  have hConvex : Convex ℝ S := by
    intro G hG H hH a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · have hmix : a • G + b • H - lo = a • (G - lo) + b • (H - lo) := by
        calc
          a • G + b • H - lo = a • G + b • H - (a + b) • lo := by rw [hab, one_smul]
          _ = a • (G - lo) + b • (H - lo) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hmix]
      exact (hG.1.smul ha).add (hH.1.smul hb)
    · have hmix : hi - (a • G + b • H) = a • (hi - G) + b • (hi - H) := by
        calc
          hi - (a • G + b • H) = (a + b) • hi - (a • G + b • H) := by rw [hab, one_smul]
          _ = a • (hi - G) + b • (hi - H) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hmix]
      exact (hG.2.1.smul ha).add (hH.2.1.smul hb)
    · change ((a • G + b • H) * σ).trace = 1
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, hG.2.2, hH.2.2, ← add_smul, hab, one_smul]
  have hOne : (1 : Matrix I I ℂ) ∈ S := by
    have hvi : 1 ≤ v⁻¹ := (one_le_inv₀ hv).2 hv1
    refine ⟨?_, ?_, ?_⟩
    · change (1 - v • (1 : Matrix I I ℂ)).PosSemidef
      simpa only [sub_smul, one_smul] using
        (perron_scalar_identity_pos (I := I) (sub_nonneg.mpr hv1))
    · change (v⁻¹ • (1 : Matrix I I ℂ) - 1).PosSemidef
      simpa only [sub_smul, one_smul] using
        (perron_scalar_identity_pos (I := I) (sub_nonneg.mpr hvi))
    · simpa only [Matrix.one_mul] using hσtrace
  have hMaps : Set.MapsTo D S S := by
    intro G hG
    have hGpos := hS_pos hG
    have hDpos : (D G).PosSemidef := krausLinear_pos _ hGpos
    have hloH := (hDpos.isHermitian.sub (perron_scalar_identity_pos hv.le).isHermitian)
    have hhiH := ((perron_scalar_identity_pos hv_inv).isHermitian.sub hDpos.isHermitian)
    have hbounds (u : I → ℂ) :
        v * (star u ⬝ᵥ u).re ≤ (star u ⬝ᵥ (D G).mulVec u).re ∧
          (star u ⬝ᵥ (D G).mulVec u).re ≤ v⁻¹ * (star u ⬝ᵥ u).re := by
      let P := Matrix.vecMulVec u (star u)
      have hP : P.PosSemidef := Matrix.posSemidef_vecMulVec_self_star u
      have ht₁ := posSemidef_trace_mul_re_nonneg hGpos (hlo hP)
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Complex.sub_re,
        perron_real_trace_smul, hG.2.2, Complex.one_re, mul_one, ← krausAdjoint_trace_pair,
        perron_rank_one_trace, Matrix.trace_vecMulVec, dotProduct_comm u (star u)] at ht₁
      have ht₂ := posSemidef_trace_mul_re_nonneg hGpos (hhi hP)
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Complex.sub_re,
        perron_real_trace_smul, hG.2.2, Complex.one_re, mul_one, ← krausAdjoint_trace_pair,
        perron_rank_one_trace, Matrix.trace_vecMulVec, dotProduct_comm u (star u)] at ht₂
      exact ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_, ?_⟩
    · apply Matrix.posSemidef_iff_dotProduct_mulVec.2
      refine ⟨hloH, fun u => Complex.le_def.2 ⟨?_, ?_⟩⟩
      · simpa [lo, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul, sub_nonneg]
          using (hbounds u).1
      · simpa using (hloH.im_star_dotProduct_mulVec_self u).symm
    · apply Matrix.posSemidef_iff_dotProduct_mulVec.2
      refine ⟨hhiH, fun u => Complex.le_def.2 ⟨?_, ?_⟩⟩
      · simpa [hi, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul, sub_nonneg]
          using (hbounds u).2
      · simpa using (hhiH.im_star_dotProduct_mulVec_self u).symm
    · rw [krausAdjoint_trace_pair, hfixed]
      exact hG.2.2
  let Dc : Matrix I I ℂ →L[ℝ] Matrix I I ℂ :=
    { toLinearMap := D.restrictScalars ℝ
      cont := (D.restrictScalars ℝ).continuous_of_finiteDimensional }
  obtain ⟨G, hG, hD⟩ := fixedPoint_of_compact_convex_linear Dc hCompact hConvex hMaps hOne
  refine ⟨⟨G, ?_, ?_, hG.2.2, ?_⟩⟩
  · change (G - algebraMap ℝ ℂ v • 1).PosSemidef
    rw [algebraMap_smul]
    exact hG.1
  · change (((algebraMap ℝ ℂ v)⁻¹) • 1 - G).PosSemidef
    rw [← map_inv₀, algebraMap_smul]
    exact hG.2.1
  · intro P
    rw [← krausAdjoint_trace_pair, show D G = G from hD]

run_cmd do
  for result in #[``perron_of_kraus_doeblin] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
