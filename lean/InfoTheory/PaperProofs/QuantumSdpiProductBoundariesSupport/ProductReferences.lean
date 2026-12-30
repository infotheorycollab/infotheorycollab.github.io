import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Theorem3RankDeficient

/-! The arbitrary independent product supremum. We work on the support at
each reference, so even the output of a replacement channel is allowed. -/

open scoped Matrix Topology ComplexOrder
open InfoTheory InfoTheory.Bridge Filter

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

def productReferenceMat {d : ℕ} :
    (n : ℕ) → (Fin n → DensityMatrix d) → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ
  | 0, _ => 1
  | n+1, σ => kronMat (productReferenceMat n (fun i => σ i.castSucc)) (σ (Fin.last n)).mat

theorem productReferenceMat_posDef {d : ℕ} : ∀ (n : ℕ) (σ : Fin n → DensityMatrix d),
    (∀ i, (σ i).mat.PosDef) → (productReferenceMat n σ).PosDef
  | 0, _, _ => Matrix.PosDef.one
  | n+1, σ, h => kronMat_posDef
      (productReferenceMat_posDef n (fun i => σ i.castSucc) (fun i => h i.castSucc)) (h (Fin.last n))

theorem productReferenceMat_const {d : ℕ} (σ : DensityMatrix d) (n : ℕ) :
    productReferenceMat n (fun _ => σ) = matKronPower σ.mat n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [productReferenceMat, ih, matKronPower]

def productReferenceRatios (M : PetzMean) {a b : ℕ} (N : QuantumChannel a b) (n : ℕ) : Set ℝ :=
  {r | ∃ (σ : Fin n → DensityMatrix a) (h : ∀ i, (σ i).mat.PosDef),
    r = etaChiSqSupport M (channelPower N n)
      (productReferenceMat n σ) (productReferenceMat_posDef n σ h)}

def etaChiSqProdRefGeneral (M : PetzMean) {a b : ℕ} (N : QuantumChannel a b) (n : ℕ) : ℝ :=
  sSup (productReferenceRatios M N n)

private lemma productReferenceRatios_le (M : PetzMonotoneMean) {a b : ℕ}
    (N : QuantumChannel a b) (n : ℕ) :
    ∀ r ∈ productReferenceRatios M.toPetzMean N n, r ≤ 1 := by
  rintro _ ⟨σ, h, rfl⟩
  unfold etaChiSqSupport etaChiSq
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨X, hX, _, hne, rfl⟩
  exact (div_le_one (petzPrimalNormSq_pos_of_ne_zero _ _ hne)).mpr (M.dpi _ _ _ _ X hX)

theorem etaChiSqProdRefGeneral_le_one (M : PetzMonotoneMean) {a b : ℕ}
    (N : QuantumChannel a b) (n : ℕ) :
    etaChiSqProdRefGeneral M.toPetzMean N n ≤ 1 :=
  Real.sSup_le (productReferenceRatios_le M N n) zero_le_one

theorem etaChiSqProdRefPower_le_general (M : PetzMonotoneMean) {a b : ℕ}
    (N : QuantumChannel a b) (n : ℕ) :
    etaChiSqProdRefPower M.toPetzMean N n ≤ etaChiSqProdRefGeneral M.toPetzMean N n := by
  refine Real.sSup_le ?_ ?_
  · rintro _ ⟨σ, hσ, hout, rfl⟩
    refine le_csSup (show BddAbove (productReferenceRatios M.toPetzMean N n) from
      ⟨1, productReferenceRatios_le M N n⟩) ⟨fun _ => σ, fun _ => hσ, ?_⟩
    rw [← etaChiSqSupport_eq_etaChiSq_of_posDef]
    exact (show ∀ (A : Matrix (Fin (a ^ n)) (Fin (a ^ n)) ℂ)
        (hA : A.PosDef), A = matKronPower σ.mat n →
          etaChiSqSupport M.toPetzMean (channelPower N n) (matKronPower σ.mat n)
            (matKronPower_posDef hσ n) =
          etaChiSqSupport M.toPetzMean (channelPower N n) A hA from
        by rintro _ _ rfl; rfl) _ _ (productReferenceMat_const σ n)
  · apply Real.sSup_nonneg
    rintro _ ⟨σ, h, rfl⟩
    exact etaChiSq_nonneg _ _ _ _ _

theorem etaChiSqProdRefGeneral_dampPower_sld_lb {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    sldBoundaryRatio γ n ≤ etaChiSqProdRefGeneral sldMean (damp γ hγ0.le hγ1.le) n :=
  (etaChiSqProdRef_dampPower_sld_lb hγ0 hγ1 hn).trans
    (etaChiSqProdRefPower_le_general sldMonotoneMean _ _)

theorem etaChiSqProdRefGeneral_dampPower_sld_gt_single {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1/2)
    {n : ℕ} (hn : 2 ≤ n) :
    1 - γ < etaChiSqProdRefGeneral sldMean (damp γ hγ0.le (by linarith)) n :=
  (etaChiSqProdRef_dampPower_sld_gt_single hγ0 hγ1 hn).trans_le
    (etaChiSqProdRefPower_le_general sldMonotoneMean _ _)

theorem etaChiSqProdRefGeneral_dampPower_sld_tendsto_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1/2) :
    Tendsto (fun n => etaChiSqProdRefGeneral sldMean (damp γ hγ0.le (by linarith)) n)
      atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (etaChiSqProdRef_dampPower_sld_tendsto_one hγ0 hγ1) tendsto_const_nhds
    (etaChiSqProdRefPower_le_general sldMonotoneMean _)
    (etaChiSqProdRefGeneral_le_one sldMonotoneMean _)
/-- The extra full-rank hypothesis on the single-copy SLD calculation is
automatic, by the exact determinant formula for the damping channel. -/
theorem damp_posDef {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosDef) :
    ((damp γ hγ0.le hγ1.le).applyMat A).PosDef := by
  have hr : (Real.sqrt (1-γ) : ℂ)^2 = 1-(γ : ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hγ1.le)
  have he : ((damp γ hγ0.le hγ1.le).applyMat A).det =
      (1-(γ : ℂ)) * (A.det + (γ : ℂ) * (A 1 1)^2) := by
    rw [damp_apply_mat]
    simp [Matrix.det_fin_two]
    linear_combination - A 0 1 * A 1 0 * hr
  apply (applyMat_posSemidef _ hA.posSemidef).posDef_iff_det_ne_zero.mpr
  rw [he]
  have ha : 0 ≤ A 1 1 := by
    obtain ⟨hr₀,hi⟩ := posSemidef_diag_entry hA.posSemidef 1
    exact Complex.nonneg_iff.mpr ⟨hr₀,hi.symm⟩
  have hg : 0 ≤ (γ : ℂ) := Complex.zero_le_real.mpr hγ0.le
  have ht : 0 < 1-(γ : ℂ) := sub_pos.mpr (by exact_mod_cast hγ1)
  exact (mul_pos ht (add_pos_of_pos_of_nonneg hA.det_pos
    (mul_nonneg hg (pow_nonneg ha _)))).ne'

theorem etaChiSqSupport_damp_sld_universal {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (σ : DensityMatrix 2) (hσ : σ.mat.PosDef) :
    etaChiSqSupport sldMean (damp γ hγ0.le hγ1.le) σ.mat hσ = 1-γ := by
  rw [etaChiSqSupport_eq_etaChiSq_of_posDef _ _ _ _ (damp_posDef hγ0 hγ1 hσ),
    etaChiSq_damp_sld_universal hγ0 hγ1]

def globalChiSq (M : PetzMean) {a b : ℕ} (N : QuantumChannel a b) : ℝ :=
  sSup {r : ℝ | ∃ (σ : DensityMatrix a) (hσ : σ.mat.PosDef), r = etaChiSqSupport M N σ.mat hσ}

theorem globalChiSq_damp_sld {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    globalChiSq sldMean (damp γ hγ0.le hγ1.le) = 1-γ := by
  have h : {r : ℝ | ∃ (σ : DensityMatrix 2) (hσ : σ.mat.PosDef),
      r = etaChiSqSupport sldMean (damp γ hγ0.le hγ1.le) σ.mat hσ} = {1-γ} := by
    ext r
    constructor
    · rintro ⟨σ,hσ,rfl⟩
      exact etaChiSqSupport_damp_sld_universal hγ0 hγ1 σ hσ
    · rintro (hr : r = 1-γ)
      let σ : DensityMatrix 2 := ⟨diagQubit (1/2),
        (diagQubit_posDef (by norm_num) (by norm_num)).posSemidef,
        by simp [diagQubit, Matrix.trace, Fin.sum_univ_two]⟩
      have hσ : σ.mat.PosDef := diagQubit_posDef (by norm_num) (by norm_num)
      exact ⟨σ,hσ,hr.trans (etaChiSqSupport_damp_sld_universal hγ0 hγ1 σ hσ).symm⟩
  rw [globalChiSq, h, csSup_singleton]

theorem wy_twoCopy_violation_eventually {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1/2) :
    ∀ᶠ p in 𝓝[<] (1 : ℝ), ∃ (hp0 : 0 < p) (hp1 : p < 1),
      etaChiSq wyMean (damp γ hγ0.le (by linarith)) (diagQubit p)
        (diagQubit_posDef hp0 hp1) (damp_diagQubit_posDef hγ0 (by linarith) hp0 hp1) <
      etaChiSq wyMean (channelPower (damp γ hγ0.le (by linarith)) 2)
        (matKronPower (diagQubit p) 2) (matKronPower_diagQubit_posDef hp0 hp1 2)
        (dampPower_diagQubit_posDef hγ0 (by linarith) hp0 hp1 2) := by
  have he := (wySingleCopy_tendsto γ hγ0 (by linarith)).eventually
    (Iio_mem_nhds (wy_twoCopy_boundary_strict γ hγ0 hγ1))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,he] with p hp h
  refine ⟨hp.1,hp.2,?_⟩
  rw [etaChiSq_damp_wy_eq_wySingleCopy hγ0 (by linarith) hp.1 hp.2]
  exact lt_of_lt_of_le h (etaChiSq_dampPower_wy_twoCopy_lb_uncond hγ0 (by linarith) hp.1 hp.2)

theorem wy_nCopy_liminf {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {n : ℕ} (hn : 1 ≤ n) :
    (1 + (Real.sqrt (γ/(1-γ)))^n)^(-2 : ℤ) ≤
      liminf (fun p => if hp : 0 < p ∧ p < 1 then
        etaChiSq wyMean (channelPower (damp γ hγ0.le hγ1.le) n)
          (matKronPower (diagQubit p) n) (matKronPower_diagQubit_posDef hp.1 hp.2 n)
          (dampPower_diagQubit_posDef hγ0 hγ1 hp.1 hp.2 n) else 0) (𝓝[<] (1 : ℝ)) := by
  refine le_of_forall_lt_imp_le_of_dense fun b hb => le_liminf_of_le ?_ ?_
  · apply isCoboundedUnder_ge_of_eventually_le _ (x := 1)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
    rw [dite_eq_left (show 0 < p ∧ p < 1 from hp)]
    refine Real.sSup_le ?_ zero_le_one
    rintro _ ⟨X,hX,_,hne,rfl⟩
    exact (div_le_one (petzPrimalNormSq_pos_of_ne_zero _ _ hne)).mpr
      (wyMonotoneMean.dpi _ _ _ _ X hX)
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one, (wyCoherenceRatio_limit hγ0 hγ1 hn).eventually
      (Ioi_mem_nhds hb)] with p hp h
    rw [dite_eq_left (show 0 < p ∧ p < 1 from hp)]
    exact (le_of_lt h).trans (etaChiSq_dampPower_wy_nCopy_lb_uncond hγ0 hγ1 hp.1 hp.2 hn)

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
