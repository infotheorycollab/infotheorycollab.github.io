import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GaussV

/-!
# Lemma 1 for the actual Gaussian minimax risk, and the concrete `GaussianRiskModel`
-/

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Filter Topology ProbabilityTheory Matrix WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Real-valued `V(Σ)`; `V` is finite on positive definite matrices by `gaussV_ne_top`. -/
noncomputable def VR (S : Matrix ι ι ℝ) : ℝ := (gaussV S).toReal

/-- Precision parametrization `g(A) = V(A⁻¹)`. -/
noncomputable def gR (A : Matrix ι ι ℝ) : ℝ := VR A⁻¹

/-- The constant `V₁ = V([1])` as a real number. -/
noncomputable def V1 : ℝ := V1e.toReal

lemma ofReal_VR {S : Matrix ι ι ℝ} (hS : S.PosDef) : ENNReal.ofReal (VR S) = gaussV S :=
  ENNReal.ofReal_toReal (gaussV_ne_top hS)

lemma ofReal_V1 : ENNReal.ofReal V1 = V1e := ENNReal.ofReal_toReal V1e_ne_top

lemma VR_nonneg (S : Matrix ι ι ℝ) : 0 ≤ VR S := ENNReal.toReal_nonneg

theorem V1_ge : Real.log 2 / 4 ≤ V1 :=
  (ENNReal.ofReal_le_iff_le_toReal V1e_ne_top).mp V1e_ge

theorem V1_le_two : V1 ≤ 2 := by
  have := ENNReal.toReal_mono (by norm_num) V1e_le_two
  simpa [V1] using this

lemma V1_pos : 0 < V1 := ENNReal.toReal_pos V1e_pos.ne' V1e_ne_top

theorem VR_mono {S S' : Matrix ι ι ℝ} (hS : S.PosDef) (hS' : S'.PosDef) (h : (S' - S).PosSemidef) :
    VR S ≤ VR S' :=
  ENNReal.toReal_mono (gaussV_ne_top hS') (gaussV_mono hS.posSemidef h)

theorem VR_scale {S : Matrix ι ι ℝ} (hS : S.PosDef) {c : ℝ} (hc : 0 < c) :
    VR (c • S) = Real.sqrt c * VR S := by
  unfold VR
  rw [gaussV_scale hS.posSemidef hc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

theorem VR_submatrix {S : Matrix ι ι ℝ} (hS : S.PosDef) (e : κ ≃ ι) :
    VR (S.submatrix e e) = VR S := by
  unfold VR; rw [gaussV_submatrix hS.posSemidef]

theorem gR_antitone {A₁ A₂ : Matrix ι ι ℝ} (h₁ : A₁.PosDef) (h₂ : A₂.PosDef)
    (h : (A₂ - A₁).PosSemidef) : gR A₂ ≤ gR A₁ :=
  VR_mono h₂.inv h₁.inv (inv_sub_inv_posSemidef h₁ h₂ h)

lemma inv_smul_pos {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  refine inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), mul_inv_cancel₀ hc.ne', one_smul]

theorem gR_scale {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    gR (c • A) = (Real.sqrt c)⁻¹ * gR A := by
  unfold gR
  rw [inv_smul_pos hA hc, VR_scale hA.inv (inv_pos.mpr hc), Real.sqrt_inv]

theorem gR_submatrix {A : Matrix ι ι ℝ} (hA : A.PosDef) (e : κ ≃ ι) :
    gR (A.submatrix e e) = gR A := by
  unfold gR
  rw [← VR_submatrix hA.inv e, Matrix.inv_submatrix_equiv]

theorem gR_lower {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    V1 * ∑ i, (Real.sqrt (A i i))⁻¹ ≤ gR A := by
  have h := ENNReal.toReal_mono (gaussV_ne_top hA.inv) (sum_le_gaussV hA)
  rw [ENNReal.toReal_sum fun i _ => scalarV_ne_top (inv_pos.mpr hA.diag_pos)] at h
  refine le_trans (le_of_eq ?_) h
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scalarV_eq (inv_pos.mpr hA.diag_pos), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sqrt_inv, mul_comm]; rfl

theorem gR_upper {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    gR A ≤ V1 * ∑ i, Real.sqrt (A⁻¹ i i) := by
  have hd : ∀ i, 0 < A⁻¹ i i := fun i => hA.inv.diag_pos
  have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => scalarV_ne_top (hd i))
    (gaussV_le_sum hA.inv.posSemidef)
  rw [ENNReal.toReal_sum fun i _ => scalarV_ne_top (hd i)] at h
  refine h.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scalarV_eq (hd i), ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), mul_comm]
  rfl

/-- **The actual Gaussian minimax risk satisfies every field of the interface** (Lemma 1). -/
noncomputable def gaussModel : GaussianRiskModel where
  g := fun _ A => gR A
  V₁ := V1
  V₁_eq := by simp [gR, VR, V1, V1e]
  V₁_lower := V1_ge
  V₁_upper := V1_le_two
  mono := gR_antitone
  scale := fun hA hc => gR_scale hA hc
  perm := fun π hA => gR_submatrix hA π
  lower_bound := gR_lower
  upper_bound := gR_upper

@[simp] lemma gaussModel_g (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) : gaussModel.g d A = gR A := rfl
@[simp] lemma gaussModel_V₁ : gaussModel.V₁ = V1 := rfl

theorem gR_one : gR (1 : Matrix ι ι ℝ) = Fintype.card ι * V1 := by
  have hlo := gR_lower (PosDef.one : (1 : Matrix ι ι ℝ).PosDef)
  have hhi := gR_upper (PosDef.one : (1 : Matrix ι ι ℝ).PosDef)
  rw [inv_one] at hhi
  simp only [Matrix.one_apply_eq, Real.sqrt_one, inv_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hlo hhi
  linarith

lemma VR_pos [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) : 0 < VR S := by
  have h := gR_lower hS.inv
  rw [gR, nonsing_inv_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')] at h
  refine lt_of_lt_of_le (mul_pos V1_pos ?_) h
  exact Finset.sum_pos (fun i _ => inv_pos.mpr (Real.sqrt_pos.mpr hS.inv.diag_pos)) Finset.univ_nonempty

/-! ### Continuity -/

/-- Loewner sandwich in a neighbourhood of a positive definite matrix. -/
lemma eventually_sandwich {S : Matrix ι ι ℝ} (hS : S.PosDef) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ S' in 𝓝 S, S'.IsHermitian →
      (S' - (1 - γ) • S).PosSemidef ∧ ((1 + γ) • S - S').PosSemidef := by
  let T : ℝ := ∑ i, S⁻¹ i i
  have hdiag : ∀ i, 0 ≤ S⁻¹ i i := fun i => hS.inv.posSemidef.diag_nonneg
  have hx : ∀ (x : ι → ℝ) i, x i ^ 2 ≤ T * (x ⬝ᵥ S *ᵥ x) := by
    intro x i
    have h1 := sq_le_diag_mul hS.inv i x
    rw [nonsing_inv_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')] at h1
    have h2 : 0 ≤ x ⬝ᵥ S *ᵥ x := by simpa using hS.posSemidef.dotProduct_mulVec_nonneg x
    exact h1.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => hdiag i) (Finset.mem_univ i)) h2)
  have hcont : Continuous fun S' : Matrix ι ι ℝ => (∑ i, ∑ j, |S' i j - S i j|) * T := by
    fun_prop
  have hev : ∀ᶠ S' in 𝓝 S, (∑ i, ∑ j, |S' i j - S i j|) * T < γ := by
    have := hcont.tendsto S
    simp only [sub_self, abs_zero, Finset.sum_const_zero, zero_mul] at this
    exact this.eventually (gt_mem_nhds hγ)
  filter_upwards [hev] with S' h hH
  have hq : ∀ x : ι → ℝ, |x ⬝ᵥ (S' - S) *ᵥ x| ≤ γ * (x ⬝ᵥ S *ᵥ x) := by
    intro x
    have h2 : 0 ≤ x ⬝ᵥ S *ᵥ x := by simpa using hS.posSemidef.dotProduct_mulVec_nonneg x
    have h3 : x ⬝ᵥ (S' - S) *ᵥ x = ∑ i, ∑ j, (S' i j - S i j) * (x i * x j) := by
      simp only [dotProduct, mulVec, Finset.mul_sum, Matrix.sub_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h3]
    calc |∑ i, ∑ j, (S' i j - S i j) * (x i * x j)|
        ≤ ∑ i, ∑ j, |S' i j - S i j| * (T * (x ⬝ᵥ S *ᵥ x)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_le]
          constructor <;> nlinarith [hx x i, hx x j, sq_nonneg (x i - x j), sq_nonneg (x i + x j)]
      _ = ((∑ i, ∑ j, |S' i j - S i j|) * T) * (x ⬝ᵥ S *ᵥ x) := by
          simp only [← Finset.sum_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h.le h2
  constructor
  · refine PosSemidef.of_dotProduct_mulVec_nonneg (hH.sub ?_) fun x => ?_
    · exact hS.isHermitian.smul (IsSelfAdjoint.all _)
    · have h4 := (abs_le.mp (hq x)).1
      rw [star_trivial]
      simp only [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] at h4 ⊢
      linarith
  · refine PosSemidef.of_dotProduct_mulVec_nonneg (IsHermitian.sub ?_ hH) fun x => ?_
    · exact hS.isHermitian.smul (IsSelfAdjoint.all _)
    · have h4 := (abs_le.mp (hq x)).2
      rw [star_trivial]
      simp only [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] at h4 ⊢
      linarith

/-- `V` is continuous on positive definite matrices. -/
theorem VR_continuousOn : ContinuousOn (VR : Matrix ι ι ℝ → ℝ) {S | S.PosDef} := by
  intro S hS
  have hS' : S.PosDef := hS
  rw [ContinuousWithinAt, tendsto_order]
  have hc1 : Tendsto (fun γ : ℝ => Real.sqrt (1 - γ) * VR S) (𝓝[>] 0) (𝓝 (VR S)) := by
    have : Continuous fun γ : ℝ => Real.sqrt (1 - γ) * VR S := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hc2 : Tendsto (fun γ : ℝ => Real.sqrt (1 + γ) * VR S) (𝓝[>] 0) (𝓝 (VR S)) := by
    have : Continuous fun γ : ℝ => Real.sqrt (1 + γ) * VR S := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  constructor
  · intro a ha
    obtain ⟨γ, h1, h2⟩ := ((hc1.eventually (lt_mem_nhds ha)).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_sandwich hS' h2.1),
      self_mem_nhdsWithin] with S'' h3 h4
    have h4' : S''.PosDef := h4
    have hpos : 0 < 1 - γ := by linarith [h2.2]
    refine h1.trans_le ?_
    rw [← VR_scale hS' hpos]
    exact VR_mono (hS'.smul hpos) h4' (h3 h4'.isHermitian).1
  · intro a ha
    obtain ⟨γ, h1, h2⟩ := ((hc2.eventually (gt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    have h2' : 0 < γ := h2
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_sandwich hS' h2'),
      self_mem_nhdsWithin] with S'' h3 h4
    have h4' : S''.PosDef := h4
    refine lt_of_le_of_lt ?_ h1
    rw [← VR_scale hS' (by linarith : 0 < 1 + γ)]
    exact VR_mono h4' (hS'.smul (by linarith)) (h3 h4'.isHermitian).2

lemma continuousOn_inv_posDef :
    ContinuousOn (fun A : Matrix ι ι ℝ => A⁻¹) {A | A.PosDef} := by
  intro A hA
  have hA' : A.PosDef := hA
  have h1 : (fun A : Matrix ι ι ℝ => A⁻¹) = fun A => (A.det)⁻¹ • A.adjugate := by
    funext A; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h1]
  refine ContinuousAt.continuousWithinAt ?_
  exact ((Continuous.matrix_det continuous_id).continuousAt.inv₀ hA'.det_pos.ne').smul
    (Continuous.matrix_adjugate continuous_id).continuousAt

/-- `g` is continuous on positive definite matrices. -/
theorem gR_continuousOn : ContinuousOn (gR : Matrix ι ι ℝ → ℝ) {A | A.PosDef} :=
  VR_continuousOn.comp continuousOn_inv_posDef fun _ hA => PosDef.inv hA

/-! ### Compact exhaustion -/

lemma gaussVT_mono (S : Matrix ι ι ℝ) : Monotone fun T => gaussVT T S := by
  intro T T' h
  exact mmx_comp_le (P := fun h : {h : ι → ℝ // ∀ i, 0 ≤ h i ∧ h i ≤ T'} => gN h.1 S)
    (H := fun h => h.1) (fun h : {h : ι → ℝ // ∀ i, 0 ≤ h i ∧ h i ≤ T} =>
      (⟨h.1, fun i => ⟨(h.2 i).1, (h.2 i).2.trans ‹T ≤ T'›⟩⟩ : {h : ι → ℝ // ∀ i, 0 ≤ h i ∧ h i ≤ T'}))

lemma gaussVT_le (S : Matrix ι ι ℝ) (T : ℝ) : gaussVT T S ≤ gaussV S :=
  mmx_comp_le (P := fun h : Cone ι => gN h.1 S) (H := fun h => h.1)
    (fun h : {h : ι → ℝ // ∀ i, 0 ≤ h i ∧ h i ≤ T} => (⟨h.1, fun i => (h.2 i).1⟩ : Cone ι))

/-- `V_T ↑ V`. -/
theorem gaussVT_tendsto {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Tendsto (fun T => gaussVT T S) atTop (𝓝 (gaussV S)) := by
  have h1 : ⨆ T, gaussVT T S = gaussV S := by
    refine le_antisymm (iSup_le (gaussVT_le S)) ?_
    rw [gaussV_eq_iSup_bayes hS]
    refine iSup_le fun N => iSup_le fun θ => iSup_le fun w => iSup_le fun hw => ?_
    let T : ℝ := ∑ j, ∑ i, (θ j).1 i
    have hT : ∀ j i, (θ j).1 i ≤ T := by
      intro j i
      have a1 : (θ j).1 i ≤ ∑ i, (θ j).1 i :=
        Finset.single_le_sum (fun i _ => (θ j).2 i) (Finset.mem_univ i)
      have a2 : ∑ i, (θ j).1 i ≤ T := Finset.single_le_sum (f := fun j => ∑ i, (θ j).1 i)
        (fun j _ => Finset.sum_nonneg fun i _ => (θ j).2 i) (Finset.mem_univ j)
      exact a1.trans a2
    refine le_trans ?_ (le_iSup (fun T => gaussVT T S) T)
    exact bayes_le_mmx (P := fun h : {h : ι → ℝ // ∀ i, 0 ≤ h i ∧ h i ≤ T} => gN h.1 S)
      (H := fun h => h.1) (fun j => ⟨(θ j).1, fun i => ⟨(θ j).2 i, hT j i⟩⟩) w hw
  rw [← h1]
  exact tendsto_atTop_iSup (gaussVT_mono S)

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
