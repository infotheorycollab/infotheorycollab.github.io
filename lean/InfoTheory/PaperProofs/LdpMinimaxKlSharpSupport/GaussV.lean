import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GaussLaw
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.ExperimentProduct
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GaussianRisk

/-!
# The boundary Gaussian minimax risk `V(Σ)` and its structural properties (Lemma 1)
-/

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Filter Topology ProbabilityTheory Matrix WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The parameter cone `[0,∞)^ι`. -/
abbrev Cone (ι : Type*) := {h : ι → ℝ // ∀ i, 0 ≤ h i}

/-- **Boundary Gaussian minimax risk** `V(Σ)`: infimum over measurable positive rules of the
supremum over `h ∈ [0,∞)^ι` of the expected generalized KL loss under `N(h, Σ)`. -/
noncomputable def gaussV (S : Matrix ι ι ℝ) : ℝ≥0∞ :=
  mmx (fun h : Cone ι => gN h.1 S) (fun h => h.1)

/-- Restriction of the parameter set to `[0,T]^ι`. -/
noncomputable def gaussVT (T : ℝ) (S : Matrix ι ι ℝ) : ℝ≥0∞ :=
  mmx (fun h : {h : ι → ℝ // ∀ i, 0 ≤ h i ∧ h i ≤ T} => gN h.1 S) (fun h => h.1)

/-- The scalar constant `V₁ = V([1])`. -/
noncomputable def V1e : ℝ≥0∞ := gaussV (1 : Matrix (Fin 1) (Fin 1) ℝ)

theorem gaussV_mono {S S' : Matrix ι ι ℝ} (hS : S.PosSemidef) (h : (S' - S).PosSemidef) :
    gaussV S ≤ gaussV S' := by
  have hT : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      (toLp 2 ((1 : Matrix ι ι ℝ) *ᵥ p.1.ofLp + 0 + p.2.ofLp) : EuclideanSpace ℝ ι)) := by
    have : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      (toLp 2 ((1 : Matrix ι ι ℝ) *ᵥ p.1.ofLp + 0 + p.2.ofLp) : EuclideanSpace ℝ ι)) := by fun_prop
    exact this.measurable
  refine mmx_le_of_sim (ρ := gN 0 (S' - S)) hT (fun θ => θ.2) fun θ => ?_
  rw [gN_sim hS h]
  simp

/-- Risk scaling for a diagonal change of variables is used only with scalar matrices here. -/
theorem gaussV_smul {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {c : ℝ} (hc : 0 < c) :
    gaussV (c ^ 2 • S) = ENNReal.ofReal c * gaussV S := by
  have key : ∀ {S : Matrix ι ι ℝ}, S.PosSemidef → ∀ {c : ℝ}, 0 < c →
      gaussV (c ^ 2 • S) ≤ ENNReal.ofReal c * gaussV S := by
    intro S hS c hc
    let σ : Cone ι → Cone ι := fun h => ⟨fun i => c * h.1 i, fun i => mul_nonneg hc.le (h.2 i)⟩
    have hσ : Function.Surjective σ := fun h =>
      ⟨⟨fun i => c⁻¹ * h.1 i, fun i => mul_nonneg (inv_nonneg.mpr hc.le) (h.2 i)⟩, by
        ext i; simp [σ, hc.ne']⟩
    unfold gaussV
    rw [← mmx_comp_eq hσ, ← mmx_smul hc]
    have hT : Continuous (fun x : EuclideanSpace ℝ ι =>
      (toLp 2 ((c⁻¹ • (1 : Matrix ι ι ℝ)) *ᵥ x.ofLp + 0) : EuclideanSpace ℝ ι)) := by fun_prop
    refine mmx_le_of_map hT.measurable fun h => ?_
    rw [gN_map (hS.smul (sq_nonneg c))]
    congr 1
    · ext i; simp [σ, smul_mulVec, hc.ne']
    · ext i j; simp [hc.ne']; field_simp
  refine le_antisymm (key hS hc) ?_
  have h2 := key (hS.smul (sq_nonneg c)) (inv_pos.mpr hc)
  have h3 : c⁻¹ ^ 2 • (c ^ 2 • S) = S := by
    rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_smul]
  rw [h3] at h2
  calc ENNReal.ofReal c * gaussV S
      ≤ ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * gaussV (c ^ 2 • S)) := by gcongr
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne']; simp

theorem gaussV_scale {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {c : ℝ} (hc : 0 < c) :
    gaussV (c • S) = ENNReal.ofReal (Real.sqrt c) * gaussV S := by
  rw [← gaussV_smul hS (Real.sqrt_pos.mpr hc), Real.sq_sqrt hc.le]

omit [DecidableEq κ] in
lemma select_mulVec (f : κ → ι) (u : ι → ℝ) :
    (Matrix.of fun a j => if j = f a then (1 : ℝ) else 0) *ᵥ u = fun a => u (f a) := by
  ext a; simp [mulVec, dotProduct]

omit [DecidableEq κ] in
lemma select_conj (f : κ → ι) (S : Matrix ι ι ℝ) :
    (Matrix.of fun a j => if j = f a then (1 : ℝ) else 0) * S *
      (Matrix.of fun a j => if j = f a then (1 : ℝ) else 0)ᵀ = S.submatrix f f := by
  ext a b
  simp [Matrix.mul_apply, transpose_apply]

/-- Selecting (and possibly repeating) coordinates of a Gaussian vector. -/
lemma gN_select {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (m : ι → ℝ) (f : κ → ι) :
    (gN m S).map (fun x => (toLp 2 (fun a => x.ofLp (f a)) : EuclideanSpace ℝ κ)) =
      gN (fun a => m (f a)) (S.submatrix f f) := by
  have h := gN_map hS (Matrix.of fun a j => if j = f a then (1 : ℝ) else 0) m 0
  simpa only [select_mulVec, add_zero, select_conj] using h

theorem gaussV_submatrix_le {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (e : κ ≃ ι) :
    gaussV (S.submatrix e e) ≤ gaussV S := by
  let σ : Cone κ → Cone ι := fun h => ⟨fun i => h.1 (e.symm i), fun i => h.2 _⟩
  have hT : Continuous (fun x : EuclideanSpace ℝ κ =>
      (toLp 2 (fun i => x.ofLp (e.symm i)) : EuclideanSpace ℝ ι)) := by fun_prop
  have h1 : gaussV (S.submatrix e e) ≤
      mmx (fun h : Cone κ => gN (σ h).1 S) (fun h => h.1) := by
    refine mmx_le_of_map hT.measurable fun h => ?_
    rw [gN_select (hS.submatrix e)]
    have : (S.submatrix e e).submatrix e.symm e.symm = S := by
      ext i j; simp only [submatrix_apply, Equiv.apply_symm_apply]
    rw [this]
  have h2 : mmx (fun h : Cone κ => gN (σ h).1 S) (fun h j => (σ h).1 (e j)) ≤
      mmx (fun h : Cone κ => gN (σ h).1 S) (fun h => (σ h).1) :=
    mmx_target_le (fun h => (σ h).2) e e.injective
  have h3 : (fun (h : Cone κ) (j : κ) => (σ h).1 (e j)) = fun h => h.1 := by
    funext h j; simp only [σ, Equiv.symm_apply_apply]
  have h4 : mmx (fun h : Cone κ => gN (σ h).1 S) (fun h => (σ h).1) ≤ gaussV S :=
    mmx_comp_le (P := fun h : Cone ι => gN h.1 S) (H := fun h : Cone ι => h.1) σ
  rw [h3] at h2
  exact h1.trans (h2.trans h4)

theorem gaussV_submatrix {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (e : κ ≃ ι) :
    gaussV (S.submatrix e e) = gaussV S := by
  refine le_antisymm (gaussV_submatrix_le hS e) ?_
  have := gaussV_submatrix_le (hS.submatrix e) e.symm
  simpa using this

/-! ### Scalar reduction -/

/-- The scalar experiment with variance `s`. -/
noncomputable def scalarV (s : ℝ) : ℝ≥0∞ :=
  mmx (fun h : Cone (Fin 1) => gN h.1 (s • (1 : Matrix (Fin 1) (Fin 1) ℝ))) (fun h => h.1)

lemma scalarV_eq {s : ℝ} (hs : 0 < s) : scalarV s = ENNReal.ofReal (Real.sqrt s) * V1e :=
  gaussV_scale PosSemidef.one hs

/-- Coordinate marginal of a Gaussian. -/
lemma gN_marginal {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (m : ι → ℝ) (i : ι) :
    (gN m S).map (fun x => (toLp 2 (fun _ => x.ofLp i) : EuclideanSpace ℝ (Fin 1))) =
      gN (fun _ => m i) (S i i • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  rw [gN_select hS m fun _ : Fin 1 => i]
  congr 1
  ext a b
  rw [Subsingleton.elim a b]; simp

/-- Upper scalar bound in Lemma 1(3). -/
theorem gaussV_le_sum {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    gaussV S ≤ ∑ i, scalarV (S i i) := by
  refine (mmx_le_sum fun θ => θ.2).trans (Finset.sum_le_sum fun i _ => ?_)
  let σ : Cone ι → Cone (Fin 1) := fun h => ⟨fun _ => h.1 i, fun _ => h.2 i⟩
  have hT : Continuous (fun x : EuclideanSpace ℝ ι =>
    (toLp 2 (fun _ => x.ofLp i) : EuclideanSpace ℝ (Fin 1))) := by fun_prop
  have h1 : mmx (fun h : Cone ι => gN h.1 S) (fun h (_ : Fin 1) => h.1 i) ≤ scalarV (S i i) := by
    refine (mmx_le_of_map (P' := fun h : Cone ι => gN (σ h).1 (S i i • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      hT.measurable fun h => (gN_marginal hS h.1 i).symm).trans ?_
    exact mmx_comp_le σ (P := fun h : Cone (Fin 1) =>
      gN h.1 (S i i • (1 : Matrix (Fin 1) (Fin 1) ℝ))) (H := fun h => h.1)
  refine le_trans ?_ h1
  exact mmx_target_le (P := fun h : Cone ι => gN h.1 S) (H := fun h (_ : Fin 1) => h.1 i)
    (fun h _ => h.2 i) (fun _ : Unit => (0 : Fin 1)) (fun _ _ _ => rfl)

/-! ### Bounds on `V₁` -/

lemma ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have hp : Integrable (fun x => max (f x) 0) μ := hf.pos_part
  calc ENNReal.ofReal (∫ x, f x ∂μ) ≤ ENNReal.ofReal (∫ x, max (f x) 0 ∂μ) :=
        ENNReal.ofReal_le_ofReal (integral_mono hf hp fun x => le_max_left _ _)
    _ = ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun x => le_max_right _ _)
    _ = _ := lintegral_congr fun x => by simp


lemma lintegral_sq_dev {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (h : ι → ℝ) (i : ι) :
    ∫⁻ x, ENNReal.ofReal ((x.ofLp i - h i) ^ 2) ∂(gN h S) = ENNReal.ofReal (S i i) := by
  have h1 := (measurePreserving_eval_multivariateGaussian (μ := toLp 2 h) hS (i := i))
  have hm : Measurable fun y : ℝ => ENNReal.ofReal ((y - h i) ^ 2) := by fun_prop
  have h2 := h1.lintegral_comp hm
  unfold gN
  rw [h2]
  have hint : Integrable (fun y => (y - h i) ^ 2) (gaussianReal (h i) (S i i).toNNReal) :=
    ((memLp_id_gaussianReal 2).sub (memLp_const (h i))).integrable_sq
  rw [show (toLp 2 h : EuclideanSpace ℝ ι).ofLp i = h i from rfl,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => sq_nonneg _)]
  congr 1
  have h3 := variance_id_gaussianReal (μ := h i) (v := (S i i).toNNReal)
  rw [variance_eq_integral measurable_id.aemeasurable] at h3
  simp only [id, integral_id_gaussianReal] at h3
  rw [h3, Real.coe_toNNReal _ (hS.diag_nonneg)]

lemma phi_max_one_le {h x : ℝ} (hh : 0 ≤ h) : phi h (max 1 x) ≤ (x - h) ^ 2 + 1 := by
  have h1 : (1 : ℝ) ≤ max 1 x := le_max_left _ _
  refine (phi_le_quad hh (by linarith)).trans ?_
  refine (div_le_self (sq_nonneg _) h1).trans ?_
  rcases le_total 1 x with h2 | h2
  · rw [max_eq_right h2]; nlinarith
  · rw [max_eq_left h2]
    rcases le_total h 1 with h3 | h3
    · nlinarith [sq_nonneg (x - h)]
    · nlinarith

theorem V1e_le_two : V1e ≤ 2 := by
  let v : Rule (EuclideanSpace ℝ (Fin 1)) (Fin 1) := ⟨fun x i => max 1 (x.ofLp i),
    measurable_pi_iff.mpr fun i => by fun_prop, fun x i => lt_max_of_lt_left one_pos⟩
  refine (mmx_le_risk v).trans (iSup_le fun θ => ?_)
  calc mRisk (gN θ.1 1) θ.1 v.1
      ≤ ∫⁻ x, (ENNReal.ofReal ((x.ofLp 0 - θ.1 0) ^ 2) + 1) ∂(gN θ.1 1) := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sq_nonneg _) zero_le_one]
        refine ENNReal.ofReal_le_ofReal ?_
        simpa [loss, v] using phi_max_one_le (x := x.ofLp 0) (θ.2 0)
    _ = 2 := by
        rw [lintegral_add_right _ measurable_const, lintegral_sq_dev PosSemidef.one]
        norm_num

lemma min_one_ge {L : ℝ} (hL : 0 ≤ L) :
    Real.sqrt 3 * Real.sqrt L - (1 + L) / 2 ≤ min 1 L := by
  have h : Real.sqrt 3 * Real.sqrt L ≤ (3 + L) / 2 ∧ Real.sqrt 3 * Real.sqrt L ≤ (1 + 3 * L) / 2 := by
    rw [← Real.sqrt_mul (by norm_num)]
    constructor <;> apply Real.sqrt_le_iff.mpr <;> constructor <;> nlinarith [sq_nonneg (L - 3), sq_nonneg (3 * L - 1)]
  rcases le_total 1 L with h1 | h1
  · rw [min_eq_left h1]; linarith [h.1]
  · rw [min_eq_right h1]; linarith [h.2]

lemma overlap_const : (1 : ℝ) / 2 ≤ Real.sqrt 3 * Real.exp (-1 / 8) - 1 := by
  have h1 : Real.exp (-1 / 8) ≥ 7 / 8 := by
    have := Real.add_one_le_exp (-1 / 8 : ℝ); linarith
  have h3 : (1.7318 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  nlinarith

theorem V1e_ge : ENNReal.ofReal (Real.log 2 / 4) ≤ V1e := by
  refine le_iInf fun v => ?_
  let θ₀ : Cone (Fin 1) := ⟨0, fun _ => le_rfl⟩
  let θ₁ : Cone (Fin 1) := ⟨1, fun _ => zero_le_one⟩
  set s := ⨆ θ : Cone (Fin 1), mRisk (gN θ.1 1) θ.1 v.1
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hw : mRisk (gN θ₁.1 1) θ₁.1 v.1 =
      ∫⁻ x, ENNReal.ofReal (gLR 1 1 x * loss 1 (v.1 x)) ∂(gN (0 : Fin 1 → ℝ) 1) := by
    unfold mRisk
    rw [show θ₁.1 = 1 from rfl, gN_withDensity PosDef.one, lintegral_withDensity_eq_lintegral_mul _
      (continuous_gLR _ _).measurable.ennreal_ofReal (v.meas_loss _)]
    refine lintegral_congr fun x => ?_
    exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  have hexp : ∀ t : ℝ, Integrable (fun x : EuclideanSpace ℝ (Fin 1) => Real.exp (t * x.ofLp 0))
      (gN 0 1) ∧ ∫ x : EuclideanSpace ℝ (Fin 1), Real.exp (t * x.ofLp 0) ∂(gN 0 1) =
        Real.exp (t ^ 2 / 2) := by
    intro t
    have h1 := (measurePreserving_eval_multivariateGaussian
      (μ := toLp 2 (0 : Fin 1 → ℝ)) PosSemidef.one (i := 0))
    have hm : Measurable fun y : ℝ => Real.exp (t * y) := by fun_prop
    constructor
    · refine (h1.integrable_comp hm.aestronglyMeasurable).mpr ?_
      exact integrable_exp_mul_gaussianReal t
    · 
      have h3 : ∫ x : EuclideanSpace ℝ (Fin 1), Real.exp (t * x.ofLp 0) ∂(gN 0 1) =
          ∫ y, Real.exp (t * y) ∂(gaussianReal 0 1) := by
        have := (integral_map (μ := gN (0 : Fin 1 → ℝ) 1) h1.measurable.aemeasurable (φ := fun x : EuclideanSpace ℝ (Fin 1) => x.ofLp 0)
          (f := fun y : ℝ => Real.exp (t * y)) hm.aestronglyMeasurable)
        rw [gN, h1.map_eq] at this
        simpa [gN] using this.symm
      rw [h3]
      have h4 := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
      simpa [mgf] using h4
  have hL : ∀ x : EuclideanSpace ℝ (Fin 1), gLR 1 1 x = Real.exp (1 * x.ofLp 0) * Real.exp (-1/2) := by
    intro x; rw [← Real.exp_add]; unfold gLR; congr 1; simp [dotProduct]; ring
  have hsL : ∀ x : EuclideanSpace ℝ (Fin 1), Real.sqrt (gLR 1 1 x) =
      Real.exp (1/2 * x.ofLp 0) * Real.exp (-1/4) := by
    intro x
    rw [hL, ← Real.exp_add, ← Real.exp_add, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x =>
    (Real.sqrt 3 * Real.sqrt (gLR 1 1 x) - (1 + gLR 1 1 x) / 2) * Real.log 2
  have hf : f = fun x => (Real.sqrt 3 * (Real.exp (1/2 * x.ofLp 0) * Real.exp (-1/4)) -
      (1 + Real.exp (1 * x.ofLp 0) * Real.exp (-1/2)) / 2) * Real.log 2 := by
    funext x; simp only [f]; rw [hsL, hL]
  have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) =>
      (1 + Real.exp (1 * x.ofLp 0) * Real.exp (-1/2)) / 2) (gN 0 1) :=
    ((integrable_const 1).add ((hexp 1).1.mul_const _)).div_const 2
  have hfi : Integrable f (gN 0 1) := by
    rw [hf]
    exact ((((hexp (1/2)).1.mul_const _).const_mul _).sub hint2).mul_const _
  have hfv : ∫ x, f x ∂(gN 0 1) = (Real.sqrt 3 * Real.exp (-1/8) - 1) * Real.log 2 := by
    rw [hf, integral_mul_const, integral_sub (((hexp (1/2)).1.mul_const _).const_mul _) hint2,
      integral_const_mul,
      integral_mul_const, (hexp (1/2)).2, integral_div, integral_add (integrable_const 1)
      ((hexp 1).1.mul_const _), integral_mul_const, (hexp 1).2, ← Real.exp_add, ← Real.exp_add]
    norm_num
  have hmain : ENNReal.ofReal (Real.log 2 / 2) ≤ 2 * s := by
    calc ENNReal.ofReal (Real.log 2 / 2) ≤ ENNReal.ofReal (∫ x, f x ∂(gN 0 1)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hfv]; nlinarith [overlap_const]
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂(gN 0 1) := by
          exact ofReal_integral_le_lintegral hfi
      _ ≤ ∫⁻ x, (ENNReal.ofReal (loss 0 (v.1 x)) +
            ENNReal.ofReal (gLR 1 1 x * loss 1 (v.1 x))) ∂(gN (0 : Fin 1 → ℝ) 1) := by
          refine lintegral_mono fun x => ?_
          have hLp : 0 < gLR 1 1 x := Real.exp_pos _
          have p0 : 0 ≤ loss 0 (v.1 x) := loss_nonneg (fun _ => le_rfl) (v.pos x)
          have p1 : 0 ≤ loss 1 (v.1 x) := loss_nonneg (fun _ => zero_le_one) (v.pos x)
          rw [← ENNReal.ofReal_add p0 (mul_nonneg hLp.le p1)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := two_point_phi_ge (v.pos x 0)
          have e0 : loss 0 (v.1 x) = phi 0 (v.1 x 0) := by simp [loss]
          have e1 : loss 1 (v.1 x) = phi 1 (v.1 x 0) := by simp [loss]
          have hm := min_one_ge hLp.le
          calc f x ≤ min 1 (gLR 1 1 x) * Real.log 2 := mul_le_mul_of_nonneg_right hm hl2.le
            _ ≤ min 1 (gLR 1 1 x) * (loss 0 (v.1 x) + loss 1 (v.1 x)) := by
                refine mul_le_mul_of_nonneg_left ?_ (le_min zero_le_one hLp.le)
                rw [e0, e1]; linarith
            _ ≤ _ := by
                have := mul_le_mul_of_nonneg_right (min_le_left 1 (gLR 1 1 x)) p0
                have := mul_le_mul_of_nonneg_right (min_le_right 1 (gLR 1 1 x)) p1
                linarith
      _ = mRisk (gN θ₀.1 1) θ₀.1 v.1 + mRisk (gN θ₁.1 1) θ₁.1 v.1 := by
          rw [hw, lintegral_add_left (v.meas_loss _)]; rfl
      _ ≤ 2 * s := by
          rw [two_mul]
          exact add_le_add (le_iSup (fun θ : Cone (Fin 1) => mRisk (gN θ.1 1) θ.1 v.1) θ₀)
            (le_iSup (fun θ : Cone (Fin 1) => mRisk (gN θ.1 1) θ.1 v.1) θ₁)
  have h5 := ENNReal.div_le_of_le_mul' hmain
  refine le_trans (le_of_eq ?_) h5
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos two_pos]; congr 1; ring

lemma V1e_ne_top : V1e ≠ ∞ := ne_top_of_le_ne_top (by norm_num) V1e_le_two

lemma V1e_pos : 0 < V1e :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by have := Real.log_pos one_lt_two; positivity)) V1e_ge

lemma scalarV_ne_top {s : ℝ} (hs : 0 < s) : scalarV s ≠ ∞ := by
  rw [scalarV_eq hs]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top V1e_ne_top

lemma scalarV_pos {s : ℝ} (hs : 0 < s) : 0 < scalarV s := by
  rw [scalarV_eq hs]
  exact ENNReal.mul_pos (by simpa using Real.sqrt_pos.mpr hs) V1e_pos.ne'

theorem gaussV_ne_top {S : Matrix ι ι ℝ} (hS : S.PosDef) : gaussV S ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun _ _ => scalarV_ne_top hS.diag_pos)
    (gaussV_le_sum hS.posSemidef)

/-- Bayes representation in Lemma 1(2). -/
theorem gaussV_eq_iSup_bayes {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    gaussV S = ⨆ (N : ℕ) (θ : Fin N → Cone ι) (w : Fin N → ℝ≥0) (_ : ∑ j, w j = 1),
      bayes (fun j => gN (θ j).1 S) (fun j => (θ j).1) w :=
  mmx_eq_iSup_bayes ⟨0, fun _ => le_rfl⟩ (fun θ => gN_ac hS θ.1) fun θ => θ.2

lemma posDef_symm_dot {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (u v : ι → ℝ) :
    u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by
  have : Aᵀ = A := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hA
  rw [dotProduct_mulVec, ← mulVec_transpose, this, dotProduct_comm]

/-- Completing the square: `2 x·y - yᵀ A y ≤ xᵀ A⁻¹ x`. -/
lemma two_dot_sub_le {A : Matrix ι ι ℝ} (hA : A.PosDef) (x y : ι → ℝ) :
    2 * (x ⬝ᵥ y) - y ⬝ᵥ A *ᵥ y ≤ x ⬝ᵥ A⁻¹ *ᵥ x := by
  set z := A⁻¹ *ᵥ x
  have hAz : A *ᵥ z = x := by
    rw [mulVec_mulVec, mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_mulVec]
  have h1 : 0 ≤ (z - y) ⬝ᵥ A *ᵥ (z - y) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (z - y)
  have h2 : (z - y) ⬝ᵥ A *ᵥ (z - y) = x ⬝ᵥ z - 2 * (x ⬝ᵥ y) + y ⬝ᵥ A *ᵥ y := by
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, posDef_symm_dot hA.isHermitian z y, hAz]
    rw [dotProduct_comm z x, dotProduct_comm y x]; ring
  linarith

lemma sq_le_diag_mul {A : Matrix ι ι ℝ} (hA : A.PosDef) (i : ι) (x : ι → ℝ) :
    x i ^ 2 ≤ A i i * (x ⬝ᵥ A⁻¹ *ᵥ x) := by
  have hii : 0 < A i i := hA.diag_pos
  have h := two_dot_sub_le hA x ((x i / A i i) • Pi.single i (1 : ℝ))
  have h3 : (Pi.single i (1 : ℝ) : ι → ℝ) ⬝ᵥ A *ᵥ (Pi.single i (1 : ℝ)) = A i i := by simp
  have h4 : x ⬝ᵥ (Pi.single i (1 : ℝ) : ι → ℝ) = x i := by simp
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, h3, h4, smul_eq_mul] at h
  have h5 : 2 * (x i / A i i * x i) - x i / A i i * (x i / A i i * A i i) = x i ^ 2 / A i i := by
    field_simp; ring
  rw [h5, div_le_iff₀ hii] at h
  linarith

/-- Inversion reverses the Loewner order on positive definite matrices. -/
lemma inv_sub_inv_posSemidef {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (h : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (IsHermitian.sub hA.inv.isHermitian hB.inv.isHermitian) fun x => ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub]
  set y := B⁻¹ *ᵥ x
  have hBy : B *ᵥ y = x := by
    rw [mulVec_mulVec, mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), one_mulVec]
  have h1 := two_dot_sub_le hA x y
  have h2 : 0 ≤ y ⬝ᵥ (B - A) *ᵥ y := by simpa using h.dotProduct_mulVec_nonneg y
  rw [sub_mulVec, dotProduct_sub, hBy, dotProduct_comm y x] at h2
  linarith

/-- A scalar Gaussian with precision `A_ii` simulates `N(h, A⁻¹)` when the other coordinates of
`h` are known. -/
lemma gN_reveal {A : Matrix ι ι ℝ} (hA : A.PosDef) (i : ι) (m : ι → ℝ) (t : ℝ) :
    gN (Function.update m i t) A⁻¹ =
      ((gN (fun _ : Fin 1 => t) ((A i i)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))).prod
        (gN 0 (A⁻¹ - (A i i)⁻¹ • Matrix.of fun a b => if a = i ∧ b = i then (1 : ℝ) else 0))).map
      (fun p => (toLp 2 ((Matrix.of fun a (_ : Fin 1) => if a = i then (1 : ℝ) else 0) *ᵥ p.1.ofLp +
        Function.update m i 0 + p.2.ofLp) : EuclideanSpace ℝ ι)) := by
  have hii : 0 < A i i := hA.diag_pos
  have hPSD : (A⁻¹ - (A i i)⁻¹ • Matrix.of fun a b => if a = i ∧ b = i then (1 : ℝ) else 0).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · refine IsHermitian.sub hA.inv.isHermitian ?_
      ext a b; simp [conjTranspose_apply, and_comm]
    · have hform : (Matrix.of fun a b => if a = i ∧ b = i then (1 : ℝ) else 0) *ᵥ x =
          fun a => if a = i then x i else 0 := by
        ext a; by_cases ha : a = i <;> simp [mulVec, dotProduct, ha]
      rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, hform]
      have h5 : x ⬝ᵥ (fun a => if a = i then x i else 0) = x i ^ 2 := by simp [dotProduct, sq]
      have h6 := sq_le_diag_mul hA i x
      rw [h5, smul_eq_mul, sub_nonneg, inv_mul_le_iff₀ hii]
      exact h6
  rw [gN_sim (PosSemidef.one.smul (inv_nonneg.mpr hii.le)) hPSD]
  congr 1
  · ext a
    by_cases ha : a = i
    · subst ha; simp [mulVec, dotProduct]
    · simp [mulVec, dotProduct, ha]
  · have : (Matrix.of fun a (_ : Fin 1) => if a = i then (1 : ℝ) else 0) *
        ((A i i)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
        (Matrix.of fun a (_ : Fin 1) => if a = i then (1 : ℝ) else 0)ᵀ =
        (A i i)⁻¹ • Matrix.of fun a b => if a = i ∧ b = i then (1 : ℝ) else 0 := by
      ext a b
      by_cases ha : a = i <;> by_cases hb : b = i <;> simp [Matrix.mul_apply, transpose_apply, ha, hb]
    rw [this]; simp

/-- Lower scalar bound in Lemma 1(3). -/
theorem sum_le_gaussV {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∑ i, scalarV (A i i)⁻¹ ≤ gaussV A⁻¹ := by
  -- reduce to strict lower approximations by finite priors
  have hpos : ∀ i, 0 < (A i i)⁻¹ := fun i => inv_pos.mpr hA.diag_pos
  have key : ∀ β : ι → ℝ≥0∞, (∀ i, β i < scalarV (A i i)⁻¹) → ∑ i, β i ≤ gaussV A⁻¹ := by
    intro β hβ
    have hex : ∀ i, ∃ (N : ℕ) (θ : Fin N → Cone (Fin 1)) (w : Fin N → ℝ≥0), ∑ j, w j = 1 ∧
        β i < bayes (fun j => gN (θ j).1 ((A i i)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
          (fun j => (θ j).1) w := by
      intro i
      have h1 := hβ i
      rw [show scalarV (A i i)⁻¹ = gaussV ((A i i)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) from rfl,
        gaussV_eq_iSup_bayes (PosDef.one.smul (hpos i))] at h1
      simp only [lt_iSup_iff] at h1
      obtain ⟨N, θ, w, hw, h⟩ := h1
      exact ⟨N, θ, w, hw, h⟩
    choose N θ w hw hB using hex
    let h : ∀ i, Fin (N i) → ℝ := fun i j => (θ i j).1 0
    have h1 := sum_le_bayes_pi w hw h (fun i j => (θ i j).2 0)
      (fun J => gN (fun i => h i (J i)) A⁻¹) β (fun i J => by
        have hu : ∀ j, (fun l => h l (Function.update J i j l)) =
            Function.update (fun l => h l (J l)) i (h i j) := by
          intro j; ext l
          by_cases hl : l = i
          · subst hl; simp
          · simp [hl]
        refine (hB i).le.trans ?_
        have hθ : ∀ j, (θ i j).1 = fun _ => h i j := fun j => by ext a; fin_cases a; rfl
        have hT : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ ι =>
          (toLp 2 ((Matrix.of fun a (_ : Fin 1) => if a = i then (1 : ℝ) else 0) *ᵥ p.1.ofLp +
            Function.update (fun l => h l (J l)) i 0 + p.2.ofLp) : EuclideanSpace ℝ ι)) := by
          fun_prop
        refine (bayes_le_of_sim (ρ := gN 0 (A⁻¹ - (A i i)⁻¹ • Matrix.of fun a b =>
          if a = i ∧ b = i then (1 : ℝ) else 0)) hT.measurable (fun j => (θ i j).2) (w i)
          (P' := fun j => gN (fun l => h l (Function.update J i j l)) A⁻¹) fun j => ?_).trans ?_
        · rw [hu, gN_reveal hA, hθ]
        · refine le_iInf fun v => ?_
          let u : Rule (EuclideanSpace ℝ ι) (Fin 1) := ⟨fun x _ => v.1 x (),
            measurable_pi_iff.mpr fun _ => v.meas_i (), fun x _ => v.pos x ()⟩
          refine (bayes_le u).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
          rw [mRisk_eq_sum (fun _ => (θ i j).2 0) v, mRisk_eq_sum (θ i j).2 u]
          simp [u, h])
    refine h1.trans ?_
    exact bayes_le_mmx (J := ∀ i, Fin (N i)) (P := fun h : Cone ι => gN h.1 A⁻¹) (H := fun h => h.1)
      (fun J => ⟨fun i => h i (J i), fun i => (θ i (J i)).2 0⟩) _ (by
        rw [← Fintype.prod_sum fun i j => w i j]; simp [hw])
  · have h0 : ∀ i, scalarV (A i i)⁻¹ ≠ 0 ∧ scalarV (A i i)⁻¹ ≠ ∞ := fun i =>
      ⟨(scalarV_pos (hpos i)).ne', scalarV_ne_top (hpos i)⟩
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    let δ : ℝ≥0∞ := ε / (Fintype.card ι + 1 : ℝ≥0)
    have hδ : 0 < δ := by
      simp only [δ]
      rw [← ENNReal.coe_div (by positivity)]
      exact ENNReal.coe_pos.mpr (by positivity)
    have h2 := key (fun i => scalarV (A i i)⁻¹ - δ) fun i =>
      ENNReal.sub_lt_self (h0 i).2 (h0 i).1 hδ.ne'
    calc ∑ i, scalarV (A i i)⁻¹ ≤ ∑ i, ((scalarV (A i i)⁻¹ - δ) + δ) :=
          Finset.sum_le_sum fun i _ => le_tsub_add
      _ = ∑ i, (scalarV (A i i)⁻¹ - δ) + ∑ _i : ι, δ := Finset.sum_add_distrib
      _ ≤ gaussV A⁻¹ + ε := by
          gcongr
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [δ]
          rw [← ENNReal.coe_div (by positivity),
            ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
          push_cast
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [ε.coe_nonneg]

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
