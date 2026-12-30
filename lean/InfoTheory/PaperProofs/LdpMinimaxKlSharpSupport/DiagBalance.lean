import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GaussModel

/-!
# Lemma 4 (two-dimensional diagonal balancing) for the actual Gaussian minimax risk
-/

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Filter Topology ProbabilityTheory Matrix WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

section
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

lemma mRisk_mix_le {P : Measure Ω} {h : ι → ℝ} (hh : ∀ i, 0 ≤ h i) (v₁ v₂ : Rule Ω ι) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    mRisk P h (v₁.mix v₂ a b ha hb hab).1 ≤
      ENNReal.ofReal a * mRisk P h v₁.1 + ENNReal.ofReal b * mRisk P h v₂.1 := by
  calc mRisk P h (v₁.mix v₂ a b ha hb hab).1
      ≤ ∫⁻ x, (ENNReal.ofReal a * ENNReal.ofReal (loss h (v₁.1 x)) +
          ENNReal.ofReal b * ENNReal.ofReal (loss h (v₂.1 x))) ∂P := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add
          (mul_nonneg ha (loss_nonneg hh (v₁.pos x))) (mul_nonneg hb (loss_nonneg hh (v₂.pos x)))]
        exact ENNReal.ofReal_le_ofReal (loss_mix_le hh v₁ v₂ ha hb hab x)
    _ = _ := by
        rw [lintegral_add_left ((v₁.meas_loss h).const_mul _),
          lintegral_const_mul _ (v₁.meas_loss h), lintegral_const_mul _ (v₂.meas_loss h)]
        rfl
end

/-- Coordinate swap on `Fin 2`. -/
def sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1

@[simp] lemma sw_zero : sw 0 = 1 := by decide
@[simp] lemma sw_one : sw 1 = 0 := by decide

/-- For a swap-invariant covariance, a weighted loss with `w₀ w₁ = 1` is at least as hard as the
unweighted one. -/
theorem gaussV_le_weighted {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    (hsym : S.submatrix sw sw = S) {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) (hw1 : w 0 * w 1 = 1) :
    gaussV S ≤ mmx (fun h : Cone (Fin 2) => gN h.1 S) (fun h i => w i * h.1 i) := by
  refine le_iInf fun v => ?_
  set s := ⨆ h : Cone (Fin 2), mRisk (gN h.1 S) (fun i => w i * h.1 i) v.1
  have hmsw : Measurable fun x : EuclideanSpace ℝ (Fin 2) =>
      (toLp 2 (fun a => x.ofLp (sw a)) : EuclideanSpace ℝ (Fin 2)) := by
    have : Continuous fun x : EuclideanSpace ℝ (Fin 2) =>
      (toLp 2 (fun a => x.ofLp (sw a)) : EuclideanSpace ℝ (Fin 2)) := by fun_prop
    exact this.measurable
  let S' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x => toLp 2 fun a => x.ofLp (sw a)
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x => (w i)⁻¹ * v.1 x i
  have hum : ∀ i, Measurable (u i) := fun i => (v.meas_i i).const_mul _
  have hup : ∀ i x, 0 < u i x := fun i x => mul_pos (inv_pos.mpr (hw i)) (v.pos x i)
  let r : Fin 2 → (Fin 2 → ℝ) → ℝ≥0∞ := fun i h => ∫⁻ x, ENNReal.ofReal (phi (h i) (u i x)) ∂(gN h S)
  let U : Fin 2 → Rule (EuclideanSpace ℝ (Fin 2)) (Fin 2) := fun i =>
    ⟨fun x a => if a = i then u i x else u i (S' x), measurable_pi_iff.mpr fun a => by
      by_cases ha : a = i
      · simpa [ha] using hum i
      · simp only [ha, if_false]; exact (hum i).comp hmsw, fun x a => by
      by_cases ha : a = i <;> simp only [ha, if_true, if_false] <;> exact hup _ _⟩
  -- swap invariance
  have hswap : ∀ i (h : Fin 2 → ℝ), ∫⁻ x, ENNReal.ofReal (phi (h (sw i)) (u i (S' x))) ∂(gN h S) =
      r i (fun a => h (sw a)) := by
    intro i h
    have h1 := gN_select hS h sw
    rw [hsym] at h1
    simp only [r]
    rw [← h1, lintegral_map _ hmsw]
    exact ((measurable_phi _).comp (hum i)).ennreal_ofReal
  have hUr : ∀ i (h : Fin 2 → ℝ), (∀ a, 0 ≤ h a) →
      mRisk (gN h S) h (U i).1 = r i h + r i (fun a => h (sw a)) := by
    intro i h hh
    rw [mRisk_eq_sum hh (U i), Fin.sum_univ_two, ← hswap]
    fin_cases i
    · simp [U, r]
    · simp [U, r, add_comm]
  have hrs : ∀ h : Fin 2 → ℝ, (∀ a, 0 ≤ h a) →
      ENNReal.ofReal (w 0) * r 0 h + ENNReal.ofReal (w 1) * r 1 h ≤ s := by
    intro h hh
    refine le_trans (le_of_eq ?_)
      (le_iSup (fun h : Cone (Fin 2) => mRisk (gN h.1 S) (fun i => w i * h.1 i) v.1) ⟨h, hh⟩)
    rw [mRisk_eq_sum (fun i => mul_nonneg (hw i).le (hh i)) v, Fin.sum_univ_two]
    have e : ∀ i, ENNReal.ofReal (w i) * r i h =
        ∫⁻ x, ENNReal.ofReal (phi (w i * h i) (v.1 x i)) ∂(gN h S) := by
      intro i
      simp only [r]
      have hm : Measurable fun x => ENNReal.ofReal (phi (h i) (u i x)) :=
        ((measurable_phi _).comp (hum i)).ennreal_ofReal
      rw [← lintegral_const_mul _ hm]
      refine lintegral_congr fun x => ?_
      rw [← ENNReal.ofReal_mul (hw i).le, ← phi_homog (hw i)]
      congr 2
      simp only [u]
      rw [← mul_assoc, mul_inv_cancel₀ (hw i).ne', one_mul]
    rw [e, e]
  have hW : 0 < w 0 + w 1 := add_pos (hw 0) (hw 1)
  have hW2 : 2 ≤ w 0 + w 1 := by nlinarith [sq_nonneg (w 0 - w 1), hw 0, hw 1]
  have hab : w 0 / (w 0 + w 1) + w 1 / (w 0 + w 1) = 1 := by rw [← add_div, div_self hW.ne']
  refine (mmx_le_risk ((U 0).mix (U 1) _ _ (div_pos (hw 0) hW).le (div_pos (hw 1) hW).le hab)).trans
    (iSup_le fun h => ?_)
  refine (mRisk_mix_le h.2 _ _ _ _ _).trans ?_
  rw [hUr 0 h.1 h.2, hUr 1 h.1 h.2, ENNReal.ofReal_div_of_pos hW, ENNReal.ofReal_div_of_pos hW]
  have h1 := add_le_add (hrs h.1 h.2) (hrs (fun a => h.1 (sw a)) fun a => h.2 _)
  calc _ = (ENNReal.ofReal (w 0 + w 1))⁻¹ *
        ((ENNReal.ofReal (w 0) * r 0 h.1 + ENNReal.ofReal (w 1) * r 1 h.1) +
          (ENNReal.ofReal (w 0) * r 0 (fun a => h.1 (sw a)) +
            ENNReal.ofReal (w 1) * r 1 (fun a => h.1 (sw a)))) := by
        simp only [ENNReal.div_eq_inv_mul]; ring
    _ ≤ (ENNReal.ofReal (w 0 + w 1))⁻¹ * (s + s) := by gcongr
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (s + s) := by
        gcongr
        rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hW2
    _ = s := by
        rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

lemma posDef_two {x y c : ℝ} (hx : 0 < x) (hd : 0 < x * y - c ^ 2) :
    (!![x, c; c, y] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]
    have h1 : 0 < x * (v 0 * (x * v 0 + c * v 1) + v 1 * (c * v 0 + y * v 1)) := by
      have e : x * (v 0 * (x * v 0 + c * v 1) + v 1 * (c * v 0 + y * v 1)) =
          (x * v 0 + c * v 1) ^ 2 + (x * y - c ^ 2) * v 1 ^ 2 := by ring
      rw [e]
      by_cases h1 : v 1 = 0
      · have h0 : v 0 ≠ 0 := by
          intro h0; apply hv; ext i; fin_cases i <;> simp [h0, h1]
        rw [h1]; have := pow_pos (mul_pos hx hx) 1
        have h2 : 0 < (x * v 0) ^ 2 := by positivity
        nlinarith
      · have : 0 < v 1 ^ 2 := by positivity
        nlinarith [sq_nonneg (x * v 0 + c * v 1), mul_pos hd this]
    exact (mul_pos_iff_of_pos_left hx).mp h1

lemma posDef_two_iff {x y c : ℝ} (h : (!![x, c; c, y] : Matrix (Fin 2) (Fin 2) ℝ).PosDef) :
    0 < x ∧ 0 < y ∧ 0 < x * y - c ^ 2 := by
  have h0 := h.diag_pos (i := 0)
  have h1 := h.diag_pos (i := 1)
  have h2 := h.det_pos
  rw [det_fin_two_of] at h2
  exact ⟨by simpa using h0, by simpa using h1, by linarith [sq c]⟩

/-- **Lemma 4 (two-dimensional diagonal balancing).** -/
theorem gR_diag_balance {x y c : ℝ} (hA : (!![x, c; c, y] : Matrix (Fin 2) (Fin 2) ℝ).PosDef) :
    gR !![(x + y) / 2, c; c, (x + y) / 2] ≤ gR !![x, c; c, y] := by
  obtain ⟨hx, hy, hd⟩ := posDef_two_iff hA
  set q := Real.sqrt (x * y)
  have hq : 0 < q := Real.sqrt_pos.mpr (mul_pos hx hy)
  have hq2 : q ^ 2 = x * y := Real.sq_sqrt (mul_pos hx hy).le
  have hB : (!![q, c; c, q] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := posDef_two hq (by nlinarith)
  have hmq : q ≤ (x + y) / 2 := by nlinarith [sq_nonneg (x - y)]
  have hM : (!![(x + y) / 2, c; c, (x + y) / 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
    posDef_two (by linarith) (by nlinarith)
  have h1 : gR !![(x + y) / 2, c; c, (x + y) / 2] ≤ gR !![q, c; c, q] := by
    refine gR_antitone hB hM ?_
    have : (!![(x + y) / 2, c; c, (x + y) / 2] - !![q, c; c, q] : Matrix (Fin 2) (Fin 2) ℝ) =
        ((x + y) / 2 - q) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [this]
    exact PosSemidef.one.smul (by linarith)
  refine h1.trans ?_
  -- change of variables with `w = (w₀, w₁)`, `w₀² = y / q`, `w₁² = x / q`
  set w : Fin 2 → ℝ := ![Real.sqrt (q / x), Real.sqrt (q / y)]
  have w0 : w 0 = Real.sqrt (q / x) := rfl
  have w1 : w 1 = Real.sqrt (q / y) := rfl
  have hw : ∀ i, 0 < w i := by
    intro i; fin_cases i
    · exact Real.sqrt_pos.mpr (div_pos hq hx)
    · exact Real.sqrt_pos.mpr (div_pos hq hy)
  have hw01 : w 0 * w 1 = 1 := by
    rw [w0, w1, ← Real.sqrt_mul (div_pos hq hx).le, Real.sqrt_eq_one]
    rw [div_mul_div_comm, ← sq, hq2, div_self (mul_pos hx hy).ne']
  have hw0 : w 0 ^ 2 = q / x := Real.sq_sqrt (div_pos hq hx).le
  have hw1 : w 1 ^ 2 = q / y := Real.sq_sqrt (div_pos hq hy).le
  -- `B⁻¹ = W⁻¹ A⁻¹ W⁻¹`, i.e. `W B⁻¹ W = A⁻¹`
  have hinv : diagonal w * (!![q, c; c, q] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * (diagonal w)ᵀ =
      (!![x, c; c, y] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by
    have hA2 : diagonal w * !![x, c; c, y] * diagonal w = (!![q, c; c, q] : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagonal_mul, mul_diagonal]
      · have : w 0 * x * w 0 = x * w 0 ^ 2 := by ring
        rw [this, hw0]; field_simp
      · have : w 0 * c * w 1 = c * (w 0 * w 1) := by ring
        rw [this, hw01, mul_one]
      · have : w 1 * c * w 0 = c * (w 0 * w 1) := by ring
        rw [this, hw01, mul_one]
      · have : w 1 * y * w 1 = y * w 1 ^ 2 := by ring
        rw [this, hw1]; field_simp
    symm
    refine inv_eq_right_inv ?_
    have hWW : diagonal w * diagonal (fun i => (w i)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; exact mul_inv_cancel₀ (hw i).ne'
    have hWW' : diagonal (fun i => (w i)⁻¹) * diagonal w = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; exact inv_mul_cancel₀ (hw i).ne'
    have hBB : (!![q, c; c, q] : Matrix (Fin 2) (Fin 2) ℝ) * (!![q, c; c, q])⁻¹ = 1 :=
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
    rw [diagonal_transpose]
    calc !![x, c; c, y] * (diagonal w * (!![q, c; c, q])⁻¹ * diagonal w)
        = diagonal (fun i => (w i)⁻¹) * (diagonal w * !![x, c; c, y] * diagonal w) *
            (!![q, c; c, q])⁻¹ * diagonal w := by
          simp only [← Matrix.mul_assoc]; rw [hWW', Matrix.one_mul]
      _ = 1 := by
          rw [hA2, Matrix.mul_assoc _ !![q, c; c, q], hBB, Matrix.mul_one, hWW']
  have hsw : ((!![q, c; c, q] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).submatrix sw sw = (!![q, c; c, q])⁻¹ := by
    rw [← Matrix.inv_submatrix_equiv]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h2 := gaussV_le_weighted hB.inv.posSemidef hsw hw hw01
  have h3 : mmx (fun h : Cone (Fin 2) => gN h.1 (!![q, c; c, q])⁻¹) (fun h i => w i * h.1 i) ≤
      gaussV (!![x, c; c, y])⁻¹ := by
    let σ : Cone (Fin 2) → Cone (Fin 2) := fun h => ⟨fun i => w i * h.1 i, fun i =>
      mul_nonneg (hw i).le (h.2 i)⟩
    have hT : Continuous (fun x : EuclideanSpace ℝ (Fin 2) =>
      (toLp 2 (diagonal w *ᵥ x.ofLp + 0) : EuclideanSpace ℝ (Fin 2))) := by fun_prop
    have h4 : mmx (fun h : Cone (Fin 2) => gN h.1 (!![q, c; c, q])⁻¹) (fun h i => w i * h.1 i) ≤
        mmx (fun h : Cone (Fin 2) => gN (σ h).1 (!![x, c; c, y])⁻¹) (fun h => (σ h).1) := by
      refine mmx_le_of_map hT.measurable fun h => ?_
      rw [gN_map hB.inv.posSemidef, hinv]
      congr 1
      ext i; simp [σ, mulVec_diagonal]
    exact h4.trans (mmx_comp_le (P := fun h : Cone (Fin 2) => gN h.1 (!![x, c; c, y])⁻¹)
      (H := fun h => h.1) σ)
  exact ENNReal.toReal_mono (gaussV_ne_top hA.inv) (h2.trans h3)

theorem diagBalanceProp_gaussModel : DiagBalanceProp gaussModel := by
  intro x y c A m hA
  exact gR_diag_balance hA

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
