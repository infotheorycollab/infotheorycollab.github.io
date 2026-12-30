import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ObservableShadowing

/-! Attainment of the optimal single-observable second moment in Theorem 4(3). -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix Kronecker
open Filter Topology

noncomputable section

private def twoBlockLift (x y : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, (x : ℂ);
     0, 0, Complex.I * (y : ℂ), 0;
     0, -Complex.I * (y : ℂ), 0, 0;
     (x : ℂ), 0, 0, 0]

private theorem twoBlockLift_hermitian (x y : ℝ) : (twoBlockLift x y).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoBlockLift, Matrix.conjTranspose_apply, Complex.star_def]

private theorem twoBlockLift_compression {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : ℝ) :
    (V_depol p)ᴴ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ twoBlockLift x y) * V_depol p =
      ((2 * Real.sqrt (depolA p * depolB p) * x - 2 * depolB p * y : ℝ) : ℂ) • pauliZ := by
  have ha : 0 ≤ depolA p := by unfold depolA; linarith
  have hb : 0 ≤ depolB p := by unfold depolB; positivity
  rw [Real.sqrt_mul ha]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [twoBlockLift, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_four, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, V_depol, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      pauliI, pauliX, pauliY, pauliZ, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] <;>
    ring_nf <;> simp only [Real.sq_sqrt hb] <;> ring

private def environmentMoment (p : ℝ) (JZ : Matrix (Fin 4) (Fin 4) ℂ) : ℝ :=
  (JZ * JZ * Matrix.diagonal (fun e : Fin 4 =>
    if e = 0 then (depolA p : ℂ) else (depolB p : ℂ))).trace.re

private theorem environmentMoment_twoBlockLift (p x y : ℝ) :
    environmentMoment p (twoBlockLift x y) =
      (depolA p + depolB p) * x ^ 2 + 2 * depolB p * y ^ 2 := by
  simp [environmentMoment, twoBlockLift, Matrix.trace, Matrix.diag, Matrix.mul_diagonal,
    Matrix.mul_apply, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- Environment second moments of the Hermitian unbiased lifts of the receiver's Pauli Z. -/
def singleObservableMoments (p : ℝ) : Set ℝ :=
  {m | ∃ JZ : Matrix (Fin 4) (Fin 4) ℂ, JZ.IsHermitian ∧
    (V_depol p)ᴴ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ JZ) * V_depol p =
      (depolEta p : ℂ) • pauliZ ∧ environmentMoment p JZ = m}

private def observableRatio (p : ℝ) : ℝ :=
  depolEta p ^ 2 / (4 * depolA p * depolB p / (depolA p + depolB p) + 2 * depolB p)

private theorem exists_optimal_lift_parameters {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ x y : ℝ, 2 * Real.sqrt (depolA p * depolB p) * x - 2 * depolB p * y = depolEta p ∧
      (depolA p + depolB p) * x ^ 2 + 2 * depolB p * y ^ 2 = observableRatio p := by
  let a := depolA p
  let b := depolB p
  let η := depolEta p
  let D := 4 * a * b / (a + b) + 2 * b
  let c := 2 * Real.sqrt (a * b)
  let x := η / D * c / (a + b)
  let y := -(η / D)
  have ha : 0 ≤ a := by unfold a depolA; linarith
  have hb : 0 < b := by unfold b depolB; linarith
  have hD : 0 < D := by unfold D; positivity
  have hab : a + b ≠ 0 := (add_pos_of_nonneg_of_pos ha hb).ne'
  have hc : c ^ 2 = 4 * a * b := by
    unfold c
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha hb.le)]
    ring
  refine ⟨x, y, ?_, ?_⟩
  · change c * x - 2 * b * y = η
    calc
      c * x - 2 * b * y = (η / D) * (c ^ 2 / (a + b) + 2 * b) := by
        unfold x y
        ring
      _ = η := by rw [hc]; change (η / D) * D = η; exact div_mul_cancel₀ _ hD.ne'
  · change (a + b) * x ^ 2 + 2 * b * y ^ 2 = η ^ 2 / D
    calc
      (a + b) * x ^ 2 + 2 * b * y ^ 2 =
          (η / D) ^ 2 * (c ^ 2 / (a + b) + 2 * b) := by
        unfold x y
        field_simp [hab, hD.ne'] <;> ring
      _ = η ^ 2 / D := by
        rw [hc]
        change (η / D) ^ 2 * D = η ^ 2 / D
        field_simp [hD.ne']

private theorem singleObservableMoment_mem {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    observableRatio p ∈ singleObservableMoments p := by
  obtain ⟨x, y, hbias, hmoment⟩ := exists_optimal_lift_parameters hp0 hp1
  refine ⟨twoBlockLift x y, twoBlockLift_hermitian x y, ?_, ?_⟩
  · rw [twoBlockLift_compression hp0.le hp1, hbias]
  · rw [environmentMoment_twoBlockLift, hmoment]

/-- Theorem 4(3): the second-moment ratio attains its printed minimum on `(0, 1]`.
The receiver's Pauli Z squares to the identity, so its second moment is one. -/
theorem thm_shadowing_single_obs_min {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsLeast (singleObservableMoments p)
      (depolEta p ^ 2 / (4 * depolA p * depolB p / (depolA p + depolB p) + 2 * depolB p)) := by
  refine ⟨singleObservableMoment_mem hp0 hp1, ?_⟩
  rintro m ⟨JZ, hJ, hunbiased, rfl⟩
  exact thm_shadowing_single_obs_lb_closed hp0 hp1 hJ hunbiased

private def qubitObservable (c u v w : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(c : ℂ) + w, (u : ℂ) - Complex.I * v;
     (u : ℂ) + Complex.I * v, (c : ℂ) - w]

private def observableLift (x y c u v w : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(c : ℂ), (x : ℂ) * u, (x : ℂ) * v, (x : ℂ) * w;
     (x : ℂ) * u, (c : ℂ), Complex.I * y * w, -Complex.I * y * v;
     (x : ℂ) * v, -Complex.I * y * w, (c : ℂ), Complex.I * y * u;
     (x : ℂ) * w, Complex.I * y * v, -Complex.I * y * u, (c : ℂ)]

private lemma exists_qubitObservable (Y : Matrix (Fin 2) (Fin 2) ℂ) (hY : Y.IsHermitian) :
    ∃ c u v w, Y = qubitObservable c u v w := by
  have h0 : star (Y 0 0) = Y 0 0 := congrArg (fun M => M 0 0) hY.eq
  have h1 : star (Y 1 1) = Y 1 1 := congrArg (fun M => M 1 1) hY.eq
  have h01 : star (Y 1 0) = Y 0 1 := congrArg (fun M => M 0 1) hY.eq
  have h0i := congrArg Complex.im h0
  have h1i := congrArg Complex.im h1
  have h01r := congrArg Complex.re h01
  have h01i := congrArg Complex.im h01
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im] at h0i h1i h01r h01i
  refine ⟨((Y 0 0).re + (Y 1 1).re) / 2, (Y 0 1).re, -(Y 0 1).im,
    ((Y 0 0).re - (Y 1 1).re) / 2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qubitObservable, Complex.mul_re, Complex.mul_im] <;> linarith

private theorem unbiased_observableLift {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {x y : ℝ} (hbias : 2 * Real.sqrt (depolA p * depolB p) * x - 2 * depolB p * y = depolEta p)
    (c u v w : ℝ) :
    (V_depol p)ᴴ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ observableLift x y c u v w) *
        V_depol p =
      (V_depol p)ᴴ * (qubitObservable c u v w ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
        V_depol p := by
  have ha : 0 ≤ depolA p := by unfold depolA; linarith
  have hb : 0 ≤ depolB p := by unfold depolB; positivity
  rw [Real.sqrt_mul ha] at hbias
  have scaled (s d : ℝ) :=
    congrArg (fun z : ℝ => s * z + d) hbias
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [observableLift, qubitObservable, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_four, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, V_depol, Matrix.of_apply, pauliI, pauliX, pauliY, pauliZ, Complex.star_def,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im] <;>
    ring_nf <;> simp only [Real.sq_sqrt ha, Real.sq_sqrt hb] <;>
    first
      | (convert scaled w c using 1 <;> simp [depolA, depolB, depolEta, div_eq_mul_inv] <;> ring1)
      | (convert scaled (-w) c using 1 <;> simp [depolA, depolB, depolEta, div_eq_mul_inv] <;> ring1)
      | (convert scaled u 0 using 1 <;> simp [depolA, depolB, depolEta, div_eq_mul_inv] <;> ring1)
      | (convert scaled v 0 using 1 <;> simp [depolA, depolB, depolEta, div_eq_mul_inv] <;> ring1)
      | (convert scaled (-v) 0 using 1 <;> simp [depolA, depolB, depolEta, div_eq_mul_inv] <;> ring1)
      | (simp [depolA, depolB, depolEta, div_eq_mul_inv] <;> ring1)

private theorem environmentMoment_observableLift (p x y c u v w : ℝ) :
    environmentMoment p (observableLift x y c u v w) =
      c ^ 2 + ((depolA p + depolB p) * x ^ 2 + 2 * depolB p * y ^ 2) *
        (u ^ 2 + v ^ 2 + w ^ 2) := by
  simp [environmentMoment, observableLift, Matrix.trace, Matrix.diag, Matrix.mul_diagonal,
    Matrix.mul_apply, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, depolA, depolB]
  ring

/-- Every single Hermitian observable has an unbiased, second-moment contracting lift
at the maximally mixed input for all parameters sufficiently close to 1/4.
The neighborhood includes parameters below 1/4, where complete shadowing fails. -/
theorem thm_shadowing_single_observable_no_threshold :
    ∀ᶠ p : ℝ in 𝓝 (1 / 4), ∀ Y : Matrix (Fin 2) (Fin 2) ℂ, Y.IsHermitian →
      ∃ JY : Matrix (Fin 4) (Fin 4) ℂ, JY.IsHermitian ∧
        (V_depol p)ᴴ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ JY) * V_depol p =
          (V_depol p)ᴴ * (Y ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * V_depol p ∧
        environmentMoment p JY ≤ (Y * Y).trace.re / 2 := by
  let a := depolA
  let b := depolB
  have ha : ContinuousAt a (1 / 4) := continuousAt_const.sub continuousAt_id
  have hb : ContinuousAt b (1 / 4) := continuousAt_id.div_const 3
  have hη : ContinuousAt depolEta (1 / 4) :=
    continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).div_const 3)
  have hab : a (1 / 4) + b (1 / 4) ≠ 0 := by norm_num [a, b, depolA, depolB]
  have hden := (((continuousAt_const (y := (4 : ℝ))).mul ha).mul hb).div (ha.add hb) hab
  have hden' := hden.add ((continuousAt_const (y := (2 : ℝ))).mul hb)
  have hRatio : ContinuousAt observableRatio (1 / 4) :=
    (hη.pow 2).div hden' (by norm_num [a, b, depolA, depolB])
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num),
    gt_mem_nhds (show (1 / 4 : ℝ) < 1 by norm_num),
    hRatio.eventually_lt continuousAt_const thm_shadowing_single_obs_quarter.2] with p hp hq hR
  intro Y hY
  obtain ⟨c, u, v, w, rfl⟩ := exists_qubitObservable Y hY
  obtain ⟨x, y, hbias, hmoment⟩ := exists_optimal_lift_parameters hp hq.le
  refine ⟨observableLift x y c u v w, ?_, unbiased_observableLift hp.le hq.le hbias c u v w, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [observableLift, Matrix.conjTranspose_apply, Complex.star_def]
  · have hreceiver : (qubitObservable c u v w * qubitObservable c u v w).trace.re / 2 =
        c ^ 2 + u ^ 2 + v ^ 2 + w ^ 2 := by
      simp [qubitObservable, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im]
      ring
    rw [environmentMoment_observableLift, hmoment, hreceiver]
    nlinarith [mul_nonneg (sub_nonneg.mpr hR.le) (show 0 ≤ u ^ 2 + v ^ 2 + w ^ 2 by positivity)]

run_cmd do
  for result in #[``thm_shadowing_single_obs_min, ``thm_shadowing_single_observable_no_threshold] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
