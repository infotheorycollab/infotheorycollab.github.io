import InfoTheory.PaperProofs.Dimension10MubRigiditySupport.Geometry

noncomputable section
namespace InfoTheory.PaperProofs.Dimension10MubRigidity

open scoped Real

def cis (a : ℝ) : ℂ := Complex.exp (a * Complex.I)

@[simp] theorem cis_unit (a : ℝ) : ‖cis a‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem cis_add (a b : ℝ) : cis (a+b) = cis a * cis b := by
  simp [cis, add_mul, Complex.exp_add]

theorem cap_coordinate {a t d : ℝ} (ht : |t-a| ≤ d) (hd : d ≤ π/2) :
    ‖cis t - Real.cos d * cis a‖^2 ≤ Real.sin d ^ 2 := by
  have h₁ : 0 ≤ Real.cos d :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg (t-a), Real.pi_pos], hd⟩
  have h₂ := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ht
  rw [Real.cos_abs] at h₂
  have he : cis t = cis (t-a) * cis a := by rw [← cis_add, sub_add_cancel]
  rw [he, ← sub_mul, norm_mul, cis_unit, mul_one, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub, Complex.normSq_eq_norm_sq, cis_unit]
  have hc : (cis (t-a)).re = Real.cos (t-a) := Complex.exp_ofReal_mul_I_re _
  simp only [Complex.normSq_ofReal, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, hc]
  nlinarith [Real.sin_sq_add_cos_sq d, mul_le_mul_of_nonneg_right h₂ h₁]

abbrev Angles := Fin 10 → ℝ
def torus (t : Angles) : Vec := WithLp.toLp 2 fun j => cis (t j)
def center (a d : Angles) : Vec := WithLp.toLp 2 fun j => Real.cos (d j) * cis (a j)
def Scaled (A : Op) : Prop := ∀ z, ‖A z‖ = Real.sqrt 10 * ‖z‖
def R (A : Op) (z : Vec) := residual (Real.sqrt 10) (A z)

/-- Shifted-center circular-cap lemma, valid for every scaled isometry. -/
theorem cap (A : Op) (hs : Scaled A) (a d t : Angles) (ht : ∀ j, |t j - a j| ≤ d j)
    (hd : ∀ j, d j ≤ π/2) :
    R A (center a d) - Real.sqrt (10 * ∑ j, Real.sin (d j) ^ 2) ≤ R A (torus t) := by
  have h := residual_le (Real.sqrt 10) (A (center a d)) (A (torus t))
  rw [← map_sub, hs, norm_sub_rev, EuclideanSpace.norm_eq] at h
  rw [sub_le_iff_le_add, Real.sqrt_mul (by norm_num)]
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (Finset.sum_le_sum fun j _ => cap_coordinate (ht j) (hd j))) (Real.sqrt_nonneg _)) _)

run_cmd do
  for result in #[``cis_unit, ``cis_add, ``cap_coordinate, ``cap] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.Dimension10MubRigidity
