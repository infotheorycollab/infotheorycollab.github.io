import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateShellBounds
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.SphereDerivative

/-! The prior threshold is compared on the small-root branch specified in Table IV. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
open Real Set
noncomputable section

variable {p R d t u k s : ℝ}

def priorLimit (p R : ℝ) :=
  3*(sphereRate p R - (randomIntercept p-R))/gvSlope p

def priorRoot (p R y : ℝ) : Prop :=
  ∃ x, 0 < y ∧ y < x ∧ x ≤ priorLimit p R ∧ bernCost x y = 2*R

theorem sphere_bracket (hp : 0 < p ∧ p < 1/2)
    (hR : 0 < R ∧ R < criticalRate p) (hd : p < d ∧ d < 1/2)
    (hg : gvRate d < R) : sphereRate p R ≤ bernCost d p := by
  have ha := (critical_bias_slope hp).1
  have he := (critical_parameters hp).2.2.2
  have hc : p < criticalBias p := by
    have hh := mul_lt_mul_of_pos_right (random_parameters hp).2.1 hp.1
    have hh' := mul_lt_mul_of_pos_right ha.2 ha.1
    linarith only [hh,hh',he]
  have hr : R < gvRate p := hR.2.trans (gv_strict hp.1 hc ha.2.le)
  obtain ⟨h₀,h₁⟩ := sphere_root hp ⟨hR.1,hr⟩
  apply kl_left hp.1 h₀.1.le _ hd.2
  by_contra! h
  exact hg.not_ge (h₁ ▸ (gv_strict (hp.1.trans hd.1) h h₀.2.le).le)

theorem intercept_bracket (hp : 0 < p ∧ p < 1/2) (hu : shellDistance p ≤ u)
    (hu' : u < 1/2) : log 2-log (1-u)⁻¹ ≤ randomIntercept p := by
  have hz := (bsc_factor_range hp).1
  rw [shellDistance,div_le_iff₀ (by positivity)] at hu
  apply sub_le_sub_left
  apply log_le_log (by positivity)
  rw [← one_div,le_div_iff₀ (by linarith : 0 < 1-u)]
  linarith only [hu]

theorem prior_upper (hp : 0 < p ∧ p < 1/2)
    (hR : 0 < R ∧ R < criticalRate p) (hd : p < d ∧ d < 1/2)
    (hg : gvRate d < R) (hk : bernCost d p ≤ k)
    (hs : 0 < s ∧ s ≤ gvSlope p) (ht : 0 < t ∧ t < 1/2)
    (hl : 3*(k-(randomIntercept p-R)) ≤ t*s)
    (hu : 0 < u) (hb : bernCost t u < 2*R) :
    ∀ y, priorRoot p R y → y < u := by
  have h₁ : priorLimit p R ≤ t := by
    rw [priorLimit,div_le_iff₀ (hs.1.trans_le hs.2)]
    apply le_trans _ (mul_le_mul_of_nonneg_left hs.2 ht.1.le)
    linarith only [hl,(sphere_bracket hp hR hd hg).trans hk]
  rintro y ⟨x,hy,hxy,hx,he⟩
  by_contra! h
  have h₂ := kl_left hy hxy.le (hx.trans h₁) ht.2
  have h₃ := kl_right hu h (hxy.le.trans (hx.trans h₁)) ht.2
  exact hb.not_ge (he ▸ h₂.trans h₃)

end
open Lean Elab Command in
run_cmd do
  for result in #[``sphere_bracket,``intercept_bracket,``prior_upper] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
