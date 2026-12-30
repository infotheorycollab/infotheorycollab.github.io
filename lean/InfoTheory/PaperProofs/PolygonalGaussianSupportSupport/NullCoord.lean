import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.CurveRay

/-!
# Null coordinates of the complexified quadratic form
-/

open Filter Topology Metric Set Complex

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- Null coordinate `z₁ + ς i z₂`. -/
def uc (ς : ℝ) (z : ℂ × ℂ) : ℂ := z.1 + ς * I * z.2
/-- The point with null coordinates `u, v`. -/
noncomputable def nl (ς : ℝ) (u v : ℂ) : ℂ × ℂ := ((u + v) / 2, -(ς * I * (u - v)) / 2)

lemma sgn_sq {ς : ℝ} (h : ς = 1 ∨ ς = -1) : ((ς : ℝ) : ℂ) ^ 2 = 1 := by
  rcases h with rfl | rfl <;> simp

lemma uc_nl {ς : ℝ} (h : ς = 1 ∨ ς = -1) (u v : ℂ) : uc ς (nl ς u v) = u := by
  simp only [uc, nl]
  linear_combination (-(I ^ 2) * (u - v) / 2) * sgn_sq h - (u - v) / 2 * I_sq
lemma uc_neg_nl {ς : ℝ} (h : ς = 1 ∨ ς = -1) (u v : ℂ) : uc (-ς) (nl ς u v) = v := by
  simp only [uc, nl, Complex.ofReal_neg]
  linear_combination (I ^ 2 * (u - v) / 2) * sgn_sq h + (u - v) / 2 * I_sq
lemma nl_uc {ς : ℝ} (h : ς = 1 ∨ ς = -1) (z : ℂ × ℂ) : nl ς (uc ς z) (uc (-ς) z) = z := by
  simp only [uc, nl, Complex.ofReal_neg]
  refine Prod.ext (by ring) ?_
  show -(ς * I * (z.1 + ς * I * z.2 - (z.1 + -ς * I * z.2))) / 2 = z.2
  linear_combination (-(I ^ 2) * z.2) * sgn_sq h - z.2 * I_sq
lemma Qc_uc {ς : ℝ} (h : ς = 1 ∨ ς = -1) (z : ℂ × ℂ) : Qc z = uc ς z * uc (-ς) z := by
  simp only [uc, Qc, Complex.ofReal_neg]
  linear_combination (I ^ 2 * z.2 ^ 2) * sgn_sq h + z.2 ^ 2 * I_sq

lemma nl_scale (ς e : ℝ) (u v : ℂ) : e • nl ς u v = nl ς (e * u) (e * v) := by
  simp only [nl, Prod.smul_mk, Complex.real_smul]
  exact Prod.ext (by ring) (by ring)

lemma continuous_nl (ς : ℝ) : Continuous fun x : ℂ × ℂ => nl ς x.1 x.2 := by
  unfold nl; fun_prop

/-- Rescaling the point with parameter `α + k` of the level curve. -/
lemma nl_shift (ς : ℝ) (u₀ v α : ℂ) (k : ℝ) :
    Real.exp (-k) • nl ς (u₀ * cexp (α + k)) (v * cexp (-(α + k))) =
      nl ς (u₀ * cexp α) (v * cexp (-α) * ((Real.exp (-(2 * k)) : ℝ) : ℂ)) := by
  rw [nl_scale]
  have e1 : ((Real.exp (-k) : ℝ) : ℂ) * cexp k = 1 := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; simp
  have e2 : ((Real.exp (-k) : ℝ) : ℂ) * cexp (-(α + k)) =
      cexp (-α) * ((Real.exp (-(2 * k)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h1 : ((Real.exp (-k) : ℝ) : ℂ) * (u₀ * cexp (α + k)) = u₀ * cexp α := by
    rw [Complex.exp_add]; linear_combination (u₀ * cexp α) * e1
  have h2 : ((Real.exp (-k) : ℝ) : ℂ) * (v * cexp (-(α + k))) =
      v * cexp (-α) * ((Real.exp (-(2 * k)) : ℝ) : ℂ) := by linear_combination v * e2
  rw [h1, h2]

lemma tendsto_nl {ς : ℝ} (u v : ℂ) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun k => nl ς u (v * ((c k : ℝ) : ℂ))) atTop (𝓝 (nl ς u 0)) := by
  have hf : Continuous fun x : ℝ => nl ς u (v * (x : ℂ)) := by unfold nl; fun_prop
  have h := (hf.tendsto 0).comp hc
  have e : nl ς u (v * ((0 : ℝ) : ℂ)) = nl ς u 0 := by rw [Complex.ofReal_zero, mul_zero]
  rw [e] at h
  exact h

lemma nl_ne_zero {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {u : ℂ} (hu : u ≠ 0) (v : ℂ) : nl ς u v ≠ 0 := by
  intro h0
  have h5 := uc_nl hς u v
  rw [h0] at h5
  apply hu
  rw [← h5]
  simp [uc]

/-- Letting the second null coordinate tend to zero. -/
lemma nl_limit {X : Set (ℂ × ℂ)} {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {u v : ℂ} (hu : u ≠ 0)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (h : ∀ k : ℕ, nl ς u (v * ((c k : ℝ) : ℂ)) ∈ LimDir X) :
    nl ς u 0 ∈ LimDir X :=
  limDir_closed (mem_closure_of_tendsto (tendsto_nl u v hc) (Eventually.of_forall h))
    (nl_ne_zero hς hu 0)

lemma tendsto_exp_two : Tendsto (fun k : ℕ => Real.exp (-(2 * (k:ℝ)))) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => 2 * (k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h

/-- One of the two null coordinates of a nonzero point is nonzero. -/
lemma exists_uc_ne {z : ℂ × ℂ} (hz : z ≠ 0) : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ uc ς z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := hcon 1 (Or.inl rfl)
  have h2 := hcon (-1) (Or.inr rfl)
  have h3 := nl_uc (Or.inl rfl) z
  rw [h1, h2] at h3
  exact hz (by rw [← h3]; simp [nl])

end InfoTheory.PaperProofs.PolygonalGaussianSupport
