import InfoTheory.Known.Entropy
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Constants

/-!
# The function `Ψ_d(σ, δ)` and Corollary 1(a),(b)

`Ψ_d(σ,δ) = A_d δ/2 + max_{ω,z ≥ 0, ω+z ≤ σ, z ≤ h(d)} max_{0 ≤ Z ≤ 1}
   [ √(ln2 ω (T_δ + Z/δ)) - A_d b₀ Z + √(2 ln2 z) ]`,  with `A_d = 1 - 2d`, `T_δ = 2 + ln(1/δ)`.

The maximum is written as a supremum (`sSup`) over the feasible set; the set is nonempty and every
element is bounded by the explicit forms proved here, so no attainment argument is needed.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real

/-- `A_d = 1 - 2d`. -/
def Ad (d : ℝ) : ℝ := 1 - 2 * d
/-- `T_δ = 2 + ln(1/δ)`. -/
noncomputable def Tdel (δ : ℝ) : ℝ := 2 + Real.log (1 / δ)

/-- The bracket inside `Ψ`. -/
noncomputable def bracket (d δ ω z Z : ℝ) : ℝ :=
  Real.sqrt (Real.log 2 * ω * (Tdel δ + Z / δ)) - Ad d * b0C * Z + Real.sqrt (2 * Real.log 2 * z)

/-- The feasible values of the bracket. -/
def bracketSet (d σ δ : ℝ) : Set ℝ :=
  { v | ∃ ω z Z : ℝ, 0 ≤ ω ∧ 0 ≤ z ∧ ω + z ≤ σ ∧ z ≤ InfoTheory.binaryEntropy d ∧
      0 ≤ Z ∧ Z ≤ 1 ∧ v = bracket d δ ω z Z }

/-- `Ψ_d(σ, δ)` of equation (Psi). -/
noncomputable def Psi (d σ δ : ℝ) : ℝ := Ad d * δ / 2 + sSup (bracketSet d σ δ)

lemma Tdel_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : 2 < Tdel δ := by
  unfold Tdel
  have : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  linarith

/-- `√(x + y) ≤ √x + √y`. -/
lemma sqrt_add_le' (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

/-- Cauchy–Schwarz in the form `√(a x) + √(b y) ≤ √((a+b)(x+y))`. -/
lemma sqrt_cs (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (a * x) + Real.sqrt (b * y) ≤ Real.sqrt ((a + b) * (x + y)) := by
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have h1 := Real.sq_sqrt (mul_nonneg ha hx)
  have h2 := Real.sq_sqrt (mul_nonneg hb hy)
  have h3 : Real.sqrt (a * x) * Real.sqrt (b * y) = Real.sqrt (a * y) * Real.sqrt (b * x) := by
    rw [← Real.sqrt_mul (mul_nonneg ha hx), ← Real.sqrt_mul (mul_nonneg ha hy)]; ring_nf
  have h4 := Real.sq_sqrt (mul_nonneg ha hy)
  have h5 := Real.sq_sqrt (mul_nonneg hb hx)
  nlinarith [sq_nonneg (Real.sqrt (a * y) - Real.sqrt (b * x))]

/-- AM–GM: `√(c Z/δ) - α Z ≤ c/(4 α δ)` for `α, δ > 0`, `c, Z ≥ 0`. -/
lemma sqrt_sub_lin_le (c Z δ α : ℝ) (hc : 0 ≤ c) (hZ : 0 ≤ Z) (hδ : 0 < δ) (hα : 0 < α) :
    Real.sqrt (c * Z / δ) - α * Z ≤ c / (4 * α * δ) := by
  have hx : 0 ≤ c * Z / δ := by positivity
  have hs := Real.sq_sqrt hx
  have key : Real.sqrt (c * Z / δ) ≤ α * Z + c / (4 * α * δ) := by
    have e : c * Z / δ = 4 * (α * Z) * (c / (4 * α * δ)) := by field_simp <;> ring
    have hy : 0 ≤ c / (4 * α * δ) := by positivity
    rw [Real.sqrt_le_left (by positivity)]
    rw [e]; nlinarith [sq_nonneg (α * Z - c / (4 * α * δ))]
  linarith

lemma bracketSet_nonempty (d σ δ : ℝ) (hσ : 0 ≤ σ) (hd : 0 ≤ InfoTheory.binaryEntropy d) :
    (bracketSet d σ δ).Nonempty :=
  ⟨_, 0, 0, 0, le_refl _, le_refl _, by linarith, hd, le_refl _, zero_le_one, rfl⟩

/-- Pointwise bound on the bracket used for Corollary 1(a). -/
lemma bracket_le_a (d σ δ ω z Z θ : ℝ) (hA : 0 < Ad d) (hδ0 : 0 < δ) (hT : 0 ≤ Tdel δ)
    (hω : 0 ≤ ω) (hz : 0 ≤ z) (hωz : ω + z ≤ σ) (hZ : 0 ≤ Z)
    (hθ : 2 ≤ θ ∨ z = 0) (hθ0 : 0 ≤ θ) :
    bracket d δ ω z Z ≤ Real.sqrt (Real.log 2 * (Tdel δ + θ) * σ)
      + Real.log 2 * σ / (4 * Ad d * b0C * δ) := by
  have hb := b0C_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 ≤ Real.log 2 * ω := by positivity
  unfold bracket
  -- split the first square root
  have e1 : Real.log 2 * ω * (Tdel δ + Z / δ) = Real.log 2 * ω * Tdel δ + Real.log 2 * ω * Z / δ := by
    ring
  have hs1 := sqrt_add_le' (Real.log 2 * ω * Tdel δ) (Real.log 2 * ω * Z / δ) (by positivity)
    (by positivity)
  rw [← e1] at hs1
  have hs2 := sqrt_sub_lin_le (Real.log 2 * ω) Z δ (Ad d * b0C) hc hZ hδ0 (by positivity)
  have hs3 : Real.log 2 * ω / (4 * (Ad d * b0C) * δ) ≤ Real.log 2 * σ / (4 * Ad d * b0C * δ) := by
    rw [show 4 * (Ad d * b0C) * δ = 4 * Ad d * b0C * δ by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  -- merge √(ln2 ω T) + √(2 ln2 z)
  have hmerge : Real.sqrt (Real.log 2 * ω * Tdel δ) + Real.sqrt (2 * Real.log 2 * z)
      ≤ Real.sqrt (Real.log 2 * (Tdel δ + θ) * σ) := by
    rcases hθ with hθ | hz0
    · have := sqrt_cs (Real.log 2 * Tdel δ) (Real.log 2 * 2) ω z (by positivity) (by positivity) hω hz
      calc Real.sqrt (Real.log 2 * ω * Tdel δ) + Real.sqrt (2 * Real.log 2 * z)
          = Real.sqrt (Real.log 2 * Tdel δ * ω) + Real.sqrt (Real.log 2 * 2 * z) := by ring_nf
        _ ≤ Real.sqrt ((Real.log 2 * Tdel δ + Real.log 2 * 2) * (ω + z)) := this
        _ ≤ Real.sqrt (Real.log 2 * (Tdel δ + θ) * σ) := by
          apply Real.sqrt_le_sqrt
          have h2 : 0 ≤ Real.log 2 * Tdel δ + Real.log 2 * 2 := by positivity
          have h3 := mul_nonneg (mul_nonneg hl2.le (sub_nonneg.mpr hθ)) (add_nonneg hω hz)
          calc (Real.log 2 * Tdel δ + Real.log 2 * 2) * (ω + z)
              ≤ (Real.log 2 * (Tdel δ + θ)) * (ω + z) := by nlinarith
            _ ≤ Real.log 2 * (Tdel δ + θ) * σ := by
              apply mul_le_mul_of_nonneg_left hωz; positivity
    · subst hz0
      simp only [mul_zero, Real.sqrt_zero, add_zero]
      apply Real.sqrt_le_sqrt
      have : ω ≤ σ := by linarith
      calc Real.log 2 * ω * Tdel δ ≤ Real.log 2 * σ * Tdel δ := by
            apply mul_le_mul_of_nonneg_right _ hT; nlinarith
        _ ≤ Real.log 2 * (Tdel δ + θ) * σ := by nlinarith [mul_nonneg hl2.le (le_trans hω this)]
  linarith

/-- **Corollary 1(a), on `Ψ`.**  For `d ∈ [0,1/2)`, `σ ≥ 0`, `δ ∈ (0,1)`, with `θ = 0` if `d = 0`
and `θ = 2` if `d > 0`:
`Ψ_d(σ,δ) ≤ A_d δ/2 + √(ln2 (T_δ + θ) σ) + ln2 σ/(4 A_d b₀ δ)`. -/
theorem psi_explicit_a (d σ δ : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) (hσ : 0 ≤ σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Psi d σ δ ≤ Ad d * δ / 2
      + Real.sqrt (Real.log 2 * (Tdel δ + (if d = 0 then 0 else 2)) * σ)
      + Real.log 2 * σ / (4 * Ad d * b0C * δ) := by
  have hA : 0 < Ad d := by unfold Ad; linarith
  have hT := Tdel_pos hδ0 hδ1
  have hh : 0 ≤ InfoTheory.binaryEntropy d := InfoTheory.Known.binaryEntropy_nonneg hd0 (by linarith)
  unfold Psi
  have hrest : sSup (bracketSet d σ δ) ≤
      Real.sqrt (Real.log 2 * (Tdel δ + (if d = 0 then 0 else 2)) * σ)
      + Real.log 2 * σ / (4 * Ad d * b0C * δ) := by
    apply csSup_le (bracketSet_nonempty d σ δ hσ hh)
    rintro v ⟨ω, z, Z, hω, hz, hωz, hzh, hZ0, _, rfl⟩
    apply bracket_le_a d σ δ ω z Z _ hA hδ0 (by linarith) hω hz hωz hZ0
    · by_cases h : d = 0
      · right; subst h
        have : InfoTheory.binaryEntropy 0 = 0 := by
          simp [InfoTheory.binaryEntropy, InfoTheory.negPLogP, InfoTheory.log2]
        linarith
      · left; simp [h]
    · split_ifs <;> norm_num
  linarith

/-- Tangent-line bound for the square root: `√(x + h) ≤ √x + h/(2√x)` for `x > 0`, `h ≥ 0`. -/
lemma sqrt_tangent (x h : ℝ) (hx : 0 < x) (hh : 0 ≤ h) :
    Real.sqrt (x + h) ≤ Real.sqrt x + h / (2 * Real.sqrt x) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  rw [Real.sqrt_le_left (by positivity)]
  have hsq := Real.sq_sqrt hx.le
  have : (Real.sqrt x + h / (2 * Real.sqrt x)) ^ 2
      = x + h + (h / (2 * Real.sqrt x)) ^ 2 := by
    field_simp; rw [hsq]; ring
  rw [this]; nlinarith [sq_nonneg (h / (2 * Real.sqrt x))]

/-- **Corollary 1(b), on `Ψ`.**  If moreover `δ ≥ √(ln2 σ / T_δ)/(2 A_d b₀)`, then
`Ψ_d(σ,δ) ≤ A_d δ/2 + √(ln2 (T_δ + θ) σ)`. -/
theorem psi_explicit_b (d σ δ : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) (hσ : 0 ≤ σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ : Real.sqrt (Real.log 2 * σ / Tdel δ) / (2 * Ad d * b0C) ≤ δ) :
    Psi d σ δ ≤ Ad d * δ / 2
      + Real.sqrt (Real.log 2 * (Tdel δ + (if d = 0 then 0 else 2)) * σ) := by
  have hA : 0 < Ad d := by unfold Ad; linarith
  have hb := b0C_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT := Tdel_pos hδ0 hδ1
  have hh : 0 ≤ InfoTheory.binaryEntropy d := InfoTheory.Known.binaryEntropy_nonneg hd0 (by linarith)
  unfold Psi
  have hrest : sSup (bracketSet d σ δ) ≤
      Real.sqrt (Real.log 2 * (Tdel δ + (if d = 0 then 0 else 2)) * σ) := by
    apply csSup_le (bracketSet_nonempty d σ δ hσ hh)
    rintro v ⟨ω, z, Z, hω, hz, hωz, hzh, hZ0, _, rfl⟩
    -- the `Z`-part is maximized at `Z = 0`
    have hZpart : Real.sqrt (Real.log 2 * ω * (Tdel δ + Z / δ)) - Ad d * b0C * Z
        ≤ Real.sqrt (Real.log 2 * ω * Tdel δ) := by
      rcases eq_or_lt_of_le hω with h0 | hωpos
      · subst h0; simp; positivity
      · have hx : 0 < Real.log 2 * ω * Tdel δ := by positivity
        have e : Real.log 2 * ω * (Tdel δ + Z / δ)
            = Real.log 2 * ω * Tdel δ + Real.log 2 * ω * Z / δ := by ring
        rw [e]
        have ht := sqrt_tangent _ (Real.log 2 * ω * Z / δ) hx (by positivity)
        -- slope bound: (ln2 ω /δ)/(2√(ln2 ω T)) ≤ A_d b₀
        have hslope : Real.log 2 * ω * Z / δ / (2 * Real.sqrt (Real.log 2 * ω * Tdel δ))
            ≤ Ad d * b0C * Z := by
          have hsx : 0 < Real.sqrt (Real.log 2 * ω * Tdel δ) := Real.sqrt_pos.mpr hx
          rw [div_le_iff₀ (by positivity), div_le_iff₀ hδ0]
          -- need ln2 ω Z ≤ A b₀ Z · 2√(ln2 ω T) · δ; suffices ln2 ω ≤ 2 A b₀ δ √(ln2 ω T)
          have hkey : Real.log 2 * ω ≤ 2 * Ad d * b0C * δ * Real.sqrt (Real.log 2 * ω * Tdel δ) := by
            have h1 : Real.sqrt (Real.log 2 * ω / Tdel δ) ≤ 2 * Ad d * b0C * δ := by
              have hmono : Real.sqrt (Real.log 2 * ω / Tdel δ) ≤ Real.sqrt (Real.log 2 * σ / Tdel δ) :=
                Real.sqrt_le_sqrt (by
                  apply div_le_div_of_nonneg_right _ (by linarith); nlinarith)
              rw [div_le_iff₀ (by positivity)] at hδ; linarith
            have h2 : Real.sqrt (Real.log 2 * ω / Tdel δ) * Real.sqrt (Real.log 2 * ω * Tdel δ)
                = Real.log 2 * ω := by
              rw [← Real.sqrt_mul (by positivity)]
              have : Real.log 2 * ω / Tdel δ * (Real.log 2 * ω * Tdel δ) = (Real.log 2 * ω) ^ 2 := by
                field_simp
              rw [this, Real.sqrt_sq (by positivity)]
            nlinarith [Real.sqrt_nonneg (Real.log 2 * ω * Tdel δ)]
          nlinarith [Real.sqrt_nonneg (Real.log 2 * ω * Tdel δ)]
        linarith
    have hmerge : Real.sqrt (Real.log 2 * ω * Tdel δ) + Real.sqrt (2 * Real.log 2 * z)
        ≤ Real.sqrt (Real.log 2 * (Tdel δ + (if d = 0 then 0 else 2)) * σ) := by
      have hθ : 2 ≤ (if d = 0 then (0 : ℝ) else 2) ∨ z = 0 := by
        by_cases h : d = 0
        · right; subst h
          have : InfoTheory.binaryEntropy 0 = 0 := by simp [InfoTheory.binaryEntropy, InfoTheory.negPLogP, InfoTheory.log2]
          linarith
        · left; simp [h]
      have hθ0 : (0 : ℝ) ≤ (if d = 0 then 0 else 2) := by split_ifs <;> norm_num
      rcases hθ with hθ | hz0
      · have := sqrt_cs (Real.log 2 * Tdel δ) (Real.log 2 * 2) ω z (by positivity) (by positivity) hω hz
        calc Real.sqrt (Real.log 2 * ω * Tdel δ) + Real.sqrt (2 * Real.log 2 * z)
            = Real.sqrt (Real.log 2 * Tdel δ * ω) + Real.sqrt (Real.log 2 * 2 * z) := by ring_nf
          _ ≤ Real.sqrt ((Real.log 2 * Tdel δ + Real.log 2 * 2) * (ω + z)) := this
          _ ≤ _ := by
            apply Real.sqrt_le_sqrt
            have h2 : 0 ≤ Real.log 2 * Tdel δ + Real.log 2 * 2 := by positivity
            have h3 := mul_nonneg (mul_nonneg hl2.le (sub_nonneg.mpr hθ)) (add_nonneg hω hz)
            calc (Real.log 2 * Tdel δ + Real.log 2 * 2) * (ω + z)
                ≤ (Real.log 2 * (Tdel δ + (if d = 0 then 0 else 2))) * (ω + z) := by nlinarith
              _ ≤ _ := by apply mul_le_mul_of_nonneg_left hωz; positivity
      · subst hz0
        simp only [mul_zero, Real.sqrt_zero, add_zero]
        apply Real.sqrt_le_sqrt
        have : ω ≤ σ := by linarith
        calc Real.log 2 * ω * Tdel δ ≤ Real.log 2 * σ * Tdel δ := by
              apply mul_le_mul_of_nonneg_right _ (by linarith); nlinarith
          _ ≤ _ := by nlinarith [mul_nonneg hl2.le (le_trans hω this)]
    unfold bracket
    linarith
  linarith

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
