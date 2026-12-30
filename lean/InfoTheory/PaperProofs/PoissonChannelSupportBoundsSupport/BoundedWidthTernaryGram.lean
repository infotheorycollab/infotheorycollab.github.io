import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthSignedMixture

/-!
# Positive Gram form for the Poisson ternary transition

The first three output counts separate the two endpoint-relative likelihood differences.
Their weighted Gram form is strictly positive at the binary branch. A pointwise likelihood
bound also supplies the summability needed for this assertion over the countable output alphabet.
-/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Two endpoint-relative differences of distinct Poisson rows have no nontrivial dependence. -/
theorem poisson_three_row_differences_independent {lo u hi c₁ c₂ : ℝ}
    (hlu : lo < u) (huh : u < hi)
    (hzero : ∀ y : ℕ, c₁ * (poissonPmf hi y - poissonPmf lo y) +
      c₂ * (poissonPmf u y - poissonPmf lo y) = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  let A := c₁ * Real.exp (-hi)
  let B := c₂ * Real.exp (-u)
  let C := -(c₁ + c₂) * Real.exp (-lo)
  have e₀ : A + B + C = 0 := by
    have h := hzero 0
    norm_num [poissonPmf] at h
    dsimp [A, B, C]
    linear_combination h
  have e₁ : A * hi + B * u + C * lo = 0 := by
    have h := hzero 1
    norm_num [poissonPmf] at h
    dsimp [A, B, C]
    linear_combination h
  have e₂ : A * hi ^ 2 + B * u ^ 2 + C * lo ^ 2 = 0 := by
    have h := hzero 2
    norm_num [poissonPmf, Nat.factorial] at h
    dsimp [A, B, C]
    linear_combination 2 * h
  have eA : A * (hi - u) * (hi - lo) = 0 := by
    linear_combination e₂ - (u + lo) * e₁ + (u * lo) * e₀
  have eB : B * (u - hi) * (u - lo) = 0 := by
    linear_combination e₂ - (hi + lo) * e₁ + (hi * lo) * e₀
  have eA' := (mul_eq_zero.mp eA).resolve_right (sub_ne_zero.mpr (hlu.trans huh).ne')
  have eB' := (mul_eq_zero.mp eB).resolve_right (sub_ne_zero.mpr hlu.ne')
  have hA : A = 0 := (mul_eq_zero.mp eA').resolve_right (sub_ne_zero.mpr huh.ne')
  have hB : B = 0 := (mul_eq_zero.mp eB').resolve_right (sub_ne_zero.mpr huh.ne)
  exact ⟨(mul_eq_zero.mp hA).resolve_right (Real.exp_pos _).ne',
    (mul_eq_zero.mp hB).resolve_right (Real.exp_pos _).ne'⟩

/-- The binary output law gives a positive-definite Gram form to the two directions
associated with the two free ternary weights, with all summands absolutely summable. -/
theorem poisson_ternary_gram_form_pos {lo u hi p c₁ c₂ : ℝ}
    (hlo : 0 < lo) (hlu : lo < u) (huh : u < hi)
    (hpl : 1 / 4 ≤ p) (hpr : p ≤ 3 / 4) (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    let direction := fun y : ℕ => c₁ * (poissonPmf hi y - poissonPmf lo y) +
      c₂ * (poissonPmf u y - poissonPmf lo y)
    let mixture := fun y : ℕ => (1 - p) * poissonPmf lo y + p * poissonPmf hi y
    let energy := fun y : ℕ => direction y ^ 2 / mixture y
    Summable energy ∧ 0 < ∑' y : ℕ, energy y := by
  intro direction mixture energy
  let endpointSum := fun y : ℕ => poissonPmf lo y + poissonPmf hi y
  have hhi := hlo.trans (hlu.trans huh)
  have hnp (y : ℕ) : 0 ≤ poissonPmf u y := poissonPmf_nonneg (hlo.trans hlu).le y
  have hsumPos (y : ℕ) : 0 < endpointSum y :=
    add_pos (poissonPmf_pos hlo y) (poissonPmf_pos hhi y)
  have hmix (y : ℕ) : endpointSum y / 4 ≤ mixture y := by
    dsimp [endpointSum, mixture]
    nlinarith [mul_nonneg (show 0 ≤ 1 - p - 1 / 4 by linarith) (poissonPmf_nonneg hlo.le y),
      mul_nonneg (sub_nonneg.mpr hpl) (poissonPmf_nonneg hhi.le y)]
  have hmixPos (y : ℕ) : 0 < mixture y :=
    (div_pos (hsumPos y) (by norm_num : (0 : ℝ) < 4)).trans_le (hmix y)
  let M := Real.exp ((hi - lo) ^ 2 / lo)
  have hM : 1 ≤ M := Real.one_le_exp (by positivity)
  let C := |c₁| + |c₂| * M
  have hC : 0 ≤ C := by dsimp [C, M]; positivity
  have hdir (y : ℕ) : |direction y| ≤ C * endpointSum y := by
    have hd₁ : |poissonPmf hi y - poissonPmf lo y| ≤ endpointSum y := by
      apply abs_le.mpr
      dsimp [endpointSum]
      constructor <;> linarith [poissonPmf_nonneg hlo.le y, poissonPmf_nonneg hhi.le y]
    have hd₂ : |poissonPmf u y - poissonPmf lo y| ≤ M * endpointSum y := by
      have ht : poissonPmf u y ≤ M * endpointSum y :=
        poissonPmf_mid_le_endpoint_sum hlo hlu.le huh.le y
      have hL : poissonPmf lo y ≤ M * endpointSum y := calc
        poissonPmf lo y ≤ endpointSum y := le_add_of_nonneg_right (poissonPmf_nonneg hhi.le y)
        _ ≤ M * endpointSum y := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hM (hsumPos y).le
      exact abs_le.mpr ⟨by linarith [hnp y], by linarith [poissonPmf_nonneg hlo.le y]⟩
    calc
      |direction y| ≤ |c₁ * (poissonPmf hi y - poissonPmf lo y)| +
          |c₂ * (poissonPmf u y - poissonPmf lo y)| := abs_add_le _ _
      _ ≤ |c₁| * endpointSum y + |c₂| * (M * endpointSum y) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hd₁ (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hd₂ (abs_nonneg _))
      _ = C * endpointSum y := by unfold C; ring
  have henergy (y : ℕ) : energy y ≤ (4 * C ^ 2) * endpointSum y := by
    change direction y ^ 2 / mixture y ≤ _
    apply (div_le_iff₀ (hmixPos y)).2
    calc
      direction y ^ 2 = |direction y| ^ 2 := (sq_abs _).symm
      _ ≤ (C * endpointSum y) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hdir y) 2
      _ = (4 * C ^ 2) * endpointSum y * (endpointSum y / 4) := by ring
      _ ≤ (4 * C ^ 2) * endpointSum y * mixture y :=
        mul_le_mul_of_nonneg_left (hmix y)
          (mul_nonneg (by positivity) (hsumPos y).le)
  have hnn (y : ℕ) : 0 ≤ energy y := div_nonneg (sq_nonneg _) (hmixPos y).le
  have hsumI : Summable endpointSum :=
    (poissonPmf_hasSum_one hlo.le).summable.add (poissonPmf_hasSum_one hhi.le).summable
  have hS : Summable energy := Summable.of_nonneg_of_le hnn henergy (hsumI.mul_left _)
  have hnonzero : ∃ y, direction y ≠ 0 := by
    by_contra! h
    obtain ⟨h₁, h₂⟩ := poisson_three_row_differences_independent hlu huh h
    exact hc.elim (fun h => h h₁) (fun h => h h₂)
  obtain ⟨y, hy⟩ := hnonzero
  exact ⟨hS, hS.tsum_pos hnn y (div_pos (sq_pos_of_ne_zero hy) (hmixPos y))⟩

/-- The positive Schur complement obtained by eliminating the endpoint weight. -/
theorem poisson_ternary_gram_schur_pos {lo u hi p : ℝ}
    (hlo : 0 < lo) (hlu : lo < u) (huh : u < hi)
    (hpl : 1 / 4 ≤ p) (hpr : p ≤ 3 / 4) :
    let d₁ := fun n : ℕ => poissonPmf hi n - poissonPmf lo n
    let d₂ := fun n : ℕ => poissonPmf u n - poissonPmf lo n
    let Q := fun n : ℕ => (1 - p) * poissonPmf lo n + p * poissonPmf hi n
    let G₁₁ := ∑' n : ℕ, d₁ n ^ 2 / Q n
    let G₁₂ := ∑' n : ℕ, d₁ n * d₂ n / Q n
    let G₂₂ := ∑' n : ℕ, d₂ n ^ 2 / Q n
    0 < G₁₁ ∧ 0 < G₂₂ - G₁₂ ^ 2 / G₁₁ := by
  intro d₁ d₂ Q G₁₁ G₁₂ G₂₂
  let f₁₁ := fun n : ℕ => d₁ n ^ 2 / Q n
  let f₁₂ := fun n : ℕ => d₁ n * d₂ n / Q n
  let f₂₂ := fun n : ℕ => d₂ n ^ 2 / Q n
  have h₁₁ : Summable f₁₁ ∧ 0 < G₁₁ := by
    simpa only [d₁, f₁₁, Q, G₁₁, zero_mul, add_zero, one_mul] using
      poisson_ternary_gram_form_pos hlo hlu huh hpl hpr
        (c₁ := 1) (c₂ := 0) (Or.inl one_ne_zero)
  have h₂₂ : Summable f₂₂ := by
    simpa only [d₂, f₂₂, Q, zero_mul, zero_add, one_mul] using
      (poisson_ternary_gram_form_pos hlo hlu huh hpl hpr
        (c₁ := 0) (c₂ := 1) (Or.inr one_ne_zero)).1
  have hQ (n : ℕ) : Q n ≠ 0 := by
    unfold Q
    exact (add_pos (mul_pos (by linarith) (poissonPmf_pos hlo n))
      (mul_pos (by linarith) (poissonPmf_pos (hlo.trans (hlu.trans huh)) n))).ne'
  have hsum : Summable (fun n : ℕ => (d₁ n + d₂ n) ^ 2 / Q n) := by
    simpa only [d₁, d₂, Q, one_mul] using
      (poisson_ternary_gram_form_pos hlo hlu huh hpl hpr
        (c₁ := 1) (c₂ := 1) (Or.inl one_ne_zero)).1
  have h₁₂ : Summable f₁₂ :=
    ((hsum.sub h₁₁.1).sub h₂₂).mul_left (1 / 2) |>.congr fun n => by
      dsimp [f₁₂, f₁₁, f₂₂]
      field_simp [hQ n]
      ring
  let r := -G₁₂ / G₁₁
  have hpos : 0 < ∑' n : ℕ, (r * d₁ n + d₂ n) ^ 2 / Q n := by
    simpa only [d₁, d₂, Q, one_mul] using
      (poisson_ternary_gram_form_pos hlo hlu huh hpl hpr
        (c₁ := r) (c₂ := 1) (Or.inr one_ne_zero)).2
  have hpoint (n : ℕ) :
      (r * d₁ n + d₂ n) ^ 2 / Q n = r ^ 2 * f₁₁ n + 2 * r * f₁₂ n + f₂₂ n := by
    dsimp [f₁₁, f₁₂, f₂₂]
    field_simp [hQ n]
    ring
  simp_rw [hpoint] at hpos
  rw [Summable.tsum_add ((h₁₁.1.mul_left _).add (h₁₂.mul_left _)) h₂₂,
    Summable.tsum_add (h₁₁.1.mul_left _) (h₁₂.mul_left _), tsum_mul_left, tsum_mul_left] at hpos
  change 0 < r ^ 2 * G₁₁ + 2 * r * G₁₂ + G₂₂ at hpos
  refine ⟨h₁₁.2, ?_⟩
  convert hpos using 1
  unfold r
  field_simp [h₁₁.2.ne']
  ring

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_three_row_differences_independent,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_ternary_gram_form_pos,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_ternary_gram_schur_pos] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
