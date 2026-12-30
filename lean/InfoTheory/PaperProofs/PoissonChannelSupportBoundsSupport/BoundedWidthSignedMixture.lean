import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.Defs

/-!
# A uniform positive extension for the signed ternary Poisson mixture

At the binary-to-ternary threshold the new weight is zero. To apply a smooth implicit
function argument on a neighborhood of that weight, the output mixture must remain positive
even for small negative values of the new weight. A pointwise endpoint likelihood bound
provides such a neighborhood in centered square-root coordinates, uniformly in the dark current.
-/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma log_poissonPmf_div {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (y : ℕ) :
    Real.log (poissonPmf u y / poissonPmf v y) =
      v - u + (y : ℝ) * Real.log (u / v) := by
  rw [Real.log_div (poissonPmf_pos hu y).ne' (poissonPmf_pos hv y).ne']
  unfold poissonPmf
  have hfac : (y.factorial : ℝ) ≠ 0 := by positivity
  rw [Real.log_div (by positivity) hfac, Real.log_div (by positivity) hfac,
    Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_exp, Real.log_exp, Real.log_pow, Real.log_pow, Real.log_div hu.ne' hv.ne']
  ring

/-- Every intermediate Poisson row is bounded by the endpoint sum with a constant
depending only on the widths and lower endpoint. -/
theorem poissonPmf_mid_le_endpoint_sum {lo u hi : ℝ} (hlo : 0 < lo)
    (hlu : lo ≤ u) (huh : u ≤ hi) (y : ℕ) :
    poissonPmf u y ≤ Real.exp ((hi - lo) ^ 2 / lo) *
      (poissonPmf lo y + poissonPmf hi y) := by
  have hu := hlo.trans_le hlu
  have hhi := hu.trans_le huh
  have hcut (v : ℝ) (hv : 0 < v)
      (hlog : Real.log (poissonPmf u y / poissonPmf v y) ≤ (hi - lo) ^ 2 / lo) :
      poissonPmf u y ≤ Real.exp ((hi - lo) ^ 2 / lo) * poissonPmf v y := by
    have h := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (div_pos (poissonPmf_pos hu y) (poissonPmf_pos hv y))] at h
    exact (div_le_iff₀ (poissonPmf_pos hv y)).mp h
  rcases le_total (y : ℝ) u with hy | hy
  · have hlog0 : 0 ≤ Real.log (u / lo) :=
      Real.log_nonneg ((one_le_div hlo).2 hlu)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hu hlo)
    have hsquare : (u - lo) ^ 2 ≤ (hi - lo) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hlu) (by linarith) 2
    have hbound : Real.log (poissonPmf u y / poissonPmf lo y) ≤ (hi - lo) ^ 2 / lo := by
      rw [log_poissonPmf_div hu hlo]
      calc
        lo - u + (y : ℝ) * Real.log (u / lo) ≤ lo - u + u * Real.log (u / lo) :=
          add_le_add_right (mul_le_mul_of_nonneg_right hy hlog0) _
        _ ≤ lo - u + u * (u / lo - 1) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hlog hu.le) _
        _ = (u - lo) ^ 2 / lo := by field_simp [hlo.ne']; ring
        _ ≤ (hi - lo) ^ 2 / lo := div_le_div_of_nonneg_right hsquare hlo.le
    exact (hcut lo hlo hbound).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (poissonPmf_nonneg hhi.le y))
        (Real.exp_pos _).le)
  · have hlog0 : Real.log (u / hi) ≤ 0 :=
      Real.log_nonpos (div_pos hu hhi).le ((div_le_one hhi).2 huh)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hu hhi)
    have hsquare : (hi - u) ^ 2 ≤ (hi - lo) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr huh) (by linarith) 2
    have hbound : Real.log (poissonPmf u y / poissonPmf hi y) ≤ (hi - lo) ^ 2 / lo := by
      rw [log_poissonPmf_div hu hhi]
      calc
        hi - u + (y : ℝ) * Real.log (u / hi) ≤ hi - u + u * Real.log (u / hi) :=
          add_le_add_right (mul_le_mul_of_nonpos_right hy hlog0) _
        _ ≤ hi - u + u * (u / hi - 1) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hlog hu.le) _
        _ = (hi - u) ^ 2 / hi := by field_simp [hhi.ne']; ring
        _ ≤ (hi - lo) ^ 2 / hi := div_le_div_of_nonneg_right hsquare hhi.le
        _ ≤ (hi - lo) ^ 2 / lo :=
          div_le_div_of_nonneg_left (sq_nonneg _) hlo (hlu.trans huh)
    exact (hcut hi hhi hbound).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (poissonPmf_nonneg hlo.le y))
        (Real.exp_pos _).le)

/-- The intermediate-row likelihood bound is uniform in the dark current for bounded centered
square-root width. -/
theorem poissonPmf_bounded_width_le_endpoint_sum {a b t : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (htl : -a ≤ t) (htr : t ≤ a) (y : ℕ) :
    poissonPmf ((b + (a + t) / 2) ^ 2) y ≤ Real.exp (9 * a ^ 2) *
      (poissonPmf (b ^ 2) y + poissonPmf ((b + a) ^ 2) y) := by
  have hb := ha.trans_le hab
  have hl : b ≤ b + (a + t) / 2 := by linarith
  have hh : b + (a + t) / 2 ≤ b + a := by linarith
  have hl' := pow_le_pow_left₀ hb.le hl 2
  have hh' := pow_le_pow_left₀ (hb.le.trans hl) hh 2
  refine (poissonPmf_mid_le_endpoint_sum (by positivity) hl' hh' y).trans ?_
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by
    exact add_nonneg (poissonPmf_nonneg (sq_nonneg _) _) (poissonPmf_nonneg (sq_nonneg _) _))
  have hs : (b + a) ^ 2 - b ^ 2 ≤ 3 * a * b := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hab)]
  have hs' : ((b + a) ^ 2 - b ^ 2) ^ 2 ≤ (3 * a * b) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (hl'.trans hh')) hs 2
  apply (div_le_iff₀ (sq_pos_of_pos hb)).2
  convert hs' using 1
  ring

/-- Uniform pointwise lower and upper bounds for the ternary output mixture when the
middle weight is permitted to have either sign near zero. -/
theorem poisson_bounded_width_signed_mixture_comparable {a b t p q : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (htl : -a ≤ t) (htr : t ≤ a)
    (hpl : 1 / 4 ≤ p) (hpr : p ≤ 3 / 4)
    (hq : |q| ≤ (Real.exp (9 * a ^ 2))⁻¹ / 8) (y : ℕ) :
    let leftRow := poissonPmf (b ^ 2) y
    let rightRow := poissonPmf ((b + a) ^ 2) y
    let middleRow := poissonPmf ((b + (a + t) / 2) ^ 2) y
    let mixture := (1 - p - q) * leftRow + q * middleRow + p * rightRow
    (leftRow + rightRow) / 8 ≤ mixture ∧ mixture ≤ (9 / 8) * (leftRow + rightRow) := by
  intro leftRow rightRow middleRow mixture
  have hleftRow : 0 ≤ leftRow := poissonPmf_nonneg (sq_nonneg _) _
  have hrightRow : 0 ≤ rightRow := poissonPmf_nonneg (sq_nonneg _) _
  have hmiddleRow : 0 ≤ middleRow := poissonPmf_nonneg (sq_nonneg _) _
  let E := Real.exp (9 * a ^ 2)
  have hE : 0 < E := Real.exp_pos _
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hsum : 0 ≤ leftRow + rightRow := add_nonneg hleftRow hrightRow
  have ht := poissonPmf_bounded_width_le_endpoint_sum ha hab htl htr y
  have hdiff : |middleRow - leftRow| ≤ E * (leftRow + rightRow) := by
    apply abs_le.mpr
    constructor
    · have hleftRowbound : leftRow ≤ E * (leftRow + rightRow) := by
        calc
          leftRow ≤ 1 * (leftRow + rightRow) := by simpa only [one_mul] using le_add_of_nonneg_right hrightRow
          _ ≤ _ := mul_le_mul_of_nonneg_right hE1 hsum
      linarith
    · have htm : middleRow ≤ E * (leftRow + rightRow) := ht
      linarith
  have hqbound : |q * (middleRow - leftRow)| ≤ (leftRow + rightRow) / 8 := by
    rw [abs_mul]
    calc
      |q| * |middleRow - leftRow| ≤ (E⁻¹ / 8) * (E * (leftRow + rightRow)) :=
        mul_le_mul hq hdiff (abs_nonneg _) (by positivity)
      _ = (leftRow + rightRow) / 8 := by field_simp [hE.ne']
  have hplainLower : (leftRow + rightRow) / 4 ≤ (1 - p) * leftRow + p * rightRow := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - p - 1 / 4 by linarith) hleftRow,
      mul_nonneg (sub_nonneg.mpr hpl) hrightRow]
  have hplainUpper : (1 - p) * leftRow + p * rightRow ≤ leftRow + rightRow := by
    nlinarith [mul_nonneg (show 0 ≤ p by linarith) hleftRow,
      mul_nonneg (show 0 ≤ 1 - p by linarith) hrightRow]
  have hmix : mixture = (1 - p) * leftRow + p * rightRow + q * (middleRow - leftRow) := by
    unfold mixture
    ring
  constructor <;> rw [hmix] <;> linarith only [hplainLower, hplainUpper, (abs_le.mp hqbound).1,
    (abs_le.mp hqbound).2]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonPmf_mid_le_endpoint_sum,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonPmf_bounded_width_le_endpoint_sum,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_bounded_width_signed_mixture_comparable] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
