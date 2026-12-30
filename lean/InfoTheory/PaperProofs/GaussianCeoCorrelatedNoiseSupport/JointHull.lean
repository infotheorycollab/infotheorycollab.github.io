import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.GapTheorems
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.Witness

/-!
# The joint-`(R₁, R₂, D)` Gaussian Berger–Tung hull

Krithivasan and Pradhan (2009, Lemma 3.1) compare against the convex hull of Gaussian
Berger–Tung points taken jointly in `(R₁, R₂, D)`, which allows time-sharing between different
distortion levels.  Here `jointRBTG r c d` is the slice at distortion `d` of the closed convex hull
of all triples `(R₁, R₂, u)` with `(R₁, R₂)` a single-test-channel Gaussian point at MMSE at most
`u`.  It contains the fixed-`d` region `RBTG r c d`.

The fixed-`d` sum-rate bound `f(d) = ½ log₂ (4(c²α - c r d)/d²)` of Lemma 2(a) remains valid on the
joint hull as soon as its tangent line at `d` supports the function `u ↦ max(0, f(u))`, which we
prove under the explicit condition
`log Λ + log Y ≤ Y - 1`, `Y = 2c(1 - r)/d ≥ 2` (`jointRBTG_sum_ge`), and in particular whenever
`Λ d ≤ c(1 - r)` (`jointRBTG_sum_ge_of_lam`).  We then transfer Theorem 1(b), the negative-`ρ`
part of Theorem 1(a), and Theorem 2(a) to the joint hull.
-/

open Real Set

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-- Triples `(R₁, R₂, u)`: Gaussian Berger–Tung rate pairs at MMSE at most `u`. -/
def jointPoints (r c : ℝ) : Set (ℝ × ℝ × ℝ) := {p | (p.1, p.2.1) ∈ gaussBTPoints r c p.2.2}

/-- The slice at distortion `d` of the closed convex hull of `jointPoints r c` in `(R₁, R₂, D)`. -/
def jointRBTG (r c d : ℝ) : Set (ℝ × ℝ) :=
  {R | (R.1, R.2, d) ∈ closure (convexHull ℝ (jointPoints r c))}

/-- The joint hull contains the fixed-distortion region. -/
theorem RBTG_subset_jointRBTG (r c d : ℝ) : RBTG r c d ⊆ jointRBTG r c d := by
  set T : Set (ℝ × ℝ) := {R | (R.1, R.2, d) ∈ closure (convexHull ℝ (jointPoints r c))} with hT
  have hconv : Convex ℝ T := by
    intro R hR R' hR' a b ha hb hab
    have h := (convex_convexHull ℝ (jointPoints r c)).closure hR hR' ha hb hab
    have e : ((a • R + b • R').1, (a • R + b • R').2, d) =
        a • (R.1, R.2, d) + b • (R'.1, R'.2, d) := by
      ext
      · simp
      · simp
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [← add_mul, hab, one_mul]
    change ((a • R + b • R').1, (a • R + b • R').2, d) ∈ closure (convexHull ℝ (jointPoints r c))
    rw [e]; exact h
  have hclosed : IsClosed T := isClosed_closure.preimage (by fun_prop)
  have hsub : gaussBTPoints r c d ⊆ T := by
    intro R hR
    apply subset_closure
    apply subset_convexHull
    show ((R.1, R.2, d).1, (R.1, R.2, d).2.1) ∈ gaussBTPoints r c (R.1, R.2, d).2.2
    simpa using hR
  exact closure_minimal (convexHull_min hsub hconv) hclosed

/-- A half-space `A - B·D ≤ R₁ + R₂` containing all joint points contains the closed hull. -/
lemma joint_halfspace {r c A B : ℝ}
    (h : ∀ p ∈ jointPoints r c, A - B * p.2.2 ≤ p.1 + p.2.1) :
    ∀ p ∈ closure (convexHull ℝ (jointPoints r c)), A - B * p.2.2 ≤ p.1 + p.2.1 := by
  set H : Set (ℝ × ℝ × ℝ) := {p | A - B * p.2.2 ≤ p.1 + p.2.1} with hH
  have hHc : IsClosed H := isClosed_le (by fun_prop) (by fun_prop)
  have hHv : Convex ℝ H := by
    intro p hp q hq a b ha hb hab
    simp only [hH, mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    have h1 := mul_le_mul_of_nonneg_left hp ha
    have h2 := mul_le_mul_of_nonneg_left hq hb
    have e : A = a * A + b * A := by rw [← add_mul, hab, one_mul]
    nlinarith
  exact closure_minimal (convexHull_min (show jointPoints r c ⊆ H from fun p hp => h p hp) hHv) hHc

/-! ### The tangent-line analysis -/

/-- `G(u) = ½ log (K - u) - log u + B u`. -/
def tanG (K B u : ℝ) : ℝ := (1 / 2) * Real.log (K - u) - Real.log u + B * u

lemma tanG_hasDerivAt {K B u : ℝ} (hu : 0 < u) (huK : u < K) :
    HasDerivAt (tanG K B) (1 / 2 * (-1 / (K - u)) - u⁻¹ + B * 1) u := by
  have h1 : HasDerivAt (fun v : ℝ => K - v) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub K
  exact (((h1.log (by linarith)).const_mul (1 / 2)).sub (Real.hasDerivAt_log hu.ne')).add
    ((hasDerivAt_id u).const_mul B)

lemma mono_of_hasDeriv {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Ioo a b, 0 ≤ f' x) :
    f a ≤ f b := by
  have hmon := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (by
      rw [interior_Icc]
      exact fun x hx => (hf x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
    (by
      rw [interior_Icc]
      intro x hx
      rw [(hf x (Ioo_subset_Icc_self hx)).deriv]
      exact hpos x hx)
  exact hmon (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab

lemma anti_of_hasDeriv {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ Ioo a b, f' x ≤ 0) :
    f b ≤ f a := by
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (by
      rw [interior_Icc]
      exact fun x hx => (hf x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
    (by
      rw [interior_Icc]
      intro x hx
      rw [(hf x (Ioo_subset_Icc_self hx)).deriv]
      exact hneg x hx)
  exact hanti (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab

/-- Factorization of `G'` for the tangent slope `B = ½/(K - d) + 1/d`. -/
lemma tanG_deriv_eq {K d x : ℝ} (hd : 0 < d) (hdK : d < K) (hx : 0 < x) (hxK : x < K) :
    1 / 2 * (-1 / (K - x)) - x⁻¹ + (1 / 2 / (K - d) + 1 / d) * 1 =
      (x - d) * (2 * (K - d) * (K - x) - x * d) / (2 * x * d * (K - d) * (K - x)) := by
  have h1 : K - x ≠ 0 := by linarith
  have h2 : K - d ≠ 0 := by linarith
  field_simp
  ring

/-- **Tangent-line lemma.**  With `B = ½/(K - d) + 1/d`, if `d ≤ K - d`, `d ≤ dz < K` and
`G(d) ≤ G(dz)`, then `G(d) ≤ G(u)` for every `u ∈ (0, dz]`. -/
lemma tangent_core {K d dz u : ℝ} (hd : 0 < d) (hdKd : d ≤ K - d) (hddz : d ≤ dz) (hdzK : dz < K)
    (hend : tanG K (1 / 2 / (K - d) + 1 / d) d ≤ tanG K (1 / 2 / (K - d) + 1 / d) dz)
    (hu : 0 < u) (hudz : u ≤ dz) :
    tanG K (1 / 2 / (K - d) + 1 / d) d ≤ tanG K (1 / 2 / (K - d) + 1 / d) u := by
  set B := 1 / 2 / (K - d) + 1 / d with hB
  have hdK : d < K := by linarith
  set f' : ℝ → ℝ := fun x => 1 / 2 * (-1 / (K - x)) - x⁻¹ + B * 1 with hf'
  have hderiv : ∀ a b : ℝ, 0 < a → b < K → ∀ x ∈ Icc a b, HasDerivAt (tanG K B) (f' x) x :=
    fun a b ha hb x hx => tanG_hasDerivAt (lt_of_lt_of_le ha hx.1) (lt_of_le_of_lt hx.2 hb)
  have hval : ∀ x, 0 < x → x < K →
      f' x = (x - d) * (2 * (K - d) * (K - x) - x * d) / (2 * x * d * (K - d) * (K - x)) := by
    intro x hx hxK
    simp only [hf', hB]
    exact tanG_deriv_eq hd hdK hx hxK
  have hden : ∀ x, 0 < x → x < K → 0 < 2 * x * d * (K - d) * (K - x) := by
    intro x hx hxK
    have : 0 < K - x := by linarith
    have : 0 < K - d := by linarith
    positivity
  rcases le_total u d with hud | hdu
  · -- decreasing on `[u, d]`
    apply anti_of_hasDeriv hud (hderiv u d hu hdK)
    intro x hx
    have hxK : x < K := by linarith [hx.2]
    have hx0 : 0 < x := lt_trans hu hx.1
    rw [hval x hx0 hxK]
    apply div_nonpos_iff.2 (Or.inr ⟨?_, (hden x hx0 hxK).le⟩)
    have hψ : 0 ≤ 2 * (K - d) * (K - x) - x * d := by
      have h1 : d ≤ K - x := by linarith [hx.2]
      have h2 : x * d ≤ d * d := mul_le_mul_of_nonneg_right hx.2.le hd.le
      nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hψ
  · by_cases hψu : 0 ≤ 2 * (K - d) * (K - u) - u * d
    · -- increasing on `[d, u]`
      apply mono_of_hasDeriv hdu (hderiv d u hd (by linarith))
      intro x hx
      have hxK : x < K := by linarith [hx.2]
      have hx0 : 0 < x := lt_trans hd hx.1
      rw [hval x hx0 hxK]
      apply div_nonneg _ (hden x hx0 hxK).le
      have hψ : 0 ≤ 2 * (K - d) * (K - x) - x * d := by
        have : 0 ≤ (u - x) * (2 * (K - d) + d) :=
          mul_nonneg (by linarith [hx.2]) (by linarith)
        nlinarith
      exact mul_nonneg (by linarith [hx.1]) hψ
    · -- decreasing on `[u, dz]`, then compare with the right endpoint
      push_neg at hψu
      have h := anti_of_hasDeriv hudz (hderiv u dz hu hdzK) (by
        intro x hx
        have hxK : x < K := by linarith [hx.2]
        have hx0 : 0 < x := lt_trans hu hx.1
        rw [hval x hx0 hxK]
        apply div_nonpos_iff.2 (Or.inr ⟨?_, (hden x hx0 hxK).le⟩)
        have hψ : 2 * (K - d) * (K - x) - x * d ≤ 0 := by
          have : 0 ≤ (x - u) * (2 * (K - d) + d) :=
            mul_nonneg (by linarith [hx.1]) (by linarith)
          nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) hψ)
      linarith

/-- `log₂` form of the sum-rate function in natural logarithms. -/
lemma sumfun_eq {r c u : ℝ} (hr0 : 0 < r) (hc : 0 < c) (hu : 0 < u)
    (huK : u < c * (1 - r ^ 2) / r) :
    log2 (4 * (c ^ 2 * (1 - r ^ 2) - c * r * u) / u ^ 2) =
      (Real.log (4 * c * r) + 2 * tanG (c * (1 - r ^ 2) / r) 0 u) / Real.log 2 := by
  have hKu : 0 < c * (1 - r ^ 2) / r - u := by linarith
  have e : 4 * (c ^ 2 * (1 - r ^ 2) - c * r * u) / u ^ 2 =
      (4 * c * r) * (c * (1 - r ^ 2) / r - u) / u ^ 2 := by
    field_simp
  unfold log2 tanG
  rw [e, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hKu.ne',
    Real.log_pow]
  push_cast
  ring

/-- `log y ≤ y / 2` for `y > 0`. -/
lemma log_le_half {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / 2 := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hy.le] at h1
  have h2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  nlinarith [sq_nonneg (Real.sqrt y - 2)]

/-- **Joint-hull sum-rate bound.**  Let `Y = 2c(1 - r)/d`.  If `d ≤ c(1 - r)` and
`log Λ + log Y ≤ Y - 1` (`Λ = √((1+r)/(1-r))`), then every pair in the joint hull at distortion `d`
obeys the fixed-`d` bound of Lemma 2(a). -/
theorem jointRBTG_sum_ge {r c d : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c) (hd : 0 < d)
    (h2 : d ≤ c * (1 - r))
    (hlog : Real.log (Lam r) + Real.log (2 * c * (1 - r) / d) ≤ 2 * c * (1 - r) / d - 1)
    {R : ℝ × ℝ} (hR : R ∈ jointRBTG r c d) :
    (1 / 2) * log2 (4 * (c ^ 2 * (1 - r ^ 2) - c * r * d) / d ^ 2) ≤ R.1 + R.2 := by
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  have h1r : 0 < 1 - r := by linarith
  set K := c * (1 - r ^ 2) / r with hK
  set dz := 2 * c * (1 - r) with hdz
  have hKdz : dz < K := by
    rw [hK, hdz, lt_div_iff₀ hr0]
    have : 0 < c * (1 - r) * (1 - r) := by positivity
    nlinarith
  have hKd : d ≤ K - d := by
    have : c * (1 - r) ≤ K - c * (1 - r) := by
      rw [hK, le_sub_iff_add_le, le_div_iff₀ hr0]
      have : 0 < c * (1 - r) * (1 - r) := by positivity
      nlinarith
    linarith
  have hddz : d ≤ dz := by rw [hdz]; nlinarith
  have hdK : d < K := by linarith
  set B := 1 / 2 / (K - d) + 1 / d with hB
  have hB0 : 0 ≤ B := by
    have : 0 < K - d := by linarith
    positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set G := tanG K B with hG
  -- `G₀ = tanG K 0`
  have hG0 : ∀ u, G u = tanG K 0 u + B * u := by
    intro u; simp only [hG, tanG]; ring
  -- `f(dz) = 0`
  have hfdz : Real.log (4 * c * r) + 2 * tanG K 0 dz = 0 := by
    have hKdz' : K - dz = c * (1 - r) ^ 2 / r := by
      rw [hK, hdz]; field_simp; ring
    unfold tanG
    rw [hKdz', Real.log_div (by positivity) hr0.ne', Real.log_mul hc.ne' (by positivity),
      Real.log_pow, hdz, Real.log_mul (by positivity) h1r.ne', Real.log_mul (by norm_num) hc.ne',
      Real.log_mul (by positivity) hr0.ne', Real.log_mul (by norm_num) hc.ne']
    push_cast
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    rw [this]; ring
  -- the endpoint inequality `E := ½ log(4cr) + G₀(d) - B(dz - d) ≤ 0`
  have hE : Real.log (4 * c * r) + 2 * tanG K 0 d - 2 * B * (dz - d) ≤ 0 := by
    set Y := dz / d with hY
    have hYpos : 0 < Y := by positivity
    have hBY : Y - 1 ≤ B * (dz - d) := by
      have : 0 ≤ 1 / 2 / (K - d) * (dz - d) := by
        have : 0 < K - d := by linarith
        apply mul_nonneg (by positivity); linarith
      rw [hB, add_mul, hY, div_sub_one hd.ne', one_div_mul_eq_div]
      linarith
    -- `log(4cr) + 2 G₀(d) ≤ log(4c²α) - 2 log d = 2 (log Λ + log Y)`
    have hlogK : Real.log (K - d) ≤ Real.log K := Real.log_le_log (by linarith) (by linarith)
    have hsplit : Real.log (4 * c * r) + Real.log K = 2 * (Real.log (Lam r) + Real.log Y) +
        2 * Real.log d := by
      have hLam2 : Lam r ^ 2 = (1 + r) / (1 - r) := Lam_sq hr1 hr0
      have hprod : 4 * c * r * K = (Lam r * Y) ^ 2 * d ^ 2 := by
        rw [mul_pow, hLam2, hY, hdz, hK]; field_simp; ring
      have hLY : 0 < Lam r * Y := mul_pos (Lam_pos hr0 hr1) hYpos
      rw [← Real.log_mul (by positivity) (by positivity), hprod,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_mul (Lam_pos hr0 hr1).ne' hYpos.ne']
      push_cast; ring
    have : Real.log (4 * c * r) + 2 * tanG K 0 d ≤ 2 * (Real.log (Lam r) + Real.log Y) := by
      unfold tanG; nlinarith
    have hlog' : Real.log (Lam r) + Real.log Y ≤ Y - 1 := by rw [hY, hdz]; exact hlog
    nlinarith
  -- the support inequality for every joint point
  have hsupp : ∀ p ∈ jointPoints r c,
      ((1 / 2) * log2 (4 * (c ^ 2 * (1 - r ^ 2) - c * r * d) / d ^ 2) + B / Real.log 2 * d)
        - B / Real.log 2 * p.2.2 ≤ p.1 + p.2.1 := by
    intro p hp
    have hp' : (p.1, p.2.1) ∈ gaussBTPoints r c p.2.2 := hp
    obtain ⟨b₁, b₂, hb₁, hb₂, -, -, hsum, hdist⟩ := id hp'
    have hZ1 : 1 ≤ faceZ r b₁ b₂ := by
      unfold faceZ
      have : 0 ≤ (1 - r ^ 2) * b₁ * b₂ := by positivity
      linarith
    have hsum0 : 0 ≤ p.1 + p.2.1 := by
      have : 0 ≤ log2 (faceZ r b₁ b₂) := by
        unfold log2; exact div_nonneg (Real.log_nonneg hZ1) hl2.le
      simp only at hsum; linarith
    have hu : 0 < p.2.2 := by
      refine lt_of_lt_of_le ?_ hdist
      unfold btDist
      apply div_pos _ (by linarith)
      have : 0 ≤ (1 - r ^ 2) * b₂ + c ^ 2 * (1 - r ^ 2) * b₁ := by positivity
      nlinarith [sq_nonneg (r - c)]
    have hfd : (1 / 2) * log2 (4 * (c ^ 2 * (1 - r ^ 2) - c * r * d) / d ^ 2) =
        (Real.log (4 * c * r) + 2 * tanG K 0 d) / (2 * Real.log 2) := by
      rw [sumfun_eq hr0 hc hd hdK, ← hK]; field_simp
    have hLHS : ((1 / 2) * log2 (4 * (c ^ 2 * (1 - r ^ 2) - c * r * d) / d ^ 2) +
        B / Real.log 2 * d) - B / Real.log 2 * p.2.2 =
        (Real.log (4 * c * r) + 2 * tanG K 0 d + 2 * B * d - 2 * B * p.2.2) /
          (2 * Real.log 2) := by
      rw [hfd]; field_simp
      try ring
    rw [hLHS]
    rcases le_or_gt p.2.2 dz with hle | hlt
    · -- `u ≤ dz`: the tangent line lies below `f`
      have hpos : c * r * p.2.2 < c ^ 2 * (1 - r ^ 2) := by
        have : p.2.2 < K := lt_of_le_of_lt hle hKdz
        rw [hK, lt_div_iff₀ hr0] at this
        nlinarith
      have hf := gaussBTPoints_sum_ge hr0 hr1 hc hu hpos hp'
      simp only at hf
      have hfu : (1 / 2) * log2 (4 * (c ^ 2 * (1 - r ^ 2) - c * r * p.2.2) / p.2.2 ^ 2) =
          (Real.log (4 * c * r) + 2 * tanG K 0 p.2.2) / (2 * Real.log 2) := by
        rw [sumfun_eq hr0 hc hu (lt_of_le_of_lt hle hKdz), ← hK]; field_simp
      have hend : G d ≤ G dz := by
        rw [hG0, hG0]; linarith
      have htan := tangent_core hd hKd hddz hKdz hend hu hle
      have htan' : tanG K 0 d + B * d ≤ tanG K 0 p.2.2 + B * p.2.2 := by
        rw [← hG0, ← hG0]; exact htan
      have key : Real.log (4 * c * r) + 2 * tanG K 0 d + 2 * B * d - 2 * B * p.2.2 ≤
          Real.log (4 * c * r) + 2 * tanG K 0 p.2.2 := by linarith
      calc (Real.log (4 * c * r) + 2 * tanG K 0 d + 2 * B * d - 2 * B * p.2.2) /
            (2 * Real.log 2)
          ≤ (Real.log (4 * c * r) + 2 * tanG K 0 p.2.2) / (2 * Real.log 2) :=
            div_le_div_of_nonneg_right key (by positivity)
        _ ≤ p.1 + p.2.1 := by rw [← hfu]; exact hf
    · -- `u > dz`: the tangent line is already nonpositive
      have h3 : B * dz ≤ B * p.2.2 := mul_le_mul_of_nonneg_left hlt.le hB0
      have key : Real.log (4 * c * r) + 2 * tanG K 0 d + 2 * B * d - 2 * B * p.2.2 ≤ 0 := by
        linarith
      exact le_trans (div_nonpos_iff.2 (Or.inr ⟨key, by positivity⟩)) hsum0
  have := joint_halfspace hsupp (R.1, R.2, d) hR
  simp only at this
  linarith

/-- Sufficient condition: `Λ d ≤ c (1 - r)` (`Y ≥ 2Λ`). -/
theorem jointRBTG_sum_ge_of_lam {r c d : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (hd : 0 < d) (hΛ : Lam r * d ≤ c * (1 - r)) {R : ℝ × ℝ} (hR : R ∈ jointRBTG r c d) :
    (1 / 2) * log2 (4 * (c ^ 2 * (1 - r ^ 2) - c * r * d) / d ^ 2) ≤ R.1 + R.2 := by
  have hL1 : 1 ≤ Lam r := by
    unfold Lam
    rw [Real.le_sqrt (by norm_num) (by apply div_nonneg <;> linarith), one_pow,
      le_div_iff₀ (by linarith)]
    linarith
  have hLpos : 0 < Lam r := by linarith
  have h2 : d ≤ c * (1 - r) := le_trans (by nlinarith) hΛ
  apply jointRBTG_sum_ge hr0 hr1 hc hd h2 _ hR
  set Y := 2 * c * (1 - r) / d with hY
  have hYL : 2 * Lam r ≤ Y := by
    rw [hY, le_div_iff₀ hd]; nlinarith
  have hYpos : 0 < Y := by linarith
  have h1 := Real.log_le_sub_one_of_pos hLpos
  have h2 := log_le_half hYpos
  linarith

/-- Sufficient condition in polynomial form: `(1 + r) d² ≤ c² (1 - r)³`. -/
theorem lam_mul_le_of_poly {r c d : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c) (hd : 0 < d)
    (hpoly : (1 + r) * d ^ 2 ≤ c ^ 2 * (1 - r) ^ 3) : Lam r * d ≤ c * (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hsq : (Lam r * d) ^ 2 ≤ (c * (1 - r)) ^ 2 := by
    rw [mul_pow, Lam_sq hr1 hr0, div_mul_eq_mul_div, div_le_iff₀ h1r]
    nlinarith
  have hLpos := Lam_pos hr0 hr1
  nlinarith [sq_nonneg (Lam r * d - c * (1 - r)), sq_nonneg (Lam r * d + c * (1 - r)),
    mul_pos hLpos hd, mul_pos hc h1r]

/-- Sufficient condition in logarithmic form: `Y ≥ 2` and `log Λ ≤ Y/2 - 1`. -/
theorem jointRBTG_sum_ge_of_log {r c d : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (hd : 0 < d) (hY2 : 2 * d ≤ 2 * c * (1 - r))
    (hcap : Real.log (Lam r) ≤ c * (1 - r) / d - 1) {R : ℝ × ℝ} (hR : R ∈ jointRBTG r c d) :
    (1 / 2) * log2 (4 * (c ^ 2 * (1 - r ^ 2) - c * r * d) / d ^ 2) ≤ R.1 + R.2 := by
  apply jointRBTG_sum_ge hr0 hr1 hc hd (by linarith) _ hR
  have hYpos : 0 < 2 * c * (1 - r) / d := by
    have : 0 < 1 - r := by linarith
    positivity
  have h2 := log_le_half hYpos
  have e : 2 * c * (1 - r) / d / 2 = c * (1 - r) / d := by ring
  linarith

/-- Joint-hull analogue of `RBTG_sum_lb`. -/
theorem jointRBTG_sum_lb {r c d D B : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c) (hd : 0 < d)
    (hdD : d ≤ D) (hpos : c * r * D < c ^ 2 * (1 - r ^ 2)) (hB : 0 < B)
    (hBle : B ≤ 4 * (c ^ 2 * (1 - r ^ 2) - c * r * D) / D ^ 2)
    (hΛ : Lam r * D ≤ c * (1 - r)) {R : ℝ × ℝ} (hR : R ∈ jointRBTG r c d) :
    (1 / 2) * log2 B ≤ R.1 + R.2 := by
  have hm : 0 ≤ c * r := by positivity
  have hΛd : Lam r * d ≤ c * (1 - r) :=
    le_trans (mul_le_mul_of_nonneg_left hdD (Lam_pos hr0 hr1).le) hΛ
  have h := jointRBTG_sum_ge_of_lam hr0 hr1 hc hd hΛd hR
  have hmono := ratio_mono hm hd hdD hpos
  have := log2_le_log2 hB (hBle.trans hmono)
  linarith

/-! ### Theorem 1(b) on the joint hull -/

lemma witness_bt_joint {r c : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (hV : 0 < 1 + c ^ 2 - 2 * r * c)
    (hpos : c * r * (3216 / 10 ^ 7 * (1 + c ^ 2 - 2 * r * c)) < c ^ 2 * (1 - r ^ 2))
    (hB : 7 / 4 * 2 ^ 30 ≤ 4 * (c ^ 2 * (1 - r ^ 2) - c * r * (3216 / 10 ^ 7 *
      (1 + c ^ 2 - 2 * r * c))) / (3216 / 10 ^ 7 * (1 + c ^ 2 - 2 * r * c)) ^ 2)
    (hpoly : (1 + r) * (3216 / 10 ^ 7 * (1 + c ^ 2 - 2 * r * c)) ^ 2 ≤ c ^ 2 * (1 - r) ^ 3) :
    ∀ R ∈ jointRBTG r c (gamma0 256 (11 / 2) * (1 + c ^ 2 - 2 * r * c)),
      (77 / 5 : ℝ) ≤ R.1 + R.2 := by
  intro R hR
  have hΛ := lam_mul_le_of_poly hr0 hr1 hc (by positivity) hpoly
  have h := jointRBTG_sum_lb hr0 hr1 hc (mul_pos gamma0_pos hV)
    (mul_le_mul_of_nonneg_right gamma0_le hV.le) hpos (by norm_num) hB hΛ hR
  have := log2_B_ge
  linarith

/-- **Witness A on the joint hull.** -/
theorem witnessA_joint :
    ∀ R ∈ jointRBTG (9899 / 10001) 1 (gamma0 256 (11 / 2) * (1 + 1 ^ 2 - 2 * (9899 / 10001) * 1)),
      (77 / 5 : ℝ) ≤ R.1 + R.2 :=
  witness_bt_joint (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- **Witness B on the joint hull.** -/
theorem witnessB_joint :
    let r := ceoR (1 / 10000) 1 1000000 (99 / 100)
    let c := ceoC (1 / 10000) 1 1000000 (99 / 100)
    ∀ R ∈ jointRBTG r c (gamma0 256 (11 / 2) * (1 + c ^ 2 - 2 * r * c)),
      (77 / 5 : ℝ) ≤ R.1 + R.2 := by
  intro r c
  have hk : ceoK 1 1000000 (99 / 100) = 990 := by
    unfold ceoK
    rw [show (1 : ℝ) * 1000000 = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hku : (1 : ℝ) < ceoK 1 1000000 (99 / 100) := by rw [hk]; norm_num
  obtain ⟨hc0, hcr, hr1, hrc⟩ := ceo_pos_regime (s := 1 / 10000) (by norm_num) one_pos
    (by norm_num) (by rw [abs_of_pos (by norm_num)]; norm_num) hku
  rw [hk] at hrc
  have hc2 := ceoC_sq (ρ := 99 / 100) (s := 1 / 10000) (u := 1) (v := 1000000) (by norm_num)
    one_pos (by norm_num)
  rw [hk] at hc2
  norm_num at hrc hc2
  have hr0 : 0 < r := lt_trans hc0 hcr
  have e1 : c ^ 2 * (1 - r ^ 2) = c ^ 2 - (r * c) ^ 2 := by ring
  have e2 : c * r = r * c := by ring
  have e3 : 1 + c ^ 2 - 2 * r * c = 1 + c ^ 2 - 2 * (r * c) := by ring
  have hc2' : c ^ 2 = _ := hc2
  have hrc' : r * c = _ := hrc
  -- `r ≤ 0.99` and `c ≥ 0.98`
  have hcge : 98 / 100 ≤ c := by nlinarith
  have hrle : r ≤ 99 / 100 := by
    by_contra h
    push_neg at h
    have : 99 / 100 * c < r * c := mul_lt_mul_of_pos_right h hc0
    rw [hrc'] at this
    nlinarith
  apply witness_bt_joint hr0 hr1 hc0
  · rw [e3, hc2', hrc']; norm_num
  · rw [e1, e2, e3, hc2', hrc']; norm_num
  · rw [e1, e2, e3, hc2', hrc']; norm_num
  · rw [e3, hc2', hrc']
    have h1 : (0 : ℝ) < 1 - r := by linarith
    have hcube : (1 / 100 : ℝ) ^ 3 ≤ (1 - r) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have h1r : 1 + r ≤ 2 := by linarith
    norm_num
    nlinarith

/-! ### Theorem 1(a), negative `ρ`, on the joint hull -/

/-- **Theorem 1(a), negative `ρ`, per instance, joint hull** (for `log Λ(r) ≤ 1500`). -/
theorem neg_family_gap_joint {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hcap : Real.log (Lam r) ≤ 1500) (g : ℝ)
    (hg : (Rstar.1 + g, Rstar.2 + g) ∈
      jointRBTG r 1 (gamma0 256 (11 / 2) * (1 + 1 ^ 2 - 2 * r * 1))) :
    (1 / 4) * log2 ((1 + r) / (4 * (1 - r))) - 41 / 40 ≤ g := by
  have hγ0 := gamma0_pos
  have hγ := gamma0_le
  set γ := gamma0 256 (11 / 2)
  have h1r : 0 < 1 - r := by linarith
  have hV : 0 < 1 + 1 ^ 2 - 2 * r * 1 := by linarith
  have hd : 0 < γ * (1 + 1 ^ 2 - 2 * r * 1) := mul_pos hγ0 hV
  have hdform : γ * (1 + 1 ^ 2 - 2 * r * 1) = 2 * γ * (1 - r) := by ring
  have hpos : 1 * r * (γ * (1 + 1 ^ 2 - 2 * r * 1)) < 1 ^ 2 * (1 - r ^ 2) := by
    have e1 : 1 * r * (γ * (1 + 1 ^ 2 - 2 * r * 1)) = (1 - r) * (2 * r * γ) := by ring
    have e2 : (1 : ℝ) ^ 2 * (1 - r ^ 2) = (1 - r) * (1 + r) := by ring
    rw [e1, e2]
    apply mul_lt_mul_of_pos_left _ h1r
    have : 2 * r * γ ≤ 2 * r * gbar := by gcongr
    unfold gbar at this; nlinarith
  have hY2 : 2 * (γ * (1 + 1 ^ 2 - 2 * r * 1)) ≤ 2 * 1 * (1 - r) := by
    rw [hdform]; nlinarith
  have hcap' : Real.log (Lam r) ≤ 1 * (1 - r) / (γ * (1 + 1 ^ 2 - 2 * r * 1)) - 1 := by
    rw [hdform, show 1 * (1 - r) / (2 * γ * (1 - r)) = 1 / (2 * γ) by field_simp]
    have : 1500 ≤ 1 / (2 * γ) - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hsum := jointRBTG_sum_ge_of_log hr0 hr1 one_pos hd hY2 hcap' hg
  have hA := neg_A_ge hr0 hr1 hγ0 hγ
  have hL2 : 0 < (1 + r) / (4 * (1 - r)) := by positivity
  have hK : 0 < 4 * (1 - gbar) / gbar ^ 2 := by unfold gbar; norm_num
  have hlog := log2_le_log2 (mul_pos hL2 hK) hA
  rw [log2_mul' hL2 hK] at hlog
  have hR := two_Rsum_eq
  have hX : log2 (2 ^ 16 * Xc) ≤ log2 (2 ^ 16 * Xbar) :=
    log2_le_log2 (by have := Xc_pos; positivity) (by have := Xc_le; nlinarith)
  have hc := neg_const_le
  simp only at hsum
  have hsum' : (1 / 2) * log2 (4 * (1 ^ 2 * (1 - r ^ 2) - 1 * r * (γ * (1 + 1 ^ 2 - 2 * r * 1))) /
      (γ * (1 + 1 ^ 2 - 2 * r * 1)) ^ 2) ≤ Rstar.1 + g + (Rstar.2 + g) := hsum
  exact gap_combine hlog hsum' hR hX hc

/-- **Theorem 1(a), negative `ρ`, separation on the joint hull for `|ρ| > 0.9712`.** -/
theorem neg_separation_joint {t : ℝ} (ht : 9712 / 10000 < t) (ht1 : t < 1) :
    ∃ s : ℝ, 0 < s ∧ s + ceoK 1 1 (-t) < 0 ∧
      Rstar ∈ sqRegion (ceoR s 1 1 (-t)) (ceoC s 1 1 (-t)) (gamma0 256 (11 / 2) *
        (1 + ceoC s 1 1 (-t) ^ 2 - 2 * ceoR s 1 1 (-t) * ceoC s 1 1 (-t))) ∧
      Rstar ∉ jointRBTG (ceoR s 1 1 (-t)) (ceoC s 1 1 (-t)) (gamma0 256 (11 / 2) *
        (1 + ceoC s 1 1 (-t) ^ 2 - 2 * ceoR s 1 1 (-t) * ceoC s 1 1 (-t))) := by
  set r := (t + 9712 / 10000) / 2 with hrdef
  have hr0 : 0 < r := by rw [hrdef]; linarith
  have hrt : r < t := by rw [hrdef]; linarith
  have hr1 : r < 1 := by linarith
  have hrlo : 9712 / 10000 ≤ r := by rw [hrdef]; linarith
  have hrhi : r ≤ 9856 / 10000 := by rw [hrdef]; linarith
  obtain ⟨hs, hsk, hR, hC⟩ := neg_instance (s := (t - r) / (1 + r)) ht1 hr0 hrt rfl
  refine ⟨(t - r) / (1 + r), hs, hsk, ?_⟩
  rw [hR, hC]
  refine ⟨Rstar_mem hr0 hr1, ?_⟩
  intro hmem
  have hγ0 := gamma0_pos
  have hγ := gamma0_le
  set γ := gamma0 256 (11 / 2)
  have h1r : 0 < 1 - r := by linarith
  set d := γ * (1 + 1 ^ 2 - 2 * r * 1) with hddef
  have hd : 0 < d := mul_pos hγ0 (by linarith)
  have hdform : d = 2 * γ * (1 - r) := by rw [hddef]; ring
  have hpoly : (1 + r) * d ^ 2 ≤ 1 ^ 2 * (1 - r) ^ 3 := by
    rw [hdform]
    have hγ2 : γ ^ 2 ≤ gbar ^ 2 := pow_le_pow_left₀ hγ0.le hγ 2
    have : (1 + r) * (4 * γ ^ 2) ≤ 1 - r := by
      unfold gbar at hγ2; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (1 - r))]
  have hΛ := lam_mul_le_of_poly hr0 hr1 one_pos hd hpoly
  have hpos : 1 * r * d < 1 ^ 2 * (1 - r ^ 2) := by
    rw [hdform]
    have : r * γ ≤ r * gbar := by gcongr
    unfold gbar at this; nlinarith
  have hsum := jointRBTG_sum_ge_of_lam hr0 hr1 one_pos hd hΛ hmem
  have hnum : 2 ^ 16 * Xc * d ^ 2 < 4 * (1 ^ 2 * (1 - r ^ 2) - 1 * r * d) := by
    have hX := Xc_le
    have hXp := Xc_pos
    have hγ2 : γ ^ 2 ≤ gbar ^ 2 := pow_le_pow_left₀ hγ0.le hγ 2
    have e1 : 4 * (1 ^ 2 * (1 - r ^ 2) - 1 * r * d) = 4 * (1 - r) * (1 + r - 2 * r * γ) := by
      rw [hdform]; ring
    have e2 : 2 ^ 16 * Xc * d ^ 2 = 4 * (1 - r) * (2 ^ 16 * Xc * γ ^ 2 * (1 - r)) := by
      rw [hdform]; ring
    rw [e1, e2]
    apply mul_lt_mul_of_pos_left _ (by linarith)
    have hlin : 2 ^ 16 * Xbar * gbar ^ 2 * (1 - r) < 1 + r - 2 * r * gbar := by
      unfold Xbar gbar; norm_num; nlinarith
    have hXg : Xc * γ ^ 2 ≤ Xbar * gbar ^ 2 :=
      mul_le_mul hX hγ2 (by positivity) (by unfold Xbar; norm_num)
    have : r * γ ≤ r * gbar := by gcongr
    nlinarith
  have hA : 2 ^ 16 * Xc < 4 * (1 ^ 2 * (1 - r ^ 2) - 1 * r * d) / d ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]; exact hnum
  have hlt := log2_lt_log2 (by have := Xc_pos; positivity) hA
  have hR2 := two_Rsum_eq
  have hsum' : (1 / 2) * log2 (4 * (1 ^ 2 * (1 - r ^ 2) - 1 * r * d) / d ^ 2) ≤
      Rstar.1 + Rstar.2 := hsum
  exact sum_contra hsum' hR2 hlt

/-! ### Theorem 2(a) on the joint hull -/

/-- Shift forced on the KP pair by any sum-rate lower bound `f(d)`. -/
lemma shift_of_sum {r c d V g : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c) (hd : 0 < d)
    (hV : 0 < V) (hpos : c * r * d < c ^ 2 * (1 - r ^ 2))
    (h : (1 / 2) * log2 (4 * (c ^ 2 * (1 - r ^ 2) - c * r * d) / d ^ 2) ≤
      ((-(1 / 2)) * log2 (d / (2 * V)) + g) + ((-(1 / 2)) * log2 (d / (2 * V)) + g)) :
    (1 / 2) * log2 ((c ^ 2 * (1 - r ^ 2) - c * r * d) / V ^ 2) ≤ 2 * g := by
  have hK : 0 < c ^ 2 * (1 - r ^ 2) - c * r * d := by linarith
  have e : 4 * (c ^ 2 * (1 - r ^ 2) - c * r * d) / d ^ 2 =
      ((c ^ 2 * (1 - r ^ 2) - c * r * d) / V ^ 2) * (2 * V / d) ^ 2 := by
    field_simp; ring
  have h2V : 0 < 2 * V / d := by positivity
  rw [e, log2_mul' (by positivity) (by positivity),
    show (2 * V / d) ^ 2 = (2 * V / d) * (2 * V / d) by ring, log2_mul' h2V h2V] at h
  have e2 : log2 (d / (2 * V)) = - log2 (2 * V / d) := by
    rw [← log2_inv']; congr 1; field_simp
  rw [e2] at h
  linarith

/-- Theorem 2(a), per instance, against the joint hull. -/
theorem kp_gap_instance_joint {r c θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ d : ℝ, 0 < d ∧ d < 1 + c ^ 2 - 2 * r * c ∧ ∀ g : ℝ,
      ((-(1 / 2)) * log2 (d / (2 * (1 + c ^ 2 - 2 * r * c))) + g,
        (-(1 / 2)) * log2 (d / (2 * (1 + c ^ 2 - 2 * r * c))) + g) ∈ jointRBTG r c d →
      (1 / 4) * log2 (c ^ 2 * (1 - r ^ 2) / (1 + c ^ 2 - 2 * r * c) ^ 2) + (1 / 4) * log2 θ ≤ g := by
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  have h1r : 0 < 1 - r := by linarith
  set V := 1 + c ^ 2 - 2 * r * c with hVdef
  have hV : 0 < V := by nlinarith [sq_nonneg (r - c)]
  have hLpos := Lam_pos hr0 hr1
  set d := min (min (V / 2) ((1 - θ) * c * (1 - r ^ 2) / r)) (c * (1 - r) / Lam r) with hd
  have h1θ : 0 < 1 - θ := by linarith
  have hd0 : 0 < d := lt_min (lt_min (by linarith) (div_pos (mul_pos (mul_pos h1θ hc) hα) hr0))
    (div_pos (mul_pos hc h1r) hLpos)
  have hdV : d < V := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hdr : c * r * d ≤ (1 - θ) * (c ^ 2 * (1 - r ^ 2)) := by
    have h1 : d ≤ (1 - θ) * c * (1 - r ^ 2) / r := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hr0] at h1
    have := mul_le_mul_of_nonneg_left h1 hc.le
    nlinarith
  have hΛ : Lam r * d ≤ c * (1 - r) := by
    have h1 : d ≤ c * (1 - r) / Lam r := min_le_right _ _
    rw [le_div_iff₀ hLpos] at h1
    linarith
  refine ⟨d, hd0, hdV, fun g hg => ?_⟩
  have hpos : c * r * d < c ^ 2 * (1 - r ^ 2) := by
    have : 0 < θ * (c ^ 2 * (1 - r ^ 2)) := mul_pos hθ0 (mul_pos (pow_pos hc 2) hα)
    linarith
  have hs := jointRBTG_sum_ge_of_lam hr0 hr1 hc hd0 hΛ hg
  simp only at hs
  have h := shift_of_sum hr0 hr1 hc hd0 hV hpos hs
  have hK : 0 < c ^ 2 * (1 - r ^ 2) / V ^ 2 := div_pos (mul_pos (pow_pos hc 2) hα) (pow_pos hV 2)
  have hle : θ * (c ^ 2 * (1 - r ^ 2) / V ^ 2) ≤ (c ^ 2 * (1 - r ^ 2) - c * r * d) / V ^ 2 := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (pow_pos hV 2)]
    linarith
  have hl := log2_le_log2 (mul_pos hθ0 hK) hle
  rw [log2_mul' hθ0 hK] at hl
  linarith

/-- Theorem 2(a), negative `ρ = -t`, against the joint hull. -/
theorem kp_gap_neg_joint {t r θ : ℝ} (ht1 : t < 1) (hr0 : 0 < r) (hrt : r < t) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) :
    ∃ s : ℝ, 0 < s ∧ s + ceoK 1 1 (-t) < 0 ∧ ceoR s 1 1 (-t) = r ∧ ceoC s 1 1 (-t) = 1 ∧
      ∃ d : ℝ, 0 < d ∧ d < 1 + 1 ^ 2 - 2 * r * 1 ∧ ∀ g : ℝ,
        ((-(1 / 2)) * log2 (d / (2 * (1 + 1 ^ 2 - 2 * r * 1))) + g,
          (-(1 / 2)) * log2 (d / (2 * (1 + 1 ^ 2 - 2 * r * 1))) + g) ∈ jointRBTG r 1 d →
        (1 / 4) * log2 ((1 + r) / (4 * (1 - r))) + (1 / 4) * log2 θ ≤ g := by
  obtain ⟨hs, hsk, hR, hC⟩ := neg_instance (s := (t - r) / (1 + r)) ht1 hr0 hrt rfl
  refine ⟨_, hs, hsk, hR, hC, ?_⟩
  have hr1 : r < 1 := lt_trans hrt ht1
  obtain ⟨d, hd0, hdV, hg⟩ := kp_gap_instance_joint hr0 hr1 one_pos hθ0 hθ1
  refine ⟨d, hd0, hdV, fun g hmem => ?_⟩
  have this : (1 / 4) * log2 ((1 : ℝ) ^ 2 * (1 - r ^ 2) / (1 + 1 ^ 2 - 2 * r * 1) ^ 2) +
      (1 / 4) * log2 θ ≤ g := hg g hmem
  have e : (1 : ℝ) ^ 2 * (1 - r ^ 2) / (1 + 1 ^ 2 - 2 * r * 1) ^ 2 = (1 + r) / (4 * (1 - r)) := by
    have h1r : 1 - r ≠ 0 := by linarith
    have h1 : (1 : ℝ) + 1 ^ 2 - 2 * r * 1 = 2 * (1 - r) := by ring
    rw [h1, div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero h1r))
      (mul_ne_zero (by norm_num) h1r)]
    ring
  rw [e] at this
  exact this

/-- Theorem 2(a), positive `ρ = t`, against the joint hull. -/
theorem kp_gap_pos_joint {t θ : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < t ∧ (1 : ℝ) < ceoK 1 (1 / ε ^ 2) t ∧
      ∃ d : ℝ, 0 < d ∧
        d < 1 + ceoC ε 1 (1 / ε ^ 2) t ^ 2 - 2 * ceoR ε 1 (1 / ε ^ 2) t * ceoC ε 1 (1 / ε ^ 2) t ∧
        ∀ g : ℝ,
          ((-(1 / 2)) * log2 (d / (2 * (1 + ceoC ε 1 (1 / ε ^ 2) t ^ 2 -
              2 * ceoR ε 1 (1 / ε ^ 2) t * ceoC ε 1 (1 / ε ^ 2) t))) + g,
            (-(1 / 2)) * log2 (d / (2 * (1 + ceoC ε 1 (1 / ε ^ 2) t ^ 2 -
              2 * ceoR ε 1 (1 / ε ^ 2) t * ceoC ε 1 (1 / ε ^ 2) t))) + g) ∈
            jointRBTG (ceoR ε 1 (1 / ε ^ 2) t) (ceoC ε 1 (1 / ε ^ 2) t) d →
          (1 / 4) * log2 (t ^ 2 / (1 - t ^ 2)) + (1 / 2) * log2 θ ≤ g := by
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hQ0 : 0 < t ^ 2 / (1 - t ^ 2) := by positivity
  have hlt : θ * (t ^ 2 / (1 - t ^ 2)) < famQ t 0 := by
    rw [famQ_zero ht0 ht1]; nlinarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((famQ_continuousAt ht0 ht1).eventually (lt_mem_nhds hlt))
  set ε := min (δ / 2) (t / 2) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεt : ε < t := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hQε : θ * (t ^ 2 / (1 - t ^ 2)) < famQ t ε := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨-, -, hku, hc2, hrc, hc0, hcr, hr1⟩ := pos_instance ht1 hε hεt
  refine ⟨ε, hε, hεt, hku, ?_⟩
  set r := ceoR ε 1 (1 / ε ^ 2) t
  set c := ceoC ε 1 (1 / ε ^ 2) t
  have hr0 : 0 < r := lt_trans hc0 hcr
  obtain ⟨d, hd0, hdV, hg⟩ := kp_gap_instance_joint hr0 hr1 hc0 hθ0 hθ1
  refine ⟨d, hd0, hdV, fun g hmem => ?_⟩
  have h := hg g hmem
  have eQ : c ^ 2 * (1 - r ^ 2) / (1 + c ^ 2 - 2 * r * c) ^ 2 = famQ t ε := by
    unfold famQ famV
    rw [← hc2, ← hrc]; ring
  rw [eQ] at h
  have hl := log2_le_log2 (mul_pos hθ0 hQ0) hQε.le
  rw [log2_mul' hθ0 hQ0] at hl
  linarith

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
