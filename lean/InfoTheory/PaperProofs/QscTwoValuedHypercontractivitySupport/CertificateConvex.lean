module
public import InfoTheory.PaperProofs.IntervalCertSupport

@[expose] public section

/-!
# Convex certificates for two-point power means

A secant bounds the numerator from above before taking its root. A tangent at the left endpoint
bounds the convex power of the denominator from below. Comparing the two lines at the endpoints
establishes the strict ratio bound throughout the interval.
-/

namespace InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.Certificate

open Set

noncomputable section

def numerator (w q a b c d t : ℝ) : ℝ :=
  w * (a * t + b) ^ q + (1 - w) * (c * t + d) ^ q

def denominator (w p t : ℝ) : ℝ :=
  w * t ^ p + (1 - w)

def comparison (w p q U t : ℝ) : ℝ :=
  U ^ q * denominator w p t ^ (q / p)

def comparisonSlope (w p q U t : ℝ) : ℝ :=
  U ^ q * ((q / p) * denominator w p t ^ (q / p - 1) * (w * (p * t ^ (p - 1))))

private theorem convexOn_affine_rpow {q a b : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ConvexOn ℝ (Ici 0) fun t : ℝ => (a * t + b) ^ q := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy u v hu hv huv
  have hx' : a * x + b ∈ Ici (0 : ℝ) := add_nonneg (mul_nonneg ha hx) hb
  have hy' : a * y + b ∈ Ici (0 : ℝ) := add_nonneg (mul_nonneg ha hy) hb
  have hs : a * (u * x + v * y) + b = u * (a * x + b) + v * (a * y + b) := by
    linear_combination -b * huv
  simpa only [smul_eq_mul, hs] using (convexOn_rpow hq).2 hx' hy' hu hv huv

private theorem convexOn_numerator {w q a b c d : ℝ}
    (hw : 0 ≤ w) (hw₁ : w ≤ 1) (hq : 1 ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ConvexOn ℝ (Ici 0) (numerator w q a b c d) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy u v hu hv huv
  have h₁ := mul_le_mul_of_nonneg_left
    ((convexOn_affine_rpow hq ha hb).2 hx hy hu hv huv) hw
  have h₂ := mul_le_mul_of_nonneg_left
    ((convexOn_affine_rpow hq hc hd).2 hx hy hu hv huv) (sub_nonneg.mpr hw₁)
  simp only [numerator, smul_eq_mul] at h₁ h₂ ⊢
  linear_combination h₁ + h₂

private theorem denominator_pos {w p t : ℝ} (hw : 0 ≤ w) (hw₁ : w < 1) (ht : 0 ≤ t) :
    0 < denominator w p t :=
  add_pos_of_nonneg_of_pos (mul_nonneg hw (Real.rpow_nonneg ht _)) (sub_pos.mpr hw₁)

private theorem convexOn_comparison {w p q U : ℝ}
    (hw : 0 ≤ w) (hw₁ : w < 1) (hp : 1 ≤ p) (hpq : p ≤ q) (hU : 0 ≤ U) :
    ConvexOn ℝ (Ici 0) (comparison w p q U) := by
  have hp₀ : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hr : 1 ≤ q / p := (le_div_iff₀ hp₀).2 (by simpa using hpq)
  have hD : ConvexOn ℝ (Ici 0) (denominator w p) := by
    refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy u v hu hv huv
    have h := mul_le_mul_of_nonneg_left ((convexOn_rpow hp).2 hx hy hu hv huv) hw
    simp only [denominator, smul_eq_mul] at h ⊢
    linear_combination h - (1 - w) * huv
  refine ⟨hD.1, ?_⟩
  intro x hx y hy s t hs ht hst
  have hx' := denominator_pos (p := p) hw hw₁ hx
  have hy' := denominator_pos (p := p) hw hw₁ hy
  have hxy := denominator_pos (p := p) hw hw₁ (hD.1 hx hy hs ht hst)
  have hq : 0 ≤ U ^ q := Real.rpow_nonneg hU _
  have h₁ := Real.rpow_le_rpow hxy.le (hD.2 hx hy hs ht hst) (zero_le_one.trans hr)
  have h₂ := (convexOn_rpow hr).2 hx'.le hy'.le hs ht hst
  have h := mul_le_mul_of_nonneg_left (h₁.trans h₂) hq
  simp only [comparison, smul_eq_mul] at h ⊢
  linear_combination h

private theorem hasDerivAt_comparison {w p q U t : ℝ}
    (hw : 0 ≤ w) (hw₁ : w < 1) (hp : 1 ≤ p) (ht : 0 ≤ t) :
    HasDerivAt (comparison w p q U) (comparisonSlope w p q U t) t := by
  have hD : HasDerivAt (denominator w p) (w * (p * t ^ (p - 1))) t :=
    ((Real.hasDerivAt_rpow_const (Or.inr hp)).const_mul w).add_const (1 - w)
  have h :=
    ((Real.hasDerivAt_rpow_const (p := q / p) (Or.inl (denominator_pos hw hw₁ ht).ne')).comp t hD).const_mul (U ^ q)
  exact h

private theorem comparison_tangent {w p q U a t : ℝ}
    (hw : 0 ≤ w) (hw₁ : w < 1) (hp : 1 ≤ p) (hpq : p ≤ q) (hU : 0 ≤ U)
    (ha : 0 ≤ a) (hat : a ≤ t) :
    comparison w p q U a + comparisonSlope w p q U a * (t - a) ≤ comparison w p q U t := by
  rcases hat.eq_or_lt with rfl | hat
  · simp
  have h := (convexOn_comparison hw hw₁ hp hpq hU).le_slope_of_hasDerivAt
    ha (ha.trans hat.le) hat (hasDerivAt_comparison hw hw₁ hp ha)
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hat)] at h
  linarith

/-- The endpoint and tangent enclosures give a strict ratio bound throughout a cell. -/
theorem cell {w p q U a b c d lo hi Nlo Nhi C S : ℝ}
    (hw : 0 ≤ w) (hw₁ : w < 1) (hp : 1 ≤ p) (hpq : p ≤ q) (hU : 0 ≤ U)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hlo : 0 ≤ lo) (hcell : lo < hi)
    (hNlo : numerator w q a b c d lo ≤ Nlo)
    (hNhi : numerator w q a b c d hi ≤ Nhi)
    (hC : C ≤ comparison w p q U lo) (hS : S ≤ comparisonSlope w p q U lo)
    (hleft : Nlo < C) (hright : Nhi < C + S * (hi - lo))
    {t : ℝ} (htlo : lo ≤ t) (hthi : t ≤ hi) :
    numerator w q a b c d t ^ (1 / q) / denominator w p t ^ (1 / p) < U := by
  let u := (hi - t) / (hi - lo)
  let v := (t - lo) / (hi - lo)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hthi) (sub_nonneg.mpr hcell.le)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr htlo) (sub_nonneg.mpr hcell.le)
  have huv : u + v = 1 := by dsimp [u, v]; field_simp; ring
  have ht : u * lo + v * hi = t := by dsimp [u, v]; field_simp; ring
  have hvt : v * (hi - lo) = t - lo :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hcell.ne')
  have hN := (convexOn_numerator hw hw₁.le (hp.trans hpq) ha hb hc hd).2
    hlo (hlo.trans hcell.le) hu hv huv
  simp only [smul_eq_mul, ht] at hN
  have hN' := hN.trans (add_le_add (mul_le_mul_of_nonneg_left hNlo hu)
    (mul_le_mul_of_nonneg_left hNhi hv))
  have hline : u * Nlo + v * Nhi < C + S * (t - lo) := by
    have hbalance : u * C + v * (C + S * (hi - lo)) = C + S * (t - lo) := by
      calc
        _ = (u + v) * C + S * (v * (hi - lo)) := by ring
        _ = _ := by rw [huv, hvt, one_mul]
    rw [← hbalance]
    rcases hu.eq_or_lt with hu₀ | hu₀
    · have hv₀ : v = 1 := by linarith
      simpa [← hu₀, hv₀] using hright
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hleft hu₀)
        (mul_le_mul_of_nonneg_left hright.le hv)
  have hT := comparison_tangent hw hw₁ hp hpq hU hlo htlo
  have hT' := (add_le_add hC (mul_le_mul_of_nonneg_right hS (sub_nonneg.mpr htlo))).trans hT
  have hLT := (hN'.trans_lt hline).trans_le hT'
  have ht₀ := hlo.trans htlo
  have hden := denominator_pos (p := p) hw hw₁ ht₀
  have hp₀ : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq₀ : 0 < q := hp₀.trans_le hpq
  have hnum : 0 ≤ numerator w q a b c d t :=
    add_nonneg
      (mul_nonneg hw (Real.rpow_nonneg (add_nonneg (mul_nonneg ha ht₀) hb) _))
      (mul_nonneg (sub_nonneg.mpr hw₁.le)
        (Real.rpow_nonneg (add_nonneg (mul_nonneg hc ht₀) hd) _))
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos hden _)).2
  apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg hnum _)
    (mul_nonneg hU (Real.rpow_nonneg hden.le _)) hq₀).1
  rw [← Real.rpow_mul hnum, one_div_mul_cancel hq₀.ne',
    Real.rpow_one, Real.mul_rpow hU (Real.rpow_nonneg hden.le _), ← Real.rpow_mul hden.le]
  rw [show (1 / p) * q = q / p by ring]
  exact hLT

end

end InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.Certificate

run_cmd do
  let result := ``InfoTheory.PaperProofs.QscTwoValuedHypercontractivity.Certificate.cell
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax =>
    !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
