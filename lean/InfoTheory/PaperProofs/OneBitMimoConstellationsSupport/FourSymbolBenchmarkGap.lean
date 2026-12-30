import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkObjective

/-! The trial gradient controls both the capacity gap and the location of
each optimal orbit. We keep half the curvature in Young's inequality. -/
namespace InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Real

/-- The quadratic form has a uniform lower bound for either sign. -/
theorem power_lower {s : ℝ} (hs : s^2 = 1) (x y : ℝ) :
    (x^2+y^2)/21 ≤ power s x y := by
  have h : 80 * (21 * power s x y - (x^2+y^2)) =
      (5*y-42*s*x)^2 + 256*x^2 := by
    unfold power
    linear_combination -1344*x^2*hs
  have h' : 0 ≤ (5*y-42*s*x)^2 + 256*x^2 := by positivity
  linarith

/-- Shifting both coordinates gives the exact tangent remainder of the power. -/
theorem power_shift {s : ℝ} (hs : s^2 = 1) (x y u v : ℝ) :
    power s u v = power s x y + (10*x-s*y)/4*(u-x) +
      (y-2*s*x)/8*(v-y) + power s (u-x) (v-y) := by
  unfold power
  linear_combination (x*(u-x)/2)*hs

/-- Directional supporting-plane condition for the entropy and correlation
terms, in the two receive coordinates. -/
def Tangent (b s x y u v : ℝ) : Prop :=
  loss x y + b*corr s x y +
    gx b 0 s x y * (u-x) + gy b 0 s x y * (v-y) ≤
  loss u v + b*corr s u v

theorem gap_at {b p s x y u v : ℝ} (hs : s^2 = 1) (hp : 0 < p)
    (ht : Tangent b s x y u v) :
    floorFee b p s x y + (p/42)*((u-x)^2+(v-y)^2) ≤ fee b p s u v := by
  have h1 : fee b p s x y + gx b p s x y*(u-x) + gy b p s x y*(v-y) +
      p/21*((u-x)^2+(v-y)^2) ≤ fee b p s u v := by
    have hk := mul_le_mul_of_nonneg_left (power_lower hs (u-x) (v-y)) hp.le
    unfold Tangent at ht
    unfold fee
    rw [power_shift hs x y u v]
    unfold gx gy at ht ⊢
    linarith only [ht, hk]
  refine le_trans ?_ h1
  unfold floorFee
  generalize gx b p s x y = a
  generalize gy b p s x y = c
  field_simp
  nlinarith only [sq_nonneg (p*(u-x) + 21*a), sq_nonneg (p*(v-y) + 21*c)]

private theorem dist_small {p x : ℝ} (hp : 8/10000 < p) (hx : 0 ≤ x)
    (h : p/42*x ≤ 4*(1/10^30)) : x < 1/10^24 := by
  have hm := mul_le_mul_of_nonneg_right hp.le hx
  linarith only [h,hm]

/-- Each orbit receives at least one quarter of the optimal mass. Thus one
bound on an average objective controls the two displacements separately. -/
theorem aggregate_gap {p w f g v c base a d : ℝ} (hp : 8/10000 < p)
    (hw : 1/4 ≤ w) (hw' : w ≤ 3/4) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hf : v-1/10^30 + p/42*a ≤ f) (hg : v-1/10^30 + p/42*d ≤ g)
    (hlo : base-v ≤ c) (hhi : c ≤ base-avg w f g) :
    c ≤ base-v+1/10^30 ∧ a < 1/10^24 ∧ d < 1/10^24 := by
  have hp' : 0 < p := by linarith
  have hf' : 0 ≤ f-(v-1/10^30) := by linarith only [hf, show 0 ≤ p/42*a by positivity]
  have hg' : 0 ≤ g-(v-1/10^30) := by linarith only [hg, show 0 ≤ p/42*d by positivity]
  have hfw := mul_nonneg (sub_nonneg.mpr hw) hf'
  have hgw := mul_nonneg (sub_nonneg.mpr hw') hg'
  unfold avg at hhi
  refine ⟨by linarith only [hf',hg',hfw,hgw,hhi], dist_small hp ha ?_, dist_small hp hd ?_⟩
  · linarith only [hf,hg',hfw,hgw,hlo,hhi]
  · linarith only [hg,hf',hfw,hgw,hlo,hhi]

/-- One-unit trial rounding plus one-unit displacement, in trillionths. -/
theorem round_pair {x y u v a b : ℝ} (ha : |x-a| ≤ 1/10^12) (hb : |y-b| ≤ 1/10^12)
    (h : (u-x)^2+(v-y)^2 < 1/10^24) :
    |u-a| < 2/10^12 ∧ |v-b| < 2/10^12 := by
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  have hc (r : ℝ) (hr : r^2 < 1/10^24) : -1/10^12 < r ∧ r < 1/10^12 := by
    constructor
    · nlinarith only [hr, sq_nonneg (r+1/10^12)]
    · nlinarith only [hr, sq_nonneg (r-1/10^12)]
  have h₁ := hc (u-x) (by linarith only [h,sq_nonneg (v-y)])
  have h₂ := hc (v-y) (by linarith only [h,sq_nonneg (u-x)])
  rw [abs_lt, abs_lt]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

end InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Lean InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark in
run_cmd do
  for result in [``power_lower, ``power_shift, ``gap_at, ``aggregate_gap, ``round_pair] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
