import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The capacity function `f` of a BSC and the single-letter comparison (Lemma 5)

Natural logarithms throughout: `fb z = ln 2 - h((1+z)/2)` with `h` the binary
entropy in nats, so the bit-valued function of the paper is `fb / ln 2`.
`fb ρ` is the capacity of the BSC with reliability `ρ`, and
`fb ρ - fb (ρ a)` is its mutual information for an input of mean `a`.

* `hasSum_fb`: `fb z = Σ_{k ≥ 0} z^{2k+2} / ((2k+1)(2k+2))` for `|z| < 1`.
* `fb_cross_ge`: for `0 < v₁ ≤ v₂ < 1` and `|a| ≤ 1`,
  `fb(v₁ a) fb(v₂) - fb(v₂ a) fb(v₁) ≥ (1/24) v₁² v₂² (v₂² - v₁²) a² (1 - a²)`.
  This is the paired-series argument of Lemma 5.
* `fb_cross_one`: the boundary case `v₂ = 1`, by continuity.
-/

open scoped BigOperators Topology
open Real Filter

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace BinaryF

/-- The BSC capacity function in nats: `ln 2 - h((1+z)/2)`. -/
noncomputable def fb (z : ℝ) : ℝ := Real.log 2 - negMulLog ((1 + z) / 2) - negMulLog ((1 - z) / 2)

theorem fb_neg (z : ℝ) : fb (-z) = fb z := by
  unfold fb
  rw [show 1 + -z = 1 - z by ring, show 1 - -z = 1 + z by ring]
  ring

theorem fb_zero : fb 0 = 0 := by
  unfold fb
  simp only [add_zero, sub_zero]
  rw [negMulLog, show (1 : ℝ) / 2 = 2⁻¹ by norm_num, Real.log_inv]
  ring

theorem fb_one : fb 1 = Real.log 2 := by
  unfold fb
  norm_num

theorem continuous_fb : Continuous fb := by
  unfold fb
  exact (continuous_const.sub (continuous_negMulLog.comp (by continuity))).sub
    (continuous_negMulLog.comp (by continuity))

theorem fb_eq_log {z : ℝ} (hz : |z| < 1) :
    fb z = ((1 + z) * Real.log (1 + z) + (1 - z) * Real.log (1 - z)) / 2 := by
  have h1 : 0 < 1 + z := by linarith [neg_abs_le z]
  have h2 : 0 < 1 - z := by linarith [le_abs_self z]
  unfold fb negMulLog
  rw [Real.log_div h1.ne' two_ne_zero, Real.log_div h2.ne' two_ne_zero]
  ring

/-- `e j = z^j + (-z)^j`. -/
private noncomputable def ev (z : ℝ) (j : ℕ) : ℝ := z ^ j + (-z) ^ j

private theorem hasSum_two_fb {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ => (ev z (n + 2) - ev z (n + 1)) / (n + 1)) (2 * fb z) := by
  have hA := hasSum_pow_div_log_of_abs_lt_one hz
  have hB := hasSum_pow_div_log_of_abs_lt_one (show |(-z)| < 1 by rwa [abs_neg])
  have hsum := (hA.mul_left (-(1 - z))).add (hB.mul_left (-(1 + z)))
  rw [fb_eq_log hz]
  convert hsum using 1
  · funext n
    unfold ev
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  · rw [show 1 - -z = 1 + z by ring]
    ring

private theorem summable_geom_sq {z : ℝ} (hz : |z| < 1) :
    Summable (fun k : ℕ => |z| ^ (2 * k)) := by
  have h : |z| ^ 2 < 1 := by
    have := abs_nonneg z
    nlinarith
  simpa [pow_mul] using summable_geometric_of_lt_one (by positivity) h

/-- **Power series of `fb`.** -/
theorem hasSum_fb {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ => z ^ (2 * k + 2) / ((2 * k + 1) * (2 * k + 2))) (fb z) := by
  set d : ℕ → ℝ := fun n => (ev z (n + 2) - ev z (n + 1)) / (n + 1)
  have hd := hasSum_two_fb hz
  have e1 : ∀ k : ℕ, (-z) ^ (2 * k) = z ^ (2 * k) := fun k => by
    rw [pow_mul, pow_mul, neg_sq]
  have e2 : ∀ k : ℕ, (-z) ^ (2 * k + 1) = -z ^ (2 * k + 1) := fun k => by
    rw [pow_succ, e1, pow_succ]; ring
  have hev (k : ℕ) : d (2 * k) = 2 * z ^ (2 * k + 2) / (2 * k + 1) := by
    simp only [d, ev]
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, e1 (k + 1), e2 k]
    push_cast
    ring
  have hodd (k : ℕ) : d (2 * k + 1) = -(2 * z ^ (2 * k + 2) / (2 * k + 2)) := by
    simp only [d, ev]
    rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
      e2 (k + 1), e1 (k + 1)]
    push_cast
    ring
  have hbound (k : ℕ) (c : ℝ) (hc : 1 ≤ c) : ‖2 * z ^ (2 * k + 2) / c‖ ≤ 2 * |z| ^ (2 * k) := by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_two,
      abs_of_pos (show (0 : ℝ) < c by linarith), div_le_iff₀ (by linarith)]
    have h1 : |z| ^ (2 * k + 2) ≤ |z| ^ (2 * k) :=
      pow_le_pow_of_le_one (abs_nonneg z) hz.le (by omega)
    have h2 : 0 ≤ |z| ^ (2 * k) := by positivity
    nlinarith
  have hs₁ : Summable (fun k : ℕ => d (2 * k)) := by
    simp_rw [hev]
    refine Summable.of_norm_bounded ((summable_geom_sq hz).mul_left 2) fun k => ?_
    exact hbound k _ (by linarith [show (0 : ℝ) ≤ k from k.cast_nonneg])
  have hs₂ : Summable (fun k : ℕ => d (2 * k + 1)) := by
    simp_rw [hodd]
    refine Summable.of_norm_bounded ((summable_geom_sq hz).mul_left 2) fun k => ?_
    rw [norm_neg]
    exact hbound k _ (by linarith [show (0 : ℝ) ≤ k from k.cast_nonneg])
  have htot := hs₁.hasSum.even_add_odd hs₂.hasSum
  have hval := htot.unique hd
  have hpair := hs₁.hasSum.add hs₂.hasSum
  rw [hval] at hpair
  have h2 := hpair.div_const 2
  convert h2 using 1
  · funext k
    rw [hev, hodd]
    have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    field_simp
    ring
  · ring

/-- The coefficients `w_k = 1/((2k+1)(2k+2))`. -/
noncomputable def wc (k : ℕ) : ℝ := 1 / ((2 * k + 1) * (2 * k + 2))

theorem wc_pos (k : ℕ) : 0 < wc k := by unfold wc; positivity

theorem hasSum_fb' {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ => wc k * (z ^ 2) ^ (k + 1)) (fb z) := by
  convert hasSum_fb hz using 1
  funext k
  unfold wc
  rw [← pow_mul, show 2 * (k + 1) = 2 * k + 2 by ring]
  field_simp

theorem fb_nonneg_of_lt {z : ℝ} (hz : |z| < 1) : 0 ≤ fb z :=
  (hasSum_fb' hz).nonneg fun k => mul_nonneg (wc_pos k).le (by positivity)

theorem fb_pos {z : ℝ} (hz : |z| < 1) (hz0 : z ≠ 0) : 0 < fb z := by
  have h := hasSum_fb' hz
  have hpos : 0 < wc 0 * (z ^ 2) ^ (0 + 1) := by
    have : 0 < z ^ 2 := by positivity
    simpa using mul_pos (wc_pos 0) this
  exact lt_of_lt_of_le hpos (h.summable.le_tsum 0 (fun k _ => mul_nonneg (wc_pos k).le
    (by positivity)) |>.trans_eq h.tsum_eq)

/-- `fb` is monotone in `|z|` on `(-1, 1)`. -/
theorem fb_mono {z w : ℝ} (hzw : |z| ≤ |w|) (hw : |w| < 1) : fb z ≤ fb w := by
  have hz : |z| < 1 := lt_of_le_of_lt hzw hw
  refine hasSum_le (fun k => ?_) (hasSum_fb' hz) (hasSum_fb' hw)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (wc_pos k).le
  rw [← sq_abs z, ← sq_abs w]
  exact pow_le_pow_left₀ (abs_nonneg z) hzw 2

/-! ### The paired double series -/

section Cross

variable {v₁ v₂ a : ℝ}

/-- The summand of `fb(v₁ a) fb(v₂) - fb(v₂ a) fb(v₁)` at `(k, l)`. -/
private noncomputable def gx (v₁ v₂ a : ℝ) (p : ℕ × ℕ) : ℝ :=
  wc p.1 * wc p.2 * ((a ^ 2) ^ (p.1 + 1) *
    ((v₁ ^ 2) ^ (p.1 + 1) * (v₂ ^ 2) ^ (p.2 + 1) - (v₂ ^ 2) ^ (p.1 + 1) * (v₁ ^ 2) ^ (p.2 + 1)))

private theorem summable_term {z : ℝ} (hz : |z| < 1) :
    Summable (fun k : ℕ => ‖wc k * (z ^ 2) ^ (k + 1)‖) := by
  have h := (hasSum_fb' hz).summable
  refine h.congr fun k => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wc_pos k).le (by positivity))]

private theorem prod_hasSum {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    HasSum (fun p : ℕ × ℕ => wc p.1 * (x ^ 2) ^ (p.1 + 1) * (wc p.2 * (y ^ 2) ^ (p.2 + 1)))
      (fb x * fb y) := by
  have hsx := summable_term hx
  have hsy := summable_term hy
  have hs := summable_mul_of_summable_norm hsx hsy
  have heq := tsum_mul_tsum_of_summable_norm hsx hsy
  rw [(hasSum_fb' hx).tsum_eq, (hasSum_fb' hy).tsum_eq] at heq
  rw [heq]
  exact hs.hasSum

private theorem cross_hasSum (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1) (ha : |a| ≤ 1) :
    HasSum (gx v₁ v₂ a) (fb (v₁ * a) * fb v₂ - fb (v₂ * a) * fb v₁) := by
  have hva : ∀ {v : ℝ}, |v| < 1 → |v * a| < 1 := fun hv => by
    rw [abs_mul]
    calc |_| * |a| ≤ |_| * 1 := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
      _ < 1 := by rw [mul_one]; exact hv
  have h1 := prod_hasSum (hva hv₁) hv₂
  have h2 := prod_hasSum (hva hv₂) hv₁
  convert h1.sub h2 using 1
  funext p
  unfold gx
  simp only [mul_pow]
  ring

private theorem gx_pair_nonneg (hv₁ : 0 ≤ v₁) (h12 : v₁ ≤ v₂) (ha : |a| ≤ 1) (p : ℕ × ℕ) :
    0 ≤ gx v₁ v₂ a p + gx v₁ v₂ a p.swap := by
  obtain ⟨k, l⟩ := p
  simp only [gx, Prod.swap_prod_mk]
  have hx0 : 0 ≤ a ^ 2 := sq_nonneg a
  have hx1 : a ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have hs : v₁ ^ 2 ≤ v₂ ^ 2 := pow_le_pow_left₀ hv₁ h12 2
  have hs0 : 0 ≤ v₁ ^ 2 := sq_nonneg _
  set x := a ^ 2
  set s₁ := v₁ ^ 2
  set s₂ := v₂ ^ 2
  have hw : 0 ≤ wc k * wc l := mul_nonneg (wc_pos k).le (wc_pos l).le
  have key : gx v₁ v₂ a (k, l) + gx v₁ v₂ a (l, k) =
      wc k * wc l * ((x ^ (k + 1) - x ^ (l + 1)) *
        (s₁ ^ (k + 1) * s₂ ^ (l + 1) - s₂ ^ (k + 1) * s₁ ^ (l + 1))) := by
    simp only [gx, x, s₁, s₂]; ring
  simp only [gx] at key ⊢
  rw [key]
  refine mul_nonneg hw ?_
  rcases le_total k l with hkl | hkl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
    have hx : x ^ (k + d + 1) ≤ x ^ (k + 1) := pow_le_pow_of_le_one hx0 hx1 (by omega)
    have hsd : s₁ ^ d ≤ s₂ ^ d := pow_le_pow_left₀ hs0 hs d
    have hprod : s₁ ^ (k + 1) * s₂ ^ (k + d + 1) - s₂ ^ (k + 1) * s₁ ^ (k + d + 1) =
        (s₁ * s₂) ^ (k + 1) * (s₂ ^ d - s₁ ^ d) := by ring
    rw [hprod]
    exact mul_nonneg (sub_nonneg.mpr hx) (mul_nonneg (by positivity) (sub_nonneg.mpr hsd))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
    have hx : x ^ (l + d + 1) ≤ x ^ (l + 1) := pow_le_pow_of_le_one hx0 hx1 (by omega)
    have hsd : s₁ ^ d ≤ s₂ ^ d := pow_le_pow_left₀ hs0 hs d
    have hprod : s₁ ^ (l + d + 1) * s₂ ^ (l + 1) - s₂ ^ (l + d + 1) * s₁ ^ (l + 1) =
        -((s₁ * s₂) ^ (l + 1) * (s₂ ^ d - s₁ ^ d)) := by ring
    rw [hprod]
    have : 0 ≤ (s₁ * s₂) ^ (l + 1) * (s₂ ^ d - s₁ ^ d) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hsd)
    nlinarith

/-- **Lemma 5, single-letter core (paired series).** For `0 ≤ v₁ ≤ v₂ < 1`
and `|a| ≤ 1`: `fb(v₁ a) fb(v₂) - fb(v₂ a) fb(v₁) ≥ v₁² v₂² (v₂² - v₁²) a² (1 - a²) / 24`. -/
theorem fb_cross_ge (hv₁ : 0 ≤ v₁) (h12 : v₁ ≤ v₂) (hv₂ : v₂ < 1) (ha : |a| ≤ 1) :
    v₁ ^ 2 * v₂ ^ 2 * (v₂ ^ 2 - v₁ ^ 2) * (a ^ 2 * (1 - a ^ 2)) / 24 ≤
      fb (v₁ * a) * fb v₂ - fb (v₂ * a) * fb v₁ := by
  have hv₁' : |v₁| < 1 := by rw [abs_of_nonneg hv₁]; linarith
  have hv₂' : |v₂| < 1 := by rw [abs_of_nonneg (hv₁.trans h12)]; exact hv₂
  have hS := cross_hasSum hv₁' hv₂' ha
  have hswap := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hS
  have hpair := hS.add hswap
  have hnn : ∀ p : ℕ × ℕ, p ∉ ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) →
      0 ≤ gx v₁ v₂ a p + (gx v₁ v₂ a ∘ ⇑(Equiv.prodComm ℕ ℕ)) p := by
    intro p _
    rw [Function.comp_apply, Equiv.prodComm_apply]
    exact gx_pair_nonneg hv₁ h12 ha p
  have hle := hpair.summable.sum_le_tsum ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) hnn
  rw [hpair.tsum_eq, Finset.sum_pair (by decide), Function.comp_apply, Function.comp_apply,
    Equiv.prodComm_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.swap_prod_mk] at hle
  have hval : gx v₁ v₂ a (0, 1) + gx v₁ v₂ a (1, 0) =
      v₁ ^ 2 * v₂ ^ 2 * (v₂ ^ 2 - v₁ ^ 2) * (a ^ 2 * (1 - a ^ 2)) / 24 := by
    unfold gx wc
    push_cast
    ring
  linarith

/-- Monotone form: `fb(v a)/fb(v)` does not increase in `v ∈ (0,1)`. -/
theorem fb_cross_nonneg (hv₁ : 0 ≤ v₁) (h12 : v₁ ≤ v₂) (hv₂ : v₂ < 1) (ha : |a| ≤ 1) :
    0 ≤ fb (v₁ * a) * fb v₂ - fb (v₂ * a) * fb v₁ := by
  refine le_trans ?_ (fb_cross_ge hv₁ h12 hv₂ ha)
  have hx1 : a ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have : 0 ≤ v₂ ^ 2 - v₁ ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hv₁ h12 2)
  have : 0 ≤ a ^ 2 * (1 - a ^ 2) := mul_nonneg (sq_nonneg a) (by linarith)
  positivity

/-- The boundary case `v₂ = 1` (the erasure channel), by continuity. -/
theorem fb_cross_one (hv₁ : 0 ≤ v₁) (hv₁' : v₁ < 1) (ha : |a| ≤ 1) :
    fb a * fb v₁ ≤ fb (v₁ * a) * Real.log 2 := by
  have hlim : Tendsto (fun v : ℝ => fb (v₁ * a) * fb v - fb (v * a) * fb v₁)
      (𝓝[<] 1) (𝓝 (fb (v₁ * a) * fb 1 - fb (1 * a) * fb v₁)) := by
    have hc : Continuous fun v : ℝ => fb (v₁ * a) * fb v - fb (v * a) * fb v₁ :=
      (continuous_const.mul continuous_fb).sub
        ((continuous_fb.comp (continuous_id.mul continuous_const)).mul continuous_const)
    exact (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ v in 𝓝[<] (1 : ℝ), 0 ≤ fb (v₁ * a) * fb v - fb (v * a) * fb v₁ := by
    have : Set.Ioo v₁ 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT hv₁'
    filter_upwards [this] with v hv
    exact fb_cross_nonneg hv₁ hv.1.le hv.2 ha
  have h := ge_of_tendsto hlim hev
  rw [fb_one, one_mul] at h
  linarith

end Cross

end BinaryF
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
