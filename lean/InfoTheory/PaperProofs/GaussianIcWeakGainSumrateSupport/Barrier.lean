import InfoTheory.Core
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The non-EPI genie-mixture barrier (Theorem 7)

`Idx` indexes all correlated interference genies `(σ, ρ)` together with the noiseless-interference
bound; `objective g μ` is the value of the mixture `μ` when only monotonicity and degradedness of
the entropy curves are used, and `LPbase g` is its infimum.
-/

noncomputable section
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate.Barrier

open MeasureTheory Real Set

/-- Genie parameters `(σ, ρ) ∈ (0,∞) × (-1,1)`, or the noiseless-interference (DPI) bound. -/
abbrev Idx := (Ioi (0 : ℝ) × Ioo (-1 : ℝ) 1) ⊕ Unit

/-- `σ²` (by convention `1` for DPI). -/
def sg : Idx → ℝ := Sum.elim (fun p => (p.1 : ℝ) ^ 2) fun _ => 1

/-- `d = 1 + σ² - 2ρσ` (by convention `1` for DPI). -/
def dd : Idx → ℝ := Sum.elim (fun p => 1 + (p.1 : ℝ) ^ 2 - 2 * p.2 * p.1) fun _ => 1

/-- `e = σ²(1-ρ²)/d` (by convention `1` for DPI). -/
def ee : Idx → ℝ := Sum.elim
  (fun p => (p.1 : ℝ) ^ 2 * (1 - (p.2 : ℝ) ^ 2) / (1 + (p.1 : ℝ) ^ 2 - 2 * p.2 * p.1)) fun _ => 1

/-- Indicator of `t ≤ a`. -/
def below (a t : ℝ) : ℝ := if t ≤ a then 1 else 0

/-- The entropy-derivative kernel `K_ω(t)`. -/
def ker (g : ℝ) (ω : Idx) (t : ℝ) : ℝ := Sum.elim
  (fun _ => below (g * dd ω) t + below (sg ω) t - below 1 t - below (ee ω) t)
  (fun _ => -(if t ∈ Ioc g 1 then 1 else 0)) ω

/-- Integrability condition on mixtures. -/
def Mix (μ : Measure Idx) : Prop :=
  IsProbabilityMeasure μ ∧ Integrable (fun ω => |log (dd ω)| + log (sg ω / ee ω)) μ

/-- Value of a mixture evaluated with monotonicity and degradedness only (bits). -/
def objective (g : ℝ) (μ : Measure Idx) : ℝ :=
  ∫ ω, -(1 / 2) * log2 (g * dd ω) ∂μ +
    1 / (2 * log 2) * ∫ t in Ioi (0 : ℝ), max (∫ ω, ker g ω t ∂μ) 0 / t

/-- The linear program over all integrable genie mixtures. -/
def LPbase (g : ℝ) : ℝ := sInf (objective g '' {μ | Mix μ})

/-! ### Elementary case analysis -/

/-- `clip(x, g, 1)`. -/
def clp (g x : ℝ) : ℝ := min 1 (max g x)

lemma clp_low {g x : ℝ} (hg : g ≤ 1) (h : x ≤ g) : clp g x = g := by
  rw [clp, max_eq_left h, min_eq_right hg]

lemma clp_mid {g x : ℝ} (h : g ≤ x) (k : x ≤ 1) : clp g x = x := by
  rw [clp, max_eq_right h, min_eq_right k]

lemma clp_high {g x : ℝ} (hg : g ≤ 1) (h : 1 ≤ x) : clp g x = 1 := by
  rw [clp, max_eq_right (hg.trans h), min_eq_left h]

lemma key_quad {g s : ℝ} (hg : 0 < g) (h2 : 1 / 2 < g) (hb : 0 ≤ 4 * g ^ 3 - 4 * g + 1)
    (hs : 1 ≤ s) : 4 * s * (1 - g) ≤ (1 + s - 1 / g) ^ 2 := by
  have hi : g * (1 / g) = 1 := by field_simp
  set r := 1 / g
  have r0 : 0 < r := by positivity
  have r2 : r < 2 := by
    have : r = 1 / g := rfl
    rw [this, div_lt_iff₀ hg]; linarith
  have a : 4 * (1 - g) ≤ (2 - r) ^ 2 := by
    have : g ^ 2 * ((2 - r) ^ 2 - 4 * (1 - g)) = 4 * g ^ 3 - 4 * g + 1 := by
      have : g ^ 2 * (2 - r) ^ 2 = (2 * g - g * r) ^ 2 := by ring
      rw [mul_sub, this, hi]; ring
    have p : 0 < g ^ 2 := by positivity
    nlinarith
  by_cases h1 : 1 ≤ r
  · have b : (r - 1) ^ 2 ≤ 1 := by nlinarith
    have c : 0 ≤ (s - 1) * (s - (r - 1) ^ 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · push Not at h1
    have c : 0 ≤ (s - 1) * (s - (r - 1) ^ 2) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

section Cases
variable {g r s d e : ℝ}

lemma case2 (h45 : 4 / 5 < g) (hr : g * r = 1) (hb : 0 ≤ 4 * g ^ 3 - 4 * g + 1)
    (hs : 0 < s) (hs1 : s ≤ 1) (hd : 1 < d) (hid : 4 * d * e = 4 * s - (1 + s - d) ^ 2) :
    e ≤ 1 - d / 4 ∧ (d ≤ r → e * d ≤ g) ∧ (r ≤ d → e ≤ g ^ 2) := by
  have g0 : 0 < g := by linarith
  have r54 : r < 5 / 4 := by nlinarith
  have big : e ≤ 1 - d / 4 := by
    have a := mul_nonneg (sub_nonneg.2 hs1) (by linarith : 0 ≤ 2 * d + 1 - s)
    have b : d * (4 * e) ≤ d * (4 - d) := by linarith
    have c := le_of_mul_le_mul_left b (by linarith)
    linarith
  have q : 1 - r / 4 ≤ g ^ 2 := by
    have : g * (1 - r / 4) ≤ g * g ^ 2 := by linarith
    exact le_of_mul_le_mul_left this g0
  have r0 : 0 < r := by by_contra h; push Not at h; nlinarith
  refine ⟨big, fun h => ?_, fun h => by linarith⟩
  have u := mul_le_mul_of_nonneg_left big (by linarith : (0 : ℝ) ≤ d)
  have v := mul_nonneg (sub_nonneg.2 h) (by linarith : 0 ≤ 4 - r - d)
  have z := mul_le_mul_of_nonneg_left q r0.le
  have y : r * g ^ 2 = g := by linear_combination g * hr
  linarith

lemma case3a (h45 : 4 / 5 < g) (hg1 : g < 1) (hs : 1 < s) (hgs : g * s < 1) (hds : s ≤ d)
    (hid : 4 * d * e = 4 * s - (1 + s - d) ^ 2) : e < g := by
  have s54 : s < 5 / 4 := by nlinarith
  have a : 0 < 1 - 4 * s * (1 - g) := by
    have := mul_pos (sub_pos.2 s54) (sub_pos.2 hg1)
    linarith
  have b := mul_nonneg (sub_nonneg.2 hds) (by linarith : 0 ≤ 4 * g + (d - s) - 2)
  have c : d * (4 * e) < d * (4 * g) := by linarith
  have := lt_of_mul_lt_mul_left c (by linarith)
  linarith

lemma case3b (h45 : 4 / 5 < g) (hr : g * r = 1) (hr1 : 1 < r) (hr54 : r < 5 / 4)
    (hs : 1 < s) (kq : 4 * s * (1 - g) ≤ (1 + s - r) ^ 2) (hd : 1 < d)
    (hid : 4 * d * e = 4 * s - (1 + s - d) ^ 2) :
    (d ≤ r → e * d ≤ g * s) ∧ (r ≤ d → e ≤ g ^ 2 * s) := by
  constructor
  · intro h
    have := mul_nonneg (sub_nonneg.2 h) (by linarith : 0 ≤ 2 * (1 + s) - d - r)
    linarith
  · intro h
    have g2 : 16 / 25 ≤ g ^ 2 := by nlinarith
    have w := mul_nonneg (by linarith : 0 ≤ s) (sub_nonneg.2 g2)
    have t1 := mul_nonneg (sub_nonneg.2 h)
      (by linarith : 0 ≤ 4 * g ^ 2 * s - 2 - 2 * s + d + r)
    have t2 : r * g ^ 2 * s = g * s := by linear_combination g * s * hr
    have : d * (4 * e) ≤ d * (4 * (g ^ 2 * s)) := by linarith
    have := le_of_mul_le_mul_left this (by linarith)
    linarith

end Cases

/-- `P(σ,ρ) ≥ 1/g`, in cleared form. -/
lemma dual_feasible {g s d e : ℝ} (h45 : 4 / 5 < g) (hg1 : g < 1)
    (hb : 0 ≤ 4 * g ^ 3 - 4 * g + 1) (hs : 0 < s) (hd : 0 < d) (he : 0 < e) (he1 : e ≤ 1)
    (hes : e ≤ s) (hed : e * d ≤ s) (hid : 4 * d * e = 4 * s - (1 + s - d) ^ 2) :
    e * clp g s * clp g (g * d) ≤ g * s * clp g e := by
  have g0 : 0 < g := by linarith
  have hi : g * (1 / g) = 1 := by field_simp
  have r1 : 1 < 1 / g := by rw [lt_div_iff₀ g0]; linarith
  have r54 : 1 / g < 5 / 4 := by rw [div_lt_iff₀ g0]; linarith
  have g2 : 0 < g * g := mul_pos g0 g0
  -- the three regimes of d
  have cd : (d ≤ 1 ∧ clp g (g * d) = g) ∨ (1 < d ∧ d ≤ 1 / g ∧ clp g (g * d) = g * d) ∨
      (1 < d ∧ 1 / g ≤ d ∧ 1 ≤ g * d ∧ clp g (g * d) = 1) := by
    rcases le_or_gt d 1 with h | h
    · exact Or.inl ⟨h, clp_low hg1.le (mul_le_of_le_one_right g0.le h)⟩
    · rcases le_or_gt (g * d) 1 with k | k
      · exact Or.inr (Or.inl ⟨h, by rw [le_div_iff₀ g0]; linarith,
          clp_mid (le_mul_of_one_le_right g0.le h.le) k⟩)
      · exact Or.inr (Or.inr ⟨h, by rw [div_le_iff₀ g0]; linarith, k.le, clp_high hg1.le k.le⟩)
  rcases lt_or_ge s g with h1 | h1
  · -- Case 1
    rw [clp_low hg1.le h1.le, clp_low hg1.le (hes.trans h1.le)]
    rcases cd with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, k, c⟩ <;> rw [c]
    · have := mul_le_mul_of_nonneg_left hes g2.le; linarith
    · have := mul_le_mul_of_nonneg_left hed g2.le; linarith
    · have a : e ≤ e * (g * d) := le_mul_of_one_le_right he.le k
      have b := mul_le_mul_of_nonneg_left hed g0.le
      have c : e ≤ g * s := by linarith
      have := mul_le_mul_of_nonneg_left c g0.le
      linarith
  rcases le_or_gt s 1 with h2 | h2
  · -- Case 2
    rw [clp_mid h1 h2]
    rcases le_or_gt g e with h3 | h3
    · rw [clp_mid h3 he1]
      rcases cd with ⟨_, c⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · rw [c]; linarith
      · have := (case2 h45 hi hb hs h2 h hid).1; linarith
      · have := (case2 h45 hi hb hs h2 h hid).1; linarith
    · rw [clp_low hg1.le h3.le]
      rcases cd with ⟨_, c⟩ | ⟨h, k, c⟩ | ⟨h, k, _, c⟩ <;> rw [c]
      · have := mul_nonneg (mul_pos hs g0).le (sub_nonneg.2 h3.le); linarith
      · have := mul_le_mul_of_nonneg_left ((case2 h45 hi hb hs h2 h hid).2.1 k) (mul_pos g0 hs).le
        linarith
      · have := mul_le_mul_of_nonneg_left ((case2 h45 hi hb hs h2 h hid).2.2 k) hs.le
        linarith
  · -- Case 3
    rw [clp_high hg1.le h2.le]
    rcases le_or_gt g e with h3 | h3
    · rw [clp_mid h3 he1]
      have : clp g (g * d) ≤ g * s := by
        rcases le_or_gt 1 (g * s) with k | k
        · exact (min_le_left _ _).trans k
        · have ds : d < s := by
            by_contra hc; push Not at hc
            have := case3a h45 hg1 h2 k hc hid
            linarith
          exact (min_le_right _ _).trans (max_le (le_mul_of_one_le_right g0.le h2.le)
            (mul_le_mul_of_nonneg_left ds.le g0.le))
      have := mul_le_mul_of_nonneg_left this he.le
      linarith
    · rw [clp_low hg1.le h3.le]
      have kq := key_quad g0 (by linarith) hb h2.le
      have egs : e ≤ g * s := h3.le.trans (le_mul_of_one_le_right g0.le h2.le)
      rcases cd with ⟨_, c⟩ | ⟨h, k, c⟩ | ⟨h, k, _, c⟩ <;> rw [c]
      · have := mul_le_mul_of_nonneg_left egs g0.le; linarith
      · have := mul_le_mul_of_nonneg_left ((case3b h45 hi r1 r54 h2 kq h hid).1 k) g0.le
        linarith
      · have := (case3b h45 hi r1 r54 h2 kq h hid).2 k; linarith

/-! ### Scale integrals of indicator differences -/

lemma below_meas : Measurable fun p : ℝ × ℝ => below p.1 p.2 :=
  Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const measurable_const

lemma below_diff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t => (below a t - below b t) / t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), (below a t - below b t) / t = log (a / b) ∧
    ∫ t in Ioi (0 : ℝ), |(below a t - below b t) / t| = |log (a / b)| := by
  have main : ∀ {a b : ℝ}, 0 < b → b ≤ a →
      IntegrableOn (fun t => (below a t - below b t) / t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (below a t - below b t) / t = log (a / b) ∧
      ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (below a t - below b t) / t := by
    intro a b hb hab
    have e : ∀ t ∈ Ioi (0 : ℝ), (Ioc b a).indicator (fun t => t⁻¹) t =
        (below a t - below b t) / t := by
      intro t _
      by_cases h1 : t ≤ b
      · have : t ≤ a := h1.trans hab
        simp [below, h1, this]
      · by_cases h2 : t ≤ a
        · have : t ∈ Ioc b a := ⟨not_le.mp h1, h2⟩
          simp [below, h1, h2, this]
        · simp [below, h1, h2]
    have i0 : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc b a) :=
      ((intervalIntegral.intervalIntegrable_inv (fun x (hx : x ∈ uIcc b a) => by
        rw [uIcc_of_le hab] at hx; exact (hb.trans_le hx.1).ne') continuousOn_id).1)
    have i1 : Integrable ((Ioc b a).indicator fun t : ℝ => t⁻¹) (volume.restrict (Ioi 0)) :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr i0).integrableOn
    refine ⟨i1.congr ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ e)), ?_, ?_⟩
    · rw [← setIntegral_congr_fun measurableSet_Ioi e, setIntegral_indicator measurableSet_Ioc]
      have : Ioi (0 : ℝ) ∩ Ioc b a = Ioc b a :=
        inter_eq_self_of_subset_right fun x hx => hb.trans hx.1
      rw [this, ← intervalIntegral.integral_of_le hab, integral_inv_of_pos hb (hb.trans_le hab)]
    · intro t ht
      rw [← e t ht]
      exact indicator_nonneg (fun x (hx : x ∈ Ioc b a) => (inv_pos.mpr (hb.trans hx.1)).le) t
  rcases le_total b a with h | h
  · obtain ⟨i, v, p⟩ := main hb h
    refine ⟨i, v, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => abs_of_nonneg (p t ht), v,
      abs_of_nonneg (log_nonneg ((one_le_div hb).mpr h))]
  · obtain ⟨i, v, p⟩ := main ha h
    have e (t : ℝ) : (below a t - below b t) / t = -((below b t - below a t) / t) := by ring
    simp_rw [e, abs_neg]
    have l : log (b / a) = -log (a / b) := by rw [← log_inv, inv_div]
    refine ⟨i.neg, by rw [integral_neg, v, l, neg_neg], ?_⟩
    have := log_nonneg ((one_le_div ha).mpr h)
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => abs_of_nonneg (p t ht), v, l,
      abs_of_nonpos (by linarith)]

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate.Barrier
end
