import InfoTheory.Problems.BinaryMultiplierTwoWayChannel
import InfoTheory.Known
import InfoTheory.Bridge
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv

/-!
# Core Definitions and Binary Entropy Calculus for BMC Converse & Boundary Analysis

Defines all mathematical objects in `paper/binary-multiplier-twc-converse/main.tex` and proves
foundational calculus properties of `binaryEntropy` and `negPLogP`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.BinaryMultiplierTwoWayChannel

namespace InfoTheory.PaperProofs.BinaryMultiplierTwcConverse

/-! ### Binary Entropy Calculus -/

lemma negPLogP_eq_div_log2 (p : ℝ) :
    negPLogP p = Real.negMulLog (max p 0) / Real.log 2 := by
  unfold negPLogP log2 Real.negMulLog
  by_cases hp : p ≤ 0
  · simp [hp]
  · have hpos : 0 < p := lt_of_not_ge hp
    simp only [hp, ↓reduceIte, max_eq_left hpos.le]
    ring

lemma continuous_negPLogP : Continuous negPLogP := by
  have h : negPLogP = fun p => Real.negMulLog (max p 0) / Real.log 2 :=
    funext negPLogP_eq_div_log2
  rw [h]
  exact (Real.continuous_negMulLog.comp (continuous_id.max continuous_const)).div_const _

lemma continuous_binaryEntropy : Continuous binaryEntropy := by
  unfold binaryEntropy
  exact continuous_negPLogP.add (continuous_negPLogP.comp (continuous_const.sub continuous_id))

lemma binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy, negPLogP, log2]

lemma binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy, negPLogP, log2]

lemma hasDerivAt_negPLogP {p : ℝ} (hp : 0 < p) :
    HasDerivAt negPLogP (-(Real.log p + 1) / Real.log 2) p := by
  have heq : negPLogP =ᶠ[nhds p] fun x => Real.negMulLog x / Real.log 2 := by
    filter_upwards [Ioi_mem_nhds hp] with x hx
    rw [negPLogP_eq_div_log2, max_eq_left (le_of_lt hx)]
  have hd : HasDerivAt (fun x => Real.negMulLog x / Real.log 2)
      (-(Real.log p + 1) / Real.log 2) p := by
    have h1 := (Real.hasDerivAt_negMulLog hp.ne').div_const (Real.log 2)
    convert h1 using 1
    ring
  exact hd.congr_of_eventuallyEq heq

/-- First derivative of `binaryEntropy` on `(0, 1)`: `h'(p) = log₂((1 - p) / p)`. -/
noncomputable def binaryEntropyDeriv (p : ℝ) : ℝ :=
  log2 ((1 - p) / p)

/-- Second derivative of `binaryEntropy` on `(0, 1)`: `h''(p) = -1 / (ln 2 · p (1 - p))`. -/
noncomputable def binaryEntropyDeriv2 (p : ℝ) : ℝ :=
  -1 / (Real.log 2 * (p * (1 - p)))

lemma hasDerivAt_binaryEntropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt binaryEntropy (binaryEntropyDeriv p) p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1 := hasDerivAt_negPLogP hp0
  have h2 := (hasDerivAt_negPLogP h1p).comp p ((hasDerivAt_id p).const_sub 1)
  have h3 : HasDerivAt binaryEntropy
      (-(Real.log p + 1) / Real.log 2 + (-(Real.log (1 - p) + 1) / Real.log 2) * -1) p :=
    h1.add h2
  convert h3 using 1
  unfold binaryEntropyDeriv log2
  rw [Real.log_div h1p.ne' hp0.ne']
  ring

lemma hasDerivAt_binaryEntropyDeriv {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt binaryEntropyDeriv (binaryEntropyDeriv2 p) p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have heq : binaryEntropyDeriv =ᶠ[nhds p] fun x => (Real.log (1 - x) - Real.log x) / Real.log 2 := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with x hx
    unfold binaryEntropyDeriv log2
    rw [Real.log_div (sub_pos.mpr hx.2).ne' hx.1.ne']
  have hd1 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - p)) p := by
    have h : HasDerivAt (fun x => Real.log (1 - x)) ((1 - p)⁻¹ * -1) p :=
      (Real.hasDerivAt_log h1p.ne').comp p ((hasDerivAt_id p).const_sub 1)
    convert h using 1
    ring
  have hd2 : HasDerivAt Real.log (p⁻¹) p := Real.hasDerivAt_log hp0.ne'
  have hd : HasDerivAt (fun x => (Real.log (1 - x) - Real.log x) / Real.log 2)
      (binaryEntropyDeriv2 p) p := by
    have h := (hd1.sub hd2).div_const (Real.log 2)
    convert h using 1
    unfold binaryEntropyDeriv2
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp [hp0.ne', h1p.ne', hl2]
    ring
  exact hd.congr_of_eventuallyEq heq

lemma binaryEntropyDeriv_symm {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binaryEntropyDeriv (1 - p) = -binaryEntropyDeriv p := by
  unfold binaryEntropyDeriv log2
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [show 1 - (1 - p) = p by ring, Real.log_div hp0.ne' h1p.ne', Real.log_div h1p.ne' hp0.ne']
  ring

lemma binaryEntropyDeriv2_neg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binaryEntropyDeriv2 p < 0 := by
  unfold binaryEntropyDeriv2
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hden : 0 < Real.log 2 * (p * (1 - p)) := by positivity
  exact div_neg_of_neg_of_pos (by norm_num) hden

lemma concaveOn_binaryEntropy : ConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := by
  refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1) continuous_binaryEntropy.continuousOn ?_ ?_ ?_
  · rw [interior_Icc]
    intro x hx
    exact (hasDerivAt_binaryEntropy hx.1 hx.2).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    have heq : deriv binaryEntropy =ᶠ[nhds x] binaryEntropyDeriv := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact (hasDerivAt_binaryEntropy hy.1 hy.2).deriv
    exact ((hasDerivAt_binaryEntropyDeriv hx.1 hx.2).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    have heq : deriv binaryEntropy =ᶠ[nhds x] binaryEntropyDeriv := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact (hasDerivAt_binaryEntropy hy.1 hy.2).deriv
    have hd2 : deriv (deriv binaryEntropy) x = binaryEntropyDeriv2 x :=
      ((hasDerivAt_binaryEntropyDeriv hx.1 hx.2).congr_of_eventuallyEq heq).deriv
    change deriv (deriv binaryEntropy) x ≤ 0
    rw [hd2]
    exact (binaryEntropyDeriv2_neg hx.1 hx.2).le

/-- Tangent upper bound for `binaryEntropy`: `h(t) ≤ h(t₀) + h'(t₀)(t - t₀)`. -/
lemma binaryEntropy_le_tangent {t₀ t : ℝ} (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    binaryEntropy t ≤ binaryEntropy t₀ + binaryEntropyDeriv t₀ * (t - t₀) := by
  have hconc := concaveOn_binaryEntropy
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀0.le, ht₀1.le⟩
  rcases eq_or_ne t t₀ with rfl | hne
  · simp
  · have hslope : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        binaryEntropy t - binaryEntropy t₀ ≤
          (binaryEntropy (t₀ + s * (t - t₀)) - binaryEntropy t₀) / s := by
      intro s hs
      have hcomb := hconc.2 ht₀_mem ht_mem (sub_nonneg.mpr hs.2.le) hs.1.le (by ring)
      simp only [smul_eq_mul] at hcomb
      have heq : (1 - s) * t₀ + s * t = t₀ + s * (t - t₀) := by ring
      rw [heq] at hcomb
      rw [le_div_iff₀ hs.1]
      linarith
    have htend : Filter.Tendsto (fun s : ℝ => (binaryEntropy (t₀ + s * (t - t₀)) - binaryEntropy t₀) / s)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (binaryEntropyDeriv t₀ * (t - t₀))) := by
      have hd : HasDerivAt (fun s : ℝ => binaryEntropy (t₀ + s * (t - t₀)))
          (binaryEntropyDeriv t₀ * (t - t₀)) 0 := by
        have hlin : HasDerivAt (fun s : ℝ => t₀ + s * (t - t₀)) (t - t₀) 0 := by
          have h := ((hasDerivAt_id (0 : ℝ)).mul_const (t - t₀)).const_add t₀
          simpa using h
        have hcomp := HasDerivAt.comp (0 : ℝ) (by simpa using hasDerivAt_binaryEntropy ht₀0 ht₀1) hlin
        simpa [Function.comp_def] using hcomp
      have hslope_lim := hd.tendsto_slope_zero_right
      refine hslope_lim.congr fun s => ?_
      simp [div_eq_inv_mul]
    have hle : binaryEntropy t - binaryEntropy t₀ ≤ binaryEntropyDeriv t₀ * (t - t₀) := by
      apply ge_of_tendsto htend
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      exact hslope s hs
    linarith

/-- Explicit linear tangent form: `h(t₀) + h'(t₀)(t - t₀) = -log₂(1 - t₀) + log₂((1 - t₀)/t₀) · t`. -/
lemma binaryEntropy_tangent_eq {t₀ t : ℝ} (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1) :
    binaryEntropy t₀ + binaryEntropyDeriv t₀ * (t - t₀) =
      -log2 (1 - t₀) + binaryEntropyDeriv t₀ * t := by
  have h1t₀ : 0 < 1 - t₀ := sub_pos.mpr ht₀1
  unfold binaryEntropy negPLogP binaryEntropyDeriv log2
  simp only [not_le.mpr ht₀0, not_le.mpr h1t₀, ↓reduceIte]
  rw [Real.log_div h1t₀.ne' ht₀0.ne']
  ring

/-- Quadratic entropy-deficit lower bound: `1 - h(x) ≥ (2 / ln 2) · (x - 1/2)²` for all `x ∈ [0, 1]`. -/
lemma one_sub_binaryEntropy_ge_quad {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (2 / Real.log 2) * (x - 1 / 2) ^ 2 ≤ 1 - binaryEntropy x := by
  let g : ℝ → ℝ := fun t => 1 - binaryEntropy t - (2 / Real.log 2) * (t - 1 / 2) ^ 2
  suffices hg : 0 ≤ g x by dsimp only [g] at hg; linarith
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    apply Continuous.continuousOn
    exact (continuous_const.sub continuous_binaryEntropy).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (-binaryEntropyDeriv t - (4 / Real.log 2) * (t - 1 / 2)) t := by
    intro t ht
    have h1 := (hasDerivAt_binaryEntropy ht.1 ht.2).const_sub 1
    have h2 : HasDerivAt (fun s => (2 / Real.log 2) * (s - 1 / 2) ^ 2)
        ((4 / Real.log 2) * (t - 1 / 2)) t := by
      have hsq : HasDerivAt (fun s : ℝ => (s - 1 / 2) ^ 2) (2 * (t - 1 / 2)) t := by
        have hlin : HasDerivAt (fun s : ℝ => s - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
        have hmul := hlin.mul hlin
        convert hmul using 1
        · funext s; simp only [Pi.mul_apply]; ring
        · ring
      convert hsq.const_mul (2 / Real.log 2) using 1
      ring
    exact h1.sub h2
  have hg_deriv2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => -binaryEntropyDeriv s - (4 / Real.log 2) * (s - 1 / 2))
        (-binaryEntropyDeriv2 t - 4 / Real.log 2) t := by
    intro t ht
    have h1 := (hasDerivAt_binaryEntropyDeriv ht.1 ht.2).neg
    have h2 : HasDerivAt (fun s => (4 / Real.log 2) * (s - 1 / 2)) (4 / Real.log 2) t := by
      simpa using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_mul (4 / Real.log 2)
    exact h1.sub h2
  have hg_deriv2_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ -binaryEntropyDeriv2 t - 4 / Real.log 2 := by
    intro t ht
    unfold binaryEntropyDeriv2
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hprod : 0 < t * (1 - t) := mul_pos ht.1 ht1
    have hle : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hinv : 4 ≤ 1 / (t * (1 - t)) := by
      rw [le_div_iff₀ hprod]; linarith
    have : 4 / Real.log 2 ≤ 1 / (Real.log 2 * (t * (1 - t))) := by
      have hrew : 1 / (Real.log 2 * (t * (1 - t))) = (1 / (t * (1 - t))) / Real.log 2 := by
        field_simp [hl2.ne', hprod.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_right hinv hl2.le
    linarith [show -(-1 / (Real.log 2 * (t * (1 - t)))) = 1 / (Real.log 2 * (t * (1 - t))) by ring]
  -- `g'` is increasing on `(0, 1)` and vanishes at `1/2`, so `g` is decreasing on `[0, 1/2]`
  -- and increasing on `[1/2, 1]`, with `g(1/2) = 0`.
  have hg'_mono : MonotoneOn (fun s => -binaryEntropyDeriv s - (4 / Real.log 2) * (s - 1 / 2))
      (Set.Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · intro t ht
      exact (hg_deriv2 t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      exact (hg_deriv2 t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hg_deriv2 t ht).deriv]
      exact hg_deriv2_nonneg t ht
  have hg'_half : -binaryEntropyDeriv (1 / 2) - (4 / Real.log 2) * ((1 / 2 : ℝ) - 1 / 2) = 0 := by
    unfold binaryEntropyDeriv log2
    norm_num
  have hg_half : g (1 / 2) = 0 := by
    dsimp only [g]
    rw [binaryEntropy_half]
    norm_num
  rcases le_total x (1 / 2) with hx | hx
  · have hanti : AntitoneOn g (Set.Icc 0 (1 / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
      · exact hcont.mono (Set.Icc_subset_Icc_right (by norm_num))
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t ⟨ht.1, lt_trans ht.2 (by norm_num)⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_trans ht.2 (by norm_num)⟩
        rw [(hg_deriv t ht').deriv]
        calc -binaryEntropyDeriv t - (4 / Real.log 2) * (t - 1 / 2)
            ≤ -binaryEntropyDeriv (1 / 2) - (4 / Real.log 2) * ((1 / 2 : ℝ) - 1 / 2) :=
              hg'_mono ht' ⟨by norm_num, by norm_num⟩ ht.2.le
          _ = 0 := hg'_half
    rw [← hg_half]
    exact hanti ⟨hx0, hx⟩ ⟨by norm_num, le_rfl⟩ hx
  · have hmono : MonotoneOn g (Set.Icc (1 / 2) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) 1)
      · exact hcont.mono (Set.Icc_subset_Icc_left (by norm_num))
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t ⟨lt_trans (by norm_num) ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans (by norm_num) ht.1, ht.2⟩
        rw [(hg_deriv t ht').deriv]
        calc 0 = -binaryEntropyDeriv (1 / 2) - (4 / Real.log 2) * ((1 / 2 : ℝ) - 1 / 2) :=
              hg'_half.symm
          _ ≤ -binaryEntropyDeriv t - (4 / Real.log 2) * (t - 1 / 2) :=
              hg'_mono ⟨by norm_num, by norm_num⟩ ht' ht.1.le
    rw [← hg_half]
    exact hmono ⟨le_rfl, by norm_num⟩ ⟨hx, hx1⟩ hx

/-! ### Core Paper Definitions -/

/-- The BMC deterministic output map `Y = X₁ · X₂`. -/
def bmcOutput (x₁ x₂ : Bool) : Bool := x₁ && x₂

/-- Closed-form Hekstra–Willems directional rate `ρ₁(α, β)`. -/
noncomputable def rho1 (α β : ℝ) : ℝ :=
  let p := hwCrossover α β
  β * binaryEntropy α +
    (1 - β) * (binaryEntropy ((1 - α) * (1 - p)) - (1 - α) * binaryEntropy p)

/-- Closed-form Hekstra–Willems directional rate `ρ₂(α, β)`. -/
noncomputable def rho2 (α β : ℝ) : ℝ :=
  let p := hwCrossover α β
  α * binaryEntropy β +
    (1 - α) * (binaryEntropy ((1 - β) * p) - (1 - β) * binaryEntropy p)

lemma hwCrossover_swap (α β : ℝ) : hwCrossover β α = 1 - hwCrossover α β ∨
    ((1 - α) * β + α * (1 - β) = 0) := by
  by_cases h : (1 - α) * β + α * (1 - β) = 0
  · exact Or.inr h
  · left
    unfold hwCrossover
    have h' : (1 - β) * α + β * (1 - α) = (1 - α) * β + α * (1 - β) := by ring
    rw [h']
    rw [eq_sub_iff_add_eq, ← add_div]
    rw [show β * (1 - α) + α * (1 - β) = (1 - α) * β + α * (1 - β) by ring, div_self h]

lemma rho2_eq_rho1_swap {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    rho2 α β = rho1 β α := by
  rcases hwCrossover_swap α β with hswap | hzero
  · unfold rho2 rho1
    dsimp only
    rw [hswap, sub_sub_cancel, binaryEntropy_symm (hwCrossover α β)]
  · -- `(1 - α) * β + α * (1 - β) = 0` with `α, β ∈ [0, 1]` means `α = β = 0` or `α = β = 1`.
    have h1 : (1 - α) * β = 0 := by nlinarith
    have h2 : α * (1 - β) = 0 := by nlinarith
    rcases mul_eq_zero.mp h1 with hα | hβ
    · have hα' : α = 1 := by linarith
      subst hα'
      have hβ' : β = 1 := by nlinarith
      subst hβ'
      simp [rho1, rho2, hwCrossover, binaryEntropy_one, binaryEntropy_zero]
    · subst hβ
      have hα' : α = 0 := by nlinarith
      subst hα'
      simp [rho1, rho2, hwCrossover, binaryEntropy_zero, binaryEntropy_one]

/-- Supporting-line coefficients `c₁(t₀) = -log₂(1 - t₀)` and `c₂(t₀) = log₂((1 - t₀)/t₀)`. -/
noncomputable def c1 (t₀ : ℝ) : ℝ := -log2 (1 - t₀)
noncomputable def c2 (t₀ : ℝ) : ℝ := binaryEntropyDeriv t₀

/-- Lagrangian dual objective `g_{λ, t₀}(a, b)` of Proposition 3. -/
noncomputable def gDual (lam t₀ a b : ℝ) : ℝ :=
  (lam / 2) * (rho1 a b + rho2 a b) +
    ((1 - lam) / 2) * (c1 t₀ * (a + b) + 2 * c2 t₀ * (a * b))

/-- A finite-alphabet adaptive parallel channel assigns to each conditional input law
`q : ProbDist (Bool × Bool)` a finite output alphabet `B q` and a transition kernel
`p_{B | X₁, X₂, Y}` represented as `Bool → Bool → Bool → ProbDist (B q)`. -/
structure AdaptiveParallelChannel where
  outType : ProbDist (Bool × Bool) → Type
  [outFintype : ∀ q, Fintype (outType q)]
  kernel : ∀ q, Bool → Bool → Bool → ProbDist (outType q)

attribute [instance] AdaptiveParallelChannel.outFintype

/-- A binary adaptive parallel channel has output alphabet `Bool` for every `q`. -/
def AdaptiveParallelChannel.IsBinary (F : AdaptiveParallelChannel) : Prop :=
  ∀ q, F.outType q = Bool

/-- Constructor for a binary adaptive parallel channel. -/
def mkBinaryAdaptiveParallelChannel
    (K : ProbDist (Bool × Bool) → Bool → Bool → Bool → ProbDist Bool) :
    AdaptiveParallelChannel where
  outType := fun _ => Bool
  outFintype := fun _ => inferInstance
  kernel := K

lemma mkBinaryAdaptiveParallelChannel_isBinary
    (K : ProbDist (Bool × Bool) → Bool → Bool → Bool → ProbDist Bool) :
    (mkBinaryAdaptiveParallelChannel K).IsBinary := fun _ => rfl

/-- Joint distribution of `(U, X₁, X₂, Y, B)` induced by a finite auxiliary `U`, a joint law
`P : ProbDist (U × Bool × Bool)`, and an adaptive parallel channel `F` evaluated at the
conditional input distribution `P_{X₁ X₂ | U = u}`. -/
noncomputable def conditionalInputDist {U : Type*} [Fintype U]
    (P : ProbDist (U × Bool × Bool)) (u : U) : ProbDist (Bool × Bool) :=
  let wu := ∑ x : Bool × Bool, P.pmf (u, x)
  if h : 0 < wu then
    { pmf := fun x => P.pmf (u, x) / wu
      nonneg := fun x => div_nonneg (P.nonneg (u, x)) h.le
      sum_one := by
        rw [← Finset.sum_div, div_self h.ne'] }
  else
    ProbDist.uniform

/-- Conditional joint distribution of `(X₁, X₂, Y, B)` given `U = u` under adaptive channel `F`. -/
noncomputable def inducedCondJoint (F : AdaptiveParallelChannel) (q : ProbDist (Bool × Bool)) :
    ProbDist (Bool × Bool × Bool × F.outType q) where
  pmf := fun t =>
    if t.2.2.1 = bmcOutput t.1 t.2.1 then
      q.pmf (t.1, t.2.1) * (F.kernel q t.1 t.2.1 t.2.2.1).pmf t.2.2.2
    else 0
  nonneg := fun t => by
    split_ifs
    · exact mul_nonneg (q.nonneg _) ((F.kernel q _ _ _).nonneg _)
    · exact le_rfl
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ x₁ x₂ : Bool,
        ∑ y : Bool, ∑ b : F.outType q,
          (if y = bmcOutput x₁ x₂ then q.pmf (x₁, x₂) * (F.kernel q x₁ x₂ y).pmf b else 0) =
        q.pmf (x₁, x₂) := by
      intro x₁ x₂
      rw [Finset.sum_eq_single (bmcOutput x₁ x₂)]
      · simp only [↓reduceIte, ← Finset.mul_sum,
          (F.kernel q x₁ x₂ (bmcOutput x₁ x₂)).sum_one, mul_one]
      · intro y _ hy
        simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [← Fintype.sum_prod_type]
    exact q.sum_one

/-- Average over `u : U` with weights `w u = P_U(u)` of a conditional mutual information functional. -/
noncomputable def auxWeight {U : Type*} [Fintype U] (P : ProbDist (U × Bool × Bool)) (u : U) : ℝ :=
  ∑ x : Bool × Bool, P.pmf (u, x)

lemma auxWeight_nonneg {U : Type*} [Fintype U] (P : ProbDist (U × Bool × Bool)) (u : U) :
    0 ≤ auxWeight P u :=
  Finset.sum_nonneg fun _ _ => P.nonneg _

lemma sum_auxWeight {U : Type*} [Fintype U] (P : ProbDist (U × Bool × Bool)) :
    ∑ u : U, auxWeight P u = 1 := by
  unfold auxWeight
  rw [← Fintype.sum_prod_type]
  exact P.sum_one

/-- `I(X₁; X₂ | U)` computed as `∑_u P_U(u) I(X₁; X₂ | U = u)`. -/
noncomputable def dbInputDep {U : Type*} [Fintype U] (P : ProbDist (U × Bool × Bool)) : ℝ :=
  ∑ u : U, auxWeight P u * mutualInfo (conditionalInputDist P u)

/-- `I(X₁; X₂ | Y, B, U)` computed as `∑_u P_U(u) I(X₁; X₂ | Y, B, U = u)`. -/
noncomputable def dbResidualDep {U : Type*} [Fintype U] (F : AdaptiveParallelChannel)
    (P : ProbDist (U × Bool × Bool)) : ℝ :=
  ∑ u : U, auxWeight P u *
    condMutualInfo ((inducedCondJoint F (conditionalInputDist P u)).map
      (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2))))

/-- `I(X₁; Y, B | X₂, U)` computed as `∑_u P_U(u) I(X₁; Y, B | X₂, U = u)`. -/
noncomputable def dbRate1Cond {U : Type*} [Fintype U] (F : AdaptiveParallelChannel)
    (P : ProbDist (U × Bool × Bool)) : ℝ :=
  ∑ u : U, auxWeight P u *
    condMutualInfo ((inducedCondJoint F (conditionalInputDist P u)).map
      (fun t => (t.1, (t.2.2.1, t.2.2.2), t.2.1)))

/-- `I(X₂; Y, B | X₁, U)` computed as `∑_u P_U(u) I(X₂; Y, B | X₁, U = u)`. -/
noncomputable def dbRate2Cond {U : Type*} [Fintype U] (F : AdaptiveParallelChannel)
    (P : ProbDist (U × Bool × Bool)) : ℝ :=
  ∑ u : U, auxWeight P u *
    condMutualInfo ((inducedCondJoint F (conditionalInputDist P u)).map
      (fun t => (t.2.1, (t.2.2.1, t.2.2.2), t.1)))

/-- Marginal `(X₁, X₂)` law of `P : ProbDist (U × Bool × Bool)`. -/
noncomputable def marginalInputs {U : Type*} [Fintype U] (P : ProbDist (U × Bool × Bool)) :
    ProbDist (Bool × Bool) :=
  P.snd

/-- `I(X₁; Y | X₂)` for marginal input law `P_{X₁ X₂}`. -/
noncomputable def bmcRate1Ungenied (q : ProbDist (Bool × Bool)) : ℝ :=
  condMutualInfo (q.map (fun x => (x.1, bmcOutput x.1 x.2, x.2)))

/-- `I(X₂; Y | X₁)` for marginal input law `P_{X₁ X₂}`. -/
noncomputable def bmcRate2Ungenied (q : ProbDist (Bool × Bool)) : ℝ :=
  condMutualInfo (q.map (fun x => (x.2, bmcOutput x.1 x.2, x.1)))

/-- The four-inequality adaptive dependence-balance outer region `R_DB(F)`. -/
def R_DB (F : AdaptiveParallelChannel) : Set (ℝ × ℝ) :=
  { R | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧
    ∃ (k : ℕ) (P : ProbDist (Fin k × Bool × Bool)),
      dbInputDep P ≤ dbResidualDep F P ∧
      R.1 ≤ min (dbRate1Cond F P) (bmcRate1Ungenied (marginalInputs P)) ∧
      R.2 ≤ min (dbRate2Cond F P) (bmcRate2Ungenied (marginalInputs P)) }

/-- Hekstra–Willems benchmark binary adaptive parallel channel `F_HW`. -/
noncomputable def hwKernelFor (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : Bool → Bool → Bool → ProbDist Bool :=
  let p := hwCrossover α β
  have hp0 : 0 ≤ p := by
    unfold p hwCrossover
    exact div_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hβ1))
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hα1) hβ0) (mul_nonneg hα0 (sub_nonneg.mpr hβ1)))
  have hp1 : p ≤ 1 := by
    unfold p hwCrossover
    by_cases hden : (1 - α) * β + α * (1 - β) = 0
    · rw [hden, div_zero]; exact zero_le_one
    · have hpos : 0 < (1 - α) * β + α * (1 - β) :=
        lt_of_le_of_ne
          (add_nonneg (mul_nonneg (sub_nonneg.mpr hα1) hβ0) (mul_nonneg hα0 (sub_nonneg.mpr hβ1)))
          (Ne.symm hden)
      rw [div_le_one hpos]
      nlinarith
  fun x₁ x₂ _y =>
    match x₁, x₂ with
    | true, false => ProbDist.bernoulli 0 le_rfl zero_le_one      -- B = false (0)
    | false, true => ProbDist.bernoulli 1 zero_le_one le_rfl      -- B = true (1)
    | true, true  => ProbDist.bernoulli 0 le_rfl zero_le_one      -- B = false (0)
    | false, false => ProbDist.bernoulli (1 - p) (sub_nonneg.mpr hp1) (by linarith) -- P(B=0) = p, P(B=1) = 1-p

noncomputable def hwParallelChannel : AdaptiveParallelChannel :=
  mkBinaryAdaptiveParallelChannel fun q =>
    let α := q.fst.pmf true
    let β := q.snd.pmf true
    hwKernelFor α β (q.fst.nonneg true) (pmf_le_one q.fst true)
      (q.snd.nonneg true) (pmf_le_one q.snd true)

/-- The Hekstra–Willems region `R_HW := R_DB(F_HW)`. -/
noncomputable def R_HW : Set (ℝ × ℝ) := R_DB hwParallelChannel

/-- Symmetric Hekstra–Willems constant `C_HW := sup { R ≥ 0 : (R, R) ∈ R_HW }`. -/
noncomputable def C_HW : ℝ := sSup { R : ℝ | 0 ≤ R ∧ (R, R) ∈ R_HW }

/-! ### Region of Tension for Binary Pairs -/

/-- Tension triple `T(Q) = (I(A; Q | D), I(D; Q | A), I(A; D | Q))` in bits for a joint law
`P : ProbDist (Bool × Bool × Q)`. -/
noncomputable def tensionTriple {Q : Type*} [Fintype Q] (P : ProbDist (Bool × Bool × Q)) :
    ℝ × ℝ × ℝ :=
  (condMutualInfo (P.map (fun t => (t.1, t.2.2, t.2.1))),
   condMutualInfo (P.map (fun t => (t.2.1, t.2.2, t.1))),
   condMutualInfo P)

/-- Marginal `(A, D)` distribution of `P : ProbDist (Bool × Bool × Q)`. -/
noncomputable def tensionMarginal {Q : Type*} [Fintype Q] (P : ProbDist (Bool × Bool × Q)) :
    ProbDist (Bool × Bool) :=
  P.map (fun t => (t.1, t.2.1))

/-- The region of tension `T(A; D)` for a binary pair `(A, D) ~ P`. -/
def regionOfTension (P : ProbDist (Bool × Bool)) : Set (ℝ × ℝ × ℝ) :=
  closure { r : ℝ × ℝ × ℝ |
    0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2 ∧
    ∃ (k : ℕ) (J : ProbDist (Bool × Bool × Fin k)),
      tensionMarginal J = P ∧
      (tensionTriple J).1 ≤ r.1 ∧
      (tensionTriple J).2.1 ≤ r.2.1 ∧
      (tensionTriple J).2.2 ≤ r.2.2 }

/-! ### Genie Region, Shannon Inner Bound, and Corner Boundary Functions -/

/-- The input-history genie region `R_genie`. -/
def R_genie : Set (ℝ × ℝ) :=
  { R | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧
    ∃ (k : ℕ) (w T B : Fin k → ℝ),
      (∀ u, 0 ≤ w u) ∧ (∑ u, w u = 1) ∧
      (∀ u, 0 ≤ T u ∧ T u ≤ 1) ∧ (∀ u, 0 ≤ B u ∧ B u ≤ 1) ∧
      let ET := ∑ u, w u * T u
      let EB := ∑ u, w u * B u
      let EBT := ∑ u, w u * (B u * T u)
      let E1TB := ∑ u, w u * ((1 - T u) * B u)
      R.1 ≤ min (∑ u, w u * (B u * binaryEntropy (T u))) (EB * binaryEntropy (EBT / EB)) ∧
      R.2 ≤ min (∑ u, w u * binaryEntropy (B u)) ((1 - ET) * binaryEntropy (E1TB / (1 - ET))) }

/-- Shannon's independent-input inner bound `R_in = conv {(b h(a), a h(b)) : a, b ∈ [0, 1]}`. -/
def R_in : Set (ℝ × ℝ) :=
  convexHull ℝ { p : ℝ × ℝ | ∃ a b : ℝ, a ∈ Set.Icc 0 1 ∧ b ∈ Set.Icc 0 1 ∧
    p = (b * binaryEntropy a, a * binaryEntropy b) }

/-- Support function `S_in(κ) = sup_{(R₁, R₂) ∈ R_in} (R₁ + κ R₂)`. -/
noncomputable def S_in (κ : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ p ∈ R_in, v = p.1 + κ * p.2 }

/-- Forward-rate corner boundary function `F_op(d)` for the operational capacity region. -/
noncomputable def F_op (d : ℝ) : ℝ :=
  sSup { R₁ : ℝ | ∃ R₂ : ℝ, (R₁, R₂) ∈ twcCapacityRegion binaryMultiplyingChannel ∧ 1 - d ≤ R₂ }

/-- Forward-rate corner boundary function `F_HW(d)` for `closure R_HW`. -/
noncomputable def F_HW (d : ℝ) : ℝ :=
  sSup { R₁ : ℝ | ∃ R₂ : ℝ, (R₁, R₂) ∈ closure R_HW ∧ 1 - d ≤ R₂ }

/-- Forward-rate corner boundary function `F_genie(d)` for `closure R_genie`. -/
noncomputable def F_genie (d : ℝ) : ℝ :=
  sSup { R₁ : ℝ | ∃ R₂ : ℝ, (R₁, R₂) ∈ closure R_genie ∧ 1 - d ≤ R₂ }

/-- Forward-rate corner boundary function `F_in(d)` for `R_in`. -/
noncomputable def F_in (d : ℝ) : ℝ :=
  sSup { R₁ : ℝ | ∃ R₂ : ℝ, (R₁, R₂) ∈ R_in ∧ 1 - d ≤ R₂ }

end InfoTheory.PaperProofs.BinaryMultiplierTwcConverse
