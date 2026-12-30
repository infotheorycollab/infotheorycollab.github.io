import InfoTheory.PaperProofs.IdentificationEntropySupport.Packing
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Consequences: Scale Comparison, Reliability, and Parallel Products (Section VI)

Proves the analytic limit machinery underlying Corollaries 1, 2, and 3 of `main.tex`:
1. Lower and upper box-dimension / cost-envelope profiles `d_-`, `d_+` in `EReal`.
2. Monotone scale-comparison theorem for any sequence `m_n → ∞` eventually nondecreasing with
   `m_{n+1} / m_n → 1`, and continuous scale comparison as `E ↓ 0`.
3. Corollary 1 (fixed tolerances, general `m_n = n / s_n`, stretched exponential `s_n = n^γ`,
   and strong converse for rates strictly above `d_+ / 2`).
4. Corollary 2 (small-exponent reliability tradeoff for both lower and upper blocklength limits).
5. Corollary 3 (parallel product packing sandwich `P₁(t) P₂(t) ≤ P₁₂(t) ≤ P₁(t/3) P₂(t/3)`,
   exact additivity criterion via common realizing sequences, and zero-coefficient superactivation).
-/

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.IdentificationEntropy

section Dimensions

/-- Lower profile dimension `d_- = liminf_{t ↓ 0} F(t) / log(1/t)` in `EReal`. -/
noncomputable def lowerDim (F : ℝ → EReal) : EReal :=
  Filter.liminf (fun t : ℝ => F t / (Real.log (1 / t) : EReal)) (nhdsWithin 0 (Set.Ioi 0))

/-- Upper profile dimension `d_+ = limsup_{t ↓ 0} F(t) / log(1/t)` in `EReal`. -/
noncomputable def upperDim (F : ℝ → EReal) : EReal :=
  Filter.limsup (fun t : ℝ => F t / (Real.log (1 / t) : EReal)) (nhdsWithin 0 (Set.Ioi 0))

/-- Helper: `⊤ / (a : EReal) = ⊤` for `a > 0`. -/
lemma ereal_top_div_coe_pos {a : ℝ} (ha : 0 < a) : (⊤ : EReal) / (a : EReal) = ⊤ := by
  change (⊤ : EReal) * (a : EReal)⁻¹ = ⊤
  have hinv : (a : EReal)⁻¹ = ((a⁻¹ : ℝ) : EReal) := (EReal.coe_inv a).symm
  rw [hinv, EReal.top_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr ha))]

/-- Helper: monotonicity of multiplication on nonnegative `EReal`s. -/
lemma ereal_mul_le_mul_of_nonneg_left {a b c : EReal} (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  cases c with
  | bot => exact absurd hc (by decide)
  | top =>
    cases a with
    | bot => exact bot_le
    | top => rw [top_unique hab]
    | coe r =>
      cases b with
      | bot => exact absurd hab (not_le_of_gt (EReal.bot_lt_coe r))
      | top => exact le_top
      | coe s =>
        have hrs : r ≤ s := EReal.coe_le_coe_iff.mp hab
        by_cases hr : 0 < r
        · rw [EReal.top_mul_of_pos (EReal.coe_pos.mpr hr),
            EReal.top_mul_of_pos (EReal.coe_pos.mpr (lt_of_lt_of_le hr hrs))]
        · by_cases hr0 : r = 0
          · subst hr0; simp only [EReal.coe_zero, mul_zero]
            by_cases hs : 0 < s
            · rw [EReal.top_mul_of_pos (EReal.coe_pos.mpr hs)]; exact le_top
            · have hs0 : s = 0 := le_antisymm (not_lt.mp hs) hrs
              subst hs0; simp
          · have hrneg : r < 0 := lt_of_le_of_ne (not_lt.mp hr) hr0
            rw [EReal.top_mul_of_neg (EReal.coe_neg'.mpr hrneg)]; exact bot_le
  | coe r =>
    have hr : 0 ≤ r := EReal.coe_nonneg.mp hc
    by_cases hr0 : r = 0
    · subst hr0; simp
    have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    cases a with
    | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hrp)]; exact bot_le
    | top => rw [top_unique hab]
    | coe x =>
      cases b with
      | bot => exact absurd hab (not_le_of_gt (EReal.bot_lt_coe x))
      | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hrp)]; exact le_top
      | coe y =>
        change ((r * x : ℝ) : EReal) ≤ ((r * y : ℝ) : EReal)
        exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hab) hr)

lemma ereal_mul_le_mul_of_nonneg_right {a b c : EReal} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact ereal_mul_le_mul_of_nonneg_left hab hc

lemma ereal_mul_le_mul {a b c d : EReal} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  le_trans (ereal_mul_le_mul_of_nonneg_right hab hc) (ereal_mul_le_mul_of_nonneg_left hcd hb)

lemma ereal_div_nonneg {a : EReal} {b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (0 : EReal) ≤ a / (b : EReal) := by
  change (0 : EReal) ≤ a * (b : EReal)⁻¹
  rw [← EReal.coe_inv]
  have h := ereal_mul_le_mul_of_nonneg_right ha (EReal.coe_nonneg.mpr (inv_nonneg.mpr hb.le))
  simpa using h

lemma ereal_div_le_div_right {a b : EReal} {c : ℝ} (hab : a ≤ b) (hc : 0 < c) :
    a / (c : EReal) ≤ b / (c : EReal) := by
  change a * (c : EReal)⁻¹ ≤ b * (c : EReal)⁻¹
  rw [← EReal.coe_inv]
  exact ereal_mul_le_mul_of_nonneg_right hab (EReal.coe_nonneg.mpr (inv_nonneg.mpr hc.le))

lemma liminf_map_ereal {α β : Type*} (f : β → EReal) (g : α → β) (l : Filter α) :
    Filter.liminf f (Filter.map g l) = Filter.liminf (fun x => f (g x)) l := by
  simp only [Filter.liminf, Filter.map_map]; rfl

lemma limsup_map_ereal {α β : Type*} (f : β → EReal) (g : α → β) (l : Filter α) :
    Filter.limsup f (Filter.map g l) = Filter.limsup (fun x => f (g x)) l := by
  simp only [Filter.limsup, Filter.map_map]; rfl

lemma liminf_le_liminf_comp_ereal {α β : Type*} {l₁ : Filter α} {l₂ : Filter β}
    {g : α → β} (hg : Tendsto g l₁ l₂) (f : β → EReal) :
    Filter.liminf f l₂ ≤ Filter.liminf (fun x => f (g x)) l₁ := by
  rw [← liminf_map_ereal]
  exact Filter.liminf_le_liminf_of_le hg

lemma limsup_comp_le_limsup_ereal {α β : Type*} {l₁ : Filter α} {l₂ : Filter β}
    {g : α → β} (hg : Tendsto g l₁ l₂) (f : β → EReal) :
    Filter.limsup (fun x => f (g x)) l₁ ≤ Filter.limsup f l₂ := by
  rw [← limsup_map_ereal]
  exact Filter.limsup_le_limsup_of_le hg

/-- Helper: if `0 < a` and `a ≤ b`, then `x / (b : EReal) ≤ x / (a : EReal)` for `0 ≤ x`. -/
lemma ereal_div_le_div_of_le_left {x : EReal} {a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hab : a ≤ b) :
    x / (b : EReal) ≤ x / (a : EReal) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  cases x with
  | bot => exact absurd hx (by decide)
  | top => rw [ereal_top_div_coe_pos hb, ereal_top_div_coe_pos ha]
  | coe r =>
    have hr : 0 ≤ r := EReal.coe_nonneg.mp hx
    exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_left hr ha hab)

/-- Helper: `c * (x / (a : EReal)) = x / ((a / c) : EReal)` for `a, c > 0` and `0 ≤ x`. -/
lemma ereal_mul_div_pos {x : EReal} {a c : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hc : 0 < c) :
    (c : EReal) * (x / (a : EReal)) = x / ((a / c : ℝ) : EReal) := by
  cases x with
  | bot => exact absurd hx (by decide)
  | top =>
    rw [ereal_top_div_coe_pos ha,
      EReal.mul_top_of_pos (EReal.coe_pos.mpr hc),
      ereal_top_div_coe_pos (div_pos ha hc)]
  | coe r =>
    change ((c * (r / a) : ℝ) : EReal) = ((r / (a / c) : ℝ) : EReal)
    congr 1; field_simp [ha.ne', hc.ne']

/-- Helper: for `x : EReal` with `0 ≤ x` and `a, b > 0`,
`x / (b : EReal) = ((a / b : ℝ) : EReal) * (x / (a : EReal))`. -/
lemma ereal_div_rescale {x : EReal} {a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) :
    x / (b : EReal) = ((a / b : ℝ) : EReal) * (x / (a : EReal)) := by
  cases x with
  | bot => exact absurd hx (by decide)
  | top =>
    rw [ereal_top_div_coe_pos hb,
      ereal_top_div_coe_pos ha,
      EReal.mul_top_of_pos (EReal.coe_pos.mpr (div_pos ha hb))]
  | coe r =>
    change ((r / b : ℝ) : EReal) = (((a / b) * (r / a) : ℝ) : EReal)
    congr 1; field_simp [ha.ne', hb.ne']

/-- Helper: multiplying a `liminf` in `EReal` by a positive constant `c > 0` commutes with `liminf`. -/
lemma liminf_const_mul_ereal {α : Type*} {l : Filter α} {f : α → EReal} {c : ℝ} (hc : 0 < c) :
    Filter.liminf (fun x => (c : EReal) * f x) l = (c : EReal) * Filter.liminf f l := by
  let g : EReal ≃o EReal :=
    { toFun := fun y => (c : EReal) * y
      invFun := fun y => ((c⁻¹ : ℝ) : EReal) * y
      left_inv := fun y => by
        cases y with
        | bot => simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc), EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hc))]
        | top => simp [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc), EReal.mul_top_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hc))]
        | coe r =>
          change (((c⁻¹ * (c * r) : ℝ) : EReal)) = (r : EReal)
          congr 1; field_simp [hc.ne']
      right_inv := fun y => by
        cases y with
        | bot => simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc), EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hc))]
        | top => simp [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc), EReal.mul_top_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hc))]
        | coe r =>
          change (((c * (c⁻¹ * r) : ℝ) : EReal)) = (r : EReal)
          congr 1; field_simp [hc.ne']
      map_rel_iff' := fun {x y} => by
        constructor
        · intro h
          cases x with
          | bot => exact bot_le
          | top =>
            change (c : EReal) * ⊤ ≤ (c : EReal) * y at h
            rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)] at h
            cases y with
            | top => exact le_rfl
            | bot =>
              rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc)] at h
              exact absurd h (not_le_of_gt ((EReal.bot_lt_coe 0).trans (EReal.coe_lt_top 0)))
            | coe s =>
              exact absurd h (not_le_of_gt (EReal.coe_lt_top (c * s)))
          | coe r =>
            cases y with
            | bot =>
              change (c : EReal) * (r : EReal) ≤ (c : EReal) * ⊥ at h
              rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc)] at h
              exact absurd h (not_le_of_gt (EReal.bot_lt_coe (c * r)))
            | top => exact le_top
            | coe s =>
              change ((c * r : ℝ) : EReal) ≤ ((c * s : ℝ) : EReal) at h
              exact EReal.coe_le_coe_iff.mpr (le_of_mul_le_mul_left (EReal.coe_le_coe_iff.mp h) hc)
        · intro h
          exact ereal_mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hc.le) }
  exact (OrderIso.liminf_apply g).symm

/-- Helper: multiplying a `limsup` in `EReal` by a positive constant `c > 0` commutes with `limsup`. -/
lemma limsup_const_mul_ereal {α : Type*} {l : Filter α} {f : α → EReal} {c : ℝ} (hc : 0 < c) :
    Filter.limsup (fun x => (c : EReal) * f x) l = (c : EReal) * Filter.limsup f l := by
  let g : EReal ≃o EReal :=
    { toFun := fun y => (c : EReal) * y
      invFun := fun y => ((c⁻¹ : ℝ) : EReal) * y
      left_inv := fun y => by
        cases y with
        | bot => simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc), EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hc))]
        | top => simp [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc), EReal.mul_top_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hc))]
        | coe r =>
          change (((c⁻¹ * (c * r) : ℝ) : EReal)) = (r : EReal)
          congr 1; field_simp [hc.ne']
      right_inv := fun y => by
        cases y with
        | bot => simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc), EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hc))]
        | top => simp [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc), EReal.mul_top_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hc))]
        | coe r =>
          change (((c * (c⁻¹ * r) : ℝ) : EReal)) = (r : EReal)
          congr 1; field_simp [hc.ne']
      map_rel_iff' := fun {x y} => by
        constructor
        · intro h
          cases x with
          | bot => exact bot_le
          | top =>
            change (c : EReal) * ⊤ ≤ (c : EReal) * y at h
            rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)] at h
            cases y with
            | top => exact le_rfl
            | bot =>
              rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc)] at h
              exact absurd h (not_le_of_gt ((EReal.bot_lt_coe 0).trans (EReal.coe_lt_top 0)))
            | coe s =>
              exact absurd h (not_le_of_gt (EReal.coe_lt_top (c * s)))
          | coe r =>
            cases y with
            | bot =>
              change (c : EReal) * (r : EReal) ≤ (c : EReal) * ⊥ at h
              rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc)] at h
              exact absurd h (not_le_of_gt (EReal.bot_lt_coe (c * r)))
            | top => exact le_top
            | coe s =>
              change ((c * r : ℝ) : EReal) ≤ ((c * s : ℝ) : EReal) at h
              exact EReal.coe_le_coe_iff.mpr (le_of_mul_le_mul_left (EReal.coe_le_coe_iff.mp h) hc)
        · intro h
          exact ereal_mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hc.le) }
  exact (OrderIso.limsup_apply g).symm

/-- Rescaling the argument `t ↦ c * t` (`c > 0`) does not change `lowerDim` or `upperDim`. -/
lemma lowerDim_rescale (F : ℝ → EReal) (hF_nn : ∀ t, 0 < t → t < 1 → 0 ≤ F t) {c : ℝ} (hc : 0 < c) :
    lowerDim (fun t => F (c * t)) = lowerDim F ∧
    upperDim (fun t => F (c * t)) = upperDim F := by
  -- As `t ↓ 0`, `log (1 / (c * t)) / log (1 / t) → 1`.
  have hratio : Tendsto (fun t : ℝ => Real.log (1 / (c * t)) / Real.log (1 / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hlog_inv : Tendsto (fun t : ℝ => Real.log (1 / t)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      have h1 : Tendsto (fun t : ℝ => t⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        tendsto_inv_nhdsGT_zero
      have h2 := Real.tendsto_log_atTop.comp h1
      simpa [Function.comp_def, one_div] using h2
    have hdiv0 : Tendsto (fun t : ℝ => (-Real.log c) / Real.log (1 / t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_inv
    have h1 : Tendsto (fun t : ℝ => 1 + (-Real.log c) / Real.log (1 / t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + 0)) := tendsto_const_nhds.add hdiv0
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_forall (fun t (ht : 0 < t) => ht),
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht hIoo
    have hlog_pos : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨ht, by linarith [hIoo.2]⟩)
    have hct : 1 / (c * t) = c⁻¹ * (1 / t) := by field_simp [hc.ne', ht.ne']
    rw [hct, Real.log_mul (inv_pos.mpr hc).ne' (one_div_pos.mpr ht).ne', Real.log_inv]
    field_simp [hlog_pos.ne']
    ring
  -- Change of variables `s = c * t` maps `nhdsWithin 0 (Ioi 0)` onto itself.
  have hmap : Filter.map (fun t : ℝ => c * t) (nhdsWithin 0 (Set.Ioi 0)) = nhdsWithin 0 (Set.Ioi 0) := by
    have h1 : Tendsto (fun t : ℝ => c * t) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc0 : Tendsto (fun t : ℝ => c * t) (nhds 0) (nhds (c * 0)) :=
          (continuous_const.mul continuous_id).continuousAt.tendsto
        rw [mul_zero] at hc0
        exact hc0.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun t ht => mul_pos hc ht
    have h2 : Tendsto (fun s : ℝ => c⁻¹ * s) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc0 : Tendsto (fun s : ℝ => c⁻¹ * s) (nhds 0) (nhds (c⁻¹ * 0)) :=
          (continuous_const.mul continuous_id).continuousAt.tendsto
        rw [mul_zero] at hc0
        exact hc0.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun s hs => mul_pos (inv_pos.mpr hc) hs
    refine le_antisymm h1 ?_
    have hcomp : (fun t : ℝ => c * t) ∘ (fun s : ℝ => c⁻¹ * s) = id := by
      funext s; simp [mul_inv_cancel_left₀ hc.ne']
    calc
      nhdsWithin 0 (Set.Ioi 0) = Filter.map id (nhdsWithin 0 (Set.Ioi 0)) := Filter.map_id.symm
      _ = Filter.map (fun t : ℝ => c * t) (Filter.map (fun s : ℝ => c⁻¹ * s) (nhdsWithin 0 (Set.Ioi 0))) := by
            rw [Filter.map_map, hcomp]
      _ ≤ Filter.map (fun t : ℝ => c * t) (nhdsWithin 0 (Set.Ioi 0)) := Filter.map_mono h2
  -- Show for every `ε ∈ (0, 1)`, `(1 - ε) * liminf F ≤ liminf F(c·) ≤ (1 + ε) * liminf F` (and same for `limsup`).
  have hliminf_comp :
      Filter.liminf (fun t : ℝ => F (c * t) / (Real.log (1 / (c * t)) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) =
      lowerDim F := by
    unfold lowerDim
    rw [← liminf_map_ereal (fun s => F s / (Real.log (1 / s) : EReal)) (fun t => c * t), hmap]
  have hlimsup_comp :
      Filter.limsup (fun t : ℝ => F (c * t) / (Real.log (1 / (c * t)) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) =
      upperDim F := by
    unfold upperDim
    rw [← limsup_map_ereal (fun s => F s / (Real.log (1 / s) : EReal)) (fun t => c * t), hmap]
  -- Sandwich by `(1 - δ)` and `(1 + δ)` for all `δ ∈ (0, 1/2)`.
  have hsand : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ((1 - δ : ℝ) : EReal) * lowerDim F ≤ lowerDim (fun t => F (c * t)) ∧
      lowerDim (fun t => F (c * t)) ≤ ((1 + δ : ℝ) : EReal) * lowerDim F ∧
      ((1 - δ : ℝ) : EReal) * upperDim F ≤ upperDim (fun t => F (c * t)) ∧
      upperDim (fun t => F (c * t)) ≤ ((1 + δ : ℝ) : EReal) * upperDim F := by
    intro δ hδ0 hδ1
    have hev : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
        ((1 - δ : ℝ) : EReal) * (F (c * t) / (Real.log (1 / (c * t)) : EReal)) ≤
          F (c * t) / (Real.log (1 / t) : EReal) ∧
        F (c * t) / (Real.log (1 / t) : EReal) ≤
          ((1 + δ : ℝ) : EReal) * (F (c * t) / (Real.log (1 / (c * t)) : EReal)) := by
      have h1 : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
          1 - δ ≤ Real.log (1 / (c * t)) / Real.log (1 / t) ∧
          Real.log (1 / (c * t)) / Real.log (1 / t) ≤ 1 + δ := by
        have hmem := hratio.eventually (Icc_mem_nhds (by linarith : 1 - δ < 1) (by linarith : 1 < 1 + δ))
        exact hmem
      have h2 : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), 0 < t ∧ t < min (1 / 2) (1 / (2 * c)) :=
        Ioo_mem_nhdsGT (lt_min (by norm_num) (by positivity))
      filter_upwards [h1, h2] with t ⟨hr1, hr2⟩ ⟨ht0, ht_lt⟩
      have ht_half : t < 1 / 2 := lt_of_lt_of_le ht_lt (min_le_left _ _)
      have hct_half : c * t < 1 / 2 := by
        have hlt : t < 1 / (2 * c) := lt_of_lt_of_le ht_lt (min_le_right _ _)
        have hmul := mul_lt_mul_of_pos_left hlt hc
        have hcancel : c * (1 / (2 * c)) = 1 / 2 := by field_simp [hc.ne']
        linarith
      have hFnn : 0 ≤ F (c * t) := hF_nn (c * t) (mul_pos hc ht0) (by linarith)
      have hlog1 : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨ht0, by linarith⟩)
      have hlog2 : 0 < Real.log (1 / (c * t)) :=
        Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨mul_pos hc ht0, by linarith⟩)
      rw [ereal_div_rescale hFnn hlog2 hlog1]
      exact ⟨ereal_mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mpr hr1) (ereal_div_nonneg hFnn hlog2),
        ereal_mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mpr hr2) (ereal_div_nonneg hFnn hlog2)⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        ((1 - δ : ℝ) : EReal) * lowerDim F
          = Filter.liminf (fun t => ((1 - δ : ℝ) : EReal) * (F (c * t) / (Real.log (1 / (c * t)) : EReal)))
              (nhdsWithin 0 (Set.Ioi 0)) := by rw [liminf_const_mul_ereal (by linarith), hliminf_comp]
        _ ≤ lowerDim (fun t => F (c * t)) := Filter.liminf_le_liminf (hev.mono fun _ h => h.1)
    · calc
        lowerDim (fun t => F (c * t))
          ≤ Filter.liminf (fun t => ((1 + δ : ℝ) : EReal) * (F (c * t) / (Real.log (1 / (c * t)) : EReal)))
              (nhdsWithin 0 (Set.Ioi 0)) := Filter.liminf_le_liminf (hev.mono fun _ h => h.2)
        _ = ((1 + δ : ℝ) : EReal) * lowerDim F := by rw [liminf_const_mul_ereal (by linarith), hliminf_comp]
    · calc
        ((1 - δ : ℝ) : EReal) * upperDim F
          = Filter.limsup (fun t => ((1 - δ : ℝ) : EReal) * (F (c * t) / (Real.log (1 / (c * t)) : EReal)))
              (nhdsWithin 0 (Set.Ioi 0)) := by rw [limsup_const_mul_ereal (by linarith), hlimsup_comp]
        _ ≤ upperDim (fun t => F (c * t)) := Filter.limsup_le_limsup (hev.mono fun _ h => h.1)
    · calc
        upperDim (fun t => F (c * t))
          ≤ Filter.limsup (fun t => ((1 + δ : ℝ) : EReal) * (F (c * t) / (Real.log (1 / (c * t)) : EReal)))
              (nhdsWithin 0 (Set.Ioi 0)) := Filter.limsup_le_limsup (hev.mono fun _ h => h.2)
        _ = ((1 + δ : ℝ) : EReal) * upperDim F := by rw [limsup_const_mul_ereal (by linarith), hlimsup_comp]
  -- Conclude equality from `∀ δ ∈ (0, 1/2), (1-δ) y ≤ x ≤ (1+δ) y` for `0 ≤ x, y` in `EReal`.
  have heq_of_sand : ∀ x y : EReal, 0 ≤ y →
      (∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ((1 - δ : ℝ) : EReal) * y ≤ x ∧ x ≤ ((1 + δ : ℝ) : EReal) * y) →
      x = y := by
    intro x y hy h
    cases y with
    | bot => exact absurd hy (by decide)
    | top =>
      have h1 := (h (1 / 4) (by norm_num) (by norm_num)).1
      rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr (by norm_num))] at h1
      exact top_unique h1
    | coe r =>
      have hr : 0 ≤ r := EReal.coe_nonneg.mp hy
      cases x with
      | bot =>
        have h1 := (h (1 / 4) (by norm_num) (by norm_num)).1
        exact absurd h1 (by
          change ¬ (((1 - 1 / 4) * r : ℝ) : EReal) ≤ ⊥
          exact not_le_of_gt (EReal.bot_lt_coe _))
      | top =>
        have h2 := (h (1 / 4) (by norm_num) (by norm_num)).2
        exact absurd h2 (by
          change ¬ (⊤ : EReal) ≤ (((1 + 1 / 4) * r : ℝ) : EReal)
          exact not_le_of_gt (EReal.coe_lt_top _))
      | coe s =>
        congr 1
        refine le_antisymm ?_ ?_
        · refine le_of_forall_pos_le_add fun ε hε => ?_
          by_cases hr0 : r = 0
          · subst hr0
            have h2 := (h (1 / 4) (by norm_num) (by norm_num)).2
            have hs0 : s ≤ 0 := by simpa using EReal.coe_le_coe_iff.mp h2
            linarith
          · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
            set δ := min (1 / 4) (ε / r)
            have h2 := (h δ (lt_min (by norm_num) (div_pos hε hrp)) (lt_of_le_of_lt (min_le_left _ _) (by norm_num))).2
            have hs_le : s ≤ (1 + δ) * r := EReal.coe_le_coe_iff.mp h2
            have hδr : δ * r ≤ ε := by
              have hle := min_le_right (1 / 4) (ε / r)
              have hmul := mul_le_mul_of_nonneg_right hle hrp.le
              rwa [div_mul_cancel₀ _ hrp.ne'] at hmul
            linarith
        · refine le_of_forall_pos_le_add fun ε hε => ?_
          by_cases hr0 : r = 0
          · subst hr0
            have h1 := (h (1 / 4) (by norm_num) (by norm_num)).1
            have hs0 : 0 ≤ s := by simpa using EReal.coe_le_coe_iff.mp h1
            linarith
          · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
            set δ := min (1 / 4) (ε / r)
            have h1 := (h δ (lt_min (by norm_num) (div_pos hε hrp)) (lt_of_le_of_lt (min_le_left _ _) (by norm_num))).1
            have hs_ge : (1 - δ) * r ≤ s := EReal.coe_le_coe_iff.mp h1
            have hδr : δ * r ≤ ε := by
              have hle := min_le_right (1 / 4) (ε / r)
              have hmul := mul_le_mul_of_nonneg_right hle hrp.le
              rwa [div_mul_cancel₀ _ hrp.ne'] at hmul
            linarith
  have hlo_nn : 0 ≤ lowerDim F := by
    unfold lowerDim
    have hev : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), (0 : EReal) ≤ F t / (Real.log (1 / t) : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ⟨ht0, ht1⟩
      have hlog : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨ht0, by linarith⟩)
      exact ereal_div_nonneg (hF_nn t ht0 (by linarith)) hlog
    calc
      (0 : EReal) = Filter.liminf (fun _ => (0 : EReal)) (nhdsWithin 0 (Set.Ioi 0)) := (Filter.liminf_const (0 : EReal)).symm
      _ ≤ _ := Filter.liminf_le_liminf hev
  have hup_nn : 0 ≤ upperDim F := le_trans hlo_nn (Filter.liminf_le_limsup)
  exact ⟨heq_of_sand _ _ hlo_nn (fun δ h0 h1 => ⟨(hsand δ h0 h1).1, (hsand δ h0 h1).2.1⟩),
    heq_of_sand _ _ hup_nn (fun δ h0 h1 => ⟨(hsand δ h0 h1).2.2.1, (hsand δ h0 h1).2.2.2⟩)⟩

end Dimensions

section ParallelAdditivity

private lemma exists_maximal_packing_cover {Y : Type*} (hY : Y → Y → ℝ)
    (hY_self : ∀ y, hY y y = 0) (hY_symm : ∀ y₁ y₂, hY y₁ y₂ = hY y₂ y₁)
    {r : ℝ} (hr : 0 < r) (K : ℕ)
    (hfin : ∀ S : Finset Y, IsPacking hY r S → S.card ≤ K) :
    ∃ Q : Finset Y, Q.card ≤ K ∧ ∀ y : Y, ∃ q ∈ Q, hY y q ≤ r := by
  classical
  let valid : Finset ℕ := (Finset.range (K + 1)).filter fun k => ∃ S : Finset Y, IsPacking hY r S ∧ S.card = k
  have hne : valid.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ∅, by simp [IsPacking], by simp⟩⟩
  set km := valid.max' hne
  rcases (Finset.mem_filter.mp (Finset.max'_mem valid hne)).2 with ⟨Q, hQ_pack, hQ_card⟩
  refine ⟨Q, hfin Q hQ_pack, ?_⟩
  intro y
  by_contra hnone
  push_neg at hnone
  have hy_not : y ∉ Q := fun hm => not_lt_of_ge (by rw [hY_self y]; positivity) (hnone y hm)
  have hins : IsPacking hY r (insert y Q) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | haQ <;> rcases Finset.mem_insert.mp hb with rfl | hbQ
    · exact absurd rfl hab
    · exact le_of_lt (hnone b hbQ)
    · rw [hY_symm]; exact le_of_lt (hnone a haQ)
    · exact hQ_pack a haQ b hbQ hab
  have hcard : (insert y Q).card = km + 1 := by rw [Finset.card_insert_of_notMem hy_not, hQ_card]
  have hmem : km + 1 ∈ valid := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hcard ▸ hfin _ hins)), insert y Q, hins, hcard⟩
  have hle := Finset.le_max' valid _ hmem
  omega

/-- Parallel product packing sandwich (Corollary 3, eq. in `cor:parallel` proof):
if `max (h₁ x₁ y₁) (h₂ x₂ y₂) ≤ h₁₂ (x₁, x₂) (y₁, y₂) ≤ √(h₁ x₁ y₁² + h₂ x₂ y₂²)`,
then `P₁(t) * P₂(t) ≤ P₁₂(t) ≤ P₁(t/3) * P₂(t/3)` for all `t > 0`. -/
theorem parallel_packing_sandwich {X₁ X₂ : Type*}
    (h₁ : X₁ → X₁ → ℝ) (h₂ : X₂ → X₂ → ℝ) (h₁₂ : X₁ × X₂ → X₁ × X₂ → ℝ)
    (h₁_nn : ∀ x y, 0 ≤ h₁ x y) (h₂_nn : ∀ x y, 0 ≤ h₂ x y)
    (h₁_self : ∀ x, h₁ x x = 0) (h₂_self : ∀ x, h₂ x x = 0)
    (h₁_symm : ∀ x y, h₁ x y = h₁ y x) (h₂_symm : ∀ x y, h₂ x y = h₂ y x)
    (h₁_tri : ∀ x y z, h₁ x z ≤ h₁ x y + h₁ y z) (h₂_tri : ∀ x y z, h₂ x z ≤ h₂ x y + h₂ y z)
    (h_lo : ∀ a b : X₁ × X₂, max (h₁ a.1 b.1) (h₂ a.2 b.2) ≤ h₁₂ a b)
    (h_hi : ∀ a b : X₁ × X₂, h₁₂ a b ≤ Real.sqrt (h₁ a.1 b.1 ^ 2 + h₂ a.2 b.2 ^ 2))
    {t : ℝ} (ht : 0 < t) :
    packingNumber h₁ t * packingNumber h₂ t ≤ packingNumber h₁₂ t ∧
    packingNumber h₁₂ t ≤ packingNumber h₁ (t / 3) * packingNumber h₂ (t / 3) := by
  classical
  constructor
  · -- Lower bound: Cartesian product of a `t`-packing in `X₁` and a `t`-packing in `X₂`.
    have hmul_le : ∀ (S₁ : Finset X₁) (S₂ : Finset X₂),
        IsPacking h₁ t S₁ → IsPacking h₂ t S₂ →
        (S₁.card : ENat) * (S₂.card : ENat) ≤ packingNumber h₁₂ t := by
      intro S₁ S₂ hS₁ hS₂
      have hprod : IsPacking h₁₂ t (S₁ ×ˢ S₂) := by
        intro a ha b hb hab
        rcases Finset.mem_product.mp ha with ⟨ha1, ha2⟩
        rcases Finset.mem_product.mp hb with ⟨hb1, hb2⟩
        by_cases h1 : a.1 ≠ b.1
        · exact le_trans (hS₁ a.1 ha1 b.1 hb1 h1) (le_trans (le_max_left _ _) (h_lo a b))
        · push_neg at h1
          have h2 : a.2 ≠ b.2 := fun h2 => hab (Prod.ext h1 h2)
          exact le_trans (hS₂ a.2 ha2 b.2 hb2 h2) (le_trans (le_max_right _ _) (h_lo a b))
      have hcard : ((S₁ ×ˢ S₂).card : ENat) = (S₁.card : ENat) * (S₂.card : ENat) := by
        rw [Finset.card_product, Nat.cast_mul]
      rw [← hcard]
      exact le_iSup₂_of_le (S₁ ×ˢ S₂) hprod le_rfl
    -- Lift from finite packings to `packingNumber` (`iSup`).
    have hcases : ∀ a b : ENat,
        (∀ S₁ : Finset X₁, IsPacking h₁ t S₁ → (S₁.card : ENat) ≤ a) →
        (∀ S₂ : Finset X₂, IsPacking h₂ t S₂ → (S₂.card : ENat) ≤ b) →
        True := fun _ _ _ _ => trivial
    cases hP1 : packingNumber h₁ t with
    | top =>
      cases hP2 : packingNumber h₂ t with
      | top =>
        -- For every `K : ℕ`, pick `S₁` of card `≥ K` and `S₂` of card `≥ 1` (since `P₂ = ⊤`).
        rw [ENat.top_mul (by norm_num : (⊤ : ENat) ≠ 0)]
        cases h12 : packingNumber h₁₂ t with
        | top => exact le_rfl
        | coe K =>
          exfalso
          have hex1 : ∃ S₁ : Finset X₁, IsPacking h₁ t S₁ ∧ K + 1 ≤ S₁.card := by
            by_contra hnone; push_neg at hnone
            have hle : packingNumber h₁ t ≤ ((K + 1 : ℕ) : ENat) := iSup₂_le fun S₁ hS₁ => Nat.cast_le.mpr (le_of_lt (hnone S₁ hS₁))
            rw [hP1] at hle; exact absurd hle (not_le_of_gt (WithTop.coe_lt_top (K + 1)))
          have hex2 : ∃ S₂ : Finset X₂, IsPacking h₂ t S₂ ∧ 1 ≤ S₂.card := by
            by_contra hnone; push_neg at hnone
            have hle : packingNumber h₂ t ≤ (1 : ENat) := iSup₂_le fun S₂ hS₂ => Nat.cast_le.mpr (le_of_lt (hnone S₂ hS₂))
            rw [hP2] at hle; exact absurd hle (not_le_of_gt (WithTop.coe_lt_top 1))
          rcases hex1 with ⟨S₁, hS₁, hK1⟩
          rcases hex2 with ⟨S₂, hS₂, hK2⟩
          have hmul := hmul_le S₁ S₂ hS₁ hS₂
          rw [h12] at hmul
          have hleK : ((K + 1 : ℕ) : ENat) ≤ (K : ENat) := le_trans (by exact_mod_cast (by nlinarith : K + 1 ≤ S₁.card * S₂.card)) hmul
          have : K + 1 ≤ K := Nat.cast_le.mp hleK
          omega
      | coe K₂ =>
        by_cases hK2 : K₂ = 0
        · subst hK2; simp
        · rw [ENat.top_mul (Nat.cast_ne_zero.mpr hK2)]
          cases h12 : packingNumber h₁₂ t with
          | top => exact le_rfl
          | coe K =>
            exfalso
            have hex1 : ∃ S₁ : Finset X₁, IsPacking h₁ t S₁ ∧ K + 1 ≤ S₁.card := by
              by_contra hnone; push_neg at hnone
              have hle : packingNumber h₁ t ≤ ((K + 1 : ℕ) : ENat) := iSup₂_le fun S₁ hS₁ => Nat.cast_le.mpr (le_of_lt (hnone S₁ hS₁))
              rw [hP1] at hle; exact absurd hle (not_le_of_gt (WithTop.coe_lt_top (K + 1)))
            have hex2 : ∃ S₂ : Finset X₂, IsPacking h₂ t S₂ ∧ 1 ≤ S₂.card := by
              by_contra hnone; push_neg at hnone
              have hle : packingNumber h₂ t ≤ (0 : ENat) := iSup₂_le fun S₂ hS₂ => by
                have := hnone S₂ hS₂; exact Nat.cast_le.mpr (by omega)
              rw [hP2] at hle; have : K₂ ≤ 0 := Nat.cast_le.mp hle; omega
            rcases hex1 with ⟨S₁, hS₁, hK1⟩
            rcases hex2 with ⟨S₂, hS₂, hK2'⟩
            have hmul := hmul_le S₁ S₂ hS₁ hS₂
            rw [h12] at hmul
            have hleK : ((K + 1 : ℕ) : ENat) ≤ (K : ENat) := le_trans (by exact_mod_cast (by nlinarith : K + 1 ≤ S₁.card * S₂.card)) hmul
            have : K + 1 ≤ K := Nat.cast_le.mp hleK
            omega
    | coe K₁ =>
      cases hP2 : packingNumber h₂ t with
      | top =>
        by_cases hK1 : K₁ = 0
        · subst hK1; simp
        · rw [ENat.mul_top (Nat.cast_ne_zero.mpr hK1)]
          cases h12 : packingNumber h₁₂ t with
          | top => exact le_rfl
          | coe K =>
            exfalso
            have hex1 : ∃ S₁ : Finset X₁, IsPacking h₁ t S₁ ∧ 1 ≤ S₁.card := by
              by_contra hnone; push_neg at hnone
              have hle : packingNumber h₁ t ≤ (0 : ENat) := iSup₂_le fun S₁ hS₁ => by
                have := hnone S₁ hS₁; exact Nat.cast_le.mpr (by omega)
              rw [hP1] at hle; have : K₁ ≤ 0 := Nat.cast_le.mp hle; omega
            have hex2 : ∃ S₂ : Finset X₂, IsPacking h₂ t S₂ ∧ K + 1 ≤ S₂.card := by
              by_contra hnone; push_neg at hnone
              have hle : packingNumber h₂ t ≤ ((K + 1 : ℕ) : ENat) := iSup₂_le fun S₂ hS₂ => Nat.cast_le.mpr (le_of_lt (hnone S₂ hS₂))
              rw [hP2] at hle; exact absurd hle (not_le_of_gt (WithTop.coe_lt_top (K + 1)))
            rcases hex1 with ⟨S₁, hS₁, hK1'⟩
            rcases hex2 with ⟨S₂, hS₂, hK2⟩
            have hmul := hmul_le S₁ S₂ hS₁ hS₂
            rw [h12] at hmul
            have hleK : ((K + 1 : ℕ) : ENat) ≤ (K : ENat) := le_trans (by exact_mod_cast (by nlinarith : K + 1 ≤ S₁.card * S₂.card)) hmul
            have : K + 1 ≤ K := Nat.cast_le.mp hleK
            omega
      | coe K₂ =>
        by_cases hK1 : K₁ = 0
        · subst hK1; simp
        by_cases hK2 : K₂ = 0
        · subst hK2; simp
        have hex1 : ∃ S₁ : Finset X₁, IsPacking h₁ t S₁ ∧ S₁.card = K₁ := by
          by_contra hnone
          have hle : packingNumber h₁ t ≤ ((K₁ - 1 : ℕ) : ENat) := iSup₂_le fun S₁ hS₁ => by
            have h1 : S₁.card ≤ K₁ := Nat.cast_le.mp (by rw [← hP1]; exact le_iSup₂_of_le S₁ hS₁ le_rfl)
            have hne : S₁.card ≠ K₁ := fun heq => hnone ⟨S₁, hS₁, heq⟩
            exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt (lt_of_le_of_ne h1 hne))
          rw [hP1] at hle; have : K₁ ≤ K₁ - 1 := Nat.cast_le.mp hle; omega
        have hex2 : ∃ S₂ : Finset X₂, IsPacking h₂ t S₂ ∧ S₂.card = K₂ := by
          by_contra hnone
          have hle : packingNumber h₂ t ≤ ((K₂ - 1 : ℕ) : ENat) := iSup₂_le fun S₂ hS₂ => by
            have h2 : S₂.card ≤ K₂ := Nat.cast_le.mp (by rw [← hP2]; exact le_iSup₂_of_le S₂ hS₂ le_rfl)
            have hne : S₂.card ≠ K₂ := fun heq => hnone ⟨S₂, hS₂, heq⟩
            exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt (lt_of_le_of_ne h2 hne))
          rw [hP2] at hle; have : K₂ ≤ K₂ - 1 := Nat.cast_le.mp hle; omega
        rcases hex1 with ⟨S₁, hS₁, h1⟩
        rcases hex2 with ⟨S₂, hS₂, h2⟩
        rw [← h1, ← h2]
        exact hmul_le S₁ S₂ hS₁ hS₂
  · -- Upper bound: quantize by maximal `(t/3)`-packings `Q₁, Q₂`.
    cases hP1 : packingNumber h₁ (t / 3) with
    | top =>
      -- If `P₂(t/3) = 0`, `X₂` is empty so `P₁₂(t) = 0`; otherwise `⊤ * P₂ = ⊤`.
      by_cases hX2 : Nonempty X₂
      · have h1 : (1 : ENat) ≤ packingNumber h₂ (t / 3) := one_le_packingNumber h₂ (t / 3)
        have hne : packingNumber h₂ (t / 3) ≠ 0 := by intro h0; rw [h0] at h1; exact absurd h1 (by decide)
        rw [ENat.top_mul hne]; exact le_top
      · refine iSup₂_le fun S _ => ?_
        have hS0 : S = ∅ := by
          ext p; exact absurd ⟨p.2⟩ hX2
        simp [hS0]
    | coe K₁ =>
      cases hP2 : packingNumber h₂ (t / 3) with
      | top =>
        by_cases hX1 : Nonempty X₁
        · have h1 : (1 : ENat) ≤ (K₁ : ENat) := by rw [← hP1]; exact one_le_packingNumber h₁ (t / 3)
          have hne : (K₁ : ENat) ≠ 0 := by intro h0; rw [h0] at h1; exact absurd h1 (by decide)
          rw [ENat.mul_top hne]; exact le_top
        · refine iSup₂_le fun S _ => ?_
          have hS0 : S = ∅ := by
            ext p; exact absurd ⟨p.1⟩ hX1
          simp [hS0]
      | coe K₂ =>
        -- Both `P₁(t/3) = K₁` and `P₂(t/3) = K₂` are finite.
        -- Take maximal `(t/3)`-packings `Q₁` (size `≤ K₁`) and `Q₂` (size `≤ K₂`).
        have hfin1 : ∀ S : Finset X₁, IsPacking h₁ (t / 3) S → (∀ _x ∈ S, True) → S.card ≤ K₁ := by
          intro S hS _
          have : (S.card : ENat) ≤ (K₁ : ENat) := by rw [← hP1]; exact le_iSup₂_of_le S hS le_rfl
          exact Nat.cast_le.mp this
        have hfin2 : ∀ S : Finset X₂, IsPacking h₂ (t / 3) S → (∀ _x ∈ S, True) → S.card ≤ K₂ := by
          intro S hS _
          have : (S.card : ENat) ≤ (K₂ : ENat) := by rw [← hP2]; exact le_iSup₂_of_le S hS le_rfl
          exact Nat.cast_le.mp this
        -- Existence of maximal packings in `X₁` and `X₂`.
        rcases exists_maximal_packing_cover h₁ h₁_self h₁_symm (by positivity : 0 < t / 3) K₁
          (fun S hS => hfin1 S hS (fun _ _ => trivial)) with ⟨Q₁, hQ₁_le, hQ₁_cov⟩
        rcases exists_maximal_packing_cover h₂ h₂_self h₂_symm (by positivity : 0 < t / 3) K₂
          (fun S hS => hfin2 S hS (fun _ _ => trivial)) with ⟨Q₂, hQ₂_le, hQ₂_cov⟩
        choose q₁ hq₁_mem hq₁_dist using hQ₁_cov
        choose q₂ hq₂_mem hq₂_dist using hQ₂_cov
        refine iSup₂_le fun S hS => ?_
        have hinj : Set.InjOn (fun p : X₁ × X₂ => (q₁ p.1, q₂ p.2)) S := by
          intro a ha b hb heq
          by_contra hne
          have h1eq : q₁ a.1 = q₁ b.1 := congrArg Prod.fst heq
          have h2eq : q₂ a.2 = q₂ b.2 := congrArg Prod.snd heq
          have hd1 : h₁ a.1 b.1 ≤ 2 * t / 3 := by
            calc
              h₁ a.1 b.1 ≤ h₁ a.1 (q₁ a.1) + h₁ (q₁ a.1) b.1 := h₁_tri _ _ _
              _ = h₁ a.1 (q₁ a.1) + h₁ b.1 (q₁ b.1) := by rw [h1eq, h₁_symm (q₁ b.1)]
              _ ≤ t / 3 + t / 3 := add_le_add (hq₁_dist a.1) (hq₁_dist b.1)
              _ = 2 * t / 3 := by ring
          have hd2 : h₂ a.2 b.2 ≤ 2 * t / 3 := by
            calc
              h₂ a.2 b.2 ≤ h₂ a.2 (q₂ a.2) + h₂ (q₂ a.2) b.2 := h₂_tri _ _ _
              _ = h₂ a.2 (q₂ a.2) + h₂ b.2 (q₂ b.2) := by rw [h2eq, h₂_symm (q₂ b.2)]
              _ ≤ t / 3 + t / 3 := add_le_add (hq₂_dist a.2) (hq₂_dist b.2)
              _ = 2 * t / 3 := by ring
          have hd12_lt : h₁₂ a b < t := by
            have hsq : h₁ a.1 b.1 ^ 2 + h₂ a.2 b.2 ^ 2 < t ^ 2 := by
              have h1sq : h₁ a.1 b.1 ^ 2 ≤ (2 * t / 3) ^ 2 := pow_le_pow_left₀ (h₁_nn _ _) hd1 2
              have h2sq : h₂ a.2 b.2 ^ 2 ≤ (2 * t / 3) ^ 2 := pow_le_pow_left₀ (h₂_nn _ _) hd2 2
              nlinarith
            calc
              h₁₂ a b ≤ Real.sqrt (h₁ a.1 b.1 ^ 2 + h₂ a.2 b.2 ^ 2) := h_hi a b
              _ < Real.sqrt (t ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
              _ = t := Real.sqrt_sq ht.le
          linarith [hS a ha b hb hne]
        have hS_le : S.card ≤ Q₁.card * Q₂.card := by
          have h1 := Finset.card_le_card_of_injOn (fun p : X₁ × X₂ => (q₁ p.1, q₂ p.2))
            (fun p _ => Finset.mem_product.mpr ⟨hq₁_mem p.1, hq₂_mem p.2⟩) hinj
          rwa [Finset.card_product] at h1
        have hK : S.card ≤ K₁ * K₂ := le_trans hS_le (Nat.mul_le_mul hQ₁_le hQ₂_le)
        calc
          (S.card : ENat) ≤ ((K₁ * K₂ : ℕ) : ENat) := Nat.cast_le.mpr hK
          _ = (K₁ : ENat) * (K₂ : ENat) := Nat.cast_mul K₁ K₂

/-- Additivity criterion for `liminf` of a sum of two real-valued functions as `t ↓ 0`
(Corollary 3 in `main.tex`):
when `d₁ = liminf g₁` and `d₂ = liminf g₂` are finite reals, `liminf (g₁ + g₂) = d₁ + d₂`
if and only if there exists a sequence `t_k ↓ 0` along which `g₁(t_k) → d₁` and `g₂(t_k) → d₂`. -/
theorem liminf_add_eq_iff_common_seq (g₁ g₂ : ℝ → EReal) {d₁ d₂ : ℝ}
    (hd₁ : Filter.liminf g₁ (nhdsWithin 0 (Set.Ioi 0)) = (d₁ : EReal))
    (hd₂ : Filter.liminf g₂ (nhdsWithin 0 (Set.Ioi 0)) = (d₂ : EReal)) :
    Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0)) = ((d₁ + d₂ : ℝ) : EReal) ↔
      ∃ seq : ℕ → ℝ, (∀ k, 0 < seq k) ∧ Tendsto seq atTop (nhds 0) ∧
        Tendsto (fun k => g₁ (seq k)) atTop (nhds (d₁ : EReal)) ∧
        Tendsto (fun k => g₂ (seq k)) atTop (nhds (d₂ : EReal)) := by
  constructor
  · intro hsum
    -- For each `k : ℕ`, pick `seq k ∈ (0, 1/(k+1))` with `g₁ (seq k) + g₂ (seq k) < d₁ + d₂ + 1/(k+1)`
    -- and `g₁ (seq k) > d₁ - 1/(k+1)`, `g₂ (seq k) > d₂ - 1/(k+1)`.
    have hstep : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 / ((k : ℝ) + 1) ∧
        ((d₁ - 1 / ((k : ℝ) + 1) : ℝ) : EReal) < g₁ t ∧
        ((d₂ - 1 / ((k : ℝ) + 1) : ℝ) : EReal) < g₂ t ∧
        g₁ t + g₂ t < ((d₁ + d₂ + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
      intro k
      set ε : ℝ := 1 / ((k : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hev1 : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), ((d₁ - ε : ℝ) : EReal) < g₁ t :=
        Filter.eventually_lt_of_lt_liminf (by rw [hd₁]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
      have hev2 : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), ((d₂ - ε : ℝ) : EReal) < g₂ t :=
        Filter.eventually_lt_of_lt_liminf (by rw [hd₂]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
      have hev_t : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), 0 < t ∧ t < ε := Ioo_mem_nhdsGT hε
      have hfreq : ∃ᶠ t in nhdsWithin 0 (Set.Ioi 0), g₁ t + g₂ t < ((d₁ + d₂ + ε : ℝ) : EReal) :=
        Filter.frequently_lt_of_liminf_lt (by isBoundedDefault)
          (by rw [hsum]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
      have hfreq_all := hfreq.and_eventually (hev_t.and (hev1.and hev2))
      rcases hfreq_all.exists with ⟨t, hlt_sum, ⟨ht0, htε⟩, h1, h2⟩
      exact ⟨t, ht0, htε, h1, h2, hlt_sum⟩
    choose seq hpos hlt h1 h2 hsum_lt using hstep
    refine ⟨seq, hpos, ?_, ?_, ?_⟩
    · -- `seq k → 0` by squeeze.
      refine squeeze_zero (fun k => (hpos k).le) (fun k => (hlt k).le) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    · -- `g₁ (seq k) → d₁` via `tendsto_order`.
      rw [tendsto_order]
      constructor
      · intro a ha
        cases a with
        | bot => exact Eventually.of_forall fun k => lt_of_le_of_lt bot_le (h1 k)
        | top => exact absurd ha (not_lt_of_ge le_top)
        | coe r =>
          have hε : 0 < d₁ - r := sub_pos.mpr (EReal.coe_lt_coe_iff.mp ha)
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / (d₁ - r))
          refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
          have hk_lt : 1 / ((k : ℝ) + 1) < d₁ - r := by
            rw [div_lt_iff₀ (by positivity)]
            have h1' := (div_lt_iff₀ hε).mp hN
            have hkn : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            nlinarith
          exact lt_trans (EReal.coe_lt_coe_iff.mpr (by linarith)) (h1 k)
      · intro b hb
        cases b with
        | top =>
          refine Eventually.of_forall fun k => ?_
          have h2k := h2 k; have hs := hsum_lt k
          cases hg1 : g₁ (seq k) with
          | top =>
            cases hg2 : g₂ (seq k) with
            | bot => rw [hg2] at h2k; exact absurd h2k (not_lt_of_ge bot_le)
            | top => rw [hg1, hg2] at hs; exact absurd hs (not_lt_of_ge le_top)
            | coe r2 => rw [hg1, hg2, EReal.top_add_coe] at hs; exact absurd hs (not_lt_of_ge le_top)
          | bot => exact (EReal.bot_lt_coe 0).trans (EReal.coe_lt_top 0)
          | coe r1 => exact EReal.coe_lt_top r1
        | bot => exact absurd hb (not_lt_of_ge bot_le)
        | coe r =>
          have hε : 0 < r - d₁ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hb)
          obtain ⟨N, hN⟩ := exists_nat_gt (2 / (r - d₁))
          refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
          have hk_lt : 2 / ((k : ℝ) + 1) < r - d₁ := by
            rw [div_lt_iff₀ (by positivity)]
            have h1' := (div_lt_iff₀ hε).mp hN
            have hkn : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            nlinarith
          have h2k := h2 k; have hs := hsum_lt k
          cases hg1 : g₁ (seq k) with
          | bot => exact EReal.bot_lt_coe _
          | top =>
            cases hg2 : g₂ (seq k) with
            | bot => rw [hg2] at h2k; exact absurd h2k (not_lt_of_ge bot_le)
            | top => rw [hg1, hg2] at hs; exact absurd hs (not_lt_of_ge le_top)
            | coe r2 => rw [hg1, hg2, EReal.top_add_coe] at hs; exact absurd hs (not_lt_of_ge le_top)
          | coe r1 =>
            cases hg2 : g₂ (seq k) with
            | bot => rw [hg2] at h2k; exact absurd h2k (not_lt_of_ge bot_le)
            | top => rw [hg1, hg2, EReal.coe_add_top] at hs; exact absurd hs (not_lt_of_ge le_top)
            | coe r2 =>
              rw [hg1, hg2] at hs
              have hr2 : d₂ - 1 / ((k : ℝ) + 1) < r2 := EReal.coe_lt_coe_iff.mp (by rwa [hg2] at h2k)
              have hr12 : r1 + r2 < d₁ + d₂ + 1 / ((k : ℝ) + 1) := EReal.coe_lt_coe_iff.mp hs
              have h2eq : 2 / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
              exact EReal.coe_lt_coe_iff.mpr (by linarith)
    · -- Symmetrically `g₂ (seq k) → d₂` via `tendsto_order`.
      rw [tendsto_order]
      constructor
      · intro a ha
        cases a with
        | bot => exact Eventually.of_forall fun k => lt_of_le_of_lt bot_le (h2 k)
        | top => exact absurd ha (not_lt_of_ge le_top)
        | coe r =>
          have hε : 0 < d₂ - r := sub_pos.mpr (EReal.coe_lt_coe_iff.mp ha)
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / (d₂ - r))
          refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
          have hk_lt : 1 / ((k : ℝ) + 1) < d₂ - r := by
            rw [div_lt_iff₀ (by positivity)]
            have h1' := (div_lt_iff₀ hε).mp hN
            have hkn : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            nlinarith
          exact lt_trans (EReal.coe_lt_coe_iff.mpr (by linarith)) (h2 k)
      · intro b hb
        cases b with
        | top =>
          refine Eventually.of_forall fun k => ?_
          have h1k := h1 k; have hs := hsum_lt k
          cases hg2 : g₂ (seq k) with
          | top =>
            cases hg1 : g₁ (seq k) with
            | bot => rw [hg1] at h1k; exact absurd h1k (not_lt_of_ge bot_le)
            | top => rw [hg1, hg2] at hs; exact absurd hs (not_lt_of_ge le_top)
            | coe r1 => rw [hg1, hg2, EReal.coe_add_top] at hs; exact absurd hs (not_lt_of_ge le_top)
          | bot => exact (EReal.bot_lt_coe 0).trans (EReal.coe_lt_top 0)
          | coe r2 => exact EReal.coe_lt_top r2
        | bot => exact absurd hb (not_lt_of_ge bot_le)
        | coe r =>
          have hε : 0 < r - d₂ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hb)
          obtain ⟨N, hN⟩ := exists_nat_gt (2 / (r - d₂))
          refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
          have hk_lt : 2 / ((k : ℝ) + 1) < r - d₂ := by
            rw [div_lt_iff₀ (by positivity)]
            have h1' := (div_lt_iff₀ hε).mp hN
            have hkn : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            nlinarith
          have h1k := h1 k; have hs := hsum_lt k
          cases hg2 : g₂ (seq k) with
          | bot => exact EReal.bot_lt_coe _
          | top =>
            cases hg1 : g₁ (seq k) with
            | bot => rw [hg1] at h1k; exact absurd h1k (not_lt_of_ge bot_le)
            | top => rw [hg1, hg2] at hs; exact absurd hs (not_lt_of_ge le_top)
            | coe r1 => rw [hg1, hg2, EReal.coe_add_top] at hs; exact absurd hs (not_lt_of_ge le_top)
          | coe r2 =>
            cases hg1 : g₁ (seq k) with
            | bot => rw [hg1] at h1k; exact absurd h1k (not_lt_of_ge bot_le)
            | top => rw [hg1, hg2, EReal.top_add_coe] at hs; exact absurd hs (not_lt_of_ge le_top)
            | coe r1 =>
              rw [hg1, hg2] at hs
              have hr1 : d₁ - 1 / ((k : ℝ) + 1) < r1 := EReal.coe_lt_coe_iff.mp (by rwa [hg1] at h1k)
              have hr12 : r1 + r2 < d₁ + d₂ + 1 / ((k : ℝ) + 1) := EReal.coe_lt_coe_iff.mp hs
              have h2eq : 2 / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
              exact EReal.coe_lt_coe_iff.mpr (by linarith)
  · -- Converse: if `seq` realizes both `d₁` and `d₂`, then `liminf (g₁ + g₂) = d₁ + d₂`.
    rintro ⟨seq, hpos, hseq0, hg1, hg2⟩
    refine le_antisymm ?_ ?_
    · -- `liminf (g₁ + g₂) ≤ liminf ((g₁ + g₂) ∘ seq) = d₁ + d₂`.
      have hseq_gt : Tendsto seq atTop (nhdsWithin 0 (Set.Ioi 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq0 (Eventually.of_forall hpos)
      have hsum_seq : Tendsto (fun k => g₁ (seq k) + g₂ (seq k)) atTop (nhds ((d₁ + d₂ : ℝ) : EReal)) := by
        have hcont := EReal.continuousAt_add (p := ((d₁ : EReal), (d₂ : EReal))) (by simp) (by simp)
        have hcomp := hcont.tendsto.comp (hg1.prodMk_nhds hg2)
        simpa [Function.comp_def, EReal.coe_add] using hcomp
      calc
        Filter.liminf (fun t => g₁ t + g₂ t) (nhdsWithin 0 (Set.Ioi 0))
          ≤ Filter.liminf (fun k => g₁ (seq k) + g₂ (seq k)) atTop :=
              liminf_le_liminf_comp_ereal hseq_gt (fun t => g₁ t + g₂ t)
        _ = ((d₁ + d₂ : ℝ) : EReal) := hsum_seq.liminf_eq
    · -- `d₁ + d₂ ≤ liminf (g₁ + g₂)` by superadditivity of `liminf`.
      refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
      cases a with
      | bot => exact bot_le
      | top => exact absurd ha (not_lt_of_ge le_top)
      | coe r =>
        have hr : r < d₁ + d₂ := EReal.coe_lt_coe_iff.mp ha
        set ε := (d₁ + d₂ - r) / 2
        have hε : 0 < ε := by simp only [ε]; linarith
        have hev1 : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), ((d₁ - ε : ℝ) : EReal) < g₁ t :=
          Filter.eventually_lt_of_lt_liminf (by rw [hd₁]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
        have hev2 : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), ((d₂ - ε : ℝ) : EReal) < g₂ t :=
          Filter.eventually_lt_of_lt_liminf (by rw [hd₂]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
        have hev : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), (r : EReal) ≤ g₁ t + g₂ t := by
          filter_upwards [hev1, hev2] with t h1 h2
          have hadd := add_le_add (le_of_lt h1) (le_of_lt h2)
          have heq : ((d₁ - ε : ℝ) : EReal) + ((d₂ - ε : ℝ) : EReal) = (r : EReal) := by
            rw [← EReal.coe_add]; congr 1; simp only [ε]; ring
          rwa [heq] at hadd
        exact Filter.le_liminf_of_le (by isBoundedDefault) hev

end ParallelAdditivity

section ScaleComparison

/-- Helper: if `f : α → EReal` is eventually `≥ 0` and `r : α → ℝ` tends to `c > 0`, then
`liminf (r * f) = c * liminf f` and `limsup (r * f) = c * limsup f`. -/
lemma liminf_limsup_mul_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    (f : α → EReal) (r : α → ℝ) {c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ x in l, 0 ≤ f x) (hr : Tendsto r l (nhds c)) :
    Filter.liminf (fun x => (r x : EReal) * f x) l = (c : EReal) * Filter.liminf f l ∧
    Filter.limsup (fun x => (r x : EReal) * f x) l = (c : EReal) * Filter.limsup f l := by
  have hlo_nn : 0 ≤ Filter.liminf f l := by
    calc
      (0 : EReal) = Filter.liminf (fun _ => (0 : EReal)) l := (Filter.liminf_const (0 : EReal)).symm
      _ ≤ Filter.liminf f l := Filter.liminf_le_liminf hf
  have hup_nn : 0 ≤ Filter.limsup f l := by
    calc
      (0 : EReal) = Filter.limsup (fun _ => (0 : EReal)) l := (Filter.limsup_const (0 : EReal)).symm
      _ ≤ Filter.limsup f l := Filter.limsup_le_limsup hf
  have hsand : ∀ δ : ℝ, 0 < δ → δ < c →
      ((c - δ : ℝ) : EReal) * Filter.liminf f l ≤ Filter.liminf (fun x => (r x : EReal) * f x) l ∧
      Filter.liminf (fun x => (r x : EReal) * f x) l ≤ ((c + δ : ℝ) : EReal) * Filter.liminf f l ∧
      ((c - δ : ℝ) : EReal) * Filter.limsup f l ≤ Filter.limsup (fun x => (r x : EReal) * f x) l ∧
      Filter.limsup (fun x => (r x : EReal) * f x) l ≤ ((c + δ : ℝ) : EReal) * Filter.limsup f l := by
    intro δ hδ0 hδc
    have hev : ∀ᶠ x in l,
        ((c - δ : ℝ) : EReal) * f x ≤ (r x : EReal) * f x ∧
        (r x : EReal) * f x ≤ ((c + δ : ℝ) : EReal) * f x := by
      have hr_ev := hr.eventually (Icc_mem_nhds (by linarith : c - δ < c) (by linarith : c < c + δ))
      filter_upwards [hf, hr_ev] with x hfx ⟨hr1, hr2⟩
      exact ⟨ereal_mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mpr hr1) hfx,
        ereal_mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mpr hr2) hfx⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← liminf_const_mul_ereal (by linarith : 0 < c - δ)]
      exact Filter.liminf_le_liminf (hev.mono fun _ h => h.1)
    · rw [← liminf_const_mul_ereal (by linarith : 0 < c + δ)]
      exact Filter.liminf_le_liminf (hev.mono fun _ h => h.2)
    · rw [← limsup_const_mul_ereal (by linarith : 0 < c - δ)]
      exact Filter.limsup_le_limsup (hev.mono fun _ h => h.1)
    · rw [← limsup_const_mul_ereal (by linarith : 0 < c + δ)]
      exact Filter.limsup_le_limsup (hev.mono fun _ h => h.2)
  have heq_of_sand : ∀ x y : EReal, 0 ≤ y →
      (∀ δ : ℝ, 0 < δ → δ < c → ((c - δ : ℝ) : EReal) * y ≤ x ∧ x ≤ ((c + δ : ℝ) : EReal) * y) →
      x = (c : EReal) * y := by
    intro x y hy h
    cases y with
    | bot => exact absurd hy (by decide)
    | top =>
      have h1 := (h (c / 2) (by linarith) (by linarith)).1
      rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr (by linarith : 0 < c - c / 2))] at h1
      rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)]
      exact top_unique h1
    | coe s =>
      have hs : 0 ≤ s := EReal.coe_nonneg.mp hy
      cases x with
      | bot =>
        have h1 := (h (c / 2) (by linarith) (by linarith)).1
        exact absurd h1 (by
          change ¬ (((c - c / 2) * s : ℝ) : EReal) ≤ ⊥
          exact not_le_of_gt (EReal.bot_lt_coe _))
      | top =>
        have h2 := (h (c / 2) (by linarith) (by linarith)).2
        exact absurd h2 (by
          change ¬ (⊤ : EReal) ≤ (((c + c / 2) * s : ℝ) : EReal)
          exact not_le_of_gt (EReal.coe_lt_top _))
      | coe t =>
        change (t : EReal) = ((c * s : ℝ) : EReal)
        congr 1
        refine le_antisymm ?_ ?_
        · refine le_of_forall_pos_le_add fun ε hε => ?_
          by_cases hs0 : s = 0
          · subst hs0
            have h2 := (h (c / 2) (by linarith) (by linarith)).2
            have ht0 : t ≤ 0 := by simpa using EReal.coe_le_coe_iff.mp h2
            linarith
          · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
            set δ := min (c / 2) (ε / s)
            have h2 := (h δ (lt_min (by linarith) (div_pos hε hsp))
              (lt_of_le_of_lt (min_le_left _ _) (by linarith))).2
            have ht_le : t ≤ (c + δ) * s := EReal.coe_le_coe_iff.mp h2
            have hδs : δ * s ≤ ε := by
              have hmul := mul_le_mul_of_nonneg_right (min_le_right (c / 2) (ε / s)) hsp.le
              rwa [div_mul_cancel₀ _ hsp.ne'] at hmul
            linarith
        · refine le_of_forall_pos_le_add fun ε hε => ?_
          by_cases hs0 : s = 0
          · subst hs0
            have h1 := (h (c / 2) (by linarith) (by linarith)).1
            have ht0 : 0 ≤ t := by simpa using EReal.coe_le_coe_iff.mp h1
            linarith
          · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
            set δ := min (c / 2) (ε / s)
            have h1 := (h δ (lt_min (by linarith) (div_pos hε hsp))
              (lt_of_le_of_lt (min_le_left _ _) (by linarith))).1
            have ht_ge : (c - δ) * s ≤ t := EReal.coe_le_coe_iff.mp h1
            have hδs : δ * s ≤ ε := by
              have hmul := mul_le_mul_of_nonneg_right (min_le_right (c / 2) (ε / s)) hsp.le
              rwa [div_mul_cancel₀ _ hsp.ne'] at hmul
            linarith
  exact ⟨heq_of_sand _ _ hlo_nn (fun δ h0 hc' => ⟨(hsand δ h0 hc').1, (hsand δ h0 hc').2.1⟩),
    heq_of_sand _ _ hup_nn (fun δ h0 hc' => ⟨(hsand δ h0 hc').2.2.1, (hsand δ h0 hc').2.2.2⟩)⟩

/-- Monotone sequence scale comparison (Corollary 1 core):
if `F : ℝ → EReal` is antitone and nonnegative on `(0, 1)`, and `u : ℕ → ℝ` is eventually positive,
eventually nonincreasing, tends to `0`, and satisfies `log (1 / u (n + 1)) / log (1 / u n) → 1`,
then `liminf_n F (u n) / log (1 / u n) = lowerDim F` and
`limsup_n F (u n) / log (1 / u n) = upperDim F`. -/
theorem monotone_seq_scale_comparison (F : ℝ → EReal)
    (hF_nn : ∀ t, 0 < t → t < 1 → 0 ≤ F t)
    (hF_anti : ∀ t₁ t₂, 0 < t₁ → t₁ ≤ t₂ → t₂ < 1 → F t₂ ≤ F t₁)
    (u : ℕ → ℝ) (hu_pos : ∀ᶠ n in atTop, 0 < u n)
    (hu_anti : ∀ᶠ n in atTop, u (n + 1) ≤ u n)
    (hu_zero : Tendsto u atTop (nhds 0))
    (hu_log_ratio : Tendsto (fun n => Real.log (1 / u (n + 1)) / Real.log (1 / u n)) atTop (nhds 1)) :
    Filter.liminf (fun n => F (u n) / (Real.log (1 / u n) : EReal)) atTop = lowerDim F ∧
    Filter.limsup (fun n => F (u n) / (Real.log (1 / u n) : EReal)) atTop = upperDim F := by
  have hu_gt : Tendsto u atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_zero hu_pos
  -- Half 1: `lowerDim F ≤ liminf_n` and `limsup_n ≤ upperDim F` immediately from `u → 0⁺`.
  have hlo_le : lowerDim F ≤ Filter.liminf (fun n => F (u n) / (Real.log (1 / u n) : EReal)) atTop :=
    liminf_le_liminf_comp_ereal hu_gt (fun t => F t / (Real.log (1 / t) : EReal))
  have hup_ge : Filter.limsup (fun n => F (u n) / (Real.log (1 / u n) : EReal)) atTop ≤ upperDim F :=
    limsup_comp_le_limsup_ereal hu_gt (fun t => F t / (Real.log (1 / t) : EReal))
  -- Half 2: sandwich every small `t > 0` between `u (n + 1) ≤ t ≤ u n`.
  -- Extract `N₀` such that for all `n ≥ N₀`: `0 < u n < 1/2` and `u (n + 1) ≤ u n`.
  have hev_N : ∀ᶠ n in atTop, 0 < u n ∧ u n < 1 / 2 ∧ u (n + 1) ≤ u n := by
    have hlt := hu_zero.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [hu_pos, hlt, hu_anti] with n h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rcases Filter.eventually_atTop.mp hev_N with ⟨N₀, hN₀⟩
  -- For any `t ∈ (0, u N₀)`, there exists `n ≥ N₀` with `u (n + 1) ≤ t ≤ u n`.
  have hex_bracket : ∀ t : ℝ, 0 < t → t < u N₀ → ∃ n : ℕ, N₀ ≤ n ∧ u (n + 1) ≤ t ∧ t ≤ u n := by
    intro t ht0 ht_lt
    have hex_le : ∃ k : ℕ, u (N₀ + k) ≤ t := by
      have hev := hu_zero.eventually (Iio_mem_nhds ht0)
      rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
      refine ⟨M, le_of_lt (hM (N₀ + M) (Nat.le_add_left M N₀))⟩
    classical
    let k := Nat.find hex_le
    have hk_spec : u (N₀ + k) ≤ t := Nat.find_spec hex_le
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, add_zero] at hk_spec
      linarith
    have hk_prev : t < u (N₀ + (k - 1)) := lt_of_not_ge (Nat.find_min hex_le (by omega))
    refine ⟨N₀ + (k - 1), Nat.le_add_right N₀ _, ?_, hk_prev.le⟩
    have heq : N₀ + (k - 1) + 1 = N₀ + k := by omega
    rw [heq]; exact hk_spec
  -- For any `M ≥ N₀`, if `t ∈ (0, u M)`, the bracket index satisfies `M ≤ n`.
  have hex_bracket_ge : ∀ M : ℕ, N₀ ≤ M → ∀ t : ℝ, 0 < t → t < u M →
      ∃ n : ℕ, M ≤ n ∧ u (n + 1) ≤ t ∧ t ≤ u n := by
    intro M hMN t ht0 ht_lt
    have hex_le : ∃ k : ℕ, u (M + k) ≤ t := by
      have hev := hu_zero.eventually (Iio_mem_nhds ht0)
      rcases Filter.eventually_atTop.mp hev with ⟨K, hK⟩
      refine ⟨K, le_of_lt (hK (M + K) (Nat.le_add_left K M))⟩
    classical
    let k := Nat.find hex_le
    have hk_spec : u (M + k) ≤ t := Nat.find_spec hex_le
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, add_zero] at hk_spec
      linarith
    have hk_prev : t < u (M + (k - 1)) := lt_of_not_ge (Nat.find_min hex_le (by omega))
    refine ⟨M + (k - 1), Nat.le_add_right M _, ?_, hk_prev.le⟩
    have heq : M + (k - 1) + 1 = M + k := by omega
    rw [heq]; exact hk_spec
  -- Show `liminf_n F(u n)/log(1/u n) ≤ lowerDim F` and `upperDim F ≤ limsup_n F(u n)/log(1/u n)`.
  have hlo_ge : Filter.liminf (fun n => F (u n) / (Real.log (1 / u n) : EReal)) atTop ≤ lowerDim F := by
    -- Show for every `a < liminf_n`, `a ≤ lowerDim F` by showing `∀ᶠ t in nhdsWithin 0 (Ioi 0), a ≤ F t / log(1/t)`.
    refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    cases a with
    | bot => exact bot_le
    | top => exact absurd ha (not_lt_of_ge le_top)
    | coe r =>
      by_cases hr0 : r ≤ 0
      · -- `lowerDim F ≥ 0 ≥ r`.
        have hnn : (0 : EReal) ≤ lowerDim F := by
          unfold lowerDim
          have hev : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), (0 : EReal) ≤ F t / (Real.log (1 / t) : EReal) := by
            filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ⟨ht0, ht1⟩
            have hlog : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨ht0, by linarith⟩)
            exact ereal_div_nonneg (hF_nn t ht0 (by linarith)) hlog
          calc
            (0 : EReal) = Filter.liminf (fun _ => (0 : EReal)) (nhdsWithin 0 (Set.Ioi 0)) := (Filter.liminf_const _).symm
            _ ≤ _ := Filter.liminf_le_liminf hev
        exact le_trans (EReal.coe_le_coe_iff.mpr hr0) hnn
      · push_neg at hr0
        -- Pick `r' > r` with `(r' : EReal) < liminf_n`, and `δ` with `r < r' / (1 + δ)`.
        obtain ⟨b, hab, hblim⟩ := exists_between ha
        cases b with
        | bot => exact absurd hab (not_lt_of_ge bot_le)
        | top => exact absurd hblim (not_lt_of_ge le_top)
        | coe r' =>
          have hrr' : r < r' := EReal.coe_lt_coe_iff.mp hab
          have hr'_pos : 0 < r' := lt_trans hr0 hrr'
          have hev1 : ∀ᶠ n in atTop, (r' : EReal) < F (u n) / (Real.log (1 / u n) : EReal) :=
            Filter.eventually_lt_of_lt_liminf hblim
          have hev2 : ∀ᶠ n in atTop, Real.log (1 / u (n + 1)) / Real.log (1 / u n) < r' / r :=
            hu_log_ratio.eventually (Iio_mem_nhds ((one_lt_div hr0).mpr hrr'))
          rcases Filter.eventually_atTop.mp (hev1.and hev2) with ⟨M₁, hM₁⟩
          set M := max N₀ M₁
          have hM_pos : 0 < u M := (hN₀ M (le_max_left _ _)).1
          have hev_t : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), (r : EReal) ≤ F t / (Real.log (1 / t) : EReal) := by
            filter_upwards [Ioo_mem_nhdsGT hM_pos] with t ⟨ht0, htM⟩
            rcases hex_bracket_ge M (le_max_left _ _) t ht0 htM with ⟨n, hnM, hn1, hn2⟩
            have hnN0 : N₀ ≤ n := le_trans (le_max_left _ _) hnM
            have hnM1 : M₁ ≤ n := le_trans (le_max_right _ _) hnM
            have hun_pos : 0 < u n := (hN₀ n hnN0).1
            have hun_half : u n < 1 / 2 := (hN₀ n hnN0).2.1
            have hun1_pos : 0 < u (n + 1) := (hN₀ (n + 1) (by omega)).1
            have hlog_n : 0 < Real.log (1 / u n) :=
              Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hun_pos, by linarith⟩)
            have hlog_t : 0 < Real.log (1 / t) :=
              Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨ht0, by linarith⟩)
            have hlog_le : Real.log (1 / t) ≤ Real.log (1 / u (n + 1)) :=
              Real.log_le_log (one_div_pos.mpr ht0) (one_div_le_one_div_of_le hun1_pos hn1)
            have hF_le : F (u n) ≤ F t := hF_anti t (u n) ht0 hn2 (by linarith)
            have hF_nn_n : 0 ≤ F (u n) := hF_nn (u n) hun_pos (by linarith)
            have hratio_lt : Real.log (1 / t) / Real.log (1 / u n) ≤ r' / r :=
              le_trans (div_le_div_of_nonneg_right hlog_le hlog_n.le) (le_of_lt (hM₁ n hnM1).2)
            have hinv_ge : r / r' ≤ Real.log (1 / u n) / Real.log (1 / t) := by
              rw [div_le_div_iff₀ hr'_pos hlog_t]
              have hmul := (div_le_div_iff₀ hlog_n hr0).mp hratio_lt
              linarith
            calc
              (r : EReal) = ((r / r' : ℝ) : EReal) * (r' : EReal) := by
                change (r : EReal) = (((r / r') * r' : ℝ) : EReal)
                congr 1; field_simp [hr'_pos.ne']
              _ ≤ ((Real.log (1 / u n) / Real.log (1 / t) : ℝ) : EReal) *
                    (F (u n) / (Real.log (1 / u n) : EReal)) :=
                ereal_mul_le_mul (EReal.coe_le_coe_iff.mpr hinv_ge) (le_of_lt (hM₁ n hnM1).1)
                  (EReal.coe_nonneg.mpr hr'_pos.le) (EReal.coe_nonneg.mpr (by positivity))
              _ = F (u n) / (Real.log (1 / t) : EReal) :=
                (ereal_div_rescale hF_nn_n hlog_n hlog_t).symm
              _ ≤ F t / (Real.log (1 / t) : EReal) :=
                ereal_div_le_div_right hF_le hlog_t
          exact Filter.le_liminf_of_le (by isBoundedDefault) hev_t
  have hup_le : upperDim F ≤ Filter.limsup (fun n => F (u n) / (Real.log (1 / u n) : EReal)) atTop := by
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
    cases a with
    | top => exact le_top
    | bot => exact absurd ha (not_lt_of_ge bot_le)
    | coe r =>
      have hr_pos : 0 < r := by
        have hnn : (0 : EReal) ≤ Filter.limsup (fun n => F (u n) / (Real.log (1 / u n) : EReal)) atTop := by
          have hev : ∀ᶠ n in atTop, (0 : EReal) ≤ F (u n) / (Real.log (1 / u n) : EReal) := by
            filter_upwards [hev_N] with n ⟨h1, h2, _⟩
            have hlog : 0 < Real.log (1 / u n) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨h1, by linarith⟩)
            exact ereal_div_nonneg (hF_nn (u n) h1 (by linarith)) hlog
          calc
            (0 : EReal) = Filter.limsup (fun _ => (0 : EReal)) atTop := (Filter.limsup_const _).symm
            _ ≤ _ := Filter.limsup_le_limsup hev
        exact EReal.coe_pos.mp (lt_of_le_of_lt hnn ha)
      obtain ⟨b, hlimb, hba⟩ := exists_between ha
      cases b with
      | top => exact absurd hba (not_lt_of_ge le_top)
      | bot => exact absurd hlimb (not_lt_of_ge bot_le)
      | coe r' =>
        have hr'r : r' < r := EReal.coe_lt_coe_iff.mp hba
        set r'' := max r' (r / 2)
        have hr''_pos : 0 < r'' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have hr''_lt : r'' < r := max_lt hr'r (by linarith)
        have hev1 : ∀ᶠ n in atTop, F (u n) / (Real.log (1 / u n) : EReal) < (r'' : EReal) :=
          Filter.eventually_lt_of_limsup_lt (lt_of_lt_of_le hlimb (EReal.coe_le_coe_iff.mpr (le_max_left _ _)))
        have hev2 : ∀ᶠ n in atTop, Real.log (1 / u (n + 1)) / Real.log (1 / u n) < r / r'' :=
          hu_log_ratio.eventually (Iio_mem_nhds ((one_lt_div hr''_pos).mpr hr''_lt))
        rcases Filter.eventually_atTop.mp (hev1.and hev2) with ⟨M₁, hM₁⟩
        set M := max N₀ M₁
        have hM_pos : 0 < u M := (hN₀ M (le_max_left _ _)).1
        have hev_t : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), F t / (Real.log (1 / t) : EReal) ≤ (r : EReal) := by
          filter_upwards [Ioo_mem_nhdsGT hM_pos] with t ⟨ht0, htM⟩
          rcases hex_bracket_ge M (le_max_left _ _) t ht0 htM with ⟨n, hnM, hn1, hn2⟩
          have hnN0 : N₀ ≤ n := le_trans (le_max_left _ _) hnM
          have hnM1 : M₁ ≤ n := le_trans (le_max_right _ _) hnM
          have hun_pos : 0 < u n := (hN₀ n hnN0).1
          have hun_half : u n < 1 / 2 := (hN₀ n hnN0).2.1
          have hun1_pos : 0 < u (n + 1) := (hN₀ (n + 1) (by omega)).1
          have hun1_half : u (n + 1) < 1 / 2 := (hN₀ (n + 1) (by omega)).2.1
          have hlog_n : 0 < Real.log (1 / u n) :=
            Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hun_pos, by linarith⟩)
          have hlog_n1 : 0 < Real.log (1 / u (n + 1)) :=
            Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hun1_pos, by linarith⟩)
          have hlog_t : 0 < Real.log (1 / t) :=
            Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨ht0, by linarith⟩)
          have hlog_ge : Real.log (1 / u n) ≤ Real.log (1 / t) :=
            Real.log_le_log (one_div_pos.mpr hun_pos) (one_div_le_one_div_of_le ht0 hn2)
          have hF_le : F t ≤ F (u (n + 1)) := hF_anti (u (n + 1)) t hun1_pos hn1 (by linarith)
          have hF_nn_n1 : 0 ≤ F (u (n + 1)) := hF_nn (u (n + 1)) hun1_pos (by linarith)
          have hratio_le : Real.log (1 / u (n + 1)) / Real.log (1 / t) ≤ r / r'' :=
            le_trans (div_le_div_of_nonneg_left hlog_n1.le hlog_n hlog_ge) (le_of_lt (hM₁ n hnM1).2)
          calc
            F t / (Real.log (1 / t) : EReal)
              ≤ F (u (n + 1)) / (Real.log (1 / t) : EReal) :=
                ereal_div_le_div_right hF_le hlog_t
            _ = ((Real.log (1 / u (n + 1)) / Real.log (1 / t) : ℝ) : EReal) *
                  (F (u (n + 1)) / (Real.log (1 / u (n + 1)) : EReal)) :=
                ereal_div_rescale hF_nn_n1 hlog_n1 hlog_t
            _ ≤ ((r / r'' : ℝ) : EReal) * (r'' : EReal) :=
                ereal_mul_le_mul (EReal.coe_le_coe_iff.mpr hratio_le)
                  (le_of_lt (hM₁ (n + 1) (by omega)).1)
                  (ereal_div_nonneg hF_nn_n1 hlog_n1)
                  (EReal.coe_nonneg.mpr (by positivity))
            _ = (r : EReal) := by
                change (((r / r'') * r'' : ℝ) : EReal) = (r : EReal)
                congr 1; field_simp [hr''_pos.ne']
        exact Filter.limsup_le_of_le (by isBoundedDefault) hev_t
  exact ⟨le_antisymm hlo_ge hlo_le, le_antisymm hup_ge hup_le⟩

end ScaleComparison

end InfoTheory.PaperProofs.IdentificationEntropy
