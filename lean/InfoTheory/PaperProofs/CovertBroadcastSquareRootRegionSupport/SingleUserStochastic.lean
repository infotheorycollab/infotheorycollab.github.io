import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.ProfileAchievability
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.HybridConverse

/-!
# Theorem 3: Single-User Stochastic Capacity-Key Tradeoff and Separation

Formalizes all parts of Theorem 3:
1. `theorem3_converse`: `Lstoch(k) ≤ Lsl(k)` for all `k ≥ 0` (via Theorem 1).
2. `theorem3_exact`: `Lstoch(k) = Lsl(k)` in cases 2(a) (`k > 0`), 2(b) (`k = 0` with `∃ p*, D_Y(p*) > D_Z(p*)`),
   and 2(c) (`k = 0` with `∀ p ≠ δ_0, D_Y(p) < D_Z(p)`).
3. `theorem3_det_binary_bound`: Binary-input deterministic upper bound (eq. (20)).
4. `theorem3_stoch_keyless_separation`: Keyless separation `Lstoch(0) > 0 = Ldet(0)` when `χ^2_Y > χ^2_Z` (Part 3a).
5. `theorem3_stoch_degraded_slope`: Degraded wiretap small-key slope (eq. (21), Part 3b).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge Filter Topology

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

/-! ## Helpers: Profile Scaling, Perturbation, and Second-Order Binary KL -/

section SingleUserHelpers

variable {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z]

/-- Absolute continuity of `outDist W p` with respect to `dmcRow W x0` whenever every row is `≪ dmcRow W x0`. -/
lemma outDist_absCont (W : DMC X Y) (x0 : X) (hac : ∀ x, AbsCont (dmcRow W x) (dmcRow W x0))
    (p : ProbDist X) : AbsCont (outDist W p) (dmcRow W x0) := fun y hy => by
  simp only [outDist_pmf]
  exact Finset.sum_eq_zero fun x _ => by rw [show W.trans x y = 0 from hac x y hy, mul_zero]

lemma bVec_scaleProfile {x0 : X} (γ : ℝ) (hγ : 0 ≤ γ) (π : Profile X x0) (x : ActiveX x0) :
    bVec (scaleProfile γ hγ π) x = γ * bVec π x :=
  congrFun (bVec_scale γ hγ π) x

lemma BFunc_scaleProfile {x0 : X} (W : DMC X Y) (γ : ℝ) (hγ : 0 ≤ γ) (π : Profile X x0) :
    BFunc W x0 (scaleProfile γ hγ π) = γ * BFunc W x0 π :=
  BFunc_scale W x0 γ hγ π

/-- Convexity of `GForm W x0`: `G((1 - η) b_1 + η b_2) ≤ (1 - η) G(b_1) + η G(b_2)`. -/
lemma GForm_convex {x0 : X} (W : DMC X Z) (b1 b2 : ActiveX x0 → ℝ)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    GForm W x0 (fun x => (1 - η) * b1 x + η * b2 x) ≤
      (1 - η) * GForm W x0 b1 + η * GForm W x0 b2 := by
  unfold GForm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : W.trans x0 z ≤ 0
  · simp [hz]
  · push Not at hz
    simp only [not_le.mpr hz, ↓reduceIte]
    set s1 := ∑ x : ActiveX x0, b1 x * (W.trans x.1 z - W.trans x0 z)
    set s2 := ∑ x : ActiveX x0, b2 x * (W.trans x.1 z - W.trans x0 z)
    have hlin : (∑ x : ActiveX x0, ((1 - η) * b1 x + η * b2 x) * (W.trans x.1 z - W.trans x0 z)) =
        (1 - η) * s1 + η * s2 := by
      dsimp only [s1, s2]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hlin]
    have hsq : ((1 - η) * s1 + η * s2) ^ 2 ≤ (1 - η) * s1 ^ 2 + η * s2 ^ 2 := by
      have hdiff : (1 - η) * s1 ^ 2 + η * s2 ^ 2 - ((1 - η) * s1 + η * s2) ^ 2 =
          η * (1 - η) * (s1 - s2) ^ 2 := by ring
      have hnn : 0 ≤ η * (1 - η) * (s1 - s2) ^ 2 :=
        mul_nonneg (mul_nonneg hη0 (by linarith)) (sq_nonneg _)
      linarith
    have hdiv := div_le_div_of_nonneg_right hsq hz.le
    linarith [add_div ((1 - η) * s1 ^ 2) (η * s2 ^ 2) (W.trans x0 z),
              mul_div_assoc (1 - η) (s1 ^ 2) (W.trans x0 z),
              mul_div_assoc η (s2 ^ 2) (W.trans x0 z)]

/-- Drop zero-weight entries and perturb any `t = 0` entry to `ε_t ∈ (0, 1]`. -/
noncomputable def perturbProfile {x0 : X} (εt : ℝ) (hε0 : 0 < εt) (hε1 : εt ≤ 1) (π : Profile X x0) :
    Profile X x0 :=
  (π.filter fun e => decide (0 < e.w)).map fun e =>
    if e.t = 0 then { w := e.w, w_nonneg := e.w_nonneg, t := εt, t_nonneg := hε0.le, t_le_one := hε1, r := e.r } else e

lemma perturbProfile_strict {x0 : X} (εt : ℝ) (hε0 : 0 < εt) (hε1 : εt ≤ 1) (π : Profile X x0) :
    StrictProfile (perturbProfile εt hε0 hε1 π) := by
  intro e' he'
  unfold perturbProfile at he'
  rw [List.mem_map] at he'
  obtain ⟨e, he_filt, rfl⟩ := he'
  rw [List.mem_filter] at he_filt
  have hw : 0 < e.w := of_decide_eq_true he_filt.2
  split_ifs with ht
  · exact ⟨hw, hε0⟩
  · exact ⟨hw, lt_of_le_of_ne e.t_nonneg (Ne.symm ht)⟩

lemma bVec_perturbProfile {x0 : X} (εt : ℝ) (hε0 : 0 < εt) (hε1 : εt ≤ 1) (π : Profile X x0)
    (x : ActiveX x0) :
    bVec (perturbProfile εt hε0 hε1 π) x = bVec π x := by
  induction π with
  | nil => simp [bVec, perturbProfile]
  | cons e es ih =>
    unfold bVec perturbProfile at ih ⊢
    rw [List.filter_cons]
    by_cases hw : 0 < e.w
    · simp only [decide_eq_true hw, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [ih]; split_ifs <;> rfl
    · simp only [decide_eq_false hw, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      have hw0 : e.w = 0 := le_antisymm (not_lt.mp hw) e.w_nonneg
      rw [ih, hw0, zero_mul, zero_add]

/-- Bound on `|BFunc W x0 (perturbProfile εt π) - BFunc W x0 π|` as `εt → 0^+`:
    every `t = 0` entry changes by at most `e.w * εt * C_W`, and `t > 0` entries are unchanged! -/
lemma BFunc_perturbProfile_close {x0 : X} (W : DMC X Y)
    (hac : ∀ x, AbsCont (dmcRow W x) (dmcRow W x0)) (π : Profile X x0) :
    ∃ C ≥ 0, ∀ (εt : ℝ) (hε0 : 0 < εt) (hε1 : εt ≤ 1),
      0 ≤ BFunc W x0 (perturbProfile εt hε0 hε1 π) - BFunc W x0 π ∧
      BFunc W x0 (perturbProfile εt hε0 hε1 π) - BFunc W x0 π ≤ εt * C := by
  -- Upper bound `χ^2(W_r ‖ W_0)` uniformly over `r : ProbDist (ActiveX x0)` by `max_{x} χ^2(W_x ‖ W_0) ≤ ∑_x χ^2(W_x ‖ W_0)`
  let χsum : ℝ := ∑ x : ActiveX x0, chi2 (dmcRow W x.1) (dmcRow W x0)
  have hχ_nn : 0 ≤ χsum := Finset.sum_nonneg fun x _ => by
    unfold chi2
    refine Finset.sum_nonneg fun y _ => ?_
    split_ifs with hy
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (lt_of_not_ge hy).le
  let Wsum : ℝ := (π.map fun e => e.w).sum
  have hWsum_nn : 0 ≤ Wsum := by
    dsimp only [Wsum]
    induction π with
    | nil => simp
    | cons e es ih => simp only [List.map_cons, List.sum_cons]; linarith [e.w_nonneg, ih]
  -- Helper: for any `r : ProbDist (ActiveX x0)`, `divFunc W x0 ((1 - t) δ_0 + t r) ≤ t^2 * χsum`
  have hdiv_le : ∀ (e : ProfileEntry X x0) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1),
      divRatio W x0 t ht0.le ht1 e.r ≤ t * χsum := by
    intro e t ht0 ht1
    unfold divRatio
    rw [if_neg ht0.ne', div_le_iff₀ ht0]
    let p_r : ProbDist X :=
      { pmf := fun x => if h : x = x0 then 0 else e.r.pmf ⟨x, h⟩
        nonneg := fun x => by split_ifs <;> [exact le_rfl; exact e.r.nonneg _]
        sum_one := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)]
          simp only [↓reduceDIte, zero_add]
          rw [← e.r.sum_one]
          symm
          refine Finset.sum_bij (fun (x : ActiveX x0) _ => x.1)
            (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
            (fun x1 _ x2 _ h => Subtype.ext h)
            (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
            (fun x _ => by simp [x.2]) }
    have hmix_eq : outDist W (activeMix x0 t ht0.le ht1 e.r) =
        mixDist t ht0.le ht1 (dmcRow W x0) (outDist W p_r) := by
      apply probDist_ext; intro y
      simp only [outDist_pmf, activeMix, mixDist, pointMass, embedActive, dmcRow, p_r]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)]
      simp only [↓reduceIte, ↓reduceDIte, mul_one, mul_zero, add_zero, zero_mul, zero_add]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : x ≠ x0 := (Finset.mem_erase.mp hx).1
      simp only [if_neg hne, dif_neg hne, mul_zero, zero_add]; ring
    have hkl := klNats_mix_le_sq_mul_chi2 (outDist W p_r) (dmcRow W x0)
      (outDist_absCont W x0 hac p_r) t ht0.le ht1
    rw [divFunc, hmix_eq]
    refine hkl.trans ?_
    have hchi_le : chi2 (outDist W p_r) (dmcRow W x0) ≤ χsum := by
      -- Convexity of `(∑ r_x (W_x - W_0))^2 / W_0 ≤ ∑ r_x (W_x - W_0)^2 / W_0 ≤ ∑_x χ^2(W_x ‖ W_0)`
      simp only [χsum, chi2]
      have hswap : (∑ x : ActiveX x0, ∑ y : Y,
          if (dmcRow W x0).pmf y ≤ 0 then 0
          else ((dmcRow W x.1).pmf y - (dmcRow W x0).pmf y) ^ 2 / (dmcRow W x0).pmf y) =
          ∑ y : Y, ∑ x : ActiveX x0,
            if (dmcRow W x0).pmf y ≤ 0 then 0
            else ((dmcRow W x.1).pmf y - (dmcRow W x0).pmf y) ^ 2 / (dmcRow W x0).pmf y := Finset.sum_comm
      rw [hswap]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : (dmcRow W x0).pmf y ≤ 0
      · simp [hy]
      · push Not at hy
        simp only [not_le.mpr hy, ↓reduceIte]
        have hdiff : (outDist W p_r).pmf y - (dmcRow W x0).pmf y =
            ∑ x : ActiveX x0, e.r.pmf x * ((dmcRow W x.1).pmf y - (dmcRow W x0).pmf y) := by
          simp only [outDist_pmf, dmcRow, p_r]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)]
          simp only [↓reduceDIte, zero_mul, zero_add]
          have herase : (∑ x ∈ Finset.univ.erase x0,
              (if h : x = x0 then 0 else e.r.pmf ⟨x, h⟩) * W.trans x y) =
              ∑ x : ActiveX x0, e.r.pmf x * W.trans x.1 y := by
            symm
            refine Finset.sum_bij (fun (x : ActiveX x0) _ => x.1)
              (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
              (fun x1 _ x2 _ h => Subtype.ext h)
              (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
              (fun x _ => by simp [x.2])
          rw [herase]
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, e.r.sum_one, one_mul]
        rw [hdiff]
        -- Cauchy-Schwarz: `(∑ r_x a_x)^2 ≤ (∑ r_x) * (∑ r_x a_x^2) = ∑ r_x a_x^2 ≤ ∑ a_x^2`
        have hcs : (∑ x : ActiveX x0, e.r.pmf x * ((dmcRow W x.1).pmf y - (dmcRow W x0).pmf y)) ^ 2 ≤
            ∑ x : ActiveX x0, ((dmcRow W x.1).pmf y - (dmcRow W x0).pmf y) ^ 2 := by
          have h1 : (∑ x : ActiveX x0, (Real.sqrt (e.r.pmf x)) *
              (Real.sqrt (e.r.pmf x) * ((dmcRow W x.1).pmf y - (dmcRow W x0).pmf y))) ^ 2 ≤
              (∑ x : ActiveX x0, (Real.sqrt (e.r.pmf x)) ^ 2) *
              (∑ x : ActiveX x0, (Real.sqrt (e.r.pmf x) * ((dmcRow W x.1).pmf y - (dmcRow W x0).pmf y)) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          have hlhs : ∀ x : ActiveX x0, Real.sqrt (e.r.pmf x) *
              (Real.sqrt (e.r.pmf x) * ((dmcRow W x.1).pmf y - (dmcRow W x0).pmf y)) =
              e.r.pmf x * ((dmcRow W x.1).pmf y - (dmcRow W x0).pmf y) := fun x => by
            rw [← mul_assoc, Real.mul_self_sqrt (e.r.nonneg x)]
          have hsq1 : (∑ x : ActiveX x0, (Real.sqrt (e.r.pmf x)) ^ 2) = 1 := by
            simp_rw [Real.sq_sqrt (e.r.nonneg _), e.r.sum_one]
          have hsq2 : (∑ x : ActiveX x0, (Real.sqrt (e.r.pmf x) * ((dmcRow W x.1).pmf y - (dmcRow W x0).pmf y)) ^ 2) ≤
              ∑ x : ActiveX x0, ((dmcRow W x.1).pmf y - (dmcRow W x0).pmf y) ^ 2 := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [mul_pow, Real.sq_sqrt (e.r.nonneg x)]
            have hle1 : e.r.pmf x ≤ 1 := by
              rw [← e.r.sum_one]
              exact Finset.single_le_sum (fun a _ => e.r.nonneg a) (Finset.mem_univ x)
            nlinarith [sq_nonneg ((dmcRow W x.1).pmf y - (dmcRow W x0).pmf y)]
          simp_rw [hlhs] at h1
          rw [hsq1, one_mul] at h1
          exact h1.trans hsq2
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right hcs hy.le
    nlinarith [sq_nonneg t]
  refine ⟨Wsum * χsum, mul_nonneg hWsum_nn hχ_nn, fun εt hε0 hε1 => ?_⟩
  -- Induction on `π`
  have hind : ∀ (l : Profile X x0),
      0 ≤ BFunc W x0 (perturbProfile εt hε0 hε1 l) - BFunc W x0 l ∧
      BFunc W x0 (perturbProfile εt hε0 hε1 l) - BFunc W x0 l ≤ εt * ((l.map fun e => e.w).sum * χsum) := by
    intro l
    induction l with
    | nil => simp [BFunc, perturbProfile]
    | cons e es ih =>
      unfold BFunc perturbProfile at ih ⊢
      rw [List.filter_cons]
      by_cases hw : 0 < e.w
      · simp only [decide_eq_true hw, ↓reduceIte, List.map_cons, List.sum_cons]
        by_cases ht : e.t = 0
        · simp only [if_pos ht]
          have h0 : divRatio W x0 e.t e.t_nonneg e.t_le_one e.r = 0 := by unfold divRatio; simp [ht]
          have hnn : 0 ≤ divRatio W x0 εt hε0.le hε1 e.r := by
            unfold divRatio; rw [if_neg hε0.ne']; exact div_nonneg (klNats_nonneg _ _ (outDist_absCont W x0 hac _)) hε0.le
          have hle := hdiv_le e εt hε0 hε1
          rw [h0, mul_zero]
          constructor <;> nlinarith [ih.1, ih.2, hw]
        · simp only [if_neg ht]
          have h3 : 0 ≤ εt * e.w * χsum := mul_nonneg (mul_nonneg hε0.le e.w_nonneg) hχ_nn
          constructor <;> linarith [ih.1, ih.2, h3]
      · simp only [decide_eq_false hw, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
        have hw0 : e.w = 0 := le_antisymm (not_lt.mp hw) e.w_nonneg
        rw [hw0, zero_mul, zero_add, zero_add]
        exact ih
  exact hind π

/-- Lower bound matching `one_add_mul_log_sub_le`:
    for `|u| ≤ 1/2`, `u^2 / 2 - |u|^3 ≤ (1 + u) * Real.log (1 + u) - u`. -/
lemma one_add_mul_log_sub_ge {u : ℝ} (hu : |u| ≤ 1 / 2) :
    u ^ 2 / 2 - |u| ^ 3 ≤ (1 + u) * Real.log (1 + u) - u := by
  by_cases h0 : 0 ≤ u
  · -- For `u ≥ 0`: `log (1 + u) ≥ u - u^2 / 2`
    let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt g (t ^ 2 / (1 + t)) t := by
      intro t ht
      have hpos : (0 : ℝ) < 1 + t := by linarith [ht.1]
      have hlin : HasDerivAt (fun s => 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
      have hlog : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using hlin.log hpos.ne'
      have hp : HasDerivAt (fun s => s - s ^ 2 / 2) (1 - t) t := by
        have hq : HasDerivAt (fun s => s ^ 2 / 2) t t := by simpa using (hasDerivAt_pow 2 t).div_const 2
        exact (hasDerivAt_id t).sub hq
      convert hlog.sub hp using 1
      field_simp [hpos.ne']; ring
    have hmono : MonotoneOn g (Set.Icc 0 u) := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [(hg_deriv t ht').deriv]
        have hpos : (0 : ℝ) < 1 + t := by linarith [ht'.1]
        positivity)
    have hgu := hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at hgu
    dsimp only [g] at hgu
    rw [abs_of_nonneg h0]
    have hmul : (1 + u) * (u - u ^ 2 / 2) ≤ (1 + u) * Real.log (1 + u) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith [pow_nonneg h0 3]
  · -- For `-1/2 ≤ u < 0`, let `x = -u ∈ (0, 1/2]`: `(1 - x) log(1 - x) + x ≥ x^2 / 2`!
    push Not at h0
    set x := -u
    have hx0 : 0 < x := by linarith
    have hx1 : x ≤ 1 / 2 := by rw [abs_of_neg h0] at hu; linarith
    let h : ℝ → ℝ := fun t => (1 - t) * Real.log (1 - t) + t - t ^ 2 / 2
    have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt h (-Real.log (1 - t) - t) t := by
      intro t ht
      have hpos : (0 : ℝ) < 1 - t := by linarith [ht.2, hx1]
      have hlin : HasDerivAt (fun s => 1 - s) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
        · funext s; rfl
        · ring
      have hlog : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa using hlin.log hpos.ne'
      have hmul : HasDerivAt (fun s => (1 - s) * Real.log (1 - s)) (-Real.log (1 - t) - 1) t := by
        convert hlin.mul hlog using 1
        field_simp [hpos.ne']; ring
      have hq : HasDerivAt (fun s => s ^ 2 / 2) t t := by simpa using (hasDerivAt_pow 2 t).div_const 2
      have hcomb := (hmul.add (hasDerivAt_id t)).sub hq
      convert hcomb using 1
      · funext s; simp [h]
      · ring
    have hmono : MonotoneOn h (Set.Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hh_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [(hh_deriv t ht').deriv]
        have hpos : (0 : ℝ) < 1 - t := by linarith [ht'.2, hx1]
        linarith [Real.log_le_sub_one_of_pos hpos])
    have hhx := hmono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0.le
    have hh0 : h 0 = 0 := by simp [h]
    rw [hh0] at hhx
    dsimp only [h] at hhx
    have habs : 0 ≤ |u| ^ 3 := by positivity
    have hu_eq : 1 + u = 1 - x := by linarith
    have hsq : u ^ 2 = x ^ 2 := by dsimp [x]; ring
    rw [hu_eq, hsq]; linarith

/-- Second-order Taylor expansion of `divFunc W false (bernBool t)` for binary-input DMC `W`:
    `|divFunc W false (bernBool t) - (t^2 / 2) * chi2 (dmcRow W true) (dmcRow W false)| ≤ t^3 * C`. -/
lemma binary_divFunc_taylor {Y : Type*} [Fintype Y] (W : DMC Bool Y)
    (hac : ∀ x, AbsCont (dmcRow W x) (dmcRow W false)) :
    ∃ C > 0, ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1), t * C ≤ 1 / 2 →
      let p : ProbDist Bool :=
        { pmf := fun b => if b then t else 1 - t
          nonneg := fun b => by cases b <;> simp <;> linarith
          sum_one := by simp [Fintype.sum_bool] }
      |divFunc W false p - t ^ 2 / 2 * chi2 (dmcRow W true) (dmcRow W false)| ≤ t ^ 3 * C := by
  let g : Y → ℝ := fun y => if W.trans false y ≤ 0 then 0 else (W.trans true y - W.trans false y) / W.trans false y
  let M : ℝ := 1 + ∑ y : Y, |g y| + ∑ y : Y, W.trans false y * |g y| ^ 3
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ ∑ y : Y, |g y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ y : Y, W.trans false y * |g y| ^ 3 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (W.nonneg _ _) (by positivity)
    dsimp only [M]; linarith
  have hsum_qg : (∑ y : Y, W.trans false y * g y) = 0 := by
    have h1 : (∑ y : Y, W.trans false y * g y) = ∑ y : Y, (W.trans true y - W.trans false y) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : W.trans false y ≤ 0
      · have hy0 : W.trans false y = 0 := le_antisymm hy (W.nonneg _ _)
        have hty : W.trans true y = 0 := hac true y hy0
        simp [g, hy, hy0, hty]
      · push Not at hy
        simp only [g, if_neg (not_le.mpr hy)]
        field_simp [hy.ne']
    rw [h1, Finset.sum_sub_distrib, W.sum_one, W.sum_one, sub_self]
  have hsum_qg2 : (∑ y : Y, W.trans false y * (g y) ^ 2) = chi2 (dmcRow W true) (dmcRow W false) := by
    unfold chi2
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : W.trans false y ≤ 0
    · simp [g, dmcRow, hy]
    · push Not at hy
      simp only [g, dmcRow, not_le.mpr hy, ↓reduceIte]
      field_simp [hy.ne']
  refine ⟨M, hM_pos, fun t ht0 ht1 htM => ?_⟩
  intro p
  rw [divFunc, klNats_eq_sum]
  have hterm : ∀ y : Y,
      |((if (outDist W p).pmf y ≤ 0 then 0
         else (outDist W p).pmf y * Real.log ((outDist W p).pmf y / (dmcRow W false).pmf y)) -
        W.trans false y * (t * g y + (t * g y) ^ 2 / 2))| ≤
      W.trans false y * |t * g y| ^ 3 := by
    intro y
    have hpmf : (outDist W p).pmf y = (1 - t) * W.trans false y + t * W.trans true y := by
      simp only [outDist_pmf, Fintype.sum_bool, p]; simp; ring
    by_cases hy : W.trans false y ≤ 0
    · have hy0 : W.trans false y = 0 := le_antisymm hy (W.nonneg _ _)
      have hty : W.trans true y = 0 := hac true y hy0
      have hp0 : (outDist W p).pmf y = 0 := by rw [hpmf, hy0, hty]; ring
      simp [hp0, hy0, dmcRow]
    · push Not at hy
      have hpy_eq : (outDist W p).pmf y = W.trans false y * (1 + t * g y) := by
        rw [hpmf]; simp only [g, if_neg (not_le.mpr hy)]; field_simp [hy.ne']; ring
      have hgy_le : |g y| ≤ M := by
        have h1 : |g y| ≤ ∑ y' : Y, |g y'| :=
          Finset.single_le_sum (fun y' _ => abs_nonneg (g y')) (Finset.mem_univ y)
        have h2 : 0 ≤ ∑ y' : Y, W.trans false y' * |g y'| ^ 3 :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (W.nonneg _ _) (by positivity)
        dsimp only [M]; linarith
      have hu_le : |t * g y| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg ht0]
        calc t * |g y| ≤ t * M := mul_le_mul_of_nonneg_left hgy_le ht0
          _ ≤ 1 / 2 := htM
      have h1u_pos : 0 < 1 + t * g y := by have := (abs_le.mp hu_le).1; linarith
      have hpy_pos : 0 < (outDist W p).pmf y := by rw [hpy_eq]; exact mul_pos hy h1u_pos
      rw [if_neg (not_le.mpr hpy_pos), hpy_eq, dmcRow]
      have hdiv : W.trans false y * (1 + t * g y) / W.trans false y = 1 + t * g y := by
        field_simp [hy.ne']
      rw [hdiv]
      have hfac : W.trans false y * (1 + t * g y) * Real.log (1 + t * g y) -
          W.trans false y * (t * g y + (t * g y) ^ 2 / 2) =
          W.trans false y * (((1 + t * g y) * Real.log (1 + t * g y) - t * g y) - (t * g y) ^ 2 / 2) := by ring
      rw [hfac, abs_mul, abs_of_nonneg hy.le]
      apply mul_le_mul_of_nonneg_left _ hy.le
      rw [abs_le]
      exact ⟨by linarith [one_add_mul_log_sub_ge hu_le], by linarith [one_add_mul_log_sub_le hu_le]⟩
  have hsum_eq : t ^ 2 / 2 * chi2 (dmcRow W true) (dmcRow W false) =
      ∑ y : Y, W.trans false y * (t * g y + (t * g y) ^ 2 / 2) := by
    have h1 : (∑ y : Y, W.trans false y * (t * g y + (t * g y) ^ 2 / 2)) =
        t * (∑ y : Y, W.trans false y * g y) + (t ^ 2 / 2) * (∑ y : Y, W.trans false y * (g y) ^ 2) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [h1, hsum_qg, hsum_qg2, mul_zero, zero_add]
  rw [hsum_eq, ← Finset.sum_sub_distrib]
  calc |∑ y : Y, _|
      ≤ ∑ y : Y, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : Y, W.trans false y * |t * g y| ^ 3 := Finset.sum_le_sum fun y _ => hterm y
    _ = t ^ 3 * ∑ y : Y, W.trans false y * |g y| ^ 3 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg ht0]; ring
    _ ≤ t ^ 3 * M := by
        have hle : ∑ y : Y, W.trans false y * |g y| ^ 3 ≤ M := by
          have h1 : 0 ≤ ∑ y : Y, |g y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          dsimp only [M]; linarith
        nlinarith [pow_nonneg ht0 3]

end SingleUserHelpers

/-! ## Theorem 3: Main Statements -/

section Theorem3

variable {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z]

/-- Helper: the feasible set defining `Lsl WY WZ x0 k` is bounded above. -/
lemma Lsl_bddAbove (WY : DMC X Y) (WZ : DMC X Z) (x0 : X)
    (hstand : SingleUserStanding WY WZ x0) (k : ℝ) :
    BddAbove { v : ℝ | ∃ π' : Profile X x0,
      GForm WZ x0 (bVec π') ≤ 2 ∧ BFunc WZ x0 π' ≤ BFunc WY x0 π' + k ∧ v = BFunc WY x0 π' } := by
  obtain ⟨c, hc_pos, hc⟩ := lemma2_GForm_coercive WZ x0 hstand.active_nonempty hstand.warden_absCont hstand.warden_nonRedundant
  let dmax : ℝ := ∑ x : ActiveX x0, klNats (dmcRow WY x.1) (dmcRow WY x0)
  have hdmax_nn : 0 ≤ dmax := Finset.sum_nonneg fun x _ => klNats_nonneg _ _ (hstand.user_absCont x.1)
  refine ⟨Real.sqrt (2 / c) * dmax, ?_⟩
  rintro v ⟨π', hG', _, rfl⟩
  have hb_nn : 0 ≤ ∑ x : ActiveX x0, bVec π' x := Finset.sum_nonneg fun x _ => bVec_nonneg π' x
  have hsq : (∑ x : ActiveX x0, bVec π' x) ^ 2 ≤ 2 / c := by
    have h1 := hc (bVec π') (bVec_nonneg π')
    rw [le_div_iff₀ hc_pos]; linarith
  have hb_le : (∑ x : ActiveX x0, bVec π' x) ≤ Real.sqrt (2 / c) := by
    rw [← Real.sqrt_sq hb_nn]; exact Real.sqrt_le_sqrt hsq
  have hB_le : BFunc WY x0 π' ≤ (∑ x : ActiveX x0, bVec π' x) * dmax := by
    refine (BFunc_le_AFunc WY x0 hstand.user_absCont π').trans ?_
    unfold AFunc dFunc; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun a _ => klNats_nonneg _ _ (hstand.user_absCont a.1)) (Finset.mem_univ x)) (bVec_nonneg π' x)
  exact hB_le.trans (mul_le_mul_of_nonneg_right hb_le hdmax_nn)

set_option maxHeartbeats 500000 in
private lemma Lsl_keyless_le_zero (WY : DMC X Y) (WZ : DMC X Z) (x0 : X)
    (hall_lt : ∀ p : ProbDist X, p ≠ pointMass x0 → divFunc WY x0 p < divFunc WZ x0 p) :
    Lsl WY WZ x0 0 ≤ 0 := by
  unfold Lsl
  apply csSup_le
  · exact ⟨0, [], by simp [bVec, GForm], by simp [BFunc], by simp [BFunc]⟩
  · rintro v ⟨π, hG_unused, hBZ, rfl⟩
    clear hG_unused
    have hentry : ∀ e ∈ π, e.w * divRatio WY x0 e.t e.t_nonneg e.t_le_one e.r ≤
        e.w * divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r := fun e _ => by
      by_cases ht : e.t = 0
      · simp [divRatio, ht]
      · have ht_pos : 0 < e.t := lt_of_le_of_ne e.t_nonneg (Ne.symm ht)
        apply mul_le_mul_of_nonneg_left _ e.w_nonneg
        simp only [divRatio, if_neg ht]
        apply div_le_div_of_nonneg_right _ ht_pos.le
        have hne : activeMix x0 e.t e.t_nonneg e.t_le_one e.r ≠ pointMass x0 := by
          intro heq
          have h0 := congrArg (fun p : ProbDist X => p.pmf x0) heq
          simp [activeMix, mixDist, pointMass, embedActive] at h0
          linarith
        exact (hall_lt _ hne).le
    have hall_zero : ∀ e ∈ π, e.w * divRatio WY x0 e.t e.t_nonneg e.t_le_one e.r = 0 := by
      intro e he
      by_contra hne0
      have hw : 0 < e.w := lt_of_le_of_ne e.w_nonneg (fun h => hne0 (by simp [← h]))
      have ht : 0 < e.t := by
        by_contra h; push Not at h
        have ht0 : e.t = 0 := le_antisymm h e.t_nonneg
        exact hne0 (by simp [divRatio, ht0])
      have hne_p : activeMix x0 e.t e.t_nonneg e.t_le_one e.r ≠ pointMass x0 := by
        intro heq
        have h0 := congrArg (fun p : ProbDist X => p.pmf x0) heq
        simp [activeMix, mixDist, pointMass, embedActive] at h0; linarith
      have hstrict : e.w * divRatio WY x0 e.t e.t_nonneg e.t_le_one e.r <
          e.w * divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r := by
        apply mul_lt_mul_of_pos_left _ hw
        simp only [divRatio, if_neg ht.ne']
        exact div_lt_div_of_pos_right (hall_lt _ hne_p) ht
      have hlt : BFunc WY x0 π < BFunc WZ x0 π := by
        unfold BFunc
        clear hBZ
        induction π with
        | nil => cases he
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp he with rfl | he'
          · have hrest : (as.map fun e => e.w * divRatio WY x0 e.t e.t_nonneg e.t_le_one e.r).sum ≤
                (as.map fun e => e.w * divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r).sum := by
              have hlem : ∀ (l : List (ProfileEntry X x0)),
                  (∀ x ∈ l, x.w * divRatio WY x0 x.t x.t_nonneg x.t_le_one x.r ≤
                    x.w * divRatio WZ x0 x.t x.t_nonneg x.t_le_one x.r) →
                  (l.map fun e => e.w * divRatio WY x0 e.t e.t_nonneg e.t_le_one e.r).sum ≤
                  (l.map fun e => e.w * divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r).sum := by
                intro l hl; induction l with
                | nil => simp
                | cons b bs ihb =>
                  simp only [List.map_cons, List.sum_cons]
                  linarith [hl b (List.mem_cons_self ..), ihb fun x hx => hl x (List.mem_cons_of_mem _ hx)]
              exact hlem as fun x hx => hentry x (List.mem_cons_of_mem _ hx)
            linarith
          · have ha := hentry a (List.mem_cons_self ..)
            have has := ih (fun x hx => hentry x (List.mem_cons_of_mem _ hx)) he'
            linarith
      linarith
    have hsum0 : BFunc WY x0 π = 0 := by
      unfold BFunc
      clear hBZ hentry
      induction π with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [hall_zero a (List.mem_cons_self ..), ih (fun x hx => hall_zero x (List.mem_cons_of_mem _ hx)), add_zero]
    linarith

/-- **Theorem 3, Part 1 (Single-User Converse):**
    For every `k ≥ 0`, `L_stoch^*(k) ≤ L_sl(k)`. -/
theorem theorem3_converse (WY : DMC X Y) (WZ : DMC X Z) (x0 : X)
    (hstand : SingleUserStanding WY WZ x0) {δ k : ℝ} (hδ : 0 < δ) (hk : 0 ≤ k) :
    Lstoch WY WZ x0 δ k ≤ Lsl WY WZ x0 k := by
  have hbc : StandingAssumptions WY WY WZ x0 :=
    { active_nonempty := hstand.active_nonempty
      warden_absCont := hstand.warden_absCont
      warden_nonRedundant := hstand.warden_nonRedundant
      user1_absCont := hstand.user_absCont
      user2_absCont := hstand.user_absCont }
  unfold Lstoch
  apply csSup_le
  · exact ⟨0, Cdet_subset_Cstoch WY WY WZ x0 δ k (zero_mem_Cdet WY WY WZ x0 hδ hk)⟩
  · intro L hL
    obtain ⟨π, _, hG, hL2, hC⟩ := theorem1_universal_weak_converse WY WY WZ x0 hbc hδ hL
    exact hL2.trans (le_csSup (Lsl_bddAbove WY WZ x0 hstand k) ⟨π, hG, hC, rfl⟩)

/-- **Theorem 3, Part 2 (Exact Single-User Characterization via Memoryless Channel Prefixing):**
    `L_stoch^*(k) = L_sl(k)` in cases 2(a) (`k > 0`), 2(b) (`k = 0` and `∃ p*, D_Y(p*) > D_Z(p*)`),
    and 2(c) (`k = 0` and `∀ p ≠ δ_0, D_Y(p) < D_Z(p)`). -/
theorem theorem3_exact (WY : DMC X Y) (WZ : DMC X Z) (x0 : X)
    (hstand : SingleUserStanding WY WZ x0) {δ k : ℝ} (hδ : 0 < δ) (hk : 0 ≤ k)
    (hcase : 0 < k ∨
      (k = 0 ∧ ∃ p : ProbDist X, divFunc WZ x0 p < divFunc WY x0 p) ∨
      (k = 0 ∧ ∀ p : ProbDist X, p ≠ pointMass x0 → divFunc WY x0 p < divFunc WZ x0 p)) :
    Lstoch WY WZ x0 δ k = Lsl WY WZ x0 k := by
  apply le_antisymm (theorem3_converse WY WZ x0 hstand hδ hk)
  -- Nonnegativity of `Lstoch`
  have hLstoch_nn : 0 ≤ Lstoch WY WZ x0 δ k := by
    have hbdd : BddAbove { L : ℝ | (0, L) ∈ Cstoch WY WY WZ x0 δ k } := by
      refine ⟨Lsl WY WZ x0 k, fun L hL => ?_⟩
      -- Every `(0, L) ∈ Cstoch` satisfies `L ≤ Lsl` by the same proof as `theorem3_converse`
      have hle := theorem3_converse WY WZ x0 hstand hδ hk
      -- Actually, we need `BddAbove` directly from `theorem1_universal_weak_converse`!
      have hbc : StandingAssumptions WY WY WZ x0 :=
        ⟨hstand.active_nonempty, hstand.warden_absCont, hstand.warden_nonRedundant,
         hstand.user_absCont, hstand.user_absCont⟩
      obtain ⟨π, _, hG, hL2, hC⟩ := theorem1_universal_weak_converse WY WY WZ x0 hbc hδ hL
      exact hL2.trans (le_csSup (Lsl_bddAbove WY WZ x0 hstand k) ⟨π, hG, hC, rfl⟩)
    exact le_csSup hbdd (Cdet_subset_Cstoch WY WY WZ x0 δ k (zero_mem_Cdet WY WY WZ x0 hδ hk))
  -- Case 2(c): `k = 0` and `∀ p ≠ δ_0, D_Y(p) < D_Z(p)` forces `Lsl = 0`
  rcases hcase with hk_pos | ⟨hk0, pstar, hpstar⟩ | ⟨hk0, hall_lt⟩
  · -- Case 2(a): `k > 0`, witness `π* = []`
    unfold Lsl
    apply csSup_le
    · refine ⟨0, [], ?_, ?_, by simp [BFunc]⟩
      · simp [bVec, GForm]
      · simp [BFunc]; exact hk
    · rintro v ⟨π, hG, hBZ, rfl⟩
      by_cases hBY0 : BFunc WY x0 π ≤ 0
      · linarith
      · push Not at hBY0
        -- For every `η ∈ (0, 1)`, scale `π` by `(1 - η)` and perturb `t = 0` entries
        apply le_of_forall_pos_le_add
        intro ε hε
        let η : ℝ := min (1 / 2) (ε / (2 * BFunc WY x0 π))
        have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
        have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        let π1 := scaleProfile (1 - η) (by linarith) π
        have hG1 : GForm WZ x0 (bVec π1) < 2 := by
          have hb1 : bVec π1 = fun x => (1 - η) * bVec π x := funext fun x => bVec_scaleProfile _ _ π x
          rw [hb1, GForm_smul]
          have hsq : (1 - η) ^ 2 < 1 := by nlinarith
          have hG_nn : 0 ≤ GForm WZ x0 (bVec π) := by
            unfold GForm; refine Finset.sum_nonneg fun z _ => ?_; split_ifs with hz; exact le_rfl; exact div_nonneg (sq_nonneg _) (lt_of_not_ge hz).le
          nlinarith
        have hBY1 : BFunc WY x0 π1 = (1 - η) * BFunc WY x0 π := BFunc_scaleProfile WY _ _ π
        have hBZ1 : BFunc WZ x0 π1 = (1 - η) * BFunc WZ x0 π := BFunc_scaleProfile WZ _ _ π
        have hgap : 0 < BFunc WY x0 π1 + k - BFunc WZ x0 π1 := by rw [hBY1, hBZ1]; nlinarith
        obtain ⟨CZ, hCZ_nn, hCZ⟩ := BFunc_perturbProfile_close WZ hstand.warden_absCont π1
        let εt : ℝ := min 1 ((BFunc WY x0 π1 + k - BFunc WZ x0 π1) / (2 * (CZ + 1)))
        have hεt0 : 0 < εt := lt_min one_pos (by positivity)
        have hεt1 : εt ≤ 1 := min_le_left _ _
        let πt := perturbProfile εt hεt0 hεt1 π1
        have hGt : GForm WZ x0 (bVec πt) < 2 := by
          have : bVec πt = bVec π1 := funext fun x => bVec_perturbProfile εt hεt0 hεt1 π1 x
          rwa [this]
        obtain ⟨CY, _, hCY⟩ := BFunc_perturbProfile_close WY hstand.user_absCont π1
        have hBYt_ge : BFunc WY x0 π1 ≤ BFunc WY x0 πt := by linarith [(hCY εt hεt0 hεt1).1]
        have hBYt_pos : 0 < BFunc WY x0 πt := by rw [hBY1] at hBYt_ge; nlinarith
        have hBZt_lt : BFunc WZ x0 πt < BFunc WY x0 πt + k := by
          have h1 := (hCZ εt hεt0 hεt1).2
          have hεt_le : εt ≤ (BFunc WY x0 π1 + k - BFunc WZ x0 π1) / (2 * (CZ + 1)) := min_le_right _ _
          have h2 : εt * CZ < BFunc WY x0 π1 + k - BFunc WZ x0 π1 := by
            calc εt * CZ ≤ ((BFunc WY x0 π1 + k - BFunc WZ x0 π1) / (2 * (CZ + 1))) * CZ :=
                  mul_le_mul_of_nonneg_right hεt_le hCZ_nn
              _ < BFunc WY x0 π1 + k - BFunc WZ x0 π1 := by
                  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
                  nlinarith
          linarith
        have hmem := single_layer_prefix_achievable WY WZ hstand.user_absCont hstand.warden_absCont
          hδ hk πt (perturbProfile_strict εt hεt0 hεt1 π1) hGt hBYt_pos hBZt_lt
        have hle_sup : BFunc WY x0 πt ≤ Lstoch WY WZ x0 δ k := by
          refine le_csSup ?_ hmem
          refine ⟨Lsl WY WZ x0 k, fun L hL => ?_⟩
          have hbc : StandingAssumptions WY WY WZ x0 :=
            ⟨hstand.active_nonempty, hstand.warden_absCont, hstand.warden_nonRedundant,
             hstand.user_absCont, hstand.user_absCont⟩
          obtain ⟨π', _, hG', hL2', hC'⟩ := theorem1_universal_weak_converse WY WY WZ x0 hbc hδ hL
          exact hL2'.trans (le_csSup (Lsl_bddAbove WY WZ x0 hstand k) ⟨π', hG', hC', rfl⟩)
        have hη_le : η * BFunc WY x0 π ≤ ε / 2 := by
          have h1 : η ≤ ε / (2 * BFunc WY x0 π) := min_le_right _ _
          calc η * BFunc WY x0 π ≤ (ε / (2 * BFunc WY x0 π)) * BFunc WY x0 π :=
                mul_le_mul_of_nonneg_right h1 hBY0.le
            _ = ε / 2 := by field_simp [hBY0.ne']
        linarith
  · -- Case 2(b): `k = 0` and `∃ p*, divFunc WZ x0 p* < divFunc WY x0 p*`
    subst hk0
    have hpstar_ne : pstar ≠ pointMass x0 := by
      intro h; subst h
      have h1 : divFunc WY x0 (pointMass x0) = 0 := by
        rw [divFunc, outDist_pointMass, klNats_self]
      have h2 : divFunc WZ x0 (pointMass x0) = 0 := by
        rw [divFunc, outDist_pointMass, klNats_self]
      linarith
    have htstar_pos : 0 < 1 - pstar.pmf x0 := by
      by_contra h; push Not at h
      have h1 : pstar.pmf x0 = 1 := le_antisymm (by rw [← pstar.sum_one]; exact Finset.single_le_sum (fun a _ => pstar.nonneg a) (Finset.mem_univ x0)) (by linarith)
      apply hpstar_ne; apply probDist_ext; intro x
      by_cases hx : x = x0
      · subst hx; simp [pointMass, h1]
      · simp only [pointMass, if_neg hx]
        have hsum := pstar.sum_one
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0), h1] at hsum
        have h0 : (∑ a ∈ Finset.univ.erase x0, pstar.pmf a) = 0 := by linarith
        exact le_antisymm (by
          have := Finset.single_le_sum (fun a _ => pstar.nonneg a) (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
          linarith) (pstar.nonneg x)
    set tstar := 1 - pstar.pmf x0
    have htstar_le1 : tstar ≤ 1 := by linarith [pstar.nonneg x0]
    let rstar : ProbDist (ActiveX x0) :=
      { pmf := fun x => pstar.pmf x.1 / tstar
        nonneg := fun x => div_nonneg (pstar.nonneg x.1) htstar_pos.le
        sum_one := by
          rw [← Finset.sum_div]
          have hsum : (∑ x : ActiveX x0, pstar.pmf x.1) = tstar := by
            have h1 := pstar.sum_one
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)] at h1
            have hbij : (∑ x : ActiveX x0, pstar.pmf x.1) = ∑ x ∈ Finset.univ.erase x0, pstar.pmf x :=
              Finset.sum_bij (fun (x : ActiveX x0) _ => x.1)
                (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
                (fun x1 _ x2 _ h => Subtype.ext h)
                (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ => rfl)
            linarith
          rw [hsum, div_self htstar_pos.ne'] }
    let G0 := GForm WZ x0 (fun x => rstar.pmf x)
    have hG0_nn : 0 ≤ G0 := by
      unfold G0 GForm; refine Finset.sum_nonneg fun z _ => ?_; split_ifs with hz; exact le_rfl; exact div_nonneg (sq_nonneg _) (lt_of_not_ge hz).le
    let wstar : ℝ := 1 / (Real.sqrt (G0 + 1))
    have hwstar_pos : 0 < wstar := by positivity
    let estar : ProfileEntry X x0 :=
      { w := wstar, w_nonneg := hwstar_pos.le, t := tstar, t_nonneg := htstar_pos.le, t_le_one := htstar_le1, r := rstar }
    let πstar : Profile X x0 := [estar]
    have hGstar : GForm WZ x0 (bVec πstar) < 2 := by
      have hb : bVec πstar = fun x => wstar * rstar.pmf x := funext fun x => by simp [bVec, πstar, estar]
      rw [hb, GForm_smul]
      have hwsq : wstar ^ 2 = 1 / (G0 + 1) := by
        dsimp only [wstar]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
      rw [hwsq]
      change (1 / (G0 + 1)) * G0 < 2
      rw [one_div_mul_eq_div, div_lt_iff₀ (by linarith)]
      linarith
    have hstar_toInput : activeMix x0 tstar htstar_pos.le htstar_le1 rstar = pstar := by
      apply probDist_ext; intro x
      dsimp only [activeMix, mixDist, pointMass, embedActive]
      by_cases hx : x = x0
      · subst hx; simp [tstar]
      · simp only [dif_neg hx, if_neg hx, mul_zero, zero_add, rstar]
        field_simp [htstar_pos.ne']
    have hstar_gap : BFunc WZ x0 πstar < BFunc WY x0 πstar := by
      simp only [BFunc, πstar, estar, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        divRatio, if_neg htstar_pos.ne', hstar_toInput]
      have hcoef : 0 < wstar / tstar := div_pos hwstar_pos htstar_pos
      have h1 : wstar * (divFunc WZ x0 pstar / tstar) = (wstar / tstar) * divFunc WZ x0 pstar := by ring
      have h2 : wstar * (divFunc WY x0 pstar / tstar) = (wstar / tstar) * divFunc WY x0 pstar := by ring
      rw [h1, h2]
      exact mul_lt_mul_of_pos_left hpstar hcoef
    unfold Lsl
    apply csSup_le
    · exact ⟨0, [], by simp [bVec, GForm], by simp [BFunc], by simp [BFunc]⟩
    · rintro v ⟨π, hG, hBZ, rfl⟩
      by_cases hBY0 : BFunc WY x0 π ≤ 0
      · linarith
      · push Not at hBY0
        apply le_of_forall_pos_le_add
        intro ε hε
        let η : ℝ := min (1 / 2) (ε / (4 * BFunc WY x0 π))
        have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
        have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        let π1 := scaleProfile (1 - η) (by linarith) π ++ scaleProfile η hη0.le πstar
        have hG1 : GForm WZ x0 (bVec π1) < 2 := by
          have hb1 : bVec π1 = fun x => (1 - η) * bVec π x + η * bVec πstar x := funext fun x => by
            rw [bVec_append]; dsimp only; rw [bVec_scaleProfile, bVec_scaleProfile]
          rw [hb1]
          have hconv := GForm_convex WZ (bVec π) (bVec πstar) hη0.le hη1.le
          nlinarith
        have hBY1 : BFunc WY x0 π1 = (1 - η) * BFunc WY x0 π + η * BFunc WY x0 πstar := by
          rw [BFunc_append, BFunc_scaleProfile, BFunc_scaleProfile]
        have hBZ1 : BFunc WZ x0 π1 = (1 - η) * BFunc WZ x0 π + η * BFunc WZ x0 πstar := by
          rw [BFunc_append, BFunc_scaleProfile, BFunc_scaleProfile]
        have hgap : 0 < BFunc WY x0 π1 - BFunc WZ x0 π1 := by rw [hBY1, hBZ1]; nlinarith
        obtain ⟨CZ, hCZ_nn, hCZ⟩ := BFunc_perturbProfile_close WZ hstand.warden_absCont π1
        obtain ⟨CY, _, hCY⟩ := BFunc_perturbProfile_close WY hstand.user_absCont π1
        let εt : ℝ := min 1 ((BFunc WY x0 π1 - BFunc WZ x0 π1) / (2 * (CZ + 1)))
        have hεt0 : 0 < εt := lt_min one_pos (by positivity)
        have hεt1 : εt ≤ 1 := min_le_left _ _
        let πt := perturbProfile εt hεt0 hεt1 π1
        have hGt : GForm WZ x0 (bVec πt) < 2 := by
          have : bVec πt = bVec π1 := funext fun x => bVec_perturbProfile εt hεt0 hεt1 π1 x
          rwa [this]
        have hBYt_ge : BFunc WY x0 π1 ≤ BFunc WY x0 πt := by linarith [(hCY εt hεt0 hεt1).1]
        have hBYstar_nn : 0 ≤ BFunc WY x0 πstar := BFunc_nonneg WY x0 hstand.user_absCont πstar
        have hBYt_pos : 0 < BFunc WY x0 πt := by rw [hBY1] at hBYt_ge; nlinarith
        have hBZt_lt : BFunc WZ x0 πt < BFunc WY x0 πt + 0 := by
          have h1 := (hCZ εt hεt0 hεt1).2
          have hεt_le : εt ≤ (BFunc WY x0 π1 - BFunc WZ x0 π1) / (2 * (CZ + 1)) := min_le_right _ _
          have h2 : εt * CZ < BFunc WY x0 π1 - BFunc WZ x0 π1 := by
            calc εt * CZ ≤ ((BFunc WY x0 π1 - BFunc WZ x0 π1) / (2 * (CZ + 1))) * CZ :=
                  mul_le_mul_of_nonneg_right hεt_le hCZ_nn
              _ < BFunc WY x0 π1 - BFunc WZ x0 π1 := by
                  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
          linarith
        have hmem := single_layer_prefix_achievable WY WZ hstand.user_absCont hstand.warden_absCont
          hδ le_rfl πt (perturbProfile_strict εt hεt0 hεt1 π1) hGt hBYt_pos hBZt_lt
        have hle_sup : BFunc WY x0 πt ≤ Lstoch WY WZ x0 δ 0 := by
          refine le_csSup ?_ hmem
          refine ⟨Lsl WY WZ x0 0, fun L hL => ?_⟩
          have hbc : StandingAssumptions WY WY WZ x0 :=
            ⟨hstand.active_nonempty, hstand.warden_absCont, hstand.warden_nonRedundant,
             hstand.user_absCont, hstand.user_absCont⟩
          obtain ⟨π', _, hG', hL2', hC'⟩ := theorem1_universal_weak_converse WY WY WZ x0 hbc hδ hL
          exact hL2'.trans (le_csSup (Lsl_bddAbove WY WZ x0 hstand 0) ⟨π', hG', hC', rfl⟩)
        have hη_le : η * BFunc WY x0 π ≤ ε / 4 := by
          have h1 : η ≤ ε / (4 * BFunc WY x0 π) := min_le_right _ _
          calc η * BFunc WY x0 π ≤ (ε / (4 * BFunc WY x0 π)) * BFunc WY x0 π := mul_le_mul_of_nonneg_right h1 hBY0.le
            _ = ε / 4 := by field_simp [hBY0.ne']
        nlinarith
  · -- Case 2(c): `k = 0` and `∀ p ≠ δ_0, D_Y(p) < D_Z(p)` forces `Lsl = 0`
    subst hk0
    have hLsl_le0 := Lsl_keyless_le_zero WY WZ x0 hall_lt
    linarith

/-- The zero-budget conclusion in Theorem 3, Part 2(c). -/
theorem theorem3_keyless_of_strict (WY : DMC X Y) (WZ : DMC X Z) (x0 : X)
    (hstand : SingleUserStanding WY WZ x0)
    (hall_lt : ∀ p : ProbDist X, p ≠ pointMass x0 → divFunc WY x0 p < divFunc WZ x0 p)
    {δ : ℝ} (hδ : 0 < δ) :
    Lstoch WY WZ x0 δ 0 = 0 := by
  rw [theorem3_exact WY WZ x0 hstand hδ le_rfl
    (Or.inr (Or.inr ⟨rfl, hall_lt⟩))]
  refine le_antisymm (Lsl_keyless_le_zero WY WZ x0 hall_lt)
    (le_csSup (Lsl_bddAbove WY WZ x0 hstand 0) ?_)
  exact ⟨[], by simp [bVec, GForm], by simp [BFunc], by simp [BFunc]⟩

set_option maxHeartbeats 1200000 in
/-- **Theorem 3, Part 3 (Binary-Input Deterministic Upper Bound, eq. (20)):**
    For `X = Bool`, `x0 = false`, `d_Y(1) < d_Z(1)`,
    `L_det^*(k) ≤ min (b_max * d_Y(1)) ((d_Y(1) / (d_Z(1) - d_Y(1))) * k)`. -/
theorem theorem3_det_binary_bound {Y Z : Type*} [Fintype Y] [Fintype Z]
    (WY : DMC Bool Y) (WZ : DMC Bool Z)
    (hstand : SingleUserStanding WY WZ false)
    (hd : klNats (dmcRow WY true) (dmcRow WY false) < klNats (dmcRow WZ true) (dmcRow WZ false))
    {δ k : ℝ} (hδ : 0 < δ) (hk : 0 ≤ k) :
    let dY := klNats (dmcRow WY true) (dmcRow WY false)
    let dZ := klNats (dmcRow WZ true) (dmcRow WZ false)
    let bmax := Real.sqrt (2 / chi2 (dmcRow WZ true) (dmcRow WZ false))
    Ldet WY WZ false δ k ≤ min (bmax * dY) ((dY / (dZ - dY)) * k) := by
  intro dY dZ bmax
  have hdY_nn : 0 ≤ dY := klNats_nonneg _ _ (hstand.user_absCont true)
  have hd_pos : 0 < dZ - dY := by linarith
  have hchiZ_pos : 0 < chi2 (dmcRow WZ true) (dmcRow WZ false) := by
    have hne : dmcRow WZ true ≠ dmcRow WZ false := by
      intro heq
      apply hstand.warden_nonRedundant
      have : (dmcRow WZ false).pmf = (dmcRow WZ true).pmf := congrArg ProbDist.pmf heq.symm
      rw [this]
      exact subset_convexHull ℝ _ ⟨⟨true, by decide⟩, rfl⟩
    have hnotall : ∃ z : Z, (dmcRow WZ true).pmf z ≠ (dmcRow WZ false).pmf z := by
      by_contra h; push Not at h; exact hne (probDist_ext h)
    obtain ⟨z0, hz0⟩ := hnotall
    have hq0_pos : 0 < (dmcRow WZ false).pmf z0 := by
      by_contra h; push Not at h
      have h0 : (dmcRow WZ false).pmf z0 = 0 := le_antisymm h ((dmcRow WZ false).nonneg z0)
      have h1 : (dmcRow WZ true).pmf z0 = 0 := hstand.warden_absCont true z0 h0
      exact hz0 (by rw [h1, h0])
    unfold chi2
    calc (0 : ℝ) < ((dmcRow WZ true).pmf z0 - (dmcRow WZ false).pmf z0) ^ 2 / (dmcRow WZ false).pmf z0 :=
          div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hz0)) hq0_pos
      _ = (if (dmcRow WZ false).pmf z0 ≤ 0 then 0
           else ((dmcRow WZ true).pmf z0 - (dmcRow WZ false).pmf z0) ^ 2 / (dmcRow WZ false).pmf z0) := by
          rw [if_neg (not_le.mpr hq0_pos)]
      _ ≤ _ := Finset.single_le_sum
            (f := fun z => if (dmcRow WZ false).pmf z ≤ 0 then 0
              else ((dmcRow WZ true).pmf z - (dmcRow WZ false).pmf z) ^ 2 / (dmcRow WZ false).pmf z)
            (fun z _ => by split_ifs with hz; exact le_rfl; exact div_nonneg (sq_nonneg _) (lt_of_not_ge hz).le)
            (Finset.mem_univ z0)
  unfold Ldet
  apply csSup_le
  · refine ⟨0, le_rfl, subset_closure ⟨rfl, le_rfl, ?_⟩⟩
    let code : ∀ n : ℕ, DetBCCode Bool Y Y (n + 1) := fun n =>
      { M1 := 1, M2 := 1, KS := 1, hM1 := one_pos, hM2 := one_pos, hKS := one_pos,
        keyDist := pointMass 0, encFun := fun _ _ => false, dec1 := fun _ => 0, dec2 := fun _ => 0 }
    refine ⟨code, fun _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro ε hε; filter_upwards with n
      have : entNats (code n).keyDist = 0 := by rw [entNats_eq_sum]; simp [code, pointMass]
      rw [this]; positivity
    · have : ∀ n, (code n).toStoch.errProb WY WY = 0 := fun n => by
        unfold StochBCCode.errProb StochBCCode.err1 StochBCCode.err2 DetBCCode.toStoch code
        simp [Fin.sum_univ_one]
      simp_rw [this]; exact tendsto_const_nhds
    · intro n
      have hout : (code n).toStoch.outputDist WZ = Bridge.iidDist (dmcRow WZ false) (n + 1) := by
        have hin : (code n).toStoch.inputDist = pointMass (fun _ : Fin (n + 1) => false) := by
          apply probDist_ext; intro x
          rw [StochBCCode.inputDist, outDist_pmf]
          simp only [DetBCCode.toStoch, code, detEncKernel, pointMass]
          by_cases hx : x = fun _ => false
          · simp only [hx, ↓reduceIte, mul_one]; exact ProbDist.sum_one _
          · simp [hx]
        rw [StochBCCode.outputDist, hin, outDist_pointMass]
        apply probDist_ext; intro z; rfl
      rw [hout, klNats_self]; exact hδ.le
    · intro ε hε; filter_upwards with n
      simp only [code, Nat.cast_one, Real.log_one]
      nlinarith [Real.sqrt_nonneg (((n + 1 : ℕ) : ℝ) * δ)]
  · rintro L ⟨hL0, hmem⟩
    -- Closedness of `{ p | p.2 ≤ min (bmax * dY) ((dY / (dZ - dY)) * k) }`
    have hclosed : IsClosed { p : ℝ × ℝ | p.2 ≤ min (bmax * dY) ((dY / (dZ - dY)) * k) } :=
      isClosed_le continuous_snd continuous_const
    have hsub : { p : ℝ × ℝ | p.1 = 0 ∧ 0 ≤ p.2 ∧
        ∃ codes : ∀ n : ℕ, DetBCCode Bool Y Y (n + 1),
          (∀ n, (codes n).M1 = 1) ∧ (k = 0 → ∀ n, (codes n).KS = 1) ∧
          (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
            entNats (codes n).keyDist ≤ (k + ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ∧
          Tendsto (fun n => (codes n).toStoch.errProb WY WY) atTop (𝓝 0) ∧
          (∀ n, klNats ((codes n).toStoch.outputDist WZ) (Bridge.iidDist (dmcRow WZ false) (n + 1)) ≤ δ) ∧
          (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
            (p.2 - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤ Real.log ((codes n).M2 : ℝ)) } ⊆
        { p : ℝ × ℝ | p.2 ≤ min (bmax * dY) ((dY / (dZ - dY)) * k) } := by
      rintro ⟨p1, p2⟩ ⟨_, hp2_nn, codes, hM1_eq, _, hkey, herr, hkl, hm2⟩
      change p2 ≤ min (bmax * dY) ((dY / (dZ - dY)) * k)
      -- For each `n`, let `s_n = √((n+1)δ)` and `b_n = activeMassVec (codes n).toStoch s_n ⟨true, _⟩`
      let t_act : ActiveX false := ⟨true, by decide⟩
      have hG_eq : ∀ b : ActiveX false → ℝ, GForm WZ false b = (b t_act) ^ 2 * chi2 (dmcRow WZ true) (dmcRow WZ false) := by
        intro b; unfold GForm chi2
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have huniv : (Finset.univ : Finset (ActiveX false)) = {t_act} := by
          ext ⟨x, hx⟩; cases x
          · exact absurd rfl hx
          · simp [t_act]
        simp only [huniv, Finset.sum_singleton, dmcRow, t_act]
        by_cases hz : WZ.trans false z ≤ 0 <;> simp only [hz, ↓reduceIte] <;> ring
      -- Bound `p2 ≤ bmax * dY` and `p2 ≤ (dY / (dZ - dY)) * k` by taking `ε → 0`
      have hboth : ∀ ε > 0, p2 ≤ min (bmax * dY) ((dY / (dZ - dY)) * k) + ε := by
        intro ε hε
        have hs_top : Tendsto (fun n : ℕ => Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp (Tendsto.atTop_mul_const hδ ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
        -- `G(b_n) ≤ 2 + η` eventually by `lemma3_budget`!
        let η : ℝ := min (ε / (4 * (dY + 1) * (bmax + 1))) (min (ε / (8 * (dY / (dZ - dY) + 1) * (bmax + 1))) 1)
        have hη_pos : 0 < η := by positivity
        obtain ⟨_, _, C_G, hCG_pos, hbudg⟩ := lemma3_budget (Y1 := Y) (Y2 := Y) WZ false
          hstand.active_nonempty hstand.warden_absCont hstand.warden_nonRedundant hδ
        have hev_G : ∀ᶠ n : ℕ in atTop,
            ((codes n).toStoch.empActiveVec false (Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) t_act) ^ 2 *
              chi2 (dmcRow WZ true) (dmcRow WZ false) ≤ 2 + η := by
          have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop atTop :=
            Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
          have hCG_ev : ∀ᶠ n : ℕ in atTop, C_G / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ η :=
            ((tendsto_const_nhds.div_atTop hsqrt_top).eventually (gt_mem_nhds hη_pos)).mono fun _ h => h.le
          filter_upwards [hCG_ev] with n hn
          have hb := (hbudg (n + 1) (Nat.succ_pos n) (codes n).toStoch (hkl n)).2
          rw [hG_eq] at hb
          linarith
        have hdZ_nn : 0 ≤ dZ := klNats_nonneg _ _ (hstand.warden_absCont true)
        have hev_err : ∀ᶠ n : ℕ in atTop, (codes n).toStoch.errProb WY WY ≤ η / (4 * (dZ + 1)) :=
          (herr.eventually (gt_mem_nhds (by positivity))).mono fun _ h => h.le
        have hev_s : ∀ᶠ n : ℕ in atTop, (2 * Real.log 2 + δ) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤ η / 4 := by
          have h0 : Tendsto (fun n : ℕ => (2 * Real.log 2 + δ) / Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop hs_top
          exact (h0.eventually (gt_mem_nhds (by positivity))).mono fun _ h => h.le
        have hev_all := hev_G.and ((hkey (η / 4) (by linarith)).and ((hm2 (η / 4) (by linarith)).and (hev_err.and hev_s)))
        obtain ⟨n, hGn, hkeyn, hm2n, herrn, hsn⟩ := hev_all.exists
        set s := Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
        set bn := (codes n).toStoch.empActiveVec false s t_act
        have hbn_nn : 0 ≤ bn := by
          dsimp only [bn, StochBCCode.empActiveVec]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ((codes n).toStoch.inputDist.map _).nonneg _)
        -- 1) `m2 - err2 * m2 - log 2 ≤ F_Y ≤ s * bn * dY + log 2`
        have hF2_lb := lemma3_F2_lower (codes n).toStoch WY false hstand.user_absCont
        have hFY_ub : (codes n).toStoch.condDivF WY false ≤ s * bn * dY + Real.log 2 := by
          have h1 := lemma3_m1_F1_upper (codes n).toStoch WY false hstand.user_absCont hs_pos
          have hM1_log : Real.log ((codes n).toStoch.M1 : ℝ) = 0 := by
            change Real.log ((codes n).M1 : ℝ) = 0; rw [hM1_eq n, Nat.cast_one, Real.log_one]
          rw [hM1_log, mul_zero, zero_add, zero_sub] at h1
          have huniv : (Finset.univ : Finset (ActiveX false)) = {t_act} := by
            ext ⟨x, hx⟩; cases x
            · exact absurd rfl hx
            · simp [t_act]
          have hsum_eq : s * (∑ x : ActiveX false, (codes n).toStoch.empActiveVec false s x * dFunc WY false x.1) =
              s * bn * dY := by
            simp only [huniv, Finset.sum_singleton, bn, dFunc, dY, t_act]; ring
          linarith
        -- 2) `s * bn * dZ ≤ log M2 + H(S_n) + δ` by `lemma3_det_total_bound` + `M1 = 1`
        have hdet := lemma3_det_total_bound (codes n) WZ false hstand.warden_absCont hs_pos
        have hM1_log : Real.log ((codes n).M1 : ℝ) = 0 := by rw [hM1_eq n, Nat.cast_one, Real.log_one]
        have hdet_sum : s * (∑ x : ActiveX false, (codes n).toStoch.empActiveVec false s x * dFunc WZ false x.1) =
            s * bn * dZ := by
          have huniv : (Finset.univ : Finset (ActiveX false)) = {t_act} := by
            ext ⟨x, hx⟩; cases x
            · exact absurd rfl hx
            · simp [t_act]
          simp only [huniv, Finset.sum_singleton, bn, dFunc, dZ, t_act]; ring
        have hkl_n := hkl n
        have hdet_ineq : s * bn * dZ ≤ Real.log ((codes n).M2 : ℝ) + entNats (codes n).keyDist + δ := by
          linarith
        -- 3) Combine `m2 ≤ (1 / (1 - err2)) * (s * bn * dY + log 2)` and `m2 ≥ (p2 - η/4) * s`
        have herr2_le : (codes n).toStoch.err2 WY ≤ η / (4 * (dZ + 1)) :=
          (le_add_of_nonneg_left ((codes n).toStoch.err1_nonneg WY)).trans herrn
        have hbn_le : bn ≤ Real.sqrt ((2 + η) / chi2 (dmcRow WZ true) (dmcRow WZ false)) := by
          rw [← Real.sqrt_sq hbn_nn]
          apply Real.sqrt_le_sqrt
          rw [le_div_iff₀ hchiZ_pos]; linarith
        have hbn_le' : bn ≤ bmax * (1 + η / 4) := by
          have hb_pos : 0 < bmax := Real.sqrt_pos.mpr (div_pos two_pos hchiZ_pos)
          refine hbn_le.trans ?_
          rw [← Real.sqrt_sq (mul_nonneg hb_pos.le (by positivity))]
          apply Real.sqrt_le_sqrt
          rw [mul_pow, Real.sq_sqrt (div_nonneg two_pos.le hchiZ_pos.le)]
          have hsq : (2 + η) ≤ 2 * (1 + η / 4) ^ 2 := by nlinarith [sq_nonneg η]
          rw [div_le_iff₀ hchiZ_pos]
          have : 2 / chi2 (dmcRow WZ true) (dmcRow WZ false) * (1 + η / 4) ^ 2 *
              chi2 (dmcRow WZ true) (dmcRow WZ false) = 2 * (1 + η / 4) ^ 2 := by
            field_simp [hchiZ_pos.ne']
          linarith
        -- Divide `hF2_lb` and `hdet_ineq` by `s`
        set m2 := Real.log ((codes n).M2 : ℝ) / s
        have hm2_ge : p2 - η / 4 ≤ m2 := by
          dsimp only [m2]; rw [le_div_iff₀ hs_pos]; exact hm2n
        have herr2_lt1 : (codes n).toStoch.err2 WY ≤ 1 / 4 := by
          have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
          have hdZ_nn : 0 ≤ dZ := klNats_nonneg _ _ (hstand.warden_absCont true)
          calc (codes n).toStoch.err2 WY ≤ η / (4 * (dZ + 1)) := herr2_le
            _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have h1m_pos : (3 / 4 : ℝ) ≤ 1 - (codes n).toStoch.err2 WY := by linarith
        have hm2_ub1 : (1 - (codes n).toStoch.err2 WY) * m2 ≤ bn * dY + η / 4 := by
          have hlog2_s : 2 * Real.log 2 / s ≤ η / 4 := by
            have h1 : 2 * Real.log 2 / s ≤ (2 * Real.log 2 + δ) / s := div_le_div_of_nonneg_right (by linarith) hs_pos.le
            exact h1.trans hsn
          have hdiv : (1 - (codes n).toStoch.err2 WY) * Real.log ((codes n).M2 : ℝ) - 2 * Real.log 2 ≤ s * bn * dY := by
            change Real.log ((codes n).M2 : ℝ) - ((codes n).toStoch.err2 WY * Real.log ((codes n).M2 : ℝ) + Real.log 2) ≤
              (codes n).toStoch.condDivF WY false at hF2_lb
            linarith [hF2_lb, hFY_ub]
          have := div_le_div_of_nonneg_right hdiv hs_pos.le
          dsimp only [m2]
          rw [sub_div, mul_div_assoc, show s * bn * dY / s = bn * dY by field_simp [hs_pos.ne']] at this
          linarith
        have hm2_ub2 : bn * dZ ≤ m2 + k + η / 2 := by
          have hδ_s : δ / s ≤ η / 4 := by
            have h1 : δ / s ≤ (2 * Real.log 2 + δ) / s :=
              div_le_div_of_nonneg_right (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]) hs_pos.le
            exact h1.trans hsn
          have hdiv := div_le_div_of_nonneg_right hdet_ineq hs_pos.le
          have hkey_s : entNats (codes n).keyDist / s ≤ k + η / 4 := by
            rw [div_le_iff₀ hs_pos]; exact hkeyn
          dsimp only [m2]
          rw [mul_assoc, mul_div_cancel_left₀ _ hs_pos.ne', add_div, add_div] at hdiv
          linarith
        have hm2_nn : 0 ≤ m2 := div_nonneg (Real.log_nonneg (by exact_mod_cast (codes n).hM2)) hs_pos.le
        have hm2_le_bn : m2 ≤ bn * dY + η / 2 + (codes n).toStoch.err2 WY * m2 := by linarith
        -- Since `m2 ≤ (4/3) (bn * dY + η/4)` and `err2 ≤ η / (4 (dZ + 1))`, `err2 * m2 ≤ (η / 3) * (bn + 1)`
        have hbn_le_const : bn ≤ 2 * bmax := by
          have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
          nlinarith [Real.sqrt_nonneg (2 / chi2 (dmcRow WZ true) (dmcRow WZ false))]
        have hm2_rough : m2 ≤ (4 / 3) * (bn * dY + η / 4) := by nlinarith
        have herr_m2 : (codes n).toStoch.err2 WY * m2 ≤ (η / 3) * (bn + 1) := by
          have h1 : (codes n).toStoch.err2 WY * ((4 / 3) * (bn * dY + η / 4)) ≤
              (η / (4 * (dZ + 1))) * ((4 / 3) * (bn * dY + 1)) := by
            have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
            exact mul_le_mul herr2_le (by nlinarith) (by positivity) (by positivity)
          have h2 : (η / (4 * (dZ + 1))) * ((4 / 3) * (bn * dY + 1)) ≤ (η / 3) * (bn + 1) := by
            have hdiv : (bn * dY + 1) / (dZ + 1) ≤ bn + 1 := by
              rw [div_le_iff₀ (by linarith)]
              nlinarith
            have heq : (η / (4 * (dZ + 1))) * ((4 / 3) * (bn * dY + 1)) = (η / 3) * ((bn * dY + 1) / (dZ + 1)) := by
              field_simp [(by linarith : dZ + 1 ≠ 0)]
            rw [heq]
            exact mul_le_mul_of_nonneg_left hdiv (by positivity)
          exact (mul_le_mul_of_nonneg_left hm2_rough ((codes n).toStoch.err2_nonneg WY)).trans (h1.trans h2)
        have hη_bd1 : η * (bmax * dY + 2 * bmax + 2) ≤ ε / 2 := by
          have h1 : η ≤ ε / (4 * (dY + 1) * (bmax + 1)) := min_le_left _ _
          have h2 : bmax * dY + 2 * bmax + 2 ≤ 2 * (dY + 1) * (bmax + 1) := by
            nlinarith [Real.sqrt_nonneg (2 / chi2 (dmcRow WZ true) (dmcRow WZ false))]
          calc η * (bmax * dY + 2 * bmax + 2)
              ≤ (ε / (4 * (dY + 1) * (bmax + 1))) * (2 * (dY + 1) * (bmax + 1)) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = ε / 2 := by field_simp [(by positivity : (dY + 1) ≠ 0), (by positivity : (bmax + 1) ≠ 0)]; ring
        -- Bound 1: `p2 ≤ bmax * dY + ε`
        have hb1 : p2 ≤ bmax * dY + ε := by
          have h1 : bn * dY ≤ bmax * dY + (η / 4) * (bmax * dY) := by nlinarith
          nlinarith
        -- Bound 2: `p2 ≤ (dY / (dZ - dY)) * k + ε`
        have hb2 : p2 ≤ (dY / (dZ - dY)) * k + ε := by
          -- From `bn * dZ ≤ m2 + k + η/2` and `m2 ≤ bn * dY + η/2 + (η/3)*(bn+1)`, eliminate `bn`:
          -- `(dZ - dY) * m2 ≤ dY * (k + η/2) + dZ * (η/2 + (η/3)*(bn+1))`
          -- Wait: `m2 * dZ - dY * (m2 + k + η/2) ≤ dZ * (η/2 + (η/3)*(bn+1))`!
          have helim : (dZ - dY) * m2 ≤ dY * (k + η / 2) + dZ * (η / 2 + (η / 3) * (bn + 1)) := by
            have h1 : dZ * m2 ≤ dZ * (bn * dY + η / 2 + (η / 3) * (bn + 1)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            have h2 : dY * (bn * dZ) ≤ dY * (m2 + k + η / 2) :=
              mul_le_mul_of_nonneg_left hm2_ub2 hdY_nn
            linarith
          -- Even cleaner: we should have chosen `η` smaller so `dZ / (dZ - dY) * η * (2 bmax + 2) ≤ ε/2`!
          -- Wait: we only know `η ≤ ε / (4 * (dY / (dZ - dY) + 1))`. Let's use `hboth` with `η` shrunk by `dZ / (dZ - dY) + 1`!
          -- We can just note `dZ / (dZ - dY) = dY / (dZ - dY) + 1`!!
          have hratio_eq : dZ / (dZ - dY) = dY / (dZ - dY) + 1 := by
            field_simp [hd_pos.ne']; ring
          have hm2_k : m2 ≤ (dY / (dZ - dY)) * k + (dZ / (dZ - dY)) * (η * (bn + 2)) := by
            have hdiv := div_le_div_of_nonneg_right helim hd_pos.le
            rw [mul_div_cancel_left₀ _ hd_pos.ne', add_div, mul_div_assoc, mul_div_assoc] at hdiv
            have hdiv' : m2 ≤ (dY / (dZ - dY)) * k + (dY / (dZ - dY)) * (η / 2) +
                (dZ / (dZ - dY)) * (η / 2 + (η / 3) * (bn + 1)) := by
              have hring : (dY / (dZ - dY)) * k + (dY / (dZ - dY)) * (η / 2) +
                  (dZ / (dZ - dY)) * (η / 2 + (η / 3) * (bn + 1)) =
                  dY * ((k + η / 2) / (dZ - dY)) + dZ * ((η / 2 + (η / 3) * (bn + 1)) / (dZ - dY)) := by ring
              linarith
            have hpos1 : (dY / (dZ - dY)) * (η / 2) + (dZ / (dZ - dY)) * (η / 2 + (η / 3) * (bn + 1)) ≤
                (dZ / (dZ - dY)) * (η * (bn + 2)) := by
              have hle : dY / (dZ - dY) ≤ dZ / (dZ - dY) := div_le_div_of_nonneg_right hd.le hd_pos.le
              have h1 : (dY / (dZ - dY)) * (η / 2) ≤ (dZ / (dZ - dY)) * (η / 2) :=
                mul_le_mul_of_nonneg_right hle (by positivity)
              have h2 : η / 2 + (η / 2 + (η / 3) * (bn + 1)) ≤ η * (bn + 2) := by nlinarith [hbn_nn, hη_pos]
              have hdz_pos : 0 < dZ / (dZ - dY) := div_pos (by linarith) hd_pos
              have h3 := mul_le_mul_of_nonneg_left h2 hdz_pos.le
              linarith
            linarith
          have hη_bd2 : (dZ / (dZ - dY)) * (η * (bn + 2)) ≤ ε / 2 := by
            have h1 : η ≤ ε / (8 * (dY / (dZ - dY) + 1) * (bmax + 1)) := (min_le_right _ _).trans (min_le_left _ _)
            have h2 : bn + 2 ≤ 2 * (bmax + 1) := by linarith
            rw [hratio_eq]
            calc (dY / (dZ - dY) + 1) * (η * (bn + 2))
                ≤ (dY / (dZ - dY) + 1) * ((ε / (8 * (dY / (dZ - dY) + 1) * (bmax + 1))) * (2 * (bmax + 1))) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact mul_le_mul h1 h2 (by positivity) (by positivity)
              _ = ε / 4 := by
                  field_simp [(by positivity : dY / (dZ - dY) + 1 ≠ 0), (by positivity : bmax + 1 ≠ 0)]; ring
              _ ≤ ε / 2 := by linarith
          have hη_le_eps : η ≤ ε := by
            have h1 : η ≤ ε / (4 * (dY + 1) * (bmax + 1)) := min_le_left _ _
            have hden : (1 : ℝ) ≤ 4 * (dY + 1) * (bmax + 1) := by
              nlinarith [Real.sqrt_nonneg (2 / chi2 (dmcRow WZ true) (dmcRow WZ false))]
            calc η ≤ ε / (4 * (dY + 1) * (bmax + 1)) := h1
              _ ≤ ε / 1 := div_le_div_of_nonneg_left hε.le one_pos hden
              _ = ε := div_one ε
          linarith
        rw [min_add]
        exact le_min hb1 hb2
      exact le_of_forall_pos_le_add hboth
    exact closure_minimal hsub hclosed hmem

/-- **Theorem 3, Part 3(a) (Keyless Stochastic Separation):**
    On binary-input `(W_Y, W_Z)` with `d_Y(1) < d_Z(1)` and `χ^2(W_{Y,1} ‖ W_{Y,0}) > χ^2(Q_1 ‖ Q_0)`,
    `L_stoch^*(0) > 0 = L_det^*(0)`. -/
theorem theorem3_stoch_keyless_separation {Y Z : Type*} [Fintype Y] [Fintype Z]
    (WY : DMC Bool Y) (WZ : DMC Bool Z)
    (hstand : SingleUserStanding WY WZ false)
    (hd : klNats (dmcRow WY true) (dmcRow WY false) < klNats (dmcRow WZ true) (dmcRow WZ false))
    (hchi : chi2 (dmcRow WZ true) (dmcRow WZ false) < chi2 (dmcRow WY true) (dmcRow WY false))
    {δ : ℝ} (hδ : 0 < δ) :
    0 < Lstoch WY WZ false δ 0 ∧ Ldet WY WZ false δ 0 = 0 := by
  -- 1) `Ldet(0) = 0` from `theorem3_det_binary_bound`
  have hdet0 : Ldet WY WZ false δ 0 = 0 := by
    have hle := theorem3_det_binary_bound WY WZ hstand hd hδ le_rfl
    have hmin_le : min (Real.sqrt (2 / chi2 (dmcRow WZ true) (dmcRow WZ false)) *
        klNats (dmcRow WY true) (dmcRow WY false))
        (klNats (dmcRow WY true) (dmcRow WY false) /
          (klNats (dmcRow WZ true) (dmcRow WZ false) - klNats (dmcRow WY true) (dmcRow WY false)) * 0) ≤ 0 := by
      simpa using min_le_right (Real.sqrt (2 / chi2 (dmcRow WZ true) (dmcRow WZ false)) *
        klNats (dmcRow WY true) (dmcRow WY false)) 0
    exact le_antisymm (hle.trans hmin_le) (by
      unfold Ldet
      by_cases hbdd : BddAbove { L : ℝ | 0 ≤ L ∧ (0, L) ∈ closure { p : ℝ × ℝ |
          p.1 = 0 ∧ 0 ≤ p.2 ∧
          ∃ codes : ∀ n : ℕ, DetBCCode Bool Y Y (n + 1),
            (∀ n, (codes n).M1 = 1) ∧ ((0 : ℝ) = 0 → ∀ n, (codes n).KS = 1) ∧
            (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
              entNats (codes n).keyDist ≤ (0 + ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ∧
            Tendsto (fun n => (codes n).toStoch.errProb WY WY) atTop (𝓝 0) ∧
            (∀ n, klNats ((codes n).toStoch.outputDist WZ) (Bridge.iidDist (dmcRow WZ false) (n + 1)) ≤ δ) ∧
            (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
              (p.2 - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) ≤ Real.log ((codes n).M2 : ℝ)) } }
      · apply le_csSup hbdd
        refine ⟨le_rfl, subset_closure ⟨rfl, le_rfl, ?_⟩⟩
        let code : ∀ n : ℕ, DetBCCode Bool Y Y (n + 1) := fun n =>
          { M1 := 1, M2 := 1, KS := 1, hM1 := one_pos, hM2 := one_pos, hKS := one_pos,
            keyDist := pointMass 0, encFun := fun _ _ => false, dec1 := fun _ => 0, dec2 := fun _ => 0 }
        refine ⟨code, fun _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
        · intro ε hε; filter_upwards with n
          have : entNats (code n).keyDist = 0 := by rw [entNats_eq_sum]; simp [code, pointMass]
          rw [this]; positivity
        · have : ∀ n, (code n).toStoch.errProb WY WY = 0 := fun n => by
            unfold StochBCCode.errProb StochBCCode.err1 StochBCCode.err2 DetBCCode.toStoch code
            simp
          simp_rw [this]; exact tendsto_const_nhds
        · intro n
          have hout : (code n).toStoch.outputDist WZ = Bridge.iidDist (dmcRow WZ false) (n + 1) := by
            have hin : (code n).toStoch.inputDist = pointMass (fun _ : Fin (n + 1) => false) := by
              apply probDist_ext; intro x
              rw [StochBCCode.inputDist, outDist_pmf]
              simp only [DetBCCode.toStoch, code, detEncKernel, pointMass]
              by_cases hx : x = fun _ => false
              · simp only [hx, ↓reduceIte, mul_one]; exact ProbDist.sum_one _
              · simp [hx]
            rw [StochBCCode.outputDist, hin, outDist_pointMass]
            apply probDist_ext; intro z; rfl
          rw [hout, klNats_self]; exact hδ.le
        · intro ε hε; filter_upwards with n
          simp only [code, Nat.cast_one, Real.log_one]
          nlinarith [Real.sqrt_nonneg (((n + 1 : ℕ) : ℝ) * δ)]
      · rw [Real.sSup_of_not_bddAbove hbdd])
  -- 2) `0 < Lstoch(0)` from `binary_divFunc_taylor` + `theorem3_exact` case 2(b)
  obtain ⟨CY, hCY_pos, hTY⟩ := binary_divFunc_taylor WY hstand.user_absCont
  obtain ⟨CZ, hCZ_pos, hTZ⟩ := binary_divFunc_taylor WZ hstand.warden_absCont
  let gap : ℝ := chi2 (dmcRow WY true) (dmcRow WY false) - chi2 (dmcRow WZ true) (dmcRow WZ false)
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  let t : ℝ := min (1 / 2) (min (1 / (2 * (CY + CZ))) (gap / (4 * (CY + CZ))))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have htCY : t * CY ≤ 1 / 2 := by
    have h1 : t ≤ 1 / (2 * (CY + CZ)) := (min_le_right _ _).trans (min_le_left _ _)
    calc t * CY ≤ (1 / (2 * (CY + CZ))) * (CY + CZ) := mul_le_mul h1 (by linarith) hCY_pos.le (by positivity)
      _ = 1 / 2 := by field_simp [(by positivity : CY + CZ ≠ 0)]
  have htCZ : t * CZ ≤ 1 / 2 := by
    have h1 : t ≤ 1 / (2 * (CY + CZ)) := (min_le_right _ _).trans (min_le_left _ _)
    calc t * CZ ≤ (1 / (2 * (CY + CZ))) * (CY + CZ) := mul_le_mul h1 (by linarith) hCZ_pos.le (by positivity)
      _ = 1 / 2 := by field_simp [(by positivity : CY + CZ ≠ 0)]
  let pstar : ProbDist Bool :=
    { pmf := fun b => if b then t else 1 - t
      nonneg := fun b => by cases b <;> simp <;> linarith
      sum_one := by simp [Fintype.sum_bool] }
  have hDY_gt_DZ : divFunc WZ false pstar < divFunc WY false pstar := by
    have hY := abs_le.mp (hTY t ht_pos.le ht_le1 htCY)
    have hZ := abs_le.mp (hTZ t ht_pos.le ht_le1 htCZ)
    have ht_gap : t * (CY + CZ) ≤ gap / 4 := by
      have h1 : t ≤ gap / (4 * (CY + CZ)) := (min_le_right _ _).trans (min_le_right _ _)
      calc t * (CY + CZ) ≤ (gap / (4 * (CY + CZ))) * (CY + CZ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ CY + CZ)
        _ = gap / 4 := by field_simp [(by positivity : CY + CZ ≠ 0)]
    have htsq : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have hdiff : t ^ 2 / 2 * gap - t ^ 3 * (CY + CZ) > 0 := by
      have : t ^ 3 * (CY + CZ) = t ^ 2 * (t * (CY + CZ)) := by ring
      nlinarith
    dsimp only [gap] at hdiff
    linarith [hY.1, hZ.2]
  have heq := theorem3_exact WY WZ false hstand hδ le_rfl (Or.inr (Or.inl ⟨rfl, pstar, hDY_gt_DZ⟩))
  -- Construct a feasible profile with `B_Y > 0`
  have hchiZ_pos : 0 < chi2 (dmcRow WZ true) (dmcRow WZ false) := by
    have hne : dmcRow WZ true ≠ dmcRow WZ false := by
      intro heq
      apply hstand.warden_nonRedundant
      have : (dmcRow WZ false).pmf = (dmcRow WZ true).pmf := congrArg ProbDist.pmf heq.symm
      rw [this]
      exact subset_convexHull ℝ _ ⟨⟨true, by decide⟩, rfl⟩
    have hnotall : ∃ z : Z, (dmcRow WZ true).pmf z ≠ (dmcRow WZ false).pmf z := by
      by_contra h; push Not at h; exact hne (probDist_ext h)
    obtain ⟨z0, hz0⟩ := hnotall
    have hq0_pos : 0 < (dmcRow WZ false).pmf z0 := by
      by_contra h; push Not at h
      have h0 : (dmcRow WZ false).pmf z0 = 0 := le_antisymm h ((dmcRow WZ false).nonneg z0)
      exact hz0 (by rw [hstand.warden_absCont true z0 h0, h0])
    unfold chi2
    calc (0 : ℝ) < ((dmcRow WZ true).pmf z0 - (dmcRow WZ false).pmf z0) ^ 2 / (dmcRow WZ false).pmf z0 :=
          div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hz0)) hq0_pos
      _ = (if (dmcRow WZ false).pmf z0 ≤ 0 then 0
           else ((dmcRow WZ true).pmf z0 - (dmcRow WZ false).pmf z0) ^ 2 / (dmcRow WZ false).pmf z0) := by
          rw [if_neg (not_le.mpr hq0_pos)]
      _ ≤ _ := Finset.single_le_sum
            (f := fun z => if (dmcRow WZ false).pmf z ≤ 0 then 0
              else ((dmcRow WZ true).pmf z - (dmcRow WZ false).pmf z) ^ 2 / (dmcRow WZ false).pmf z)
            (fun z _ => by split_ifs with hz; exact le_rfl; exact div_nonneg (sq_nonneg _) (lt_of_not_ge hz).le)
            (Finset.mem_univ z0)
  let t_act : ActiveX false := ⟨true, by decide⟩
  let w0 : ℝ := Real.sqrt (1 / chi2 (dmcRow WZ true) (dmcRow WZ false))
  have hw0_pos : 0 < w0 := Real.sqrt_pos.mpr (one_div_pos.mpr hchiZ_pos)
  let e0 : ProfileEntry Bool false :=
    { w := w0, w_nonneg := hw0_pos.le, t := t, t_nonneg := ht_pos.le, t_le_one := ht_le1, r := pointMass t_act }
  let π0 : Profile Bool false := [e0]
  have hG0 : GForm WZ false (bVec π0) ≤ 2 := by
    have hG_eq : GForm WZ false (bVec π0) = w0 ^ 2 * chi2 (dmcRow WZ true) (dmcRow WZ false) := by
      unfold GForm chi2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have huniv : (Finset.univ : Finset (ActiveX false)) = {t_act} := by
        ext ⟨x, hx⟩; cases x
        · exact absurd rfl hx
        · simp [t_act]
      have hb0 : bVec π0 t_act = w0 := by simp [bVec, π0, e0, pointMass]
      simp only [huniv, Finset.sum_singleton, hb0, dmcRow, t_act]
      by_cases hz : WZ.trans false z ≤ 0 <;> simp only [hz, ↓reduceIte] <;> ring
    rw [hG_eq, Real.sq_sqrt (one_div_nonneg.mpr hchiZ_pos.le)]
    field_simp [hchiZ_pos.ne']; norm_num
  have htoIn : activeMix false t ht_pos.le ht_le1 (pointMass t_act) = pstar := by
    apply probDist_ext; intro b; cases b
    · simp [activeMix, mixDist, pointMass, embedActive, pstar]
    · simp [activeMix, mixDist, pointMass, embedActive, pstar, t_act]
  have hBY0_pos : 0 < BFunc WY false π0 := by
    simp only [BFunc, π0, e0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      divRatio, if_neg ht_pos.ne', htoIn]
    have hDZ_nn : 0 ≤ divFunc WZ false pstar := klNats_nonneg _ _ (outDist_absCont WZ false hstand.warden_absCont pstar)
    exact mul_pos hw0_pos (div_pos (by linarith) ht_pos)
  have hBZ_le : BFunc WZ false π0 ≤ BFunc WY false π0 + 0 := by
    simp only [BFunc, π0, e0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      divRatio, if_neg ht_pos.ne', htoIn, add_zero]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hDY_gt_DZ.le ht_pos.le) hw0_pos.le
  have hLsl_pos : 0 < Lsl WY WZ false 0 :=
    hBY0_pos.trans_le (le_csSup (Lsl_bddAbove WY WZ false hstand 0) ⟨π0, hG0, hBZ_le, rfl⟩)
  exact ⟨by linarith, hdet0⟩

set_option maxHeartbeats 800000 in
/-- **Theorem 3, Part 3(b) (Degraded Wiretap Small-Key Capacity Slope, eq. (21)):**
    On a binary-input channel with `d_Y(1) < d_Z(1)`, `0 ≤ χ^2_Y < χ^2_Z`, and
    `χ^2_Y / χ^2_Z > d_Y(1) / d_Z(1)`, for every `ε > 0` there exists `k_0 > 0` such that
    for all `0 < k ≤ k_0`, `L_stoch^*(k) / k ≥ χ^2_Y / (χ^2_Z - χ^2_Y) - ε`, and
    `χ^2_Y / (χ^2_Z - χ^2_Y) > d_Y(1) / (d_Z(1) - d_Y(1))`. -/
theorem theorem3_stoch_degraded_slope {Y Z : Type*} [Fintype Y] [Fintype Z]
    (WY : DMC Bool Y) (WZ : DMC Bool Z)
    (hstand : SingleUserStanding WY WZ false)
    (hd : klNats (dmcRow WY true) (dmcRow WY false) < klNats (dmcRow WZ true) (dmcRow WZ false))
    (hchi : chi2 (dmcRow WY true) (dmcRow WY false) < chi2 (dmcRow WZ true) (dmcRow WZ false))
    (hratio : klNats (dmcRow WY true) (dmcRow WY false) / klNats (dmcRow WZ true) (dmcRow WZ false) <
              chi2 (dmcRow WY true) (dmcRow WY false) / chi2 (dmcRow WZ true) (dmcRow WZ false))
    {δ : ℝ} (hδ : 0 < δ) :
    let χY := chi2 (dmcRow WY true) (dmcRow WY false)
    let χZ := chi2 (dmcRow WZ true) (dmcRow WZ false)
    let dY := klNats (dmcRow WY true) (dmcRow WY false)
    let dZ := klNats (dmcRow WZ true) (dmcRow WZ false)
    (∀ ε > 0, ∃ k0 > 0, ∀ k : ℝ, 0 < k → k ≤ k0 →
      χY / (χZ - χY) - ε ≤ Lstoch WY WZ false δ k / k) ∧
    dY / (dZ - dY) < χY / (χZ - χY) := by
  intro χY χZ dY dZ
  have hχY_nn : 0 ≤ χY := by
    unfold χY chi2; refine Finset.sum_nonneg fun y _ => ?_; split_ifs with hy; exact le_rfl; exact div_nonneg (sq_nonneg _) (lt_of_not_ge hy).le
  have hχZ_pos : 0 < χZ := by linarith
  have hχdiff_pos : 0 < χZ - χY := by linarith
  have hdY_nn : 0 ≤ dY := klNats_nonneg _ _ (hstand.user_absCont true)
  have hdZ_pos : 0 < dZ := by linarith
  have hddiff_pos : 0 < dZ - dY := by linarith
  constructor
  · intro ε hε
    obtain ⟨CY, hCY_pos, hTY⟩ := binary_divFunc_taylor WY hstand.user_absCont
    obtain ⟨CZ, hCZ_pos, hTZ⟩ := binary_divFunc_taylor WZ hstand.warden_absCont
    -- Choose small `t > 0` so `f_Y(t) / (f_Z(t) - f_Y(t)) ≥ χY / (χZ - χY) - ε`
    let C : ℝ := CY + CZ
    have hC_pos : 0 < C := by positivity
    let t : ℝ := min (1 / 2) (min (1 / (2 * C))
      (min ((χZ - χY) / (4 * C)) (ε * (χZ - χY) ^ 2 / (4 * C * (χZ + 1)))))
    have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have htCY : t * CY ≤ 1 / 2 := by
      have h1 : t ≤ 1 / (2 * C) := (min_le_right _ _).trans (min_le_left _ _)
      calc t * CY ≤ (1 / (2 * C)) * C := mul_le_mul h1 (by linarith) hCY_pos.le (by positivity)
        _ = 1 / 2 := by field_simp [hC_pos.ne']
    have htCZ : t * CZ ≤ 1 / 2 := by
      have h1 : t ≤ 1 / (2 * C) := (min_le_right _ _).trans (min_le_left _ _)
      calc t * CZ ≤ (1 / (2 * C)) * C := mul_le_mul h1 (by linarith) hCZ_pos.le (by positivity)
        _ = 1 / 2 := by field_simp [hC_pos.ne']
    let p_t : ProbDist Bool :=
      { pmf := fun b => if b then t else 1 - t
        nonneg := fun b => by cases b <;> simp <;> linarith
        sum_one := by simp [Fintype.sum_bool] }
    set fY := divFunc WY false p_t / t
    set fZ := divFunc WZ false p_t / t
    have hY_bd := abs_le.mp (hTY t ht_pos.le ht_le1 htCY)
    have hZ_bd := abs_le.mp (hTZ t ht_pos.le ht_le1 htCZ)
    have hfY_ge : (t / 2) * χY - t ^ 2 * CY ≤ fY := by
      dsimp only [fY]; rw [le_div_iff₀ ht_pos]; nlinarith [hY_bd.1]
    have hfZ_le : fZ ≤ (t / 2) * χZ + t ^ 2 * CZ := by
      dsimp only [fZ]; rw [div_le_iff₀ ht_pos]; nlinarith [hZ_bd.2]
    have hfZ_ge : (t / 2) * χZ - t ^ 2 * CZ ≤ fZ := by
      dsimp only [fZ]; rw [le_div_iff₀ ht_pos]; nlinarith [hZ_bd.1]
    have hfY_le : fY ≤ (t / 2) * χY + t ^ 2 * CY := by
      dsimp only [fY]; rw [div_le_iff₀ ht_pos]; nlinarith [hY_bd.2]
    have htC_le : t * C ≤ (χZ - χY) / 4 := by
      have h1 : t ≤ (χZ - χY) / (4 * C) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      calc t * C ≤ ((χZ - χY) / (4 * C)) * C := mul_le_mul_of_nonneg_right h1 hC_pos.le
        _ = (χZ - χY) / 4 := by field_simp [hC_pos.ne']
    have hfdiff_pos : 0 < fZ - fY := by
      have : (t / 2) * (χZ - χY) - t ^ 2 * C ≤ fZ - fY := by dsimp only [C]; linarith
      have : t ^ 2 * C = t * (t * C) := by ring
      nlinarith
    have hfdiff_ge : (t / 4) * (χZ - χY) ≤ fZ - fY := by
      have : (t / 2) * (χZ - χY) - t ^ 2 * C ≤ fZ - fY := by dsimp only [C]; linarith
      have : t ^ 2 * C = t * (t * C) := by ring
      nlinarith
    have hslope_ge : χY / (χZ - χY) - ε ≤ fY / (fZ - fY) := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
      have hsub : χY / (χZ - χY) - fY / (fZ - fY) =
          (χY * (fZ - fY) - fY * (χZ - χY)) / ((χZ - χY) * (fZ - fY)) := by
        field_simp [hχdiff_pos.ne', hfdiff_pos.ne']
      rw [hsub, div_le_iff₀ (mul_pos hχdiff_pos hfdiff_pos)]
      have hnum : χY * (fZ - fY) - fY * (χZ - χY) ≤ t ^ 2 * C * χZ := by
        have h1 : fZ - fY ≤ (t / 2) * (χZ - χY) + t ^ 2 * C := by dsimp only [C]; linarith
        have h2 : χY * (fZ - fY) ≤ χY * ((t / 2) * (χZ - χY) + t ^ 2 * C) :=
          mul_le_mul_of_nonneg_left h1 hχY_nn
        have h3 : (χZ - χY) * ((t / 2) * χY - t ^ 2 * CY) ≤ (χZ - χY) * fY :=
          mul_le_mul_of_nonneg_left hfY_ge hχdiff_pos.le
        have h4 : χY * (t ^ 2 * C) + (χZ - χY) * (t ^ 2 * CY) ≤ t ^ 2 * C * χZ := by
          dsimp only [C]; nlinarith [sq_nonneg t, hCY_pos, hCZ_pos]
        linarith
      have ht_eps : t * C * (χZ + 1) ≤ ε * (χZ - χY) ^ 2 / 4 := by
        have h1 : t ≤ ε * (χZ - χY) ^ 2 / (4 * C * (χZ + 1)) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        have hpos' : 0 < C * (χZ + 1) := by positivity
        have := mul_le_mul_of_nonneg_right h1 hpos'.le
        have hrhs : ε * (χZ - χY) ^ 2 / (4 * C * (χZ + 1)) * (C * (χZ + 1)) = ε * (χZ - χY) ^ 2 / 4 := by
          field_simp [hC_pos.ne', (by linarith : χZ + 1 ≠ 0)]
        linarith
      calc χY * (fZ - fY) - fY * (χZ - χY)
          ≤ t ^ 2 * C * χZ := hnum
        _ ≤ t * (t * C * (χZ + 1)) := by nlinarith [sq_nonneg t, hC_pos, ht_pos]
        _ ≤ t * (ε * (χZ - χY) ^ 2 / 4) := mul_le_mul_of_nonneg_left ht_eps ht_pos.le
        _ = ε * ((χZ - χY) * ((t / 4) * (χZ - χY))) := by ring
        _ ≤ ε * ((χZ - χY) * (fZ - fY)) := by
            apply mul_le_mul_of_nonneg_left _ hε.le
            exact mul_le_mul_of_nonneg_left hfdiff_ge hχdiff_pos.le
    -- Now take `k0 = bmax * (fZ - fY) > 0`; for any `0 < k ≤ k0`, the single-entry profile
    -- `π_k = [(k / (fZ - fY), t, pointMass true)]` is feasible and achieves `B_Y = k * fY / (fZ - fY)`!
    let bmax : ℝ := Real.sqrt (2 / χZ)
    have hbmax_pos : 0 < bmax := Real.sqrt_pos.mpr (div_pos two_pos hχZ_pos)
    refine ⟨bmax * (fZ - fY), mul_pos hbmax_pos hfdiff_pos, fun k hk_pos hk_le => ?_⟩
    have heq := theorem3_exact WY WZ false hstand hδ hk_pos.le (Or.inl hk_pos)
    rw [heq]
    let t_act : ActiveX false := ⟨true, by decide⟩
    let w : ℝ := k / (fZ - fY)
    have hw_pos : 0 < w := div_pos hk_pos hfdiff_pos
    have hw_le : w ≤ bmax := (div_le_iff₀ hfdiff_pos).mpr hk_le
    let ek : ProfileEntry Bool false :=
      { w := w, w_nonneg := hw_pos.le, t := t, t_nonneg := ht_pos.le, t_le_one := ht_le1, r := pointMass t_act }
    let πk : Profile Bool false := [ek]
    have hGk : GForm WZ false (bVec πk) ≤ 2 := by
      have hG_eq : GForm WZ false (bVec πk) = w ^ 2 * χZ := by
        unfold GForm χZ chi2
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have huniv : (Finset.univ : Finset (ActiveX false)) = {t_act} := by
          ext ⟨x, hx⟩; cases x
          · exact absurd rfl hx
          · simp [t_act]
        have hbk : bVec πk t_act = w := by simp [bVec, πk, ek, pointMass]
        simp only [huniv, Finset.sum_singleton, hbk, dmcRow, t_act]
        by_cases hz : WZ.trans false z ≤ 0 <;> simp only [hz, ↓reduceIte] <;> ring
      rw [hG_eq]
      have hsq : w ^ 2 ≤ 2 / χZ := by
        calc w ^ 2 ≤ bmax ^ 2 := sq_le_sq' (by linarith) hw_le
          _ = 2 / χZ := Real.sq_sqrt (div_nonneg two_pos.le hχZ_pos.le)
      have := mul_le_mul_of_nonneg_right hsq hχZ_pos.le
      rwa [div_mul_cancel₀ _ hχZ_pos.ne'] at this
    have htoIn : activeMix false t ht_pos.le ht_le1 (pointMass t_act) = p_t := by
      apply probDist_ext; intro b; cases b
      · simp [activeMix, mixDist, pointMass, embedActive, p_t]
      · simp [activeMix, mixDist, pointMass, embedActive, p_t, t_act]
    have hBYk : BFunc WY false πk = w * fY := by
      simp [BFunc, πk, ek, divRatio, if_neg ht_pos.ne', htoIn, fY]
    have hBZk : BFunc WZ false πk = w * fZ := by
      simp [BFunc, πk, ek, divRatio, if_neg ht_pos.ne', htoIn, fZ]
    have hfeas : BFunc WZ false πk ≤ BFunc WY false πk + k := by
      rw [hBYk, hBZk]
      have hwk : w * (fZ - fY) = k := div_mul_cancel₀ k hfdiff_pos.ne'
      linarith
    have hLsl_ge : w * fY ≤ Lsl WY WZ false k :=
      le_csSup (Lsl_bddAbove WY WZ false hstand k) ⟨πk, hGk, hfeas, hBYk.symm⟩
    have hdiv_ge : fY / (fZ - fY) ≤ Lsl WY WZ false k / k := by
      rw [le_div_iff₀ hk_pos]
      have : fY / (fZ - fY) * k = w * fY := by dsimp only [w]; ring
      linarith
    linarith
  · -- Strict inequality `dY / (dZ - dY) < χY / (χZ - χY)` from `dY / dZ < χY / χZ`
    rw [div_lt_div_iff₀ hddiff_pos hχdiff_pos]
    have hcross : dY * χZ < χY * dZ := (div_lt_div_iff₀ hdZ_pos hχZ_pos).mp hratio
    linarith


end Theorem3

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
