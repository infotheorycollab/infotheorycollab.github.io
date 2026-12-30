import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.LowSnrDesingularized
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dual.Defs

/-! Real-analytic unique sphere maximizer branch and strict radial concavity for Theorem 5. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter Real Set
open scoped Topology

variable {n r : ℕ}

private theorem analyticAt_sqrt_one : AnalyticAt ℝ Real.sqrt 1 := by
  have hlog : AnalyticAt ℝ (fun x : ℝ => (1 / 2 : ℝ) * Real.log x) 1 :=
    analyticAt_const.fun_mul (analyticAt_id.log zero_lt_one)
  have h : AnalyticAt ℝ (fun x : ℝ => Real.exp ((1 / 2 : ℝ) * Real.log x)) 1 :=
    (analyticAt_rexp (x := 0)).comp_of_eq hlog (by simp)
  refine h.congr ?_
  filter_upwards [Ioi_mem_nhds zero_lt_one] with x hx
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, mul_comm]

private theorem rowReadout_add (h x y : Fin n → ℝ) :
    rowReadout h (x + y) = rowReadout h x + rowReadout h y := by
  simp [rowReadout, mul_add, Finset.sum_add_distrib]

private theorem dot_self_eq_inputPower (x : Fin n → ℝ) :
    ∑ j, x j * x j = inputPower x := by
  unfold inputPower
  exact Finset.sum_congr rfl fun j _ => (sq (x j)).symm

private theorem inputPower_add_smul (x y : Fin n → ℝ) (t : ℝ) :
    inputPower (x + t • y) =
      inputPower x + 2 * t * (∑ j, x j * y j) + t ^ 2 * inputPower y := by
  simp only [inputPower, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sq, mul_pow,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem inputPower_smul_eq (t : ℝ) (x : Fin n → ℝ) :
    inputPower (t • x) = t ^ 2 * inputPower x := by
  simp only [inputPower, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- First-order stationarity of the top singular direction `v₁` on `v₁^⊥`. -/
theorem top_singular_orth_stationarity (H : Fin r → Fin n → ℝ) {σ₁ : ℝ}
    (hH : ∀ x, (∑ i, rowReadout (H i) x ^ 2) ≤ σ₁ ^ 2 * inputPower x)
    {v₁ : Fin n → ℝ} (hv₁ : inputPower v₁ = 1)
    (htop : (∑ i, rowReadout (H i) v₁ ^ 2) = σ₁ ^ 2)
    (w : Fin n → ℝ) (hw : ∑ j, v₁ j * w j = 0) :
    ∑ i, rowReadout (H i) v₁ * rowReadout (H i) w = 0 := by
  let A := ∑ i, rowReadout (H i) v₁ * rowReadout (H i) w
  let B := (∑ i, rowReadout (H i) w ^ 2) - σ₁ ^ 2 * inputPower w
  let f : ℝ → ℝ := fun t => 2 * A * t + B * t ^ 2
  have hf_le : ∀ t : ℝ, f t ≤ 0 := by
    intro t
    have h1 := hH (v₁ + t • w)
    have hpow : inputPower (v₁ + t • w) = 1 + t ^ 2 * inputPower w := by
      rw [inputPower_add_smul, hv₁, hw, mul_zero, add_zero]
    have hrow : ∑ i, rowReadout (H i) (v₁ + t • w) ^ 2 =
        σ₁ ^ 2 + 2 * t * A + t ^ 2 * ∑ i, rowReadout (H i) w ^ 2 := by
      have hexp : ∀ i, rowReadout (H i) (v₁ + t • w) ^ 2 =
          rowReadout (H i) v₁ ^ 2 + 2 * t * (rowReadout (H i) v₁ * rowReadout (H i) w) +
            t ^ 2 * rowReadout (H i) w ^ 2 := by
        intro i
        rw [rowReadout_add, rowReadout_smul]
        ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, htop]
      rfl
    rw [hrow, hpow] at h1
    dsimp only [f, A, B]
    linarith
  have hmax : IsLocalMax f 0 :=
    Filter.Eventually.of_forall fun t => by simpa [f] using hf_le t
  have hderiv : HasDerivAt f (2 * A) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * A * t) (2 * A) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * A)
    have h2 : HasDerivAt (fun t : ℝ => B * t ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul B
    simpa [f] using h1.fun_add h2
  have h0 : 2 * A = 0 := by rw [← hderiv.deriv]; exact hmax.deriv_eq_zero
  linarith

/-- Strict spectral gap on `v₁^⊥` when the top singular value `σ₁ > 0` is simple. -/
theorem top_singular_spectral_gap (H : Fin r → Fin n → ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (hH : ∀ x, (∑ i, rowReadout (H i) x ^ 2) ≤ σ₁ ^ 2 * inputPower x)
    {v₁ : Fin n → ℝ} (hv₁ : inputPower v₁ = 1)
    (hsimple : ∀ u, inputPower u = 1 → (∑ i, rowReadout (H i) u ^ 2) = σ₁ ^ 2 → u = v₁ ∨ u = -v₁) :
    ∃ γ > 0, ∀ w : Fin n → ℝ, (∑ j, v₁ j * w j = 0) →
      (∑ i, rowReadout (H i) w ^ 2) ≤ (σ₁ ^ 2 - γ) * inputPower w := by
  let Sperp : Set (Fin n → ℝ) := {w | inputPower w = 1 ∧ ∑ j, v₁ j * w j = 0}
  by_cases hne : Sperp.Nonempty
  · have hclosed : IsClosed Sperp := by
      have hc1 : Continuous (inputPower (n := n)) := by unfold inputPower; fun_prop
      have hc2 : Continuous (fun w : Fin n → ℝ => ∑ j, v₁ j * w j) := by fun_prop
      exact (isClosed_eq hc1 continuous_const).inter (isClosed_eq hc2 continuous_const)
    have hbd : Bornology.IsBounded Sperp := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
      refine ⟨1, fun w hw => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      rw [Real.norm_eq_abs]
      have hsq : w j ^ 2 ≤ 1 := by
        calc w j ^ 2 ≤ ∑ k, w k ^ 2 :=
              Finset.single_le_sum (f := fun k => w k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
          _ = 1 := hw.1
      nlinarith [sq_abs (w j), abs_nonneg (w j)]
    have hcomp : IsCompact Sperp := Metric.isCompact_of_isClosed_isBounded hclosed hbd
    have hcont : Continuous (fun w : Fin n → ℝ => ∑ i, rowReadout (H i) w ^ 2) := by
      unfold rowReadout; fun_prop
    obtain ⟨w₀, hw₀S, hw₀max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
    have hlt : (∑ i, rowReadout (H i) w₀ ^ 2) < σ₁ ^ 2 := by
      have hle : (∑ i, rowReadout (H i) w₀ ^ 2) ≤ σ₁ ^ 2 := by
        simpa [hw₀S.1] using hH w₀
      refine lt_of_le_of_ne hle fun heq => ?_
      rcases hsimple w₀ hw₀S.1 heq with rfl | rfl
      · have h1 := hw₀S.2
        rw [dot_self_eq_inputPower, hv₁] at h1
        norm_num at h1
      · have h1 := hw₀S.2
        have hneg : ∑ j, v₁ j * (-v₁) j = -inputPower v₁ := by
          simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, dot_self_eq_inputPower]
        rw [hneg, hv₁] at h1
        norm_num at h1
    refine ⟨σ₁ ^ 2 - ∑ i, rowReadout (H i) w₀ ^ 2, sub_pos.mpr hlt, fun w hw => ?_⟩
    by_cases hw0 : w = 0
    · subst hw0; simp [rowReadout, inputPower]
    · have hpow_pos : 0 < inputPower w := by
        have hne_j : ∃ j, w j ≠ 0 := by
          by_contra h
          push Not at h
          exact hw0 (funext h)
        obtain ⟨j, hj⟩ := hne_j
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hj)
          (Finset.single_le_sum (f := fun k => w k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
      let t := (Real.sqrt (inputPower w))⁻¹
      have huS : t • w ∈ Sperp := by
        refine ⟨?_, ?_⟩
        · rw [inputPower_smul_eq]
          dsimp only [t]
          rw [inv_pow, Real.sq_sqrt hpow_pos.le, inv_mul_cancel₀ hpow_pos.ne']
        · simp only [Pi.smul_apply, smul_eq_mul]
          have : ∑ j, v₁ j * (t * w j) = t * ∑ j, v₁ j * w j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          rw [this, hw, mul_zero]
      have hmax : ∑ i, rowReadout (H i) (t • w) ^ 2 ≤ ∑ i, rowReadout (H i) w₀ ^ 2 := hw₀max huS
      have hscale : ∑ i, rowReadout (H i) (t • w) ^ 2 = t ^ 2 * ∑ i, rowReadout (H i) w ^ 2 := by
        simp only [rowReadout_smul, mul_pow, Finset.mul_sum]
      rw [hscale] at hmax
      have ht2 : t ^ 2 = (inputPower w)⁻¹ := by
        dsimp only [t]; rw [inv_pow, Real.sq_sqrt hpow_pos.le]
      rw [ht2] at hmax
      have hmul := mul_le_mul_of_nonneg_left hmax hpow_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul] at hmul
      linarith
  · refine ⟨σ₁ ^ 2, sq_pos_of_pos hσ₁, fun w hw => ?_⟩
    by_cases hw0 : w = 0
    · subst hw0; simp [rowReadout, inputPower]
    · exfalso
      have hpow_pos : 0 < inputPower w := by
        have hne_j : ∃ j, w j ≠ 0 := by
          by_contra h; push Not at h; exact hw0 (funext h)
        obtain ⟨j, hj⟩ := hne_j
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hj)
          (Finset.single_le_sum (f := fun k => w k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
      let t := (Real.sqrt (inputPower w))⁻¹
      refine hne ⟨t • w, ?_, ?_⟩
      · rw [inputPower_smul_eq]
        dsimp only [t]
        rw [inv_pow, Real.sq_sqrt hpow_pos.le, inv_mul_cancel₀ hpow_pos.ne']
      · simp only [Pi.smul_apply, smul_eq_mul]
        have : ∑ j, v₁ j * (t * w j) = t * ∑ j, v₁ j * w j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [this, hw, mul_zero]

private noncomputable def orthSubspace (v₁ : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {w | ∑ j, v₁ j * w j = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib] at ha hb ⊢
    linarith
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at ha ⊢
    have : ∑ j, v₁ j * (c * a j) = c * ∑ j, v₁ j * a j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, ha, mul_zero]

private noncomputable def orthProj (v₁ : Fin n → ℝ) (hv₁ : inputPower v₁ = 1) (u : Fin n → ℝ) :
    orthSubspace v₁ :=
  ⟨u - (∑ j, v₁ j * u j) • v₁, by
    change ∑ j, v₁ j * (u j - (∑ k, v₁ k * u k) * v₁ j) = 0
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h : ∑ j, v₁ j * ((∑ k, v₁ k * u k) * v₁ j) =
        (∑ k, v₁ k * u k) * ∑ j, v₁ j * v₁ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h, dot_self_eq_inputPower, hv₁, mul_one, sub_self]⟩

private noncomputable def hemisphereChart (v₁ : Fin n → ℝ) (w : orthSubspace v₁) : Fin n → ℝ :=
  Real.sqrt (1 - inputPower w.1) • v₁ + w.1

private theorem hemisphereChart_orthProj {v₁ : Fin n → ℝ} (hv₁ : inputPower v₁ = 1)
    {u : Fin n → ℝ} (hu : inputPower u = 1) (hdot : 0 ≤ ∑ j, v₁ j * u j) :
    hemisphereChart v₁ (orthProj v₁ hv₁ u) = u := by
  let c := ∑ j, v₁ j * u j
  have hpow : inputPower (orthProj v₁ hv₁ u).1 = 1 - c ^ 2 := by
    change inputPower (u - c • v₁) = 1 - c ^ 2
    rw [sub_eq_add_neg, ← neg_smul, inputPower_add_smul, hu, hv₁, neg_sq]
    have hsym : ∑ j, u j * v₁ j = c := Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hsym]
    ring
  unfold hemisphereChart
  rw [hpow, show 1 - (1 - c ^ 2) = c ^ 2 by ring, Real.sqrt_sq hdot]
  change c • v₁ + (u - c • v₁) = u
  abel

private theorem analyticAt_inputPower_orth (v₁ : Fin n → ℝ) :
    AnalyticAt ℝ (fun w : orthSubspace v₁ => inputPower w.1) 0 := by
  unfold inputPower
  apply Finset.analyticAt_fun_sum
  intro j _
  let eval : orthSubspace v₁ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (orthSubspace v₁).subtypeL
  exact (eval.analyticAt 0).pow 2

private theorem analyticAt_hemisphereChart (v₁ : Fin n → ℝ) :
    AnalyticAt ℝ (hemisphereChart v₁) 0 := by
  have hrad : AnalyticAt ℝ (fun w : orthSubspace v₁ => 1 - inputPower w.1) 0 :=
    analyticAt_const.sub (analyticAt_inputPower_orth v₁)
  have hsqrt : AnalyticAt ℝ (fun w : orthSubspace v₁ => Real.sqrt (1 - inputPower w.1)) 0 := by
    apply analyticAt_sqrt_one.comp_of_eq hrad
    simp [inputPower]
  exact (hsqrt.smul analyticAt_const).add ((orthSubspace v₁).subtypeL.analyticAt 0)

private theorem hemisphereChart_zero (v₁ : Fin n → ℝ) : hemisphereChart v₁ 0 = v₁ := by
  simp [hemisphereChart, inputPower]

private theorem hemisphereChart_unit {v₁ : Fin n → ℝ} (hv₁ : inputPower v₁ = 1)
    (w : orthSubspace v₁) (hw : inputPower w.1 ≤ 1) :
    inputPower (hemisphereChart v₁ w) = 1 := by
  unfold hemisphereChart
  have hcomm : Real.sqrt (1 - inputPower w.1) • v₁ + w.1 =
      Real.sqrt (1 - inputPower w.1) • v₁ + (1 : ℝ) • w.1 := by simp
  rw [hcomm, inputPower_add_smul, inputPower_smul_eq, hv₁, mul_one,
    Real.sq_sqrt (sub_nonneg.mpr hw)]
  have horth : ∑ j, (Real.sqrt (1 - inputPower w.1) • v₁) j * w.1 j = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    have : ∑ j, Real.sqrt (1 - inputPower w.1) * v₁ j * w.1 j =
        Real.sqrt (1 - inputPower w.1) * ∑ j, v₁ j * w.1 j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, w.2, mul_zero]
  rw [horth]
  ring

private noncomputable def rowReadoutCLM (H : Fin r → Fin n → ℝ) (i : Fin r) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin n, H i j • ContinuousLinearMap.proj j

private theorem rowReadoutCLM_apply (H : Fin r → Fin n → ℝ) (i : Fin r) (x : Fin n → ℝ) :
    rowReadoutCLM H i x = rowReadout (H i) x := by
  simp [rowReadoutCLM, rowReadout]

private noncomputable def blockTriangularEquiv {E V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L₁ : E →L[ℝ] W) (A : V ≃L[ℝ] W) :
    (E × V) ≃L[ℝ] (E × W) where
  toFun z := (z.1, L₁ z.1 + A z.2)
  invFun z := (z.1, A.symm (z.2 - L₁ z.1))
  left_inv z := Prod.ext rfl (by dsimp; simp)
  right_inv z := Prod.ext rfl (by dsimp; simp)
  map_add' x y := Prod.ext rfl (by dsimp; simp [add_add_add_comm])
  map_smul' c x := Prod.ext rfl (by dsimp; simp [smul_add])
  continuous_toFun := continuous_fst.prodMk
    ((L₁.continuous.comp continuous_fst).add (A.continuous.comp continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    (A.symm.continuous.comp (continuous_snd.sub (L₁.continuous.comp continuous_fst)))

private theorem isCompact_unitSphere (n : ℕ) :
    IsCompact {u : Fin n → ℝ | inputPower u = 1} := by
  have hclosed : IsClosed {u : Fin n → ℝ | inputPower u = 1} := by
    have hc : Continuous (inputPower (n := n)) := by unfold inputPower; fun_prop
    exact isClosed_eq hc continuous_const
  have hbd : Bornology.IsBounded {u : Fin n → ℝ | inputPower u = 1} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
    refine ⟨1, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [Real.norm_eq_abs]
    have hsq : u j ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun k => u k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (le_of_eq hu)
    nlinarith [sq_abs (u j), abs_nonneg (u j)]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbd

set_option maxHeartbeats 400000 in
/-- Real-analytic Implicit Function Theorem on the unit sphere: any jointly real-analytic
even perturbation `G(p, u)` of `‖H u‖² / π` around `(p₀, v₁)` (where `σ₁(H) > 0` is simple)
admits a unique real-analytic sphere-maximizer branch `uHat(p)` near `p₀` with `uHat(p₀) = v₁`,
and `±uHat(p)` are the unique global maximizers of `u ↦ G(p, u)` on `S^{n-1}` near `p₀`. -/
theorem analytic_sphere_maximizer_branch {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (H : Fin r → Fin n → ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (hH : ∀ x, (∑ i, rowReadout (H i) x ^ 2) ≤ σ₁ ^ 2 * inputPower x)
    {v₁ : Fin n → ℝ} (hv₁ : inputPower v₁ = 1)
    (htop : (∑ i, rowReadout (H i) v₁ ^ 2) = σ₁ ^ 2)
    (hsimple : ∀ u, inputPower u = 1 → (∑ i, rowReadout (H i) u ^ 2) = σ₁ ^ 2 → u = v₁ ∨ u = -v₁)
    {p₀ : E} {G : E × (Fin n → ℝ) → ℝ}
    (hG_ana : ∀ u : Fin n → ℝ, AnalyticAt ℝ G (p₀, u))
    (hG_even : ∀ p u, G (p, -u) = G (p, u))
    (hG_base : ∀ u : Fin n → ℝ, G (p₀, u) = (∑ i, rowReadout (H i) u ^ 2) / π) :
    ∃ uHat : E → (Fin n → ℝ),
      AnalyticAt ℝ uHat p₀ ∧
      uHat p₀ = v₁ ∧
      (∀ᶠ p in 𝓝 p₀,
        inputPower (uHat p) = 1 ∧
        (∀ u : Fin n → ℝ, inputPower u = 1 → G (p, u) ≤ G (p, uHat p)) ∧
        (∀ u : Fin n → ℝ, inputPower u = 1 → G (p, u) = G (p, uHat p) →
          u = uHat p ∨ u = -uHat p)) := by
  let V := orthSubspace v₁
  let φ : V → Fin n → ℝ := hemisphereChart v₁
  let Φ : E × V → ℝ := fun z => G (z.1, φ z.2)
  have hΦ_ana : AnalyticAt ℝ Φ (p₀, (0 : V)) := by
    have hsnd : AnalyticAt ℝ (fun z : E × V => z.2) (p₀, (0 : V)) := analyticAt_snd
    have hpair : AnalyticAt ℝ (fun z : E × V => (z.1, φ z.2)) (p₀, (0 : V)) :=
      analyticAt_fst.prod ((analyticAt_hemisphereChart v₁).comp_of_eq hsnd rfl)
    exact (hG_ana v₁).comp_of_eq hpair (Prod.ext rfl (hemisphereChart_zero v₁))
  let b := Module.finBasis ℝ V
  let d := Module.finrank ℝ V
  let F : E × V → (Fin d → ℝ) := fun z k => (fderiv ℝ Φ z) (0, b k)
  have hF_ana : AnalyticAt ℝ F (p₀, (0 : V)) := by
    refine AnalyticAt.pi fun k => ?_
    let ek : E × V := ((0 : E), b k)
    change AnalyticAt ℝ (fun z => (fderiv ℝ Φ z) ek) (p₀, (0 : V))
    exact ((ContinuousLinearMap.apply ℝ ℝ ek).analyticAt _).comp hΦ_ana.fderiv
  have hF_eq_partial : ∀ᶠ z : E × V in 𝓝 (p₀, (0 : V)),
      ∀ k : Fin d, F z k = fderiv ℝ (fun w : V => Φ (z.1, w)) z.2 (b k) := by
    filter_upwards [hΦ_ana.eventually_analyticAt] with z hz k
    have hdiff := hz.differentiableAt.hasFDerivAt
    have hin : HasFDerivAt (fun w : V => (z.1, w)) (ContinuousLinearMap.inr ℝ E V) z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    have hcomp : HasFDerivAt (fun w : V => Φ (z.1, w))
        ((fderiv ℝ Φ z).comp (ContinuousLinearMap.inr ℝ E V)) z.2 := by
      simpa only [Function.comp_def] using hdiff.comp z.2 hin
    rw [hcomp.fderiv]
    rfl
  have hΦ_base : ∀ᶠ w : V in 𝓝 (0 : V),
      Φ (p₀, w) = σ₁ ^ 2 / π + ((∑ i, rowReadout (H i) w.1 ^ 2) - σ₁ ^ 2 * inputPower w.1) / π := by
    have hcont : Continuous (fun w : V => inputPower w.1) :=
      (by unfold inputPower; fun_prop : Continuous (inputPower (n := n))).comp continuous_subtype_val
    have hball : ∀ᶠ w : V in 𝓝 (0 : V), inputPower w.1 < 1 := by
      have ht : Tendsto (fun w : V => inputPower w.1) (𝓝 (0 : V)) (𝓝 0) := by
        simpa [inputPower] using hcont.continuousAt (x := (0 : V)).tendsto
      exact (tendsto_order.1 ht).2 1 zero_lt_one
    filter_upwards [hball] with w hw
    dsimp only [Φ, φ]
    rw [hG_base]
    have hsum : ∑ i, rowReadout (H i) (hemisphereChart v₁ w) ^ 2 =
        (1 - inputPower w.1) * σ₁ ^ 2 + ∑ i, rowReadout (H i) w.1 ^ 2 := by
      have hexp : ∀ i, rowReadout (H i) (hemisphereChart v₁ w) ^ 2 =
          (1 - inputPower w.1) * rowReadout (H i) v₁ ^ 2 +
            2 * Real.sqrt (1 - inputPower w.1) * (rowReadout (H i) v₁ * rowReadout (H i) w.1) +
            rowReadout (H i) w.1 ^ 2 := by
        intro i
        unfold hemisphereChart
        rw [rowReadout_add, rowReadout_smul]
        have hsq : (Real.sqrt (1 - inputPower w.1)) ^ 2 = 1 - inputPower w.1 :=
          Real.sq_sqrt (sub_nonneg.mpr hw.le)
        nlinarith [hsq]
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, htop]
      rw [top_singular_orth_stationarity H hH hv₁ htop w.1 w.2, mul_zero, add_zero]
    rw [hsum]
    ring
  let bil : V →ₗ[ℝ] (V →ₗ[ℝ] ℝ) :=
    { toFun := fun w₁ =>
        { toFun := fun w₂ =>
            (2 / π) * ((∑ i, rowReadout (H i) w₁.1 * rowReadout (H i) w₂.1) -
              σ₁ ^ 2 * ∑ j, w₁.1 j * w₂.1 j)
          map_add' := fun u v => by
            simp only [Submodule.coe_add, rowReadout_add, Pi.add_apply, mul_add,
              Finset.sum_add_distrib]
            ring
          map_smul' := fun c u => by
            simp only [SetLike.val_smul, rowReadout_smul, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply]
            have h1 : ∑ i, rowReadout (H i) w₁.1 * (c * rowReadout (H i) u.1) =
                c * ∑ i, rowReadout (H i) w₁.1 * rowReadout (H i) u.1 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
            have h2 : ∑ j, w₁.1 j * (c * u.1 j) = c * ∑ j, w₁.1 j * u.1 j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            rw [h1, h2]; ring }
      map_add' := fun u v => by
        ext w₂
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
          rowReadout_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun c u => by
        ext w₂
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, SetLike.val_smul,
          rowReadout_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h1 : ∑ i, c * rowReadout (H i) u.1 * rowReadout (H i) w₂.1 =
            c * ∑ i, rowReadout (H i) u.1 * rowReadout (H i) w₂.1 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        have h2 : ∑ j, c * u.1 j * w₂.1 j = c * ∑ j, u.1 j * w₂.1 j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [h1, h2]; ring }
  let A_lin : V →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun w₁ k => bil w₁ (b k)
      map_add' := fun u v => by
        ext k; change (bil (u + v)) (b k) = (bil u) (b k) + (bil v) (b k); rw [map_add]; rfl
      map_smul' := fun c u => by
        ext k; change (bil (c • u)) (b k) = c * (bil u) (b k); rw [map_smul]; rfl }
  let A : V →L[ℝ] (Fin d → ℝ) := A_lin.toContinuousLinearMap
  obtain ⟨γ, hγ, hgap⟩ := top_singular_spectral_gap H hσ₁ hH hv₁ hsimple
  have hA_inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hzero_all : ∀ k : Fin d, bil w (b k) = 0 := fun k => congrFun hw k
    have hdiag : bil w w = 0 := by
      conv_lhs => arg 2; rw [← b.sum_repr w]
      rw [map_sum]
      exact Finset.sum_eq_zero fun k _ => by rw [map_smul, hzero_all k, smul_zero]
    have hval : bil w w = (2 / π) * ((∑ i, rowReadout (H i) w.1 ^ 2) - σ₁ ^ 2 * inputPower w.1) := by
      change (2 / π) * ((∑ i, rowReadout (H i) w.1 * rowReadout (H i) w.1) -
        σ₁ ^ 2 * ∑ j, w.1 j * w.1 j) = _
      simp only [← sq, inputPower]
    rw [hval] at hdiag
    have hpi : (0 : ℝ) < 2 / π := by positivity
    have hzero : (∑ i, rowReadout (H i) w.1 ^ 2) - σ₁ ^ 2 * inputPower w.1 = 0 := by nlinarith
    have hle := hgap w.1 w.2
    have hpow0 : inputPower w.1 = 0 := by
      have hnn : 0 ≤ inputPower w.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    ext j
    have hj : w.1 j ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f := fun k => w.1 k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (le_of_eq hpow0)
    exact sq_eq_zero_iff.mp (le_antisymm hj (sq_nonneg _))
  have hA_bij : Function.Bijective A.toLinearMap := by
    have hfin : Module.finrank ℝ V = Module.finrank ℝ (Fin d → ℝ) := by
      simp [d]
    exact ⟨hA_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hA_inj⟩
  let A_equiv : V ≃L[ℝ] (Fin d → ℝ) :=
    (LinearEquiv.ofBijective A.toLinearMap hA_bij).toContinuousLinearEquiv
  have hF_base : ∀ᶠ w : V in 𝓝 (0 : V), F (p₀, w) = A w := by
    have hpar : ∀ᶠ w : V in 𝓝 (0 : V), ∀ k : Fin d,
        F (p₀, w) k = fderiv ℝ (fun w' : V => Φ (p₀, w')) w (b k) :=
      ((continuous_const.prodMk continuous_id).continuousAt (x := (0 : V))).eventually hF_eq_partial
    have hbase_nhds : ∀ᶠ w : V in 𝓝 (0 : V),
        (fun w' : V => Φ (p₀, w')) =ᶠ[𝓝 w]
          (fun w' : V => σ₁ ^ 2 / π + ((∑ i, rowReadout (H i) w'.1 ^ 2) - σ₁ ^ 2 * inputPower w'.1) / π) :=
      eventually_eventually_nhds.mpr hΦ_base
    filter_upwards [hpar, hbase_nhds] with w hpw hbw
    ext k
    rw [hpw k, hbw.fderiv_eq]
    have h1 : HasFDerivAt (fun w' : V => ∑ i, rowReadout (H i) w'.1 ^ 2)
        (∑ i : Fin r, (2 * rowReadout (H i) w.1) •
          ((rowReadoutCLM H i).comp V.subtypeL)) w := by
      have heq : (fun w' : V => ∑ i, rowReadout (H i) w'.1 ^ 2) =
          fun w' => ∑ i, ((rowReadoutCLM H i).comp V.subtypeL w') *
            ((rowReadoutCLM H i).comp V.subtypeL w') := by
        ext w'; exact Finset.sum_congr rfl fun i _ => by simp [rowReadoutCLM_apply, sq]
      rw [heq]
      refine HasFDerivAt.fun_sum fun i _ => ?_
      have hL := ((rowReadoutCLM H i).comp V.subtypeL).hasFDerivAt (x := w)
      convert hL.mul hL using 1
      ext u; simp [rowReadoutCLM_apply]; ring
    have h2 : HasFDerivAt (fun w' : V => inputPower w'.1)
        (∑ j : Fin n, (2 * w.1 j) •
          ((ContinuousLinearMap.proj j).comp V.subtypeL)) w := by
      have heq : (fun w' : V => inputPower w'.1) =
          fun w' => ∑ j, ((ContinuousLinearMap.proj j).comp V.subtypeL w') *
            ((ContinuousLinearMap.proj j).comp V.subtypeL w') := by
        ext w'; exact Finset.sum_congr rfl fun j _ => by simp [sq]
      rw [heq]
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have hP := ((ContinuousLinearMap.proj j).comp V.subtypeL).hasFDerivAt (x := w)
      convert hP.mul hP using 1
      ext u; simp; ring
    have hd : HasFDerivAt
        (fun w' : V => σ₁ ^ 2 / π + ((∑ i, rowReadout (H i) w'.1 ^ 2) - σ₁ ^ 2 * inputPower w'.1) / π)
        (bil w).toContinuousLinearMap w := by
      have hfun_eq : (fun w' : V => σ₁ ^ 2 / π + ((∑ i, rowReadout (H i) w'.1 ^ 2) - σ₁ ^ 2 * inputPower w'.1) / π) =
          fun w' => σ₁ ^ 2 / π + π⁻¹ * ((∑ i, rowReadout (H i) w'.1 ^ 2) - σ₁ ^ 2 * inputPower w'.1) := by
        ext w'; ring
      rw [hfun_eq]
      have hsub := h1.fun_sub (h2.const_mul (σ₁ ^ 2))
      have hscaled := hsub.const_mul π⁻¹
      have htot := (hasFDerivAt_const (σ₁ ^ 2 / π) w).fun_add hscaled
      convert htot using 1
      ext u
      change (2 / π) * ((∑ i, rowReadout (H i) w.1 * rowReadout (H i) u.1) -
        σ₁ ^ 2 * ∑ j, w.1 j * u.1 j) = _
      simp only [zero_add, ContinuousLinearMap.coe_smul',
        Pi.smul_apply, ContinuousLinearMap.coe_sub',
        Pi.sub_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, rowReadoutCLM_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      have hs1 : ∑ i, 2 * rowReadout (H i) w.1 * rowReadout (H i) u.1 =
          2 * ∑ i, rowReadout (H i) w.1 * rowReadout (H i) u.1 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have hs2 : ∑ j, 2 * w.1 j * u.1 j = 2 * ∑ j, w.1 j * u.1 j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hs1, hs2]
      ring
    rw [hd.fderiv]
    rfl
  have hF0 : F (p₀, (0 : V)) = 0 := by
    have h0 := mem_of_mem_nhds hF_base
    simpa using h0
  -- Apply real-analytic Inverse Function Theorem to T(p, w) = (p, F(p, w))
  let T : E × V → E × (Fin d → ℝ) := fun z => (z.1, F z)
  have hTa : AnalyticAt ℝ T (p₀, (0 : V)) := analyticAt_fst.prod hF_ana
  let L_F := fderiv ℝ F (p₀, (0 : V))
  let L₁ : E →L[ℝ] (Fin d → ℝ) := L_F.comp (ContinuousLinearMap.inl ℝ E V)
  have hL₂ : L_F.comp (ContinuousLinearMap.inr ℝ E V) = A := by
    have h1 : HasFDerivAt (fun w : V => F (p₀, w)) (L_F.comp (ContinuousLinearMap.inr ℝ E V)) 0 := by
      have hin : HasFDerivAt (fun w : V => (p₀, w)) (ContinuousLinearMap.inr ℝ E V) 0 :=
        (hasFDerivAt_const p₀ 0).prodMk (hasFDerivAt_id 0)
      exact hF_ana.differentiableAt.hasFDerivAt.comp 0 hin
    have h2 : HasFDerivAt (fun w : V => F (p₀, w)) A 0 :=
      (A.hasFDerivAt (x := 0)).congr_of_eventuallyEq hF_base
    exact h1.unique h2
  let M_equiv := blockTriangularEquiv L₁ A_equiv
  have hTd : HasFDerivAt T M_equiv.toContinuousLinearMap (p₀, (0 : V)) := by
    have heq : (ContinuousLinearMap.fst ℝ E V).prod L_F = M_equiv.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro z
      apply Prod.ext
      · rfl
      · change L_F z = L₁ z.1 + A z.2
        have hz : z = (ContinuousLinearMap.inl ℝ E V) z.1 + (ContinuousLinearMap.inr ℝ E V) z.2 := by
          ext <;> simp
        conv_lhs => rw [hz, map_add]
        rw [← hL₂]
        rfl
    rw [← heq]
    exact hasFDerivAt_fst.prodMk hF_ana.differentiableAt.hasFDerivAt
  have hTd' : HasStrictFDerivAt T M_equiv.toContinuousLinearMap (p₀, (0 : V)) := by
    rw [← hTd.fderiv]
    exact hTa.hasStrictFDerivAt
  let E_homeo := hTd'.toOpenPartialHomeomorph T
  have hEs : (p₀, (0 : V)) ∈ E_homeo.source := hTd'.mem_toOpenPartialHomeomorph_source
  have hT0 : E_homeo (p₀, (0 : V)) = (p₀, 0) := by change T (p₀, 0) = _; simp [T, hF0]
  have hEt : (p₀, (0 : Fin d → ℝ)) ∈ E_homeo.target := hT0 ▸ E_homeo.map_source hEs
  have hsymm_ana : AnalyticAt ℝ E_homeo.symm (p₀, 0) := by
    rw [← hT0]
    exact E_homeo.analyticAt_symm' hEs hTa hTd.fderiv
  let wHat : E → V := fun p => (E_homeo.symm (p, 0)).2
  let uHat : E → Fin n → ℝ := fun p => φ (wHat p)
  have hwHat0 : wHat p₀ = 0 := by
    dsimp only [wHat]
    rw [← hT0, E_homeo.left_inv hEs]
  have hwHat_ana : AnalyticAt ℝ wHat p₀ :=
    analyticAt_snd.comp (hsymm_ana.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  have huHat_ana : AnalyticAt ℝ uHat p₀ :=
    (analyticAt_hemisphereChart v₁).comp_of_eq hwHat_ana hwHat0
  have huHat0 : uHat p₀ = v₁ := by dsimp only [uHat, φ]; rw [hwHat0, hemisphereChart_zero]
  -- Source neighborhood gives local uniqueness of critical points
  have hsource_nhds : E_homeo.source ∈ 𝓝 (p₀, (0 : V)) := E_homeo.open_source.mem_nhds hEs
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hsource_nhds
  obtain ⟨U_src, hU_src, W_src, hW_src, hUW_src⟩ := hsource_nhds
  have hFpar_nhds : {z : E × V | ∀ k : Fin d, F z k = fderiv ℝ (fun w : V => Φ (z.1, w)) z.2 (b k)} ∈
      𝓝 (p₀, (0 : V)) := hF_eq_partial
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hFpar_nhds
  obtain ⟨U_par, hU_par, W_par, hW_par, hUW_par⟩ := hFpar_nhds
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hW_src hW_par)
  let ρ := min (1 / 2 : ℝ) (ρ₀ / 2)
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (half_pos hρ₀_pos)
  have hρ_lt1 : ρ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hρ_ball : ∀ w : V, inputPower w.1 < ρ ^ 2 → w ∈ W_src ∩ W_par := by
    intro w hw
    apply hρ₀_sub
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖w‖ ≤ ρ := by
      change ‖w.1‖ ≤ ρ
      rw [pi_norm_le_iff_of_nonneg hρ_pos.le]
      intro j
      rw [Real.norm_eq_abs]
      have hj : w.1 j ^ 2 ≤ ρ ^ 2 :=
        (Finset.single_le_sum (f := fun k => w.1 k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hw.le
      nlinarith [sq_abs (w.1 j), abs_nonneg (w.1 j)]
    have hlt : ρ < ρ₀ := (min_le_right _ _).trans_lt (half_lt_self hρ₀_pos)
    exact hnorm.trans_lt hlt
  -- Compactness on S^{n-1} forces every global maximizer near {±v₁}
  let S : Set (Fin n → ℝ) := {u | inputPower u = 1}
  let K_far : Set (Fin n → ℝ) :=
    S ∩ {u | ρ ^ 2 / 2 ≤ inputPower (orthProj v₁ hv₁ u).1}
  have hK_closed : IsClosed K_far := by
    have hc1 : Continuous (inputPower (n := n)) := by unfold inputPower; fun_prop
    have hc2 : Continuous (fun u : Fin n → ℝ => inputPower (orthProj v₁ hv₁ u).1) := by
      unfold inputPower orthProj; fun_prop
    exact (isClosed_eq hc1 continuous_const).inter (isClosed_le continuous_const hc2)
  have hK_comp : IsCompact K_far :=
    (isCompact_unitSphere n).of_isClosed_subset hK_closed Set.inter_subset_left
  have hG_strict_far : ∀ u ∈ K_far, G (p₀, u) < G (p₀, v₁) := by
    intro u hu
    have hu1 : inputPower u = 1 := hu.1
    rw [hG_base u, hG_base v₁, htop]
    have hle : (∑ i, rowReadout (H i) u ^ 2) ≤ σ₁ ^ 2 := by simpa [hu1] using hH u
    have hlt : (∑ i, rowReadout (H i) u ^ 2) < σ₁ ^ 2 := by
      refine lt_of_le_of_ne hle fun heq => ?_
      rcases hsimple u hu1 heq with h1 | h2
      · have h0 : (orthProj v₁ hv₁ v₁).1 = 0 := by
          ext j; change v₁ j - (∑ k, v₁ k * v₁ k) * v₁ j = 0
          rw [dot_self_eq_inputPower, hv₁, one_mul, sub_self]
        have h2' : ρ ^ 2 / 2 ≤ inputPower (orthProj v₁ hv₁ u).1 := hu.2
        rw [h1, h0] at h2'
        simp [inputPower] at h2'
        linarith [sq_pos_of_pos hρ_pos]
      · have h0 : (orthProj v₁ hv₁ (-v₁)).1 = 0 := by
          ext j; change -v₁ j - (∑ k, v₁ k * (-v₁ k)) * v₁ j = 0
          have hneg : ∑ k, v₁ k * (-v₁ k) = -inputPower v₁ := by
            simp only [mul_neg, Finset.sum_neg_distrib, dot_self_eq_inputPower]
          rw [hneg, hv₁]
          ring
        have h2' : ρ ^ 2 / 2 ≤ inputPower (orthProj v₁ hv₁ u).1 := hu.2
        rw [h2, h0] at h2'
        simp [inputPower] at h2'
        linarith [sq_pos_of_pos hρ_pos]
    exact div_lt_div_of_pos_right hlt Real.pi_pos
  have hfar_ev : ∀ᶠ p in 𝓝 p₀, ∀ u ∈ K_far, G (p, u) < G (p, v₁) := by
    have hopen : ∀ u ∈ K_far, ∃ U ∈ 𝓝 p₀, ∃ V_u ∈ 𝓝 u,
        ∀ p ∈ U, ∀ u' ∈ V_u, G (p, u') < G (p, v₁) := by
      intro u hu
      have hc2 : ContinuousAt (fun q : E × (Fin n → ℝ) => G (q.1, v₁)) (p₀, u) :=
        ((hG_ana v₁).continuousAt).comp
          (f := fun q : E × (Fin n → ℝ) => (q.1, v₁))
          (continuous_fst.prodMk continuous_const).continuousAt
      have hcont : ContinuousAt (fun q : E × (Fin n → ℝ) => G q - G (q.1, v₁)) (p₀, u) :=
        (hG_ana u).continuousAt.sub hc2
      have hneg : G (p₀, u) - G (p₀, v₁) < 0 := sub_neg.mpr (hG_strict_far u hu)
      have hmem := hcont.preimage_mem_nhds (Iio_mem_nhds hneg)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
      obtain ⟨U, hU, V_u, hV_u, hsub⟩ := hmem
      exact ⟨U, hU, V_u, hV_u, fun p hp u' hu' => sub_neg.mp (hsub ⟨hp, hu'⟩)⟩
    choose U hU V_u hV_u hlt using hopen
    have hcov : K_far ⊆ ⋃ u : K_far, interior (V_u u.1 u.2) := fun u hu =>
      Set.mem_iUnion.mpr ⟨⟨u, hu⟩, mem_interior_iff_mem_nhds.mpr (hV_u u hu)⟩
    obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover (fun u : K_far => interior (V_u u.1 u.2))
      (fun _ => isOpen_interior) hcov
    have hU_inter : (⋂ u ∈ t, U u.1 u.2) ∈ 𝓝 p₀ :=
      (Filter.biInter_finset_mem t).mpr fun u _ => hU u.1 u.2
    filter_upwards [hU_inter] with p hp u hu
    obtain ⟨u₀, hu₀t, huV⟩ := Set.mem_iUnion₂.mp (ht hu)
    exact hlt u₀.1 u₀.2 p (Set.mem_iInter₂.mp hp u₀ hu₀t) u (interior_subset huV)
  -- Also G(p, ·) is continuous on S for p near p₀ (by compactness of S)
  have hcont_S : ∀ᶠ p in 𝓝 p₀, ContinuousOn (fun u => G (p, u)) S := by
    have hopen : ∀ u ∈ S, ∃ U ∈ 𝓝 p₀, ∃ V_u ∈ 𝓝 u,
        ∀ p ∈ U, ∀ u' ∈ V_u, ContinuousAt (fun x => G (p, x)) u' := by
      intro u _
      have hmem : {q : E × (Fin n → ℝ) | AnalyticAt ℝ G q} ∈ 𝓝 (p₀, u) :=
        (hG_ana u).eventually_analyticAt
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
      obtain ⟨U, hU, V_u, hV_u, hsub⟩ := hmem
      refine ⟨U, hU, V_u, hV_u, fun p hp u' hu' => ?_⟩
      exact (hsub ⟨hp, hu'⟩).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
    choose U hU V_u hV_u hca using hopen
    have hcov : S ⊆ ⋃ u : S, interior (V_u u.1 u.2) := fun u hu =>
      Set.mem_iUnion.mpr ⟨⟨u, hu⟩, mem_interior_iff_mem_nhds.mpr (hV_u u hu)⟩
    obtain ⟨t, ht⟩ := (isCompact_unitSphere n).elim_finite_subcover
      (fun u : S => interior (V_u u.1 u.2)) (fun _ => isOpen_interior) hcov
    have hU_inter : (⋂ u ∈ t, U u.1 u.2) ∈ 𝓝 p₀ :=
      (Filter.biInter_finset_mem t).mpr fun u _ => hU u.1 u.2
    filter_upwards [hU_inter] with p hp u hu
    obtain ⟨u₀, hu₀t, huV⟩ := Set.mem_iUnion₂.mp (ht hu)
    exact (hca u₀.1 u₀.2 p (Set.mem_iInter₂.mp hp u₀ hu₀t) u (interior_subset huV)).continuousWithinAt
  have htarget_ev : ∀ᶠ p in 𝓝 p₀, (p, (0 : Fin d → ℝ)) ∈ E_homeo.target :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (E_homeo.open_target.mem_nhds hEt)
  have hwHat_small : ∀ᶠ p in 𝓝 p₀, inputPower (wHat p).1 < ρ ^ 2 := by
    have hcont : ContinuousAt (fun p => inputPower (wHat p).1) p₀ :=
      ((by unfold inputPower; fun_prop : Continuous (inputPower (n := n))).comp
        continuous_subtype_val).continuousAt.comp hwHat_ana.continuousAt
    have ht : Tendsto (fun p => inputPower (wHat p).1) (𝓝 p₀) (𝓝 0) := by
      simpa [hwHat0, inputPower] using hcont.tendsto
    exact (tendsto_order.1 ht).2 (ρ ^ 2) (sq_pos_of_pos hρ_pos)
  refine ⟨uHat, huHat_ana, huHat0, ?_⟩
  filter_upwards [hU_src, hU_par, htarget_ev, hwHat_small, hfar_ev, hcont_S]
    with p hp_src hp_par hp_tgt hw_sm hfar hcontS
  have huHat_unit : inputPower (uHat p) = 1 :=
    hemisphereChart_unit hv₁ (wHat p) (hw_sm.le.trans (by nlinarith [hρ_pos, hρ_lt1]))
  have hE_right : E_homeo (E_homeo.symm (p, 0)) = (p, 0) := E_homeo.right_inv hp_tgt
  have hsymm_fst : (E_homeo.symm (p, 0)).1 = p := congrArg Prod.fst hE_right
  have hsymm_eq : E_homeo.symm (p, 0) = (p, wHat p) := Prod.ext hsymm_fst rfl
  have hT_wHat : T (p, wHat p) = (p, 0) := by
    change E_homeo (p, wHat p) = (p, 0)
    rw [← hsymm_eq]
    exact hE_right
  -- Any global maximizer u* on S must be ± uHat p
  have hmax_is_uHat : ∀ u : Fin n → ℝ, inputPower u = 1 →
      (∀ u' : Fin n → ℝ, inputPower u' = 1 → G (p, u') ≤ G (p, u)) →
      u = uHat p ∨ u = -uHat p := by
    intro u hu hmax
    have hnot_far : inputPower (orthProj v₁ hv₁ u).1 < ρ ^ 2 / 2 := by
      by_contra hge
      push Not at hge
      have hlt := hfar u ⟨hu, hge⟩
      linarith [hmax v₁ hv₁]
    -- Choose sign so that ∑ j, v₁ j * u' j ≥ 0
    suffices hpos_case : ∀ u' : Fin n → ℝ, inputPower u' = 1 →
        (∀ x : Fin n → ℝ, inputPower x = 1 → G (p, x) ≤ G (p, u')) →
        0 ≤ ∑ j, v₁ j * u' j →
        inputPower (orthProj v₁ hv₁ u').1 < ρ ^ 2 / 2 →
        u' = uHat p by
      by_cases hdot : 0 ≤ ∑ j, v₁ j * u j
      · exact Or.inl (hpos_case u hu hmax hdot hnot_far)
      · push Not at hdot
        have hneg_unit : inputPower (-u) = 1 := by simpa [inputPower] using hu
        have hneg_max : ∀ x : Fin n → ℝ, inputPower x = 1 → G (p, x) ≤ G (p, -u) := by
          intro x hx; rw [hG_even]; exact hmax x hx
        have hneg_dot : 0 ≤ ∑ j, v₁ j * (-u) j := by
          have : ∑ j, v₁ j * (-u) j = -(∑ j, v₁ j * u j) := by
            simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
          linarith
        have hneg_orth : inputPower (orthProj v₁ hv₁ (-u)).1 < ρ ^ 2 / 2 := by
          have heq : (orthProj v₁ hv₁ (-u)).1 = -(orthProj v₁ hv₁ u).1 := by
            ext j
            change -u j - (∑ k, v₁ k * (-u k)) * v₁ j = -(u j - (∑ k, v₁ k * u k) * v₁ j)
            have : ∑ k, v₁ k * (-u k) = -(∑ k, v₁ k * u k) := by
              simp only [mul_neg, Finset.sum_neg_distrib]
            rw [this]; ring
          simpa [inputPower, heq] using hnot_far
        have hres := hpos_case (-u) hneg_unit hneg_max hneg_dot hneg_orth
        exact Or.inr (by simpa using congrArg Neg.neg hres)
    intro u' hu' hmax' hdot' horth'
    let w := orthProj v₁ hv₁ u'
    have hw_lt : inputPower w.1 < ρ ^ 2 := by linarith [sq_pos_of_pos hρ_pos]
    have hw_mem := hρ_ball w hw_lt
    have hφw : φ w = u' := hemisphereChart_orthProj hv₁ hu' hdot'
    have hlocmax : IsLocalMax (fun w' : V => Φ (p, w')) w := by
      have hcont : Continuous (fun w' : V => inputPower w'.1) :=
        (by unfold inputPower; fun_prop : Continuous (inputPower (n := n))).comp continuous_subtype_val
      have hball : ∀ᶠ w' : V in 𝓝 w, inputPower w'.1 < 1 := by
        have ht : Tendsto (fun w' : V => inputPower w'.1) (𝓝 w) (𝓝 (inputPower w.1)) :=
          hcont.continuousAt.tendsto
        exact (tendsto_order.1 ht).2 1 (hw_lt.trans (by nlinarith [hρ_pos, hρ_lt1]))
      filter_upwards [hball] with w' hw'
      dsimp only [Φ]
      rw [hφw]
      exact hmax' (hemisphereChart v₁ w') (hemisphereChart_unit hv₁ w' hw'.le)
    have hFw0 : F (p, w) = 0 := by
      ext k
      have hpar := hUW_par (show (p, w) ∈ U_par ×ˢ W_par from ⟨hp_par, hw_mem.2⟩) k
      rw [hpar, hlocmax.fderiv_eq_zero]
      rfl
    have hTw : E_homeo (p, w) = (p, 0) := by change T (p, w) = (p, 0); simp [T, hFw0]
    have hpw_src : (p, w) ∈ E_homeo.source := hUW_src ⟨hp_src, hw_mem.1⟩
    have hpw_eq : (p, w) = (p, wHat p) := by
      rw [← E_homeo.left_inv hpw_src, hTw, hsymm_eq]
    have hw_eq : w = wHat p := congrArg Prod.snd hpw_eq
    rw [← hφw, hw_eq]
  -- Existence of global maximizer on compact nonempty S
  obtain ⟨uMax, huMaxS, huMax⟩ := (isCompact_unitSphere n).exists_isMaxOn ⟨v₁, hv₁⟩ hcontS
  have hval_eq : G (p, uMax) = G (p, uHat p) := by
    rcases hmax_is_uHat uMax huMaxS (fun u' hu' => huMax hu') with h1 | h2
    · rw [h1]
    · rw [h2, hG_even]
  refine ⟨huHat_unit, fun u hu => hval_eq ▸ huMax hu, fun u hu heq => ?_⟩
  exact hmax_is_uHat u hu (fun u' hu' => by rw [heq, ← hval_eq]; exact huMax hu')

/-- Strict radial concavity of `s ↦ s * B ((s, R), uHat (s, R))` on `[0, δ₂]` for all `R`
in a neighborhood of the uniform sign distribution `uniformSignDist r`. -/
theorem lowSnr_radial_strictConcave (H : Fin r → Fin n → ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (hH : ∀ x, (∑ i, rowReadout (H i) x ^ 2) ≤ σ₁ ^ 2 * inputPower x)
    {v₁ : Fin n → ℝ} (hv₁ : inputPower v₁ = 1)
    (htop : (∑ i, rowReadout (H i) v₁ ^ 2) = σ₁ ^ 2)
    {B : (ℝ × ((Fin r → Bool) → ℝ)) × (Fin n → ℝ) → ℝ}
    (hB_ana : ∀ u : Fin n → ℝ, AnalyticAt ℝ B ((0, uniformSignDist r), u))
    (hB_base : ∀ u : Fin n → ℝ, B ((0, uniformSignDist r), u) = (∑ i, rowReadout (H i) u ^ 2) / π)
    (hB_ds : deriv (fun s => B ((s, uniformSignDist r), v₁)) 0 =
      -((π - 1) / (3 * π ^ 2)) * ∑ i, rowReadout (H i) v₁ ^ 4)
    {uHat : ℝ × ((Fin r → Bool) → ℝ) → (Fin n → ℝ)}
    (huHat_ana : AnalyticAt ℝ uHat (0, uniformSignDist r))
    (huHat0 : uHat (0, uniformSignDist r) = v₁)
    (huHat_unit : ∀ᶠ p in 𝓝 (0, uniformSignDist r), inputPower (uHat p) = 1) :
    ∃ δ₂ > 0, ∃ U₂ ∈ 𝓝 (uniformSignDist r),
      ∀ R ∈ U₂, StrictConcaveOn ℝ (Icc 0 δ₂) (fun s => s * B ((s, R), uHat (s, R))) := by
  let U := uniformSignDist r
  let b : ℝ × ((Fin r → Bool) → ℝ) → ℝ := fun p => B (p, uHat p)
  have hb_ana : AnalyticAt ℝ b (0, U) :=
    (hB_ana v₁).comp_of_eq (analyticAt_id.prod huHat_ana) (Prod.ext rfl huHat0)
  -- Envelope theorem: deriv (fun s => b (s, U)) 0 = deriv (fun s => B ((s, U), v₁)) 0 < 0
  have hb_ds0 : deriv (fun s => b (s, U)) 0 =
      -((π - 1) / (3 * π ^ 2)) * ∑ i, rowReadout (H i) v₁ ^ 4 := by
    let γ : ℝ → Fin n → ℝ := fun s => uHat (s, U)
    have hγ_ana : AnalyticAt ℝ γ 0 :=
      huHat_ana.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hγ0 : γ 0 = v₁ := huHat0
    have hγ_unit : ∀ᶠ s in 𝓝 (0 : ℝ), inputPower (γ s) = 1 :=
      ((continuous_id.prodMk continuous_const).continuousAt (x := (0 : ℝ))).eventually huHat_unit
    -- Differentiate inputPower (γ s) = 1 at s = 0 to get ∑ j, v₁ j * deriv γ 0 j = 0
    have hγ_orth : ∑ j, v₁ j * deriv γ 0 j = 0 := by
      have hd1 : HasDerivAt (fun s => inputPower (γ s)) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hγ_unit
      have hd2 : HasDerivAt (fun s => inputPower (γ s)) (∑ j, 2 * v₁ j * deriv γ 0 j) 0 := by
        unfold inputPower
        refine HasDerivAt.fun_sum fun j _ => ?_
        have hcomp : HasDerivAt (fun s => γ s j) (deriv γ 0 j) 0 := by
          have hev := (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt (x := γ 0)
          exact (hev.comp_hasDerivAt 0 hγ_ana.differentiableAt.hasDerivAt)
        have heq : (fun s => γ s j ^ 2) = fun s => γ s j * γ s j := by ext s; ring
        rw [heq]
        have hsq := hcomp.fun_mul hcomp
        rw [hγ0] at hsq
        convert hsq using 1
        ring
      have h0 := hd2.unique hd1
      have hfac : ∑ j, 2 * v₁ j * deriv γ 0 j = 2 * ∑ j, v₁ j * deriv γ 0 j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      linarith
    -- Chain rule on s ↦ B ((s, U), γ s)
    have hB_diff := (hB_ana v₁).differentiableAt.hasFDerivAt
    have hB_diff' : HasFDerivAt B (fderiv ℝ B ((0, U), v₁)) ((0, U), γ 0) := by
      simpa only [hγ0, U] using hB_diff
    have hpair : HasDerivAt (fun s : ℝ => ((s, U), γ s)) (((1, 0), deriv γ 0)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => (s, U)) (1, 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) U)
      exact h1.prodMk hγ_ana.differentiableAt.hasDerivAt
    have hchain := hB_diff'.comp_hasDerivAt 0 hpair
    -- Split fderiv B ((0, U), v₁) ((1, 0), deriv γ 0)
    have hsplit : (fderiv ℝ B ((0, U), v₁)) (((1, 0), deriv γ 0)) =
        (fderiv ℝ B ((0, U), v₁)) (((1, 0), 0)) + (fderiv ℝ B ((0, U), v₁)) (((0, 0), deriv γ 0)) := by
      rw [← map_add]
      congr 1
      ext <;> simp
    have hpart1 : (fderiv ℝ B ((0, U), v₁)) (((1, 0), 0)) = deriv (fun s => B ((s, U), v₁)) 0 := by
      have hin : HasDerivAt (fun s : ℝ => ((s, U), v₁)) (((1, 0), 0)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) U)).prodMk
          (hasDerivAt_const (0 : ℝ) v₁)
      exact (hB_diff.comp_hasDerivAt 0 hin).deriv.symm
    have hpart2 : (fderiv ℝ B ((0, U), v₁)) (((0, 0), deriv γ 0)) = 0 := by
      have hin : HasDerivAt (fun t : ℝ => (((0 : ℝ), U), v₁ + t • deriv γ 0))
          ((((0 : ℝ), (0 : (Fin r → Bool) → ℝ)), deriv γ 0)) 0 := by
        have h1 : HasDerivAt (fun _ : ℝ => ((0 : ℝ), U)) ((0 : ℝ), (0 : (Fin r → Bool) → ℝ)) 0 :=
          hasDerivAt_const 0 _
        have h2 : HasDerivAt (fun t : ℝ => v₁ + t • deriv γ 0) (deriv γ 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (deriv γ 0)).const_add v₁
        exact h1.prodMk h2
      have hB_diff0 : HasFDerivAt B (fderiv ℝ B ((0, U), v₁)) (((0 : ℝ), U), v₁ + (0 : ℝ) • deriv γ 0) := by
        simpa [U] using hB_diff
      have hdA : HasDerivAt (fun t : ℝ => B (((0 : ℝ), U), v₁ + t • deriv γ 0))
          ((fderiv ℝ B ((0, U), v₁)) ((((0 : ℝ), 0), deriv γ 0))) 0 :=
        hB_diff0.comp_hasDerivAt 0 hin
      have hfun : (fun t : ℝ => B ((0, U), v₁ + t • deriv γ 0)) =
          fun t : ℝ => (∑ i, rowReadout (H i) (v₁ + t • deriv γ 0) ^ 2) / π := by
        ext t; exact hB_base _
      rw [hfun] at hdA
      have hdB : HasDerivAt (fun t : ℝ => (∑ i, rowReadout (H i) (v₁ + t • deriv γ 0) ^ 2) / π)
          ((2 / π) * ∑ i, rowReadout (H i) v₁ * rowReadout (H i) (deriv γ 0)) 0 := by
        have hsum : HasDerivAt (fun t : ℝ => ∑ i, rowReadout (H i) (v₁ + t • deriv γ 0) ^ 2)
            (∑ i, 2 * rowReadout (H i) v₁ * rowReadout (H i) (deriv γ 0)) 0 := by
          refine HasDerivAt.fun_sum fun i _ => ?_
          have hlin : HasDerivAt (fun t : ℝ => rowReadout (H i) (v₁ + t • deriv γ 0))
              (rowReadout (H i) (deriv γ 0)) 0 := by
            have heq : (fun t : ℝ => rowReadout (H i) (v₁ + t • deriv γ 0)) =
                fun t => rowReadout (H i) v₁ + t * rowReadout (H i) (deriv γ 0) := by
              ext t; rw [rowReadout_add, rowReadout_smul]
            rw [heq]
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (rowReadout (H i) (deriv γ 0))).const_add
              (rowReadout (H i) v₁)
          have heq2 : (fun t : ℝ => rowReadout (H i) (v₁ + t • deriv γ 0) ^ 2) =
              fun t => rowReadout (H i) (v₁ + t • deriv γ 0) * rowReadout (H i) (v₁ + t • deriv γ 0) := by
            ext t; ring
          rw [heq2]
          have hsq := hlin.fun_mul hlin
          simp only [zero_smul, add_zero] at hsq
          convert hsq using 1
          ring
        convert hsum.div_const π using 1
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      have heq := hdA.unique hdB
      rw [top_singular_orth_stationarity H hH hv₁ htop (deriv γ 0) hγ_orth, mul_zero] at heq
      exact heq
    have hderiv_b : deriv (fun s => b (s, U)) 0 = (fderiv ℝ B ((0, U), v₁)) (((1, 0), deriv γ 0)) :=
      hchain.deriv
    rw [hderiv_b, hsplit, hpart1, hpart2, add_zero, hB_ds]
  -- Show deriv (fun s => b (s, U)) 0 < 0
  have hsum4_pos : 0 < ∑ i, rowReadout (H i) v₁ ^ 4 := by
    have hne : ∃ i, rowReadout (H i) v₁ ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : ∑ i, rowReadout (H i) v₁ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [h i]; simp
      linarith [sq_pos_of_pos hσ₁, htop]
    obtain ⟨i₀, hi₀⟩ := hne
    exact lt_of_lt_of_le (by positivity : 0 < rowReadout (H i₀) v₁ ^ 4)
      (Finset.single_le_sum (f := fun i => rowReadout (H i) v₁ ^ 4)
        (fun i _ => by positivity) (Finset.mem_univ i₀))
  have hds0_neg : deriv (fun s => b (s, U)) 0 < 0 := by
    rw [hb_ds0]
    have hpi : 0 < (π - 1) / (3 * π ^ 2) := by
      have h3 : (1 : ℝ) < π := by linarith [Real.two_le_pi]
      positivity
    nlinarith
  -- Second derivative of s ↦ s * b (s, R) is 2 b_s(s, R) + s b_{ss}(s, R) < 0 near (0, U)
  let e1 : ℝ × ((Fin r → Bool) → ℝ) := (1, 0)
  let b1 : ℝ × ((Fin r → Bool) → ℝ) → ℝ := fun p => fderiv ℝ b p e1
  let b2 : ℝ × ((Fin r → Bool) → ℝ) → ℝ := fun p => fderiv ℝ b1 p e1
  have hb1_ana : AnalyticAt ℝ b1 (0, U) :=
    ((ContinuousLinearMap.apply ℝ ℝ e1).analyticAt _).comp hb_ana.fderiv
  have hb2_ana : AnalyticAt ℝ b2 (0, U) :=
    ((ContinuousLinearMap.apply ℝ ℝ e1).analyticAt _).comp hb1_ana.fderiv
  let g : ℝ × ((Fin r → Bool) → ℝ) → ℝ := fun p => 2 * b1 p + p.1 * b2 p
  have hg_cont : ContinuousAt g (0, U) :=
    (continuousAt_const.mul hb1_ana.continuousAt).add (continuous_fst.continuousAt.mul hb2_ana.continuousAt)
  have hb1_0 : b1 (0, U) = deriv (fun s => b (s, U)) 0 := by
    have hin : HasDerivAt (fun s : ℝ => (s, U)) e1 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) U)
    exact (hb_ana.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hin).deriv.symm
  have hg0 : g (0, U) < 0 := by
    dsimp only [g]; rw [zero_mul, add_zero, hb1_0]; linarith
  have hmem : {p : ℝ × ((Fin r → Bool) → ℝ) | AnalyticAt ℝ b p ∧ AnalyticAt ℝ b1 p ∧ g p < 0} ∈
      𝓝 (0, U) :=
    hb_ana.eventually_analyticAt.and (hb1_ana.eventually_analyticAt.and
      (hg_cont.preimage_mem_nhds (Iio_mem_nhds hg0)))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
  obtain ⟨S₀, hS₀, U₂, hU₂, hSU⟩ := hmem
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hS₀
  let δ₂ := ε / 2
  have hδ₂_pos : 0 < δ₂ := half_pos hε_pos
  refine ⟨δ₂, hδ₂_pos, U₂, hU₂, fun R hR => ?_⟩
  have hball_mem : ∀ s ∈ Icc (0 : ℝ) δ₂, (s, R) ∈ S₀ ×ˢ U₂ := fun s hs => by
    refine ⟨hε_sub ?_, hR⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt (half_lt_self hε_pos)
  have hd1 : ∀ s ∈ Icc (0 : ℝ) δ₂,
      HasDerivAt (fun t : ℝ => t * b (t, R)) (b (s, R) + s * b1 (s, R)) s := by
    intro s hs
    have hba := (hSU (hball_mem s hs)).1
    have hin : HasDerivAt (fun t : ℝ => (t, R)) e1 s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s R)
    have hdb : HasDerivAt (fun t : ℝ => b (t, R)) (b1 (s, R)) s := by
      simpa only [Function.comp_def] using hba.differentiableAt.hasFDerivAt.comp_hasDerivAt s hin
    simpa [one_mul] using (hasDerivAt_id s).fun_mul hdb
  have hd2 : ∀ s ∈ Icc (0 : ℝ) δ₂,
      HasDerivAt (fun t : ℝ => b (t, R) + t * b1 (t, R)) (g (s, R)) s := by
    intro s hs
    have hba := (hSU (hball_mem s hs)).1
    have hb1a := (hSU (hball_mem s hs)).2.1
    have hin : HasDerivAt (fun t : ℝ => (t, R)) e1 s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s R)
    have hdb : HasDerivAt (fun t : ℝ => b (t, R)) (b1 (s, R)) s := by
      simpa only [Function.comp_def] using hba.differentiableAt.hasFDerivAt.comp_hasDerivAt s hin
    have hdb1 : HasDerivAt (fun t : ℝ => b1 (t, R)) (b2 (s, R)) s := by
      simpa only [Function.comp_def] using hb1a.differentiableAt.hasFDerivAt.comp_hasDerivAt s hin
    have hmul : HasDerivAt (fun t : ℝ => t * b1 (t, R)) (1 * b1 (s, R) + s * b2 (s, R)) s :=
      (hasDerivAt_id s).fun_mul hdb1
    have hsum := hdb.fun_add hmul
    convert hsum using 1
    dsimp only [g]; ring
  have hderiv_eq : ∀ s ∈ Ioo (0 : ℝ) δ₂,
      deriv (fun t : ℝ => t * b (t, R)) s = b (s, R) + s * b1 (s, R) := fun s hs =>
    (hd1 s (Ioo_subset_Icc_self hs)).deriv
  have hderiv2_neg : ∀ s ∈ Ioo (0 : ℝ) δ₂,
      deriv (deriv (fun t : ℝ => t * b (t, R))) s < 0 := by
    intro s hs
    have hev : deriv (fun t : ℝ => t * b (t, R)) =ᶠ[𝓝 s] (fun t : ℝ => b (t, R) + t * b1 (t, R)) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hderiv_eq
    rw [hev.deriv_eq, (hd2 s (Ioo_subset_Icc_self hs)).deriv]
    exact (hSU (hball_mem s (Ioo_subset_Icc_self hs))).2.2
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 δ₂) ?_ ?_
  · exact fun s hs => (hd1 s hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    exact hderiv2_neg s hs

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``top_singular_orth_stationarity, ``top_singular_spectral_gap,
      ``analytic_sphere_maximizer_branch, ``lowSnr_radial_strictConcave] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
