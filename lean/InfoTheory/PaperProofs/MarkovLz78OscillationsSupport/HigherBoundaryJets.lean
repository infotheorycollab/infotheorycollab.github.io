module

public import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CoincidentRates
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! For pair coefficients decaying geometrically, use the first order
at which the rescaled derivative can grow exponentially. All derivatives
through two orders below it then extend continuously to the boundary.
An induction with the tangent map avoids a combinatorial chain rule. -/

public noncomputable section
open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private def tangentRelation (P : E → F) (x : E × E) := fderiv ℂ P x.1 x.2

private theorem tangent_analytic {x : E × E} {P : E → F} (hP : AnalyticAt ℂ P x.1) :
    AnalyticAt ℂ (tangentRelation P) x := by
  exact ContDiffAt.analyticAt ((hP.fderiv.comp analyticAt_fst).contDiffAt.clm_apply
    analyticAt_snd.contDiffAt)

private theorem tangent_vertical {x : E × E} {P : E → F} (hP : AnalyticAt ℂ P x.1)
    (v : E) : fderiv ℂ (tangentRelation P) x (0,v) = fderiv ℂ P x.1 v := by
  let f := fun t : ℂ => (x.1, x.2 + t • v)
  have hd : HasDerivAt f (0,v) 0 := by
    simpa only [one_smul] using (hasDerivAt_const (0 : ℂ) x.1).prodMk
      (((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add x.2)
  have he : f 0 = x := by simp [f]
  have ha := tangent_analytic hP (x := x)
  rw [← he] at ha
  have hh := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [he] at hh
  exact hh.unique ((fderiv ℂ P x.1).hasFDerivAt.comp_hasDerivAt 0
    (show HasDerivAt (fun t : ℂ => x.2 + t • v) v 0 by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add x.2))

/-- A differential annihilates a limit of the scaled derivative of order
k+2. The penultimate derivative may grow, provided its square is negligible
at the chosen scale. -/
theorem differential_kills_scaled_higher_derivative
    (k : ℕ) {P : E → F} {X : ℕ → ℂ → E} {x : ℕ → E} {v : E}
    {z : ℕ → ℂ} {b : ℕ → ℂ}
    (hP : AnalyticAt ℂ P (x 0)) (hb : Tendsto b atTop (𝓝 0))
    (hx : ∀ j ≤ k, Tendsto (fun n => X j (z n)) atTop (𝓝 (x j)))
    (hd : ∀ j ≤ k+1, ∀ᶠ n in atTop, ∀ᶠ w in 𝓝 (z n),
      HasDerivAt (X j) (X (j+1) w) w)
    (hv : ∀ᶠ n in atTop, ∀ᶠ w in 𝓝 (z n), P (X 0 w) = 0)
    (hs : Tendsto (fun n => b n • X (k+1) (z n)) atTop (𝓝 0))
    (ht : Tendsto (fun n => (b n * b n) • X (k+2) (z n)) atTop (𝓝 v)) :
    fderiv ℂ P (x 0) v = 0 := by
  induction k generalizing E with
  | zero =>
    refine differential_kills_scaled_second_derivative hP (hx 0 (by decide))
      (hd 0 (by decide)) ((hd 1 (by decide)).mono fun _ h => h.self_of_nhds.differentiableAt)
      hv hs (ht.congr' ?_)
    filter_upwards [hd 1 (by decide)] with n hn
    rw [hn.self_of_nhds.deriv]
  | succ k ih =>
    let Y := fun j w => (X j w, X (j+1) w)
    let y := fun j => (x j,x (j+1))
    rw [← tangent_vertical (x := y 0) hP]
    refine ih (X := Y) (x := y) (tangent_analytic hP) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      exact (hx j (by omega)).prodMk_nhds (hx (j+1) (by omega))
    · intro j hj
      filter_upwards [hd j (by omega),hd (j+1) (by omega)] with n hn hn'
      filter_upwards [hn,hn'] with w hw hw'
      exact hw.prodMk hw'
    · filter_upwards [hv,hd 0 (by omega),
        (hx 0 (by omega)).eventually hP.eventually_analyticAt] with n hn hn' ha
      filter_upwards [hn.eventually_nhds,hn',
        hn'.self_of_nhds.continuousAt.eventually ha.eventually_analyticAt] with w hw hdw hw'
      have hh := hw'.differentiableAt.hasFDerivAt.comp_hasDerivAt w hdw
      exact (hh.congr_of_eventuallyEq (show (fun _ => (0 : F)) =ᶠ[𝓝 w] P ∘ X 0 from
        hw.mono fun _ h => h.symm)).unique (hasDerivAt_const w 0)
    · have h := hb.smul (hx (k+1) (by omega))
      rw [zero_smul] at h
      exact h.prodMk_nhds hs
    · have h := hb.smul hs
      simp only [zero_smul,smul_smul] at h
      exact h.prodMk_nhds ht

section Radial

variable [NormedSpace ℝ E] {F₀ F₁ : ℝ → E} {Q t A : ℝ}

def rayRadius (Q t : ℝ) (n : ℕ) := t * (Q⁻¹)^n

private theorem ray_bounds (hQ : 1 < Q) (ht : 0 < t) (n : ℕ) :
    0 < rayRadius Q t (n+1) ∧ rayRadius Q t (n+1) ≤ rayRadius Q t n := by
  have hq := zero_lt_one.trans hQ
  unfold rayRadius
  rw [pow_succ,← mul_assoc]
  exact ⟨by positivity,mul_le_of_le_one_right (by positivity) (inv_lt_one_of_one_lt₀ hQ).le⟩

omit [NormedSpace ℂ E] [CompleteSpace E] in
private theorem ray_step (hQ : 1 < Q) (ht : 0 < t)
    (hd : ∀ x, 0 < x → HasDerivAt F₀ (F₁ x) x)
    (n : ℕ) (ha : 0 ≤ A)
    (h : ∀ x ∈ Set.Icc (rayRadius Q t (n+1)) (rayRadius Q t n), ‖F₁ x‖ ≤ A)
    {x} (hx : x ∈ Set.Icc (rayRadius Q t (n+1)) (rayRadius Q t n)) :
    dist (F₀ (rayRadius Q t n)) (F₀ x) ≤ A * rayRadius Q t n := by
  obtain ⟨hp,hm⟩ := ray_bounds hQ ht n
  have he := (convex_Icc (rayRadius Q t (n+1)) (rayRadius Q t n)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y (hy : y ∈ Set.Icc (rayRadius Q t (n+1)) (rayRadius Q t n)) => (hd y (hp.trans_le hy.1)).hasDerivWithinAt) h hx (Set.right_mem_Icc.mpr hm)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hx.2)] at he
  rw [dist_eq_norm]
  exact he.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (hp.le.trans hx.1)) ha)

def LinearRayBound (Q t : ℝ) (F : ℝ → E) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ x ∈ Set.Icc (rayRadius Q t (n+1)) (rayRadius Q t n),
    ‖F x‖ ≤ B * ((n : ℝ) + 1)

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem linearRayBound_of_top (hQ : 1 < Q) (ht : 0 < t)
    (hd : ∀ x, 0 < x → HasDerivAt F₀ (F₁ x) x)
    (ha : 0 ≤ A)
    (h : ∀ n : ℕ, ∀ x ∈ Set.Icc (rayRadius Q t (n+1)) (rayRadius Q t n),
      ‖F₁ x‖ ≤ A * Q^n) : LinearRayBound Q t F₀ := by
  let B := ‖F₀ t‖ + A * t
  have hq := zero_lt_one.trans hQ
  have hh (n : ℕ) (x) (hx : x ∈ Set.Icc (rayRadius Q t (n+1)) (rayRadius Q t n)) :
      ‖F₀ x‖ ≤ ‖F₀ (rayRadius Q t n)‖ + A * t := by
    have hd' := ray_step hQ ht hd n (by positivity) (h n) hx
    have he : A * Q^n * rayRadius Q t n = A*t := by
      unfold rayRadius
      rw [inv_pow];field_simp
    rw [he,dist_comm,dist_eq_norm] at hd'
    linarith [norm_le_norm_sub_add (F₀ x) (F₀ (rayRadius Q t n))]
  refine ⟨B, by unfold B; positivity,?_⟩
  intro n
  induction n with
  | zero =>
    intro x hx
    simpa [B,rayRadius] using hh 0 x hx
  | succ n ih =>
    intro x hx
    have hi := ih _ (Set.left_mem_Icc.mpr (ray_bounds hQ ht n).2)
    have he := hh _ x hx
    push_cast
    unfold B at *
    nlinarith [norm_nonneg (F₀ t)]

private theorem summable_linear_mul_pow {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable fun n : ℕ => ((n:ℝ)+1) * r^n := by
  simpa only [pow_one,add_mul,one_mul] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by rwa [Real.norm_of_nonneg hr])).add
      (summable_geometric_of_lt_one hr hr')

omit [NormedSpace ℂ E] in
theorem LinearRayBound.primitive (hQ : 1 < Q) (ht : 0 < t)
    (hd : ∀ x, 0 < x → HasDerivAt F₀ (F₁ x) x)
    (h : LinearRayBound Q t F₁) :
    LinearRayBound Q t F₀ ∧ ∃ v, Tendsto (fun n => F₀ (rayRadius Q t n)) atTop (𝓝 v) := by
  obtain ⟨B,hB,h⟩ := h
  have hq := zero_lt_one.trans hQ
  have hs := summable_linear_mul_pow (inv_pos.mpr hq).le (inv_lt_one_of_one_lt₀ hQ)
  constructor
  · obtain ⟨C,hC⟩ := hs.tendsto_atTop_zero.isBoundedUnder_le.bddAbove_range
    have hC' (n : ℕ) : ((n:ℝ)+1) * (Q⁻¹)^n ≤ C := hC ⟨n,rfl⟩
    have hc : 0 ≤ C := le_trans (by positivity) (hC' 0)
    apply linearRayBound_of_top hQ ht hd (A := B*C) (by positivity)
    intro n x hx
    refine (h n x hx).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hB
    have hl := hC' n
    rwa [inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos hq _)] at hl
  · apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_summable_dist
    refine Summable.of_nonneg_of_le (fun n => dist_nonneg) ?_ (hs.mul_left (B*t))
    intro n
    have hl := ray_step hQ ht hd n (by positivity) (h n)
      (Set.left_mem_Icc.mpr (ray_bounds hQ ht n).2)
    exact hl.trans_eq (by unfold rayRadius;ring)

end Radial

omit [CompleteSpace E] in
theorem LinearRayBound.small {Q t R : ℝ} {F₀ : ℝ → E}
    (h : LinearRayBound Q t F₀) (hQ : 1 < Q) (ht : 0 < t) (hR : 1 < R) :
    Tendsto (fun n => ((R⁻¹ : ℝ) : ℂ)^n • F₀ (rayRadius Q t n)) atTop (𝓝 0) := by
  obtain ⟨B,_,h⟩ := h
  have hR' := (inv_pos.mpr (zero_lt_one.trans hR)).le
  have hs := summable_linear_mul_pow hR' (inv_lt_one_of_one_lt₀ hR)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (hs.mul_left B).tendsto_atTop_zero
  intro n
  rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hR']
  exact (mul_le_mul_of_nonneg_left (h _ _ (Set.right_mem_Icc.mpr (ray_bounds hQ ht n).2))
    (pow_nonneg hR' n)).trans_eq (by ring)

omit [CompleteSpace E] in
private theorem ray_derivative {g : ℂ → E} {w v : ℂ} {a : E} (h : HasDerivAt g a (w + v)) :
    HasDerivAt (fun u => g (w + u)) a v := by
  simpa only [one_smul] using! h.scomp v ((hasDerivAt_id' v).const_add w)

/-- Only the top rate series needs a bound. Radial integration supplies
all the lower derivative bounds and limits at the required orders. -/
theorem kills_geometric_jet [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (k : ℕ) {P : E → F} {X : ℕ → ℂ → E}
    {x v : E} {w : ℂ} {Q t A R : ℝ} {σ : ℕ → ℕ}
    (hQ : 1 < Q) (ht : 0 < t) (hR : 1 < R) (hw : w.re = 0)
    (hσ : Tendsto σ atTop atTop)
    (hP : AnalyticAt ℂ P x)
    (hx : Tendsto (fun n => X 0 (w + (rayRadius Q t (σ n) : ℂ))) atTop (𝓝 x))
    (hd : ∀ j ≤ k+1, ∀ z : ℂ, 0 < z.re → HasDerivAt (X j) (X (j+1) z) z)
    (hv : ∀ᶠ n in atTop, ∀ᶠ z in 𝓝 (w + (rayRadius Q t (σ n) : ℂ)), P (X 0 z) = 0)
    (ha : 0 ≤ A)
    (hb : ∀ n : ℕ, ∀ u ∈ Set.Icc (rayRadius Q t (n+1)) (rayRadius Q t n),
      ‖X (k+2) (w + (u : ℂ))‖ ≤ A * Q^n)
    (hm : Tendsto (fun n => (((R⁻¹ : ℝ) : ℂ)^(σ n) * ((R⁻¹ : ℝ) : ℂ)^(σ n)) •
      X (k+2) (w + (rayRadius Q t (σ n) : ℂ))) atTop (𝓝 v)) :
    fderiv ℂ P x v = 0 := by
  let g := fun j (u : ℝ) => X j (w + (u : ℂ))
  have hh (j) (hj : j ≤ k+1) (u : ℝ) (hu : 0 < u) :
      HasDerivAt (g j) (g (j+1) u) u := by
    have h := ray_derivative (w := w) (v := u) (hd j hj _ (by simp [hw,hu]))
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_smul] using!
      h.scomp u Complex.ofRealCLM.hasDerivAt
  have hg (j : ℕ) (hj : j ≤ k+1) : LinearRayBound Q t (g j) := by
    induction hj using Nat.decreasingInduction with
    | self => exact linearRayBound_of_top hQ ht (hh _ le_rfl) ha hb
    | of_succ j hj ih => exact (ih.primitive hQ ht (hh j (by omega))).1
  have hl (j : ℕ) : ∃ y, j ≤ k → Tendsto (fun n => g j (rayRadius Q t (σ n))) atTop (𝓝 y) := by
    by_cases hj : j ≤ k
    · obtain ⟨y,hy⟩ := ((hg (j+1) (by omega)).primitive hQ ht (hh j (by omega))).2
      exact ⟨y,fun _ => hy.comp hσ⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose y hy using hl
  have he := tendsto_nhds_unique hx (hy 0 (Nat.zero_le _))
  rw [he] at hP ⊢
  have hR' : ‖((R⁻¹ : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr (zero_lt_one.trans hR)).le]
    exact inv_lt_one_of_one_lt₀ hR
  refine differential_kills_scaled_higher_derivative k (x := y) (X := X) (z := fun n =>
    w + (rayRadius Q t (σ n) : ℂ)) hP ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hR').comp hσ)
    hy ?_ hv (((hg _ le_rfl).small hQ ht hR).comp hσ) hm
  intro j hj
  refine Eventually.of_forall fun n => ?_
  have hz : 0 < (w + (rayRadius Q t (σ n) : ℂ)).re := by
    rw [Complex.add_re,hw,zero_add,Complex.ofReal_re]
    exact (ray_bounds hQ ht _).1.trans_le (ray_bounds hQ ht _).2
  exact (Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds hz)).mono
    fun z hz => hd j hj z hz


namespace GeometricJet

open Complex

variable {m : ℕ} {Q A B : ℝ} {b : Fin m → ℝ} {c : Fin m × ℤ → E}

@[expose] def rate (Q : ℝ) (b : Fin m → ℝ) (p : Fin m × ℤ) := b p.1 * Q^p.2

@[expose] def series (Q : ℝ) (b : Fin m → ℝ) (c : Fin m × ℤ → E) (z : ℂ) :=
  ∑' p, Complex.exp (-(rate Q b p : ℂ) * z) • c p

private def phase (Q : ℝ) (b : Fin m → ℝ) (w : ℂ) (n : ℕ) (p : Fin m × ℤ) :=
  Complex.exp (-((rate Q b p * Q^n : ℝ) : ℂ) * w)

private def shifted (Q A : ℝ) (b : Fin m → ℝ) (c : Fin m × ℤ → E)
    (w : ℂ) (n : ℕ) (p : Fin m × ℤ) :=
  phase Q b w n p • (((A^n)⁻¹ : ℝ) : ℂ) • c (p.1,p.2+n)

omit [CompleteSpace E] in
private theorem shifted_bound {w : ℂ} (hw : w.re = 0)
    (hA : 1 < A) (hc : ∀ p, ‖c p‖ ≤ B*A^p.2) (n : ℕ) (p : Fin m × ℤ) :
    ‖shifted Q A b c w n p‖ ≤ B * A^p.2 := by
  have ha := zero_lt_one.trans hA
  have hu : ‖phase Q b w n p‖ = 1 := by
    rw [phase,Complex.norm_exp,Complex.mul_re,Complex.neg_im,Complex.ofReal_im,hw]
    simp
  unfold shifted
  rw [norm_smul,hu,one_mul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (pow_pos ha _)]
  exact (hc _).trans_eq (by simp only [zpow_add₀ ha.ne',zpow_natCast];ring)

omit [CompleteSpace E] in
private theorem series_shift (hQ : 1 < Q) (w : ℂ) (n : ℕ) (t : ℝ) :
    (((A^n)⁻¹ : ℝ) : ℂ) • series Q b c (w + (rayRadius Q t n : ℂ)) =
      series Q b (shifted Q A b c w n) (t : ℂ) := by
  let e := (Equiv.refl (Fin m)).prodCongr (Equiv.addRight (n : ℤ))
  have hq := zero_lt_one.trans hQ
  unfold series
  rw [← e.tsum_eq,← tsum_const_smul'']
  refine tsum_congr fun p => ?_
  have he : rate Q b (e p) = rate Q b p * Q^n := by
    change b p.1 * Q^(p.2+(n:ℤ)) = _
    rw [zpow_add₀ hq.ne',zpow_natCast,← mul_assoc]
    rfl
  have hf : -((rate Q b p * Q^n : ℝ) : ℂ) * (w + (rayRadius Q t n : ℂ)) =
      -(rate Q b p : ℂ) * (t : ℂ) + -((rate Q b p * Q^n : ℝ) : ℂ) * w := by
    have hq' := Complex.ofReal_ne_zero.mpr hq.ne'
    unfold rayRadius
    push_cast
    rw [inv_pow];field_simp;ring
  rw [he,hf,Complex.exp_add,mul_smul,smul_comm,smul_comm _ (Complex.exp _)]
  rfl

@[expose] def major (Q A B : ℝ) (b : Fin m → ℝ) (a : ℝ) (p : Fin m × ℤ) :=
  Real.exp (-(a * rate Q b p)) * (B*A^p.2)

omit [CompleteSpace E] in
private theorem major_bound {a t : ℝ} (hQ : 1 < Q) (hb : ∀ i, 0 < b i)
    (hc : ∀ p, ‖c p‖ ≤ B*A^p.2) (hat : a ≤ t) (p : Fin m × ℤ) :
    ‖Complex.exp (-(rate Q b p : ℂ) * (t : ℂ)) • c p‖ ≤ major Q A B b a p := by
  have hr : 0 < rate Q b p := mul_pos (hb _) (zpow_pos (zero_lt_one.trans hQ) _)
  rw [norm_smul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,neg_mul,mul_comm _ t]
  exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hat hr.le)))
    (hc _) (norm_nonneg _) (Real.exp_pos _).le
omit [CompleteSpace E] in
private theorem shifted_converges [ProperSpace E]
    {w : ℂ} (hw : w.re = 0) (hA : 1 < A) (hc : ∀ p, ‖c p‖ ≤ B*A^p.2)
    {i : Fin m} {v : E} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (hv : Tendsto (fun n => (((A^(σ n))⁻¹ : ℝ) : ℂ) • c (i,σ n)) atTop (𝓝 v)) :
    ∃ (d : Fin m × ℤ → E) (u : ℂ) (φ : ℕ → ℕ), Tendsto φ atTop atTop ∧
      (∀ p, ‖d p‖ ≤ B*A^p.2) ∧ ‖u‖ = 1 ∧ d (i,0) = u • v ∧
      ∀ p, Tendsto (fun n => shifted Q A b c w (φ n) p) atTop (𝓝 (d p)) := by
  have hu (n : ℕ) : ‖phase Q b w n (i,0)‖ = 1 := by
    rw [phase,Complex.norm_exp,Complex.mul_re,Complex.neg_im,Complex.ofReal_im,hw]
    simp
  let K (p : Fin m × ℤ) := Metric.closedBall (0 : E) (B*A^p.2)
  have hk := (isCompact_univ_pi (s := K) fun p => isCompact_closedBall _ _).prod
    (isCompact_sphere (0 : ℂ) 1)
  let f n := (shifted Q A b c w (σ n),phase Q b w (σ n) (i,0))
  have hm (n : ℕ) : f n ∈ Set.pi Set.univ K ×ˢ Metric.sphere (0 : ℂ) 1 := by
    refine ⟨fun p _ => Metric.mem_closedBall.mpr ?_,Metric.mem_sphere.mpr ?_⟩
    · rw [dist_zero_right]
      exact shifted_bound hw hA hc _ _
    · rw [dist_zero_right]; exact hu _
  obtain ⟨⟨d,u⟩,⟨hd,hu'⟩,φ,hφ,hf⟩ := hk.tendsto_subseq hm
  have he (p) := tendsto_pi_nhds.mp hf.fst_nhds p
  refine ⟨d,u,σ ∘ φ,hσ.comp hφ.tendsto_atTop,fun p => ?_,?_,?_,he⟩
  · simpa [K,Metric.mem_closedBall] using hd p (Set.mem_univ _)
  · simpa [Metric.mem_sphere] using hu'
  · refine tendsto_nhds_unique (he (i,0)) ?_
    exact (hf.snd_nhds.smul (hv.comp hφ.tendsto_atTop)).congr'
      (Eventually.of_forall fun n => by simp only [f,Function.comp_apply,shifted,zero_add])

omit [CompleteSpace E] in
theorem upper_bound (hQ : 1 < Q) (hA : 1 < A) (ha : A ≤ Q)
    (hb : ∀ i, 0 < b i) (hc : ∀ p, ‖c p‖ ≤ B*A^p.2)
    {w : ℂ} (hw : w.re = 0) {t : ℝ}
    (hs : Summable (major Q A B b (t*Q⁻¹))) (n : ℕ)
    {x : ℝ} (hx : rayRadius Q t (n+1) ≤ x) :
    ‖series Q b c (w + (x : ℂ))‖ ≤ (∑' p, major Q A B b (t*Q⁻¹) p)*Q^n := by
  have hq := zero_lt_one.trans hQ
  have ha' := zero_lt_one.trans hA
  let u := x * Q^n
  have hu : t*Q⁻¹ ≤ u := by
    unfold rayRadius at hx
    rw [pow_succ',← mul_assoc,inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos hq _)] at hx
    exact hx
  have he : rayRadius Q u n = x := by
    unfold rayRadius u
    rw [inv_pow,mul_assoc,mul_inv_cancel₀ (pow_pos hq _).ne',mul_one]
  have hh := major_bound hQ hb (shifted_bound (Q := Q) (b := b) hw hA hc n) hu
  have hsum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hh hs
  have hle := (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hh hs)
  have hnn := (norm_nonneg _).trans hle
  change ‖series Q b (shifted Q A b c w n) (u : ℂ)‖ ≤ _ at hle
  rw [← series_shift hQ,he,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (pow_pos ha' _)] at hle
  refine hle.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha'.le ha _) hnn

/-- Differential extraction at arbitrary geometric amplitudes. The
coefficient vector v is chosen before the boundary point w. Only the
unit phase and other coefficients can depend on that point. -/
theorem extraction [ProperSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (k : ℕ) (hQ : 1 < Q) (hA : 1 < A) (ha : A ≤ Q)
    (hb : ∀ i, 0 < b i) (hc : ∀ p, ‖c p‖ ≤ B*A^p.2)
    (hs : ∀ a : ℝ, 0 < a → Summable (major Q A B b a))
    {i : Fin m} {v : E} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (hv : Tendsto (fun n => (((A^(σ n))⁻¹ : ℝ) : ℂ) • c (i,σ n)) atTop (𝓝 v))
    {X : ℕ → ℂ → E} {x : E} {w : ℂ} (hw : w.re = 0)
    (hx : ContinuousWithinAt (X 0) {z | 0 ≤ z.re} w)
    (hx' : X 0 w = x)
    (hd : ∀ j ≤ k+1, ∀ z : ℂ, 0 < z.re → HasDerivAt (X j) (X (j+1) z) z)
    (hX : ∀ z : ℂ, 0 < z.re → X (k+2) z = series Q b c z)
    {P : E → F} (hP : AnalyticAt ℂ P x)
    (hvan : ∀ᶠ z in 𝓝 w, 0 < z.re → P (X 0 z) = 0) :
    ∃ (d : Fin m × ℤ → E) (u : ℂ), (∀ p, ‖d p‖ ≤ B*A^p.2) ∧ ‖u‖ = 1 ∧
      d (i,0) = u • v ∧ ∀ t : ℝ, 1 ≤ t → fderiv ℂ P x (series Q b d (t : ℂ)) = 0 := by
  obtain ⟨d,u,φ,hφ,hd',hu,hdu,hl⟩ := shifted_converges (Q := Q) (b := b) hw hA hc hσ hv
  refine ⟨d,u,hd',hu,hdu,?_⟩
  intro t ht
  have hq := zero_lt_one.trans hQ
  have ht' := zero_lt_one.trans_le ht
  let z := fun n => w + (rayRadius Q t (φ n) : ℂ)
  have hz (n) : 0 < (z n).re := by
    simp only [z,Complex.add_re,hw,zero_add,Complex.ofReal_re,rayRadius]
    positivity
  have hz' : Tendsto z atTop (𝓝 w) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr hq).le
      (inv_lt_one_of_one_lt₀ hQ)).comp hφ
    simpa only [Function.comp_def,mul_zero,Complex.ofReal_zero,add_zero] using!
      ((Complex.continuous_ofReal.tendsto _).comp (hh.const_mul t)).const_add w
  have htX : Tendsto (fun n => X 0 (z n)) atTop (𝓝 x) := by
    rw [← hx']
    exact hx.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hz',Eventually.of_forall fun n => (hz n).le⟩)
  let M := ∑' p, major Q A B b (t*Q⁻¹) p
  have hb' (n) {a} (haa : rayRadius Q t (n+1) ≤ a) :=
    upper_bound hQ hA ha hb hc hw (hs _ (mul_pos ht' (inv_pos.mpr hq))) n haa
  have hm : 0 ≤ M := by
    have hh := (norm_nonneg _).trans (hb' 0 le_rfl)
    simpa [M] using hh
  refine kills_geometric_jet k hQ ht' (R := Real.sqrt A) (by simpa using Real.sqrt_lt_sqrt zero_le_one hA) hw hφ hP htX hd ?_ hm ?_ ?_
  · filter_upwards [hz'.eventually hvan.eventually_nhds] with n hn
    filter_upwards [hn,Complex.continuous_re.continuousAt.eventually
      (Ioi_mem_nhds (hz n))] with y hy hy'
    exact hy hy'
  · intro n a hai
    rw [hX _ (by
      simp only [Complex.add_re,hw,zero_add,Complex.ofReal_re]
      exact (ray_bounds hQ ht' _).1.trans_le hai.1)]
    exact hb' n hai.1
  · have he : Tendsto (fun n => series Q b (shifted Q A b c w (φ n)) (t : ℂ))
        atTop (𝓝 (series Q b d (t : ℂ))) := by
      apply tendsto_tsum_of_dominated_convergence (hs t ht')
      · exact fun p => (hl p).const_smul _
      · exact Eventually.of_forall fun n => major_bound hQ hb (shifted_bound hw hA hc _) le_rfl
    refine he.congr' (Eventually.of_forall fun n => ?_)
    have hn := hX _ (hz n)
    dsimp only [z] at hn ⊢
    rw [hn,← series_shift hQ,← mul_pow,← Complex.ofReal_mul,
      ← mul_inv,Real.mul_self_sqrt (zero_lt_one.trans hA).le,← Complex.ofReal_pow,inv_pow]

end GeometricJet
end InfoTheory.PaperProofs.MarkovLz78Oscillations
