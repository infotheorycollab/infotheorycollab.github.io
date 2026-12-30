import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.Basic
import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.ConstSeedEquiv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lemma 2 (Log-Concave Tail Cancellation) and Corollary 1 (Gaussian Scale-Mixture Doubling)

Formalizes:
- Lemma~\ref{lem:tail-cancel}, Part 1 (`tail_cancel_quantile`): unique quantile `t_L > 0`
  solving `Q(t_L) = exp(-L/8)`, `t_L ≥ 1/2`, and `Q(t_L + h) ≤ exp(-(L/(16 t_L)) h) Q(t_L)`.
- Lemma~\ref{lem:tail-cancel}, Part 2 (`tail_cancel_unmixed`): universal covariance and mean
  sensitivity `|vᵀ(V - V')v| ≤ (160ε/L) vᵀ V' v`, `|vᵀ(b - b')| ≤ (64ε t_L/L) √(vᵀ V' v)`.
- Lemma~\ref{lem:tail-cancel}, Part 3 (`tail_cancel_mixed`): scale-mixture extension with
  doubling parameter `κ ∈ (0, 1]` (`320ε/(κ L)` and `64ε t_L/(κ L)`).
- Corollary~\ref{cor:gsm-doubling} (`gsm_doubling`): universal `κ = 1/5` doubling for every
  Gaussian scale mixture via `Q_N(x) ≥ Q_N(x/2)^5` and Jensen's inequality.
-/

open scoped BigOperators NNReal Real Matrix MatrixOrder
open MeasureTheory ProbabilityTheory Set

namespace InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier

/-- Upper tail `Q(u) = Pr[e₁ᵀ Ξ > u]` of the first coordinate of `L_law`. -/
noncomputable def tailQ {d : ℕ} [NeZero d] (L_law : Measure (Vec d)) (u : ℝ) : ℝ :=
  L_law.real {x : Vec d | u < coord0 x}

/-- Negative log tail `ψ(u) = -log Q(u)`. -/
noncomputable def psi {d : ℕ} [NeZero d] (L_law : Measure (Vec d)) (u : ℝ) : ℝ :=
  -Real.log (tailQ L_law u)

/-- Standard 1D Gaussian upper tail `Q_N(x) = Pr[G₁ > x]`. -/
noncomputable def stdNormalTail (x : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).real (Ioi x)

/-- Spherical symmetry implies that for any vector `w : Vec d`, the 1D projection `wᵀ Ξ`
has the same distribution as `‖w‖₂ * (e₁ᵀ Ξ)`. -/
lemma map_dot_eq_mul_coord0 {d : ℕ} [NeZero d]
    {L_law : Measure (Vec d)} (hL_sym : IsSphericallySymmetric L_law) (w : Vec d) :
    Measure.map (fun x : Vec d => dot w x) L_law =
    Measure.map (fun x : Vec d => euclidNorm w * coord0 x) L_law := by
  by_cases hw : w = 0
  · subst hw
    simp [dot, euclidNorm, euclidNormSq]
  · set s : ℝ := euclidNorm w
    have hs_pos : 0 < s := lt_of_le_of_ne (euclidNorm_nonneg w)
      (Ne.symm (mt (euclidNorm_eq_zero_iff w).mp hw))
    set u : Vec d := s⁻¹ • w
    have hu_norm : euclidNormSq u = 1 := by
      have h1 : euclidNorm u = 1 := by
        dsimp only [u]
        rw [euclidNorm_smul, abs_of_pos (inv_pos.mpr hs_pos), inv_mul_cancel₀ hs_pos.ne']
      rw [← euclidNorm_sq u, h1, one_pow]
    -- Build rank-1 matrices M₁ (first column u) and M₂ (first column e₀) so M₁ᵀ M₁ = M₂ᵀ M₂
    let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    let M₁ : Mat d := Matrix.of fun i j => if j = i0 then u i else 0
    let M₂ : Mat d := Matrix.of fun i j => if j = i0 then stdBasis i0 i else 0
    -- Apply exists_orthogonal_mul_eq_of_mul_transpose_eq to M₁ᵀ and M₂ᵀ
    have hgram : M₁ᵀ * M₁ᵀᵀ = M₂ᵀ * M₂ᵀᵀ := by
      rw [Matrix.transpose_transpose, Matrix.transpose_transpose]
      ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, M₁, M₂, Matrix.of_apply]
      by_cases ha : a = i0 <;> by_cases hb : b = i0
      · subst ha; subst hb
        simp only [ite_true]
        have h1 : ∑ k : Fin d, u k * u k = 1 := by
          simpa [euclidNormSq, sq] using hu_norm
        have h2 : ∑ k : Fin d, stdBasis i0 k * stdBasis i0 k = 1 := by
          simp [stdBasis]
        rw [h1, h2]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    obtain ⟨U, hU_orth, hU_eq⟩ := exists_orthogonal_mul_eq_of_mul_transpose_eq M₁ᵀ M₂ᵀ hgram
    -- M₁ᵀ = M₂ᵀ * U means Uᵀ * M₂ = M₁, so Uᵀ *ᵥ e₀ = u, hence U *ᵥ u = e₀!
    have hUu : U.mulVec u = stdBasis i0 := by
      have htr := congrArg Matrix.transpose hU_eq
      rw [Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose] at htr
      -- htr : M₁ = Uᵀ * M₂; multiply on left by U (using U * Uᵀ = 1)
      have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hU_orth
      have hUM1 : U * M₁ = M₂ := by
        rw [htr, ← Matrix.mul_assoc, hUUt, Matrix.one_mul]
      ext i
      have hi := congrArg (fun M : Mat d => M i i0) hUM1
      simp only [Matrix.mul_apply, M₁, M₂, Matrix.of_apply, ite_true, mul_ite, mul_zero] at hi
      simpa [Matrix.mulVec, dotProduct] using hi
    -- Use spherical symmetry with Uᵀ (since Uᵀ is orthogonal and dot w (Uᵀ x) = s * dot (U u) x = s * coord0 x)
    have hUt_orth : IsOrthogonal Uᵀ := by
      unfold IsOrthogonal; rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hU_orth
    have hsym := hL_sym Uᵀ hUt_orth
    have hmeas_dot : Measurable (fun x : Vec d => dot w x) :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
    conv_lhs => rw [← hsym]
    rw [Measure.map_map hmeas_dot (measurable_mulVec Uᵀ)]
    have hfun : (fun x : Vec d => dot w x) ∘ (fun x : Vec d => Uᵀ.mulVec x) =
        fun x : Vec d => euclidNorm w * coord0 x := by
      funext x
      simp only [Function.comp_apply]
      have hw_eq : w = s • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      calc dot w (Uᵀ.mulVec x)
          = dot (s • u) (Uᵀ.mulVec x) := by rw [hw_eq]
        _ = s * dot (U.mulVec u) x := by rw [dot_smul_left, ← dot_mulVec_transpose]
        _ = euclidNorm w * coord0 x := by
            rw [hUu]; dsimp only [s]; congr 1
            unfold dot stdBasis coord0
            simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, i0]
    rw [hfun]

/-- Non-degeneracy (`L_law ≪ volume`) implies every coordinate hyperplane `{x | coord0 x = c}`
has measure `0`. -/
lemma measure_coord0_eq_zero {d : ℕ} [NeZero d]
    {L_law : Measure (Vec d)} (hL_nd : IsNonDegenerate L_law) (c : ℝ) :
    L_law {x : Vec d | coord0 x = c} = 0 := by
  refine hL_nd ?_
  -- Volume of {x : Fin d → ℝ | x i0 = c} is 0
  let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hpi : {x : Vec d | coord0 x = c} = Set.univ.pi (fun i : Fin d => if i = i0 then {c} else Set.univ) := by
    ext x
    simp only [mem_setOf_eq, coord0, mem_pi, mem_univ, forall_const]
    constructor
    · intro hx i; by_cases hi : i = i0
      · subst hi; simpa [i0] using hx
      · simp [hi]
    · intro h; simpa [i0] using h i0
  rw [hpi, volume_pi, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
  simp

/-- Symmetry and non-degeneracy give `Q(0) = 1 / 2`. -/
lemma tailQ_zero {d : ℕ} [NeZero d]
    {L_law : Measure (Vec d)} (hL_prob : IsProbabilityMeasure L_law)
    (hL_nd : IsNonDegenerate L_law) (hL_sym : IsSphericallySymmetric L_law) :
    tailQ L_law 0 = 1 / 2 := by
  have hneg_orth : IsOrthogonal (-1 : Mat d) := by
    unfold IsOrthogonal; simp
  have hsym := hL_sym (-1) hneg_orth
  have hpos_eq_neg : L_law {x : Vec d | 0 < coord0 x} = L_law {x : Vec d | coord0 x < 0} := by
    have hmeas : MeasurableSet {x : Vec d | 0 < coord0 x} :=
      measurableSet_lt measurable_const (measurable_pi_apply _)
    conv_lhs => rw [← hsym]
    rw [Measure.map_apply (measurable_mulVec (-1)) hmeas]
    congr 1; ext x
    simp [coord0, Matrix.neg_mulVec, Matrix.one_mulVec]
  have hzero : L_law {x : Vec d | coord0 x = 0} = 0 := measure_coord0_eq_zero hL_nd 0
  have hunion : ({x : Vec d | 0 < coord0 x} ∪ {x : Vec d | coord0 x < 0}) ∪
      {x : Vec d | coord0 x = 0} = Set.univ := by
    ext x; simp only [mem_union, mem_setOf_eq, mem_univ, iff_true]
    rcases lt_trichotomy (coord0 x) 0 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have hdisj1 : Disjoint {x : Vec d | 0 < coord0 x} {x : Vec d | coord0 x < 0} := by
    rw [Set.disjoint_left]; intro x h1 h2; linarith [mem_setOf_eq.mp h1, mem_setOf_eq.mp h2]
  have hdisj2 : Disjoint ({x : Vec d | 0 < coord0 x} ∪ {x : Vec d | coord0 x < 0})
      {x : Vec d | coord0 x = 0} := by
    rw [Set.disjoint_left]; rintro x (h1 | h1) h2 <;> linarith [mem_setOf_eq.mp h1, mem_setOf_eq.mp h2]
  have hm_lt : MeasurableSet {x : Vec d | coord0 x < 0} :=
    measurableSet_lt (measurable_pi_apply _) measurable_const
  have hm_eq : MeasurableSet {x : Vec d | coord0 x = 0} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hsum : (1 : ℝ) = tailQ L_law 0 + tailQ L_law 0 := by
    have h1 : L_law Set.univ = 1 := measure_univ
    rw [← hunion, measure_union hdisj2 hm_eq, measure_union hdisj1 hm_lt, hzero, add_zero,
        ← hpos_eq_neg] at h1
    have hto := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hto
    simpa [tailQ, Measure.real_def] using hto.symm
  linarith

/-- Log-concavity of `Q(u)`: `Q(λ u₁ + (1 - λ) u₂) ≥ Q(u₁)^λ * Q(u₂)^(1 - λ)`. -/
lemma tailQ_logConcave {d : ℕ} [NeZero d]
    {L_law : Measure (Vec d)} (hL_lc : IsLogConcaveMeasure L_law)
    (u₁ u₂ : ℝ) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    (tailQ L_law u₁) ^ lam * (tailQ L_law u₂) ^ (1 - lam) ≤
      tailQ L_law (lam * u₁ + (1 - lam) * u₂) := by
  refine hL_lc {x | u₁ < coord0 x} {x | u₂ < coord0 x} {x | lam * u₁ + (1 - lam) * u₂ < coord0 x}
    (measurableSet_lt measurable_const (measurable_pi_apply _))
    (measurableSet_lt measurable_const (measurable_pi_apply _))
    (measurableSet_lt measurable_const (measurable_pi_apply _)) h0 h1 ?_
  intro x hx y hy
  simp only [mem_setOf_eq, coord0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  nlinarith

/-- Continuity of `u ↦ tailQ L_law u` on `ℝ` for any non-degenerate probability measure `L_law`. -/
lemma tailQ_continuous {d : ℕ} [NeZero d]
    {L_law : Measure (Vec d)} (hL_prob : IsProbabilityMeasure L_law)
    (hL_nd : IsNonDegenerate L_law) :
    Continuous (tailQ L_law) := by
  have hanti : Antitone (tailQ L_law) := fun a b hab =>
    measureReal_mono fun x hx => lt_of_le_of_lt hab hx
  rw [continuous_iff_continuousAt]
  intro u
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- Right continuity: ⋃ n, {coord0 x > u + 1/(n+1)} = {coord0 x > u}
  have hright : ∃ δ₁ : ℝ, 0 < δ₁ ∧ tailQ L_law u - tailQ L_law (u + δ₁) < ε := by
    have hunion : (⋃ n : ℕ, {x : Vec d | u + 1 / ((n : ℝ) + 1) < coord0 x}) =
        {x : Vec d | u < coord0 x} := by
      ext x; simp only [mem_iUnion, mem_setOf_eq]; constructor
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨n, by linarith⟩
    have hmono : Monotone (fun n : ℕ => {x : Vec d | u + 1 / ((n : ℝ) + 1) < coord0 x}) := by
      intro m n hmn x hx
      simp only [mem_setOf_eq] at hx ⊢
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    have htend : Filter.Tendsto (fun n : ℕ => L_law {x : Vec d | u + 1 / ((n : ℝ) + 1) < coord0 x})
        Filter.atTop (nhds (L_law {x : Vec d | u < coord0 x})) := by
      rw [← hunion]; exact MeasureTheory.tendsto_measure_iUnion_atTop hmono
    have htend_r : Filter.Tendsto (fun n : ℕ => tailQ L_law (u + 1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds (tailQ L_law u)) := by
      simp only [tailQ, Measure.real_def]
      exact (ENNReal.continuousAt_toReal (measure_ne_top L_law _)).tendsto.comp htend
    rw [Metric.tendsto_atTop] at htend_r
    obtain ⟨N, hN⟩ := htend_r ε hε
    have hd := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hd
    exact ⟨1 / ((N : ℝ) + 1), by positivity, by linarith⟩
  -- Left continuity: ⋂ n, {coord0 x > u - 1/(n+1)} = {coord0 x ≥ u}, which has same measure as {coord0 x > u}
  have hleft : ∃ δ₂ : ℝ, 0 < δ₂ ∧ tailQ L_law (u - δ₂) - tailQ L_law u < ε := by
    have hinter : (⋂ n : ℕ, {x : Vec d | u - 1 / ((n : ℝ) + 1) < coord0 x}) =
        {x : Vec d | u ≤ coord0 x} := by
      ext x; simp only [mem_iInter, mem_setOf_eq]; constructor
      · intro h
        by_contra hlt; push_neg at hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        linarith [h n]
      · intro hx n
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hant : Antitone (fun n : ℕ => {x : Vec d | u - 1 / ((n : ℝ) + 1) < coord0 x}) := by
      intro m n hmn x hx
      simp only [mem_setOf_eq] at hx ⊢
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    have hmeas_seq : ∀ n : ℕ, NullMeasurableSet {x : Vec d | u - 1 / ((n : ℝ) + 1) < coord0 x} L_law :=
      fun n => (measurableSet_lt measurable_const (measurable_pi_apply _)).nullMeasurableSet
    have htend : Filter.Tendsto (fun n : ℕ => L_law {x : Vec d | u - 1 / ((n : ℝ) + 1) < coord0 x})
        Filter.atTop (nhds (L_law {x : Vec d | u ≤ coord0 x})) := by
      rw [← hinter]
      exact MeasureTheory.tendsto_measure_iInter_atTop hmeas_seq hant ⟨0, measure_ne_top L_law _⟩
    have hge_eq_gt : L_law {x : Vec d | u ≤ coord0 x} = L_law {x : Vec d | u < coord0 x} := by
      have hun : {x : Vec d | u ≤ coord0 x} = {x : Vec d | u < coord0 x} ∪ {x : Vec d | coord0 x = u} := by
        ext x; simp only [mem_setOf_eq, mem_union]; constructor
        · intro h; rcases lt_or_eq_of_le h with h1 | h2; exact Or.inl h1; exact Or.inr h2.symm
        · rintro (h1 | h2); exact h1.le; exact h2.symm.le
      have hdisj : Disjoint {x : Vec d | u < coord0 x} {x : Vec d | coord0 x = u} := by
        rw [Set.disjoint_left]; intro x h1 h2; linarith [mem_setOf_eq.mp h1, mem_setOf_eq.mp h2]
      rw [hun, measure_union hdisj (measurableSet_eq_fun (measurable_pi_apply _) measurable_const),
          measure_coord0_eq_zero hL_nd u, add_zero]
    rw [hge_eq_gt] at htend
    have htend_r : Filter.Tendsto (fun n : ℕ => tailQ L_law (u - 1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds (tailQ L_law u)) := by
      simp only [tailQ, Measure.real_def]
      exact (ENNReal.continuousAt_toReal (measure_ne_top L_law _)).tendsto.comp htend
    rw [Metric.tendsto_atTop] at htend_r
    obtain ⟨N, hN⟩ := htend_r ε hε
    have hd := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hd
    exact ⟨1 / ((N : ℝ) + 1), by positivity, by linarith⟩
  obtain ⟨δ₁, hδ₁, hr⟩ := hright
  obtain ⟨δ₂, hδ₂, hl⟩ := hleft
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv => ?_⟩
  rw [Real.dist_eq] at hv ⊢
  have hv1 : u - δ₂ < v := by linarith [(abs_lt.mp hv).1, min_le_right δ₁ δ₂]
  have hv2 : v < u + δ₁ := by linarith [(abs_lt.mp hv).2, min_le_left δ₁ δ₂]
  have hlo : tailQ L_law (u + δ₁) ≤ tailQ L_law v := hanti hv2.le
  have hhi : tailQ L_law v ≤ tailQ L_law (u - δ₂) := hanti hv1.le
  rw [abs_lt]; constructor <;> linarith

/-- **Lemma 2, Part 1 (`lem:tail-cancel`(1))**:
For `L ≥ 64` and any non-degenerate, isotropic, spherically symmetric log-concave law `L_law`
on `ℝᵈ` (`d ≥ 1`), there exists a unique `t_L > 0` solving `Q(t_L) = exp(-L/8)`; it satisfies
`t_L ≥ 1/2`, and for all `h ≥ 0`, `Q(t_L + h) ≤ exp(-(L / (16 * t_L)) * h) * Q(t_L)`. -/
theorem tail_cancel_quantile {d : ℕ} [NeZero d] {L : ℝ} (hL : 64 ≤ L)
    {L_law : Measure (Vec d)}
    (hL_nd : IsNonDegenerate L_law) (hL_iso : IsIsotropic L_law)
    (hL_sym : IsSphericallySymmetric L_law) (hL_lc : IsLogConcaveMeasure L_law) :
    (∃! tL : ℝ, 0 < tL ∧ tailQ L_law tL = Real.exp (-L / 8)) ∧
    (∀ tL : ℝ, 0 < tL → tailQ L_law tL = Real.exp (-L / 8) →
      1 / 2 ≤ tL ∧ ∀ h : ℝ, 0 ≤ h →
        tailQ L_law (tL + h) ≤ Real.exp (-(L / (16 * tL)) * h) * tailQ L_law tL) := by
  haveI : IsProbabilityMeasure L_law := hL_iso.1
  have hQ0 : tailQ L_law 0 = 1 / 2 := tailQ_zero hL_iso.1 hL_nd hL_sym
  have hQ_cont : Continuous (tailQ L_law) := tailQ_continuous hL_iso.1 hL_nd
  have htarget_lt_half : Real.exp (-L / 8) < 1 / 2 := by
    have h8 : Real.exp (-L / 8) ≤ Real.exp (-8) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (2 : ℝ) < Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
    have hinv : Real.exp (-8) < 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_lt_inv₀ (Real.exp_pos 8) two_pos |>.mpr h2
    linarith
  -- Chebyshev upper bound Q(u) ≤ 1 / u² for u > 0 (since E[Z₁²] = 1)
  have hcheb : ∀ u : ℝ, 0 < u → tailQ L_law u ≤ 1 / u ^ 2 := by
    intro u hu
    let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    have hint2 : Integrable (fun x : Vec d => (coord0 x) ^ 2) L_law := by
      simpa [coord0, sq, i0] using (hL_iso.2.2 i0 i0).1
    have hval2 : ∫ x, (coord0 x) ^ 2 ∂L_law = 1 := by
      simpa [coord0, sq, i0] using (hL_iso.2.2 i0 i0).2
    have hle : u ^ 2 * tailQ L_law u ≤ ∫ x, (coord0 x) ^ 2 ∂L_law := by
      have h1 : u ^ 2 * tailQ L_law u = ∫ x in {x : Vec d | u < coord0 x}, u ^ 2 ∂L_law := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      rw [h1]
      have hmeas : MeasurableSet {x : Vec d | u < coord0 x} :=
        measurableSet_lt measurable_const (measurable_pi_apply _)
      calc ∫ x in {x : Vec d | u < coord0 x}, u ^ 2 ∂L_law
          ≤ ∫ x in {x : Vec d | u < coord0 x}, (coord0 x) ^ 2 ∂L_law := by
            refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              hint2.integrableOn hmeas fun x hx => ?_
            have hlt : u < coord0 x := hx
            nlinarith
        _ ≤ ∫ x, (coord0 x) ^ 2 ∂L_law :=
            setIntegral_le_integral hint2 (ae_of_all _ fun x => sq_nonneg _)
    rw [hval2] at hle
    rw [le_div_iff₀ (sq_pos_of_pos hu)]; linarith
  -- Existence of tL > 0 via IVT on [0, M]
  have hex : ∃ tL : ℝ, 0 < tL ∧ tailQ L_law tL = Real.exp (-L / 8) := by
    set M : ℝ := Real.exp (L / 16) + 1
    have hM_pos : 0 < M := by positivity
    have hQM_lt : tailQ L_law M < Real.exp (-L / 8) := by
      have h1 := hcheb M hM_pos
      have h2 : 1 / M ^ 2 < Real.exp (-L / 8) := by
        rw [div_lt_iff₀ (sq_pos_of_pos hM_pos)]
        have hsq : Real.exp (L / 8) < M ^ 2 := by
          have hexp : Real.exp (L / 8) = (Real.exp (L / 16)) ^ 2 := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          rw [hexp]; dsimp only [M]; nlinarith [Real.exp_pos (L / 16)]
        calc (1 : ℝ) = Real.exp (-L / 8) * Real.exp (L / 8) := by
              rw [← Real.exp_add, show -L / 8 + L / 8 = 0 by ring, Real.exp_zero]
          _ < Real.exp (-L / 8) * M ^ 2 := mul_lt_mul_of_pos_left hsq (Real.exp_pos _)
      linarith
    have hmem : Real.exp (-L / 8) ∈ Icc (tailQ L_law M) (tailQ L_law 0) :=
      ⟨hQM_lt.le, by rw [hQ0]; exact htarget_lt_half.le⟩
    obtain ⟨tL, htL_mem, htL_eq⟩ := intermediate_value_Icc' hM_pos.le hQ_cont.continuousOn hmem
    have htL_pos : 0 < tL := by
      rcases eq_or_lt_of_le htL_mem.1 with rfl | hpos
      · linarith [hQ0, htarget_lt_half, htL_eq]
      · exact hpos
    exact ⟨tL, htL_pos, htL_eq⟩
  -- Uniqueness via strict log-concavity between 0 and u₂
  have huniq : ∀ t₁ t₂ : ℝ, (0 < t₁ ∧ tailQ L_law t₁ = Real.exp (-L / 8)) →
      (0 < t₂ ∧ tailQ L_law t₂ = Real.exp (-L / 8)) → t₁ = t₂ := by
    intro t₁ t₂ ⟨ht₁, hq₁⟩ ⟨ht₂, hq₂⟩
    by_contra hne
    have hstrict : ∀ a b : ℝ, 0 < a → a < b →
        tailQ L_law a = Real.exp (-L / 8) → tailQ L_law b = Real.exp (-L / 8) → False := by
      intro a b ha hab hqa hqb
      set lam : ℝ := 1 - a / b
      have hlam0 : 0 < lam := by
        dsimp only [lam]; have : a / b < 1 := (div_lt_one (by linarith)).mpr hab; linarith
      have hlam1 : lam < 1 := by
        dsimp only [lam]; have : 0 < a / b := div_pos ha (by linarith); linarith
      have hcomb : lam * 0 + (1 - lam) * b = a := by
        dsimp only [lam]; field_simp [(show (0 : ℝ) < b by linarith).ne']; ring
      have hlc := tailQ_logConcave hL_lc 0 b hlam0 hlam1
      rw [hcomb, hQ0, hqa, hqb] at hlc
      -- (1/2)^lam * (exp(-L/8))^(1 - lam) > (exp(-L/8))^lam * (exp(-L/8))^(1 - lam) = exp(-L/8)
      have hgt : (Real.exp (-L / 8)) ^ lam < (1 / 2 : ℝ) ^ lam :=
        Real.rpow_lt_rpow (Real.exp_pos _).le htarget_lt_half hlam0
      have hmul : (Real.exp (-L / 8)) ^ lam * (Real.exp (-L / 8)) ^ (1 - lam) <
          (1 / 2 : ℝ) ^ lam * (Real.exp (-L / 8)) ^ (1 - lam) :=
        mul_lt_mul_of_pos_right hgt (Real.rpow_pos_of_pos (Real.exp_pos _) _)
      rw [← Real.rpow_add (Real.exp_pos _), add_sub_cancel, Real.rpow_one] at hmul
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hstrict t₁ t₂ ht₁ hlt hq₁ hq₂
    · exact hstrict t₂ t₁ ht₂ hgt hq₂ hq₁
  refine ⟨?_, ?_⟩
  · obtain ⟨tL, htL⟩ := hex
    exact ⟨tL, htL, fun t' ht' => huniq t' tL ht' htL⟩
  · intro tL htL_pos htL_eq
    -- Part A: tail shift bound Q(tL + h) ≤ exp(-(L/(16 tL)) * h) * Q(tL)
    have hshift : ∀ h : ℝ, 0 ≤ h →
        tailQ L_law (tL + h) ≤ Real.exp (-(L / (16 * tL)) * h) * tailQ L_law tL := by
      intro h hh
      rcases eq_or_lt_of_le hh with rfl | hh_pos
      · simp
      · by_cases hQpos : tailQ L_law (tL + h) = 0
        · rw [hQpos]; exact mul_nonneg (Real.exp_pos _).le measureReal_nonneg
        · have hQ_gt : 0 < tailQ L_law (tL + h) :=
            lt_of_le_of_ne measureReal_nonneg (Ne.symm hQpos)
          set lam : ℝ := h / (tL + h)
          have hlam0 : 0 < lam := div_pos hh_pos (by linarith)
          have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          have hcomb : lam * 0 + (1 - lam) * (tL + h) = tL := by
            dsimp only [lam]; field_simp [(show (0 : ℝ) < tL + h by linarith).ne']; ring
          have hlc := tailQ_logConcave hL_lc 0 (tL + h) hlam0 hlam1
          rw [hcomb, hQ0] at hlc
          -- Take log of both sides
          have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
            (Real.rpow_pos_of_pos hQ_gt _)) hlc
          rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.rpow_pos_of_pos hQ_gt _).ne',
              Real.log_rpow (by norm_num), Real.log_rpow hQ_gt] at hlog
          -- (1 - lam) * log Q(tL + h) ≤ log Q(tL) - lam * log(1/2)
          -- Multiply by (tL + h) / tL = 1 / (1 - lam)
          have h1mlam : 1 - lam = tL / (tL + h) := by
            dsimp only [lam]; field_simp [(show (0 : ℝ) < tL + h by linarith).ne']; ring
          have hlog_tL : Real.log (tailQ L_law tL) = -L / 8 := by rw [htL_eq, Real.log_exp]
          have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by simp
          have hlog2_lt : Real.log 2 < 1 := by
            rw [Real.log_lt_iff_lt_exp two_pos]; linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
          have hsecant : Real.log (tailQ L_law (tL + h)) ≤ Real.log (tailQ L_law tL) - (L / (16 * tL)) * h := by
            rw [h1mlam, hlog2] at hlog
            have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (tL + h) / tL by positivity)
            have hL1 : (tL + h) / tL * (lam * -Real.log 2 + tL / (tL + h) * Real.log (tailQ L_law (tL + h))) =
                -(h / tL) * Real.log 2 + Real.log (tailQ L_law (tL + h)) := by
              dsimp only [lam]; field_simp [htL_pos.ne', (show (0 : ℝ) < tL + h by linarith).ne']
            have hR1 : (tL + h) / tL * Real.log (tailQ L_law tL) =
                Real.log (tailQ L_law tL) + (h / tL) * Real.log (tailQ L_law tL) := by
              field_simp [htL_pos.ne']
            rw [hL1, hR1, hlog_tL] at hmul
            -- We have log Q(tL + h) ≤ -L/8 + (h/tL) * (-L/8 + log 2)
            -- Since L ≥ 64 and log 2 < 1, -L/8 + log 2 ≤ -L/16
            have hcoeff : -L / 8 + Real.log 2 ≤ -L / 16 := by linarith
            have hht : 0 ≤ h / tL := div_nonneg hh_pos.le htL_pos.le
            have hmul2 : (h / tL) * (-L / 8 + Real.log 2) ≤ (h / tL) * (-L / 16) :=
              mul_le_mul_of_nonneg_left hcoeff hht
            have hrew : (h / tL) * (-L / 16) = -(L / (16 * tL)) * h := by ring
            linarith
          have hexp := Real.exp_le_exp.mpr hsecant
          rw [Real.exp_log hQ_gt, Real.exp_sub, Real.exp_log (by rw [htL_eq]; exact Real.exp_pos _)] at hexp
          have hrew_div : Real.exp (-(L / (16 * tL)) * h) * tailQ L_law tL =
              tailQ L_law tL / Real.exp ((L / (16 * tL)) * h) := by
            rw [show -(L / (16 * tL)) * h = -((L / (16 * tL)) * h) by ring, Real.exp_neg]
            ring
          linarith
    -- Part B: tL ≥ 1/2 via geometric series bound on E[Z₁²] = 1
    have htL_ge : 1 / 2 ≤ tL := by
      by_contra hlt
      push_neg at hlt
      -- For every u ≥ 1/2, Q(u) ≤ Q(tL + (u - tL)) ≤ exp(-(L/(16 tL))*(u - tL)) * exp(-L/8)
      -- Since tL < 1/2 and L ≥ 64, L / (16 tL) ≥ 8, so Q(u) ≤ exp(-8 * (u - 1/2) - 8) = exp(-8 u - 4)
      have hQ_decay : ∀ u : ℝ, 1 / 2 ≤ u → tailQ L_law u ≤ Real.exp (-8 * u - 4) := by
        intro u hu
        have h1 := hshift (u - tL) (by linarith)
        rw [add_sub_cancel, htL_eq] at h1
        have hslope : 8 ≤ L / (16 * tL) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have hexp_le : -(L / (16 * tL)) * (u - tL) + (-L / 8) ≤ -8 * u - 4 := by
          have h2 : 8 * (u - 1 / 2) ≤ (L / (16 * tL)) * (u - tL) := by nlinarith
          linarith
        calc tailQ L_law u
            ≤ Real.exp (-(L / (16 * tL)) * (u - tL)) * Real.exp (-L / 8) := h1
          _ = Real.exp (-(L / (16 * tL)) * (u - tL) + (-L / 8)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (-8 * u - 4) := Real.exp_le_exp.mpr hexp_le
      -- Symmetry: L_law.real {|coord0 x| > u} = 2 * Q(u) for u ≥ 0
      have hsym_abs : ∀ u : ℝ, 0 ≤ u → L_law.real {x : Vec d | u < |coord0 x|} ≤ 2 * tailQ L_law u := by
        intro u _
        have hcov : {x : Vec d | u < |coord0 x|} ⊆ {x : Vec d | u < coord0 x} ∪ {x : Vec d | u < -coord0 x} := by
          intro x hx
          simp only [mem_setOf_eq, mem_union] at hx ⊢
          rcases le_or_gt 0 (coord0 x) with h0 | h0
          · left; rwa [abs_of_nonneg h0] at hx
          · right; rwa [abs_of_neg h0] at hx
        have hneg_eq : L_law.real {x : Vec d | u < -coord0 x} = tailQ L_law u := by
          have hneg_orth : IsOrthogonal (-1 : Mat d) := by unfold IsOrthogonal; simp
          have hsym := hL_sym (-1) hneg_orth
          have hmeas : MeasurableSet {x : Vec d | u < coord0 x} :=
            measurableSet_lt measurable_const (measurable_pi_apply _)
          unfold tailQ
          rw [Measure.real_def, Measure.real_def]
          conv_rhs => rw [← hsym]
          rw [Measure.map_apply (measurable_mulVec (-1)) hmeas]
          congr 2; ext x; simp [coord0, Matrix.neg_mulVec, Matrix.one_mulVec]
        calc L_law.real {x : Vec d | u < |coord0 x|}
            ≤ L_law.real ({x : Vec d | u < coord0 x} ∪ {x : Vec d | u < -coord0 x}) := measureReal_mono hcov
          _ ≤ tailQ L_law u + L_law.real {x : Vec d | u < -coord0 x} := measureReal_union_le _ _
          _ = 2 * tailQ L_law u := by rw [hneg_eq]; ring
      -- Bound E[(coord0 x)²] = 1 by partitioning into |coord0 x| ≤ 1/2 and k/2 < |coord0 x| ≤ (k+1)/2
      let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
      have hint2 : Integrable (fun x : Vec d => (coord0 x) ^ 2) L_law := by
        simpa [coord0, sq, i0] using (hL_iso.2.2 i0 i0).1
      have hval2 : ∫ x, (coord0 x) ^ 2 ∂L_law = 1 := by
        simpa [coord0, sq, i0] using (hL_iso.2.2 i0 i0).2
      -- Pointwise bound: (coord0 x)² ≤ 1/4 + ∑' k : ℕ, ((k + 2 : ℝ) / 2)² * 1_{(k+1)/2 < |coord0 x| ≤ (k+2)/2}
      -- Even simpler: (coord0 x)² ≤ 1/4 + ∑' k : ℕ, ((k + 2 : ℝ) / 2)² * 1_{(k+1)/2 < |coord0 x|}
      -- Integrate via tsum of ENNReal lintegrals!
      have hpt_enn : ∀ x : Vec d, ENNReal.ofReal ((coord0 x) ^ 2) ≤
          ENNReal.ofReal (1 / 4) +
          ∑' k : ℕ, Set.indicator {y : Vec d | ((k : ℝ) + 1) / 2 < |coord0 y|}
            (fun _ => ENNReal.ofReal ((((k : ℝ) + 2) / 2) ^ 2)) x := by
        intro x
        by_cases hle : |coord0 x| ≤ 1 / 2
        · refine le_trans ?_ le_self_add
          refine ENNReal.ofReal_le_ofReal ?_
          have : (coord0 x) ^ 2 = |coord0 x| ^ 2 := (sq_abs _).symm
          rw [this]; nlinarith [abs_nonneg (coord0 x)]
        · push_neg at hle
          -- Let k = Nat.floor (2 * |coord0 x|) - 1; then (k + 1)/2 < |coord0 x| ≤ (k + 2)/2
          -- Wait: if 2 * |coord0 x| is an integer m ≥ 2, take k = m - 2 so (k+1)/2 = (m-1)/2 < m/2 = |coord0 x| ≤ m/2 = (k+2)/2
          have hexk : ∃ k : ℕ, ((k : ℝ) + 1) / 2 < |coord0 x| ∧ |coord0 x| ≤ ((k : ℝ) + 2) / 2 := by
            let m := Nat.ceil (2 * |coord0 x|)
            have hm_ge2 : 2 ≤ m := by
              have h1 : (1 : ℝ) < 2 * |coord0 x| := by linarith
              have hm_gt1 : 1 < m := Nat.lt_ceil.mpr (by norm_cast)
              omega
            refine ⟨m - 2, ?_, ?_⟩
            · have hcast : (((m - 2 : ℕ) : ℝ) + 1) = (m : ℝ) - 1 := by
                rw [Nat.cast_sub hm_ge2]; norm_num; ring
              rw [hcast]
              have hlt_m : (m : ℝ) - 1 < 2 * |coord0 x| := by
                have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * |coord0 x| by positivity)
                linarith
              linarith
            · have hcast : (((m - 2 : ℕ) : ℝ) + 2) = (m : ℝ) := by
                rw [Nat.cast_sub hm_ge2]; norm_num
              rw [hcast]
              have hle_m : 2 * |coord0 x| ≤ (m : ℝ) := Nat.le_ceil _
              linarith
          obtain ⟨k, hk1, hk2⟩ := hexk
          refine le_trans ?_ (le_add_of_nonneg_left zero_le')
          refine le_trans ?_ (ENNReal.le_tsum k)
          rw [Set.indicator_of_mem hk1]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← sq_abs (coord0 x)]
          nlinarith [abs_nonneg (coord0 x)]
      have hlint_le : (1 : ENNReal) ≤ ENNReal.ofReal (1 / 4) +
          ∑' k : ℕ, ENNReal.ofReal ((((k : ℝ) + 2) / 2) ^ 2) *
            L_law {y : Vec d | ((k : ℝ) + 1) / 2 < |coord0 y|} := by
        have h1 : (1 : ENNReal) = ∫⁻ x, ENNReal.ofReal ((coord0 x) ^ 2) ∂L_law := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun x => sq_nonneg _),
              hval2, ENNReal.ofReal_one]
        rw [h1]
        calc ∫⁻ x, ENNReal.ofReal ((coord0 x) ^ 2) ∂L_law
            ≤ ∫⁻ x, (ENNReal.ofReal (1 / 4) +
                ∑' k : ℕ, Set.indicator {y : Vec d | ((k : ℝ) + 1) / 2 < |coord0 y|}
                  (fun _ => ENNReal.ofReal ((((k : ℝ) + 2) / 2) ^ 2)) x) ∂L_law :=
              lintegral_mono hpt_enn
          _ = ENNReal.ofReal (1 / 4) +
              ∑' k : ℕ, ∫⁻ x, Set.indicator {y : Vec d | ((k : ℝ) + 1) / 2 < |coord0 y|}
                  (fun _ => ENNReal.ofReal ((((k : ℝ) + 2) / 2) ^ 2)) x ∂L_law := by
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                  lintegral_tsum]
              intro k
              have hmk : MeasurableSet {y : Vec d | ((k : ℝ) + 1) / 2 < |coord0 y|} :=
                measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply _))
              exact (measurable_const.indicator hmk).aemeasurable
          _ = ENNReal.ofReal (1 / 4) +
              ∑' k : ℕ, ENNReal.ofReal ((((k : ℝ) + 2) / 2) ^ 2) *
                L_law {y : Vec d | ((k : ℝ) + 1) / 2 < |coord0 y|} := by
              congr 1; refine tsum_congr fun k => ?_
              have hmk : MeasurableSet {y : Vec d | ((k : ℝ) + 1) / 2 < |coord0 y|} :=
                measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply _))
              rw [lintegral_indicator hmk, setLIntegral_const]
      -- Bound each term by (1/2) * (1/2)^k (generously!) so the tsum is ≤ 1/2, giving 1 ≤ 1/4 + 1/2 = 3/4!
      have hterm_le : ∀ k : ℕ,
          ENNReal.ofReal ((((k : ℝ) + 2) / 2) ^ 2) * L_law {y : Vec d | ((k : ℝ) + 1) / 2 < |coord0 y|} ≤
          ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) := by
        intro k
        have hmeas_le : L_law {y : Vec d | ((k : ℝ) + 1) / 2 < |coord0 y|} ≤
            ENNReal.ofReal (2 * Real.exp (-4 * ((k : ℝ) + 1) - 4)) := by
          have h1 := hsym_abs (((k : ℝ) + 1) / 2) (by positivity)
          have h2 := hQ_decay (((k : ℝ) + 1) / 2) (by linarith [Nat.cast_nonneg (α := ℝ) k])
          have h3 : L_law.real {y : Vec d | ((k : ℝ) + 1) / 2 < |coord0 y|} ≤
              2 * Real.exp (-4 * ((k : ℝ) + 1) - 4) := by
            have heq : -8 * (((k : ℝ) + 1) / 2) - 4 = -4 * ((k : ℝ) + 1) - 4 := by ring
            rw [heq] at h2; linarith
          rw [← ENNReal.ofReal_toReal (measure_ne_top L_law _)]
          exact ENNReal.ofReal_le_ofReal h3
        refine (mul_le_mul_of_nonneg_left hmeas_le zero_le).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        -- Show ((k+2)/2)² * 2 * exp(-4k - 8) ≤ (1/4) * (1/2)^k
        -- i.e. 2 * (k + 2)² * 2^k ≤ exp(4k + 8)
        have h2k : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ zero_le_two h2e k
            _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul]; simp
        have hpoly : 2 * ((k : ℝ) + 2) ^ 2 ≤ Real.exp (3 * (k : ℝ) + 8) := by
          have hexp3 := Real.sum_le_exp_of_nonneg (show 0 ≤ 3 * (k : ℝ) + 8 by positivity) 3
          simp [Finset.sum_range_succ, Nat.factorial] at hexp3
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        have hprod : 2 * ((k : ℝ) + 2) ^ 2 * (2 : ℝ) ^ k ≤ Real.exp (4 * (k : ℝ) + 8) := by
          calc 2 * ((k : ℝ) + 2) ^ 2 * (2 : ℝ) ^ k
              ≤ Real.exp (3 * (k : ℝ) + 8) * Real.exp (k : ℝ) :=
                mul_le_mul hpoly h2k (by positivity) (Real.exp_pos _).le
            _ = Real.exp (4 * (k : ℝ) + 8) := by rw [← Real.exp_add]; congr 1; ring
        have hneg : Real.exp (-4 * ((k : ℝ) + 1) - 4) = (Real.exp (4 * (k : ℝ) + 8))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hneg]
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hexp_pos : (0 : ℝ) < Real.exp (4 * (k : ℝ) + 8) := Real.exp_pos _
        have h12 : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
        rw [h12]
        have hstep : (((k : ℝ) + 2) / 2) ^ 2 * (2 * (Real.exp (4 * (k : ℝ) + 8))⁻¹) * (4 * (2 : ℝ) ^ k) ≤ 1 := by
          have hl : (((k : ℝ) + 2) / 2) ^ 2 * (2 * (Real.exp (4 * (k : ℝ) + 8))⁻¹) * (4 * (2 : ℝ) ^ k) =
              (2 * ((k : ℝ) + 2) ^ 2 * (2 : ℝ) ^ k) * (Real.exp (4 * (k : ℝ) + 8))⁻¹ := by ring
          rw [hl]
          have hmul := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hexp_pos.le)
          rwa [mul_inv_cancel₀ hexp_pos.ne'] at hmul
        have hstep2 : (((k : ℝ) + 2) / 2) ^ 2 * (2 * (Real.exp (4 * (k : ℝ) + 8))⁻¹) ≤ (4 * (2 : ℝ) ^ k)⁻¹ := by
          have h := (le_div_iff₀ (show (0 : ℝ) < 4 * (2 : ℝ) ^ k by positivity)).mpr hstep
          rwa [one_div] at h
        have hrew : (4 * (2 : ℝ) ^ k)⁻¹ = (1 / 4 : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by ring
        linarith
      have htsum_le : (∑' k : ℕ, ENNReal.ofReal ((((k : ℝ) + 2) / 2) ^ 2) *
            L_law {y : Vec d | ((k : ℝ) + 1) / 2 < |coord0 y|}) ≤ ENNReal.ofReal (1 / 2) := by
        calc (∑' k : ℕ, ENNReal.ofReal ((((k : ℝ) + 2) / 2) ^ 2) *
              L_law {y : Vec d | ((k : ℝ) + 1) / 2 < |coord0 y|})
            ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) := ENNReal.tsum_le_tsum hterm_le
          _ = ENNReal.ofReal (∑' k : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) := by
              rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)]
              exact (summable_geometric_two).mul_left _
          _ = ENNReal.ofReal (1 / 2) := by
              rw [tsum_mul_left, tsum_geometric_two]; norm_num
      have hcontra : (1 : ENNReal) ≤ ENNReal.ofReal (3 / 4) := by
        calc (1 : ENNReal)
            ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 2) := hlint_le.trans (by gcongr)
          _ = ENNReal.ofReal (3 / 4) := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcontra
      norm_num at hreal
    exact ⟨htL_ge, hshift⟩

/-- Helper: quadratic form `vᵀ V v` equals `‖(CFC.sqrt V) *ᵥ v‖₂²` for PSD `V`. -/
lemma quadForm_eq_euclidNormSq_sqrt {d : ℕ} {V : Mat d} (hV : V.PosSemidef) (v : Vec d) :
    dot v (V.mulVec v) = euclidNormSq ((CFC.sqrt V).mulVec v) := by
  have hnn := Matrix.nonneg_iff_posSemidef.mpr hV
  have hherm : (CFC.sqrt V)ᵀ = CFC.sqrt V :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)).isHermitian.eq
  rw [← dot_self, dot_mulVec_transpose, hherm, Matrix.mulVec_mulVec,
      CFC.sqrt_mul_sqrt_self V hnn]

/-- Helper: for any `b : Vec d`, PSD `V`, and `v : Vec d`, the 1D projection
`vᵀ (b + V^{1/2} Ξ)` has upper tail `Pr[vᵀ (b + V^{1/2} Ξ) > m + u * s] = Q(u)` when `s > 0`,
where `m = vᵀ b` and `s = √(vᵀ V v)`. -/
lemma proj_upper_tail_unmixed {d : ℕ} [NeZero d]
    {L_law : Measure (Vec d)} (hL_sym : IsSphericallySymmetric L_law)
    (b : Vec d) {V : Mat d} (hV : V.PosSemidef) (v : Vec d)
    {u : ℝ} (hs_pos : 0 < Real.sqrt (dot v (V.mulVec v))) :
    (Measure.map (fun x : Vec d => b + (CFC.sqrt V).mulVec x) L_law).real
      {y : Vec d | dot v b + u * Real.sqrt (dot v (V.mulVec v)) < dot v y} =
    tailQ L_law u := by
  set s := Real.sqrt (dot v (V.mulVec v))
  set w := (CFC.sqrt V).mulVec v
  have hw_norm : euclidNorm w = s := by
    unfold euclidNorm
    rw [← quadForm_eq_euclidNormSq_sqrt hV v]
  have hherm : (CFC.sqrt V)ᵀ = CFC.sqrt V :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)).isHermitian.eq
  have hmeas_aff : Measurable (fun x : Vec d => b + (CFC.sqrt V).mulVec x) :=
    measurable_const.add (measurable_mulVec _)
  have hmeas_dotv : Measurable (fun y : Vec d => dot v y) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have hmeas_E : MeasurableSet {y : Vec d | dot v b + u * s < dot v y} :=
    measurableSet_lt measurable_const hmeas_dotv
  have hpre : (fun x : Vec d => b + (CFC.sqrt V).mulVec x) ⁻¹'
      {y : Vec d | dot v b + u * s < dot v y} = {x : Vec d | u * s < dot w x} := by
    ext x
    simp only [mem_preimage, mem_setOf_eq, dot_add_right]
    have hdw : dot v ((CFC.sqrt V).mulVec x) = dot w x := by
      rw [dot_comm, dot_mulVec_transpose, hherm, dot_comm]
    rw [hdw]
    constructor <;> intro h <;> linarith
  rw [Measure.real_def, Measure.map_apply hmeas_aff hmeas_E, hpre]
  have hsym := map_dot_eq_mul_coord0 hL_sym w
  have hIoi : MeasurableSet (Ioi (u * s)) := measurableSet_Ioi
  have hmeas_dotw : Measurable (fun x : Vec d => dot w x) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have h1 : L_law {x : Vec d | u * s < dot w x} =
      (Measure.map (fun x : Vec d => dot w x) L_law) (Ioi (u * s)) := by
    rw [Measure.map_apply hmeas_dotw hIoi]; rfl
  have hmeas_sc : Measurable (fun x : Vec d => euclidNorm w * coord0 x) :=
    measurable_const.mul (measurable_pi_apply _)
  rw [h1, hsym, Measure.map_apply hmeas_sc hIoi, hw_norm]
  have hpre2 : (fun x : Vec d => s * coord0 x) ⁻¹' Ioi (u * s) = {x : Vec d | u < coord0 x} := by
    ext x; simp only [mem_preimage, mem_Ioi, mem_setOf_eq]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hpre2]; rfl

/-- **Lemma 2, Part 2 (`lem:tail-cancel`(2), Unmixed Sensitivity)**:
For `L ≥ 128`, `exp(-L/16) ≤ ε ≤ 1`, and PSD `V, V'`, if `b + V^{1/2} Ξ` and
`b' + (V')^{1/2} Ξ` are two-sided `(3ε, exp(-L/3))`-indistinguishable, then for every `v ∈ ℝᵈ`,
`|vᵀ(V - V')v| ≤ (160ε/L) vᵀ V' v`, `|vᵀ(b - b')| ≤ (64ε t_L / L) √(vᵀ V' v)`,
and `vᵀ V v = 0 ↔ vᵀ V' v = 0` (with `vᵀ b = vᵀ b'` in the null case). -/
theorem tail_cancel_unmixed {d : ℕ} [NeZero d] {L ε tL : ℝ}
    (hL : 128 ≤ L) (hε_lo : Real.exp (-L / 16) ≤ ε) (hε_hi : ε ≤ 1)
    {L_law : Measure (Vec d)}
    (hL_nd : IsNonDegenerate L_law) (hL_iso : IsIsotropic L_law)
    (hL_sym : IsSphericallySymmetric L_law) (hL_lc : IsLogConcaveMeasure L_law)
    (htL_pos : 0 < tL) (htL_eq : tailQ L_law tL = Real.exp (-L / 8))
    {b b' : Vec d} {V V' : Mat d} (hV : V.PosSemidef) (hV' : V'.PosSemidef)
    (hind : TwoSidedIndist (3 * ε) (Real.exp (-L / 3))
      (Measure.map (fun x : Vec d => b + (CFC.sqrt V).mulVec x) L_law)
      (Measure.map (fun x : Vec d => b' + (CFC.sqrt V').mulVec x) L_law)) :
    ∀ v : Vec d,
      |dot v ((V - V').mulVec v)| ≤ (160 * ε / L) * dot v (V'.mulVec v) ∧
      |dot v (b - b')| ≤ (64 * ε * tL / L) * Real.sqrt (dot v (V'.mulVec v)) ∧
      (dot v (V.mulVec v) = 0 ↔ dot v (V'.mulVec v) = 0) ∧
      (dot v (V'.mulVec v) = 0 → dot v b = dot v b') := by
  haveI : IsProbabilityMeasure L_law := hL_iso.1
  have hshift := ((tail_cancel_quantile (by linarith : 64 ≤ L) hL_nd hL_iso hL_sym hL_lc).2
    tL htL_pos htL_eq).2
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.exp_pos _) hε_lo
  -- Core asymmetric helper: assuming s₁ ≥ s₂ and m₁ ≥ m₂ (for ordered pair (b₁,V₁), (b₂,V₂))
  have hcore : ∀ (b₁ b₂ : Vec d) (V₁ V₂ : Mat d) (hV₁ : V₁.PosSemidef) (hV₂ : V₂.PosSemidef)
      (v : Vec d),
      TwoSidedIndist (3 * ε) (Real.exp (-L / 3))
        (Measure.map (fun x : Vec d => b₁ + (CFC.sqrt V₁).mulVec x) L_law)
        (Measure.map (fun x : Vec d => b₂ + (CFC.sqrt V₂).mulVec x) L_law) →
      dot v (V₂.mulVec v) ≤ dot v (V₁.mulVec v) →
      dot v b₂ ≤ dot v b₁ →
      (dot v (V₂.mulVec v) = 0 → dot v (V₁.mulVec v) = 0 ∧ dot v b₁ = dot v b₂) ∧
      (0 < dot v (V₂.mulVec v) →
        Real.sqrt (dot v (V₁.mulVec v)) - Real.sqrt (dot v (V₂.mulVec v)) ≤
          (64 * ε / L) * Real.sqrt (dot v (V₂.mulVec v)) ∧
        dot v b₁ - dot v b₂ ≤ (64 * ε * tL / L) * Real.sqrt (dot v (V₂.mulVec v))) := by
    intro b₁ b₂ V₁ V₂ hV₁ hV₂ v hind12 hs_le hm_le
    set s₁ := Real.sqrt (dot v (V₁.mulVec v))
    set s₂ := Real.sqrt (dot v (V₂.mulVec v))
    set m₁ := dot v b₁
    set m₂ := dot v b₂
    have hs1_nn : 0 ≤ s₁ := Real.sqrt_nonneg _
    have hs2_nn : 0 ≤ s₂ := Real.sqrt_nonneg _
    have hs2_le_s1 : s₂ ≤ s₁ := Real.sqrt_le_sqrt hs_le
    have hq2_nn : 0 ≤ dot v (V₂.mulVec v) := by
      rw [quadForm_eq_euclidNormSq_sqrt hV₂ v]; exact euclidNormSq_nonneg _
    have hq1_nn : 0 ≤ dot v (V₁.mulVec v) := le_trans hq2_nn hs_le
    constructor
    · -- Null case: vᵀ V₂ v = 0
      intro hq2_zero
      have hw2_zero : (CFC.sqrt V₂).mulVec v = 0 := by
        rw [← euclidNormSq_eq_zero_iff, ← quadForm_eq_euclidNormSq_sqrt hV₂ v]; exact hq2_zero
      -- Evaluate indistinguishability on E = {y | dot v y = m₂}
      let E : Set (Vec d) := {y : Vec d | dot v y = m₂}
      have hmeas_dotv : Measurable (fun y : Vec d => dot v y) :=
        Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
      have hE_meas : MeasurableSet E := measurableSet_eq_fun hmeas_dotv measurable_const
      have hmeas_aff1 : Measurable (fun x : Vec d => b₁ + (CFC.sqrt V₁).mulVec x) :=
        measurable_const.add (measurable_mulVec _)
      have hmeas_aff2 : Measurable (fun x : Vec d => b₂ + (CFC.sqrt V₂).mulVec x) :=
        measurable_const.add (measurable_mulVec _)
      have hherm2 : (CFC.sqrt V₂)ᵀ = CFC.sqrt V₂ :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V₂)).isHermitian.eq
      have hprob2_one : (Measure.map (fun x : Vec d => b₂ + (CFC.sqrt V₂).mulVec x) L_law).real E = 1 := by
        rw [Measure.real_def, Measure.map_apply hmeas_aff2 hE_meas]
        have hpre : (fun x : Vec d => b₂ + (CFC.sqrt V₂).mulVec x) ⁻¹' E = Set.univ := by
          ext x; simp only [E, mem_preimage, mem_setOf_eq, mem_univ, iff_true, dot_add_right]
          have h0 : dot v ((CFC.sqrt V₂).mulVec x) = 0 := by
            rw [dot_comm, dot_mulVec_transpose, hherm2, hw2_zero, dot_comm]
            simp [dot]
          rw [h0, add_zero]
        rw [hpre, measure_univ, ENNReal.toReal_one]
      have hdp := (hind12 E hE_meas).2
      rw [hprob2_one] at hdp
      have hlt_one : Real.exp (-L / 3) < 1 := by
        rw [Real.exp_lt_one_iff]; linarith
      have hprob1_pos : 0 < (Measure.map (fun x : Vec d => b₁ + (CFC.sqrt V₁).mulVec x) L_law).real E := by
        by_contra h0; push_neg at h0
        have hzero : (Measure.map (fun x : Vec d => b₁ + (CFC.sqrt V₁).mulVec x) L_law).real E = 0 :=
          le_antisymm h0 measureReal_nonneg
        rw [hzero, mul_zero, zero_add] at hdp
        linarith
      -- If vᵀ V₁ v > 0, then dot v (b₁ + √V₁ x) = m₁ + s₁ * coord0 x has 0 mass on {m₂} (contradiction)
      have hq1_zero : dot v (V₁.mulVec v) = 0 := by
        by_contra hne
        have hs1_pos : 0 < s₁ := Real.sqrt_pos.mpr (lt_of_le_of_ne hq1_nn (Ne.symm hne))
        have hherm1 : (CFC.sqrt V₁)ᵀ = CFC.sqrt V₁ :=
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V₁)).isHermitian.eq
        set w₁ := (CFC.sqrt V₁).mulVec v
        have hw1_norm : euclidNorm w₁ = s₁ := by
          unfold euclidNorm; rw [← quadForm_eq_euclidNormSq_sqrt hV₁ v]
        have hpre : (fun x : Vec d => b₁ + (CFC.sqrt V₁).mulVec x) ⁻¹' E =
            {x : Vec d | dot w₁ x = m₂ - m₁} := by
          ext x; simp only [E, mem_preimage, mem_setOf_eq, dot_add_right]
          have hdw : dot v ((CFC.sqrt V₁).mulVec x) = dot w₁ x := by
            rw [dot_comm, dot_mulVec_transpose, hherm1, dot_comm]
          rw [hdw]; constructor <;> intro h <;> linarith
        have hsym := map_dot_eq_mul_coord0 hL_sym w₁
        have hmeas_dotw1 : Measurable (fun x : Vec d => dot w₁ x) :=
          Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
        have hzero1 : (Measure.map (fun x : Vec d => b₁ + (CFC.sqrt V₁).mulVec x) L_law).real E = 0 := by
          rw [Measure.real_def, Measure.map_apply hmeas_aff1 hE_meas, hpre]
          have h1 : L_law {x : Vec d | dot w₁ x = m₂ - m₁} =
              (Measure.map (fun x : Vec d => dot w₁ x) L_law) {m₂ - m₁} := by
            rw [Measure.map_apply hmeas_dotw1 (measurableSet_singleton _)]; rfl
          have hmeas_sc1 : Measurable (fun x : Vec d => euclidNorm w₁ * coord0 x) :=
            measurable_const.mul (measurable_pi_apply _)
          rw [h1, hsym, Measure.map_apply hmeas_sc1 (measurableSet_singleton _),
              hw1_norm]
          have hpre2 : (fun x : Vec d => s₁ * coord0 x) ⁻¹' {m₂ - m₁} =
              {x : Vec d | coord0 x = (m₂ - m₁) / s₁} := by
            ext x; simp only [mem_preimage, mem_singleton_iff, mem_setOf_eq]
            rw [eq_div_iff hs1_pos.ne', mul_comm]
          rw [hpre2, measure_coord0_eq_zero hL_nd _, ENNReal.toReal_zero]
        linarith
      refine ⟨hq1_zero, ?_⟩
      -- Now both w₁ = 0 and w₂ = 0; if m₁ ≠ m₂ then preimage of E is ∅, contradicting hprob1_pos > 0
      by_contra hne_m
      have hw1_zero : (CFC.sqrt V₁).mulVec v = 0 := by
        rw [← euclidNormSq_eq_zero_iff, ← quadForm_eq_euclidNormSq_sqrt hV₁ v]; exact hq1_zero
      have hherm1 : (CFC.sqrt V₁)ᵀ = CFC.sqrt V₁ :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V₁)).isHermitian.eq
      have hpre : (fun x : Vec d => b₁ + (CFC.sqrt V₁).mulVec x) ⁻¹' E = ∅ := by
        ext x; simp only [E, mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false, dot_add_right]
        have h0 : dot v ((CFC.sqrt V₁).mulVec x) = 0 := by
          rw [dot_comm, dot_mulVec_transpose, hherm1, hw1_zero, dot_comm]; simp [dot]
        rw [h0, add_zero]; exact hne_m
      rw [Measure.real_def, Measure.map_apply hmeas_aff1 hE_meas, hpre, measure_empty, ENNReal.toReal_zero] at hprob1_pos
      exact lt_irrefl 0 hprob1_pos
    · -- Positive case: s₁ ≥ s₂ > 0
      intro hq2_pos
      have hs2_pos : 0 < s₂ := Real.sqrt_pos.mpr hq2_pos
      have hs1_pos : 0 < s₁ := lt_of_lt_of_le hs2_pos hs2_le_s1
      set h : ℝ := ((m₁ - m₂) + tL * (s₁ - s₂)) / s₂
      have hh_nn : 0 ≤ h := div_nonneg (by nlinarith) hs2_pos.le
      -- Compare on half-line E = {y | m₁ + tL * s₁ < dot v y}
      let E : Set (Vec d) := {y : Vec d | m₁ + tL * s₁ < dot v y}
      have hmeas_dotv : Measurable (fun y : Vec d => dot v y) :=
        Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
      have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hmeas_dotv
      have hprob1 : (Measure.map (fun x : Vec d => b₁ + (CFC.sqrt V₁).mulVec x) L_law).real E =
          tailQ L_law tL := proj_upper_tail_unmixed hL_sym b₁ hV₁ v hs1_pos
      have hE_eq2 : E = {y : Vec d | m₂ + (tL + h) * s₂ < dot v y} := by
        ext y; simp only [E, mem_setOf_eq]
        have hrew : m₂ + (tL + h) * s₂ = m₁ + tL * s₁ := by
          dsimp only [h]; field_simp [hs2_pos.ne']; ring
        rw [hrew]
      have hprob2 : (Measure.map (fun x : Vec d => b₂ + (CFC.sqrt V₂).mulVec x) L_law).real E =
          tailQ L_law (tL + h) := by
        rw [hE_eq2]; exact proj_upper_tail_unmixed hL_sym b₂ hV₂ v hs2_pos
      have hdp := (hind12 E hE_meas).1
      rw [hprob1, hprob2] at hdp
      -- Combine with hshift: Q(tL + h) ≤ exp(-(L/(16 tL)) * h) * Q(tL)
      have h1 : tailQ L_law tL ≤
          Real.exp (3 * ε) * (Real.exp (-(L / (16 * tL)) * h) * tailQ L_law tL) + Real.exp (-L / 3) := by
        linarith [mul_le_mul_of_nonneg_left (hshift h hh_nn) (Real.exp_pos (3 * ε)).le]
      -- Divide by Q(tL) = exp(-L/8): 1 ≤ exp(3ε - L/(16 tL) * h) + exp(-5L/24)
      have h2 : 1 ≤ Real.exp (3 * ε - (L / (16 * tL)) * h) + Real.exp (-5 * L / 24) := by
        have hQtL_pos : 0 < tailQ L_law tL := by rw [htL_eq]; exact Real.exp_pos _
        have hdiv := (div_le_div_iff_of_pos_right hQtL_pos).mpr h1
        rw [div_self hQtL_pos.ne', add_div] at hdiv
        have ht1 : Real.exp (3 * ε) * (Real.exp (-(L / (16 * tL)) * h) * tailQ L_law tL) / tailQ L_law tL =
            Real.exp (3 * ε - (L / (16 * tL)) * h) := by
          rw [mul_div_assoc, mul_div_cancel_right₀ _ hQtL_pos.ne', ← Real.exp_add]
          congr 1; ring
        have ht2 : Real.exp (-L / 3) / tailQ L_law tL = Real.exp (-5 * L / 24) := by
          rw [htL_eq, ← Real.exp_sub]; congr 1; ring
        rw [ht1, ht2] at hdiv; exact hdiv
      -- exp(-5L/24) ≤ (1/2) * exp(-L/16) ≤ ε / 2 (for L ≥ 64), and 1 - ε/2 ≥ exp(-ε) on [0, 1]
      have herr : Real.exp (-5 * L / 24) ≤ ε / 2 := by
        have hstep : Real.exp (-5 * L / 24) ≤ (1 / 2) * Real.exp (-L / 16) := by
          have h2e : Real.exp (-7 * L / 48) ≤ 1 / 2 := by
            have h18 : (2 : ℝ) ≤ Real.exp (7 * L / 48) := by
              linarith [Real.add_one_le_exp (7 * L / 48)]
            rw [show -7 * L / 48 = -(7 * L / 48) by ring, Real.exp_neg, one_div]
            exact inv_anti₀ two_pos h18
          have hmul : Real.exp (-5 * L / 24) = Real.exp (-7 * L / 48) * Real.exp (-L / 16) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hmul]; exact mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
        linarith
      have hexp_neg_eps : Real.exp (-ε) ≤ 1 - ε / 2 := by
        -- On [0, 1], exp(-ε) ≤ 1 - ε + ε²/2 ≤ 1 - ε/2? Even simpler: (1 - ε/2) * exp(ε) ≥ (1 - ε/2)*(1 + ε + ε²/2) = 1 + ε/2 - ε³/4 ≥ 1!
        have h1 : 1 + ε + ε ^ 2 / 2 ≤ Real.exp ε := by
          have := Real.sum_le_exp_of_nonneg hε_pos.le 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have hprod : 1 ≤ (1 - ε / 2) * Real.exp ε := by
          have hnn : 0 ≤ 1 - ε / 2 := by linarith
          have h2 : (1 - ε / 2) * (1 + ε + ε ^ 2 / 2) ≤ (1 - ε / 2) * Real.exp ε :=
            mul_le_mul_of_nonneg_left h1 hnn
          nlinarith [sq_nonneg ε]
        rw [Real.exp_neg]
        have := (div_le_iff₀ (Real.exp_pos ε)).mpr hprod
        rwa [one_div] at this
      have h3 : Real.exp (-ε) ≤ Real.exp (3 * ε - (L / (16 * tL)) * h) := by linarith
      have h4 : (L / (16 * tL)) * h ≤ 4 * ε := by linarith [Real.exp_le_exp.mp h3]
      -- Multiply by 16 * tL / L: h ≤ 64 * ε * tL / L
      have hh_bound : h ≤ 64 * ε * tL / L := by
        have hpos : 0 < L / (16 * tL) := by positivity
        have h5 := (le_div_iff₀' hpos).mpr h4
        have hrew : 4 * ε / (L / (16 * tL)) = 64 * ε * tL / L := by
          field_simp [htL_pos.ne', (show (0 : ℝ) < L by linarith).ne']
          ring
        linarith
      have hnum_le : (m₁ - m₂) + tL * (s₁ - s₂) ≤ (64 * ε * tL / L) * s₂ := by
        dsimp only [h] at hh_bound
        exact (div_le_iff₀ hs2_pos).mp hh_bound
      constructor
      · have htL_step : tL * (s₁ - s₂) ≤ tL * ((64 * ε / L) * s₂) := by
          have : (64 * ε * tL / L) * s₂ = tL * ((64 * ε / L) * s₂) := by ring
          linarith
        exact le_of_mul_le_mul_left htL_step htL_pos
      · have hs_nonneg : 0 ≤ tL * (s₁ - s₂) := mul_nonneg htL_pos.le (by linarith)
        linarith
  -- Now prove the full symmetric conclusion for any v : Vec d
  intro v
  -- Helper: given an ordered pair (V₁, V₂) with vᵀ V₂ v ≤ vᵀ V₁ v and two-sided indist,
  -- negate v if needed to get m₂ ≤ m₁
  have hordered : ∀ (b₁ b₂ : Vec d) (V₁ V₂ : Mat d) (hV₁ : V₁.PosSemidef) (hV₂ : V₂.PosSemidef),
      TwoSidedIndist (3 * ε) (Real.exp (-L / 3))
        (Measure.map (fun x : Vec d => b₁ + (CFC.sqrt V₁).mulVec x) L_law)
        (Measure.map (fun x : Vec d => b₂ + (CFC.sqrt V₂).mulVec x) L_law) →
      dot v (V₂.mulVec v) ≤ dot v (V₁.mulVec v) →
      |dot v ((V₁ - V₂).mulVec v)| ≤ (160 * ε / L) * dot v (V₂.mulVec v) ∧
      |dot v (b₁ - b₂)| ≤ (64 * ε * tL / L) * Real.sqrt (dot v (V₂.mulVec v)) ∧
      (dot v (V₂.mulVec v) = 0 → dot v (V₁.mulVec v) = 0 ∧ dot v b₁ = dot v b₂) := by
    intro b₁ b₂ V₁ V₂ hV₁ hV₂ hind12 hs_le
    -- Choose sign w = v or -v so dot w b₂ ≤ dot w b₁
    have hsign : ∃ w : Vec d, (w = v ∨ w = -v) ∧ dot w b₂ ≤ dot w b₁ := by
      rcases le_or_gt (dot v b₂) (dot v b₁) with h | h
      · exact ⟨v, Or.inl rfl, h⟩
      · exact ⟨-v, Or.inr rfl, by rw [dot_neg_left, dot_neg_left]; linarith⟩
    obtain ⟨w, hw_sign, hwm⟩ := hsign
    have hw_quad : ∀ M : Mat d, dot w (M.mulVec w) = dot v (M.mulVec v) := by
      intro M; rcases hw_sign with rfl | rfl
      · rfl
      · rw [Matrix.mulVec_neg, dot_neg_left, dot_comm, dot_neg_left, neg_neg, dot_comm]
    have hw_b : |dot w (b₁ - b₂)| = |dot v (b₁ - b₂)| := by
      rcases hw_sign with rfl | rfl
      · rfl
      · rw [dot_neg_left, abs_neg]
    have hcore_w := hcore b₁ b₂ V₁ V₂ hV₁ hV₂ w hind12 (by rwa [hw_quad, hw_quad]) hwm
    have hnull : dot v (V₂.mulVec v) = 0 → dot v (V₁.mulVec v) = 0 ∧ dot v b₁ = dot v b₂ := by
      intro h0
      have h1 := hcore_w.1 (by rwa [hw_quad])
      rw [hw_quad] at h1
      refine ⟨h1.1, ?_⟩
      rcases hw_sign with rfl | rfl
      · exact h1.2
      · rw [dot_neg_left, dot_neg_left] at h1; linarith [h1.2]
    have hq2_nn : 0 ≤ dot v (V₂.mulVec v) := by
      rw [quadForm_eq_euclidNormSq_sqrt hV₂ v]; exact euclidNormSq_nonneg _
    by_cases hq2_zero : dot v (V₂.mulVec v) = 0
    · obtain ⟨hq1_zero, hbm⟩ := hnull hq2_zero
      refine ⟨?_, ?_, hnull⟩
      · rw [Matrix.sub_mulVec, dot_sub_right, hq1_zero, hq2_zero, sub_self, abs_zero, mul_zero]
      · rw [dot_sub_right, hbm, sub_self, abs_zero, hq2_zero, Real.sqrt_zero, mul_zero]
    · have hq2_pos : 0 < dot v (V₂.mulVec v) := lt_of_le_of_ne hq2_nn (Ne.symm hq2_zero)
      obtain ⟨hs_diff, hm_diff⟩ := hcore_w.2 (by rwa [hw_quad])
      rw [hw_quad, hw_quad] at hs_diff
      rw [hw_quad] at hm_diff
      set s₁ := Real.sqrt (dot v (V₁.mulVec v))
      set s₂ := Real.sqrt (dot v (V₂.mulVec v))
      have hs1_nn : 0 ≤ s₁ := Real.sqrt_nonneg _
      have hs2_nn : 0 ≤ s₂ := Real.sqrt_nonneg _
      have hs2_le_s1 : s₂ ≤ s₁ := Real.sqrt_le_sqrt hs_le
      set η := 64 * ε / L
      have hη_le : η ≤ 1 / 2 := by
        dsimp only [η]; rw [div_le_iff₀ (by linarith)]; linarith
      have hquad_diff : |dot v ((V₁ - V₂).mulVec v)| ≤ (160 * ε / L) * dot v (V₂.mulVec v) := by
        rw [Matrix.sub_mulVec, dot_sub_right, abs_of_nonneg (by linarith)]
        have hsq1 : dot v (V₁.mulVec v) = s₁ ^ 2 := (Real.sq_sqrt (le_trans hq2_nn hs_le)).symm
        have hsq2 : dot v (V₂.mulVec v) = s₂ ^ 2 := (Real.sq_sqrt hq2_nn).symm
        rw [hsq1, hsq2]
        have hfac : s₁ ^ 2 - s₂ ^ 2 = (s₁ + s₂) * (s₁ - s₂) := by ring
        have hsum_le : s₁ + s₂ ≤ (2 + η) * s₂ := by linarith
        have hprod : (s₁ + s₂) * (s₁ - s₂) ≤ (2 + η) * η * s₂ ^ 2 := by
          have h1 := mul_le_mul hsum_le hs_diff (by linarith) (by positivity)
          linarith [show (2 + η) * s₂ * (η * s₂) = (2 + η) * η * s₂ ^ 2 by ring]
        have hcoeff : (2 + η) * η ≤ (5 / 2) * η := by nlinarith [show 0 ≤ η by positivity]
        have h52 : (5 / 2) * η = 160 * ε / L := by dsimp only [η]; ring
        nlinarith [sq_nonneg s₂]
      have hb_diff : |dot v (b₁ - b₂)| ≤ (64 * ε * tL / L) * s₂ := by
        rw [← hw_b, dot_sub_right, abs_of_nonneg (by linarith)]
        exact hm_diff
      exact ⟨hquad_diff, hb_diff, hnull⟩
  have hind_sym : TwoSidedIndist (3 * ε) (Real.exp (-L / 3))
      (Measure.map (fun x : Vec d => b' + (CFC.sqrt V').mulVec x) L_law)
      (Measure.map (fun x : Vec d => b + (CFC.sqrt V).mulVec x) L_law) :=
    fun E hE => (hind E hE).symm
  rcases le_or_gt (dot v (V'.mulVec v)) (dot v (V.mulVec v)) with hle | hlt
  · obtain ⟨h1, h2, h3⟩ := hordered b b' V V' hV hV' hind hle
    refine ⟨h1, h2, ⟨fun h0 => ?_, fun h0 => (h3 h0).1⟩, fun h0 => (h3 h0).2⟩
    have hq'_nn : 0 ≤ dot v (V'.mulVec v) := by
      rw [quadForm_eq_euclidNormSq_sqrt hV' v]; exact euclidNormSq_nonneg _
    linarith
  · obtain ⟨h1, h2, h3⟩ := hordered b' b V' V hV' hV hind_sym hlt.le
    have hq_le : dot v (V.mulVec v) ≤ dot v (V'.mulVec v) := hlt.le
    have h1' : |dot v ((V - V').mulVec v)| ≤ (160 * ε / L) * dot v (V'.mulVec v) := by
      have hneg : |dot v ((V - V').mulVec v)| = |dot v ((V' - V).mulVec v)| := by
        rw [Matrix.sub_mulVec, Matrix.sub_mulVec, dot_sub_right, dot_sub_right, abs_sub_comm]
      rw [hneg]
      exact le_trans h1 (mul_le_mul_of_nonneg_left hq_le (by positivity))
    have h2' : |dot v (b - b')| ≤ (64 * ε * tL / L) * Real.sqrt (dot v (V'.mulVec v)) := by
      have hneg : |dot v (b - b')| = |dot v (b' - b)| := by
        rw [dot_sub_right, dot_sub_right, abs_sub_comm]
      rw [hneg]
      exact le_trans h2 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq_le) (by positivity))
    refine ⟨h1', h2', ⟨fun h0 => (h3 h0).1, fun h0 => ?_⟩, fun h0 => ?_⟩
    · have hq_nn : 0 ≤ dot v (V.mulVec v) := by
        rw [quadForm_eq_euclidNormSq_sqrt hV v]; exact euclidNormSq_nonneg _
      linarith
    · have hq_nn : 0 ≤ dot v (V.mulVec v) := by
        rw [quadForm_eq_euclidNormSq_sqrt hV v]; exact euclidNormSq_nonneg _
      have hq0 : dot v (V.mulVec v) = 0 := by linarith
      exact (h3 hq0).2.symm

set_option maxHeartbeats 600000 in
/-- **Lemma 2, Part 3 (`lem:tail-cancel`(3), Scale-Mixture Extension)**:
For `S_law` supported on `[0, 1]` with `S_law.real [1/2, 1] ≥ 3/4`, `κ ∈ (0, 1]`,
`L ≥ max(128, 256 / κ)`, `exp(-L/16) ≤ ε ≤ 1`, and doubling `Q(u/2) ≤ Q(u)^κ`
on `{u > 0 | Q(u) ≤ exp(-L/16)}`, two-sided `(3ε, exp(-L/3))`-indistinguishability of
`b + S V^{1/2} Ξ` and `b' + S (V')^{1/2} Ξ` implies for every `v ∈ ℝᵈ`:
`|vᵀ(V - V')v| ≤ (320ε/(κ L)) vᵀ V' v`, `|vᵀ(b - b')| ≤ (64ε t_L/(κ L)) √(vᵀ V' v)`,
and `vᵀ V v = 0 ↔ vᵀ V' v = 0` (with `vᵀ b = vᵀ b'` when zero). -/
theorem tail_cancel_mixed {d : ℕ} [NeZero d] {L ε tL κ : ℝ}
    (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1)
    (hL128 : 128 ≤ L) (hLκ : 256 / κ ≤ L)
    (hε_lo : Real.exp (-L / 16) ≤ ε) (hε_hi : ε ≤ 1)
    {S_law : Measure ℝ} [IsProbabilityMeasure S_law]
    (hS_supp : S_law (Icc (0 : ℝ) 1)ᶜ = 0)
    (hS_half : (3 / 4 : ℝ) ≤ S_law.real (Icc (1 / 2 : ℝ) 1))
    {L_law : Measure (Vec d)}
    (hL_nd : IsNonDegenerate L_law) (hL_iso : IsIsotropic L_law)
    (hL_sym : IsSphericallySymmetric L_law) (hL_lc : IsLogConcaveMeasure L_law)
    (htL_pos : 0 < tL) (htL_eq : tailQ L_law tL = Real.exp (-L / 8))
    (hdoubling : ∀ u : ℝ, 0 < u → tailQ L_law u ≤ Real.exp (-L / 16) →
      tailQ L_law (u / 2) ≤ (tailQ L_law u) ^ κ)
    {b b' : Vec d} {V V' : Mat d} (hV : V.PosSemidef) (hV' : V'.PosSemidef)
    (hind : TwoSidedIndist (3 * ε) (Real.exp (-L / 3))
      (Measure.map (fun sx : ℝ × Vec d => b + sx.1 • ((CFC.sqrt V).mulVec sx.2)) (S_law.prod L_law))
      (Measure.map (fun sx : ℝ × Vec d => b' + sx.1 • ((CFC.sqrt V').mulVec sx.2)) (S_law.prod L_law))) :
    ∀ v : Vec d,
      |dot v ((V - V').mulVec v)| ≤ (320 * ε / (κ * L)) * dot v (V'.mulVec v) ∧
      |dot v (b - b')| ≤ (64 * ε * tL / (κ * L)) * Real.sqrt (dot v (V'.mulVec v)) ∧
      (dot v (V.mulVec v) = 0 ↔ dot v (V'.mulVec v) = 0) ∧
      (dot v (V'.mulVec v) = 0 → dot v b = dot v b') := by
  haveI : IsProbabilityMeasure L_law := hL_iso.1
  have hQ0 : tailQ L_law 0 = 1 / 2 := tailQ_zero hL_iso.1 hL_nd hL_sym
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.exp_pos _) hε_lo
  have hL64 : 64 ≤ L / 2 := by linarith
  -- Choose t > 0 with Q(2t) = exp(-L/16) (i.e. 2t = t_{L/2})
  obtain ⟨⟨t2, ⟨ht2_pos, ht2_eq⟩, _⟩, _⟩ :=
    tail_cancel_quantile hL64 hL_nd hL_iso hL_sym hL_lc
  have ht2_eq' : tailQ L_law t2 = Real.exp (-L / 16) := by
    convert ht2_eq using 2; ring
  set t : ℝ := t2 / 2
  have ht_pos : 0 < t := by positivity
  have h2t_eq : 2 * t = t2 := by dsimp only [t]; ring
  -- Note 2t ≤ tL because Q(2t) = exp(-L/16) > exp(-L/8) = Q(tL) and Q is antitone
  have h2t_le_tL : 2 * t ≤ tL := by
    by_contra hgt; push_neg at hgt
    have hanti : tailQ L_law (2 * t) ≤ tailQ L_law tL :=
      measureReal_mono fun x hx => lt_trans hgt hx
    rw [h2t_eq, ht2_eq', htL_eq] at hanti
    have hlt : Real.exp (-L / 8) < Real.exp (-L / 16) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  -- By doubling: Q(t) = Q(t2 / 2) ≤ (Q(t2))^κ = exp(-κ L / 16)
  have hQt_le : tailQ L_law t ≤ Real.exp (-κ * L / 16) := by
    have hd := hdoubling t2 ht2_pos (le_of_eq ht2_eq')
    rw [ht2_eq', ← Real.exp_mul] at hd
    convert hd using 2; ring
  -- For every s ∈ (0, 1] and h ≥ 0, Q((t + h)/s) ≤ exp(-(κ L / (32 t)) * h) * Q(t / s)
  have hshift_s : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ h : ℝ, 0 ≤ h →
      tailQ L_law ((t + h) / s) ≤ Real.exp (-(κ * L / (32 * t)) * h) * tailQ L_law (t / s) := by
    intro s hs0 hs1 h hh
    rcases eq_or_lt_of_le hh with rfl | hh_pos
    · simp
    · by_cases hQ0' : tailQ L_law ((t + h) / s) = 0
      · rw [hQ0']; exact mul_nonneg (Real.exp_pos _).le measureReal_nonneg
      · have hQ_gt : 0 < tailQ L_law ((t + h) / s) :=
          lt_of_le_of_ne measureReal_nonneg (Ne.symm hQ0')
        have hts_ge : t ≤ t / s := by rw [le_div_iff₀ hs0]; nlinarith
        have hQt_pos : 0 < tailQ L_law (t / s) := by
          have hanti : tailQ L_law ((t + h) / s) ≤ tailQ L_law (t / s) :=
            measureReal_mono fun x hx => lt_of_le_of_lt
              (div_le_div_of_nonneg_right (show t ≤ t + h by linarith [hh_pos]) hs0.le) hx
          linarith
        set lam : ℝ := h / (t + h)
        have hlam0 : 0 < lam := div_pos hh_pos (by linarith)
        have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have hcomb : lam * 0 + (1 - lam) * ((t + h) / s) = t / s := by
          dsimp only [lam]; field_simp [hs0.ne', (show (0 : ℝ) < t + h by linarith).ne']; ring
        have hlc := tailQ_logConcave hL_lc 0 ((t + h) / s) hlam0 hlam1
        rw [hcomb, hQ0] at hlc
        have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_pos_of_pos hQ_gt _)) hlc
        rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.rpow_pos_of_pos hQ_gt _).ne',
            Real.log_rpow (by norm_num), Real.log_rpow hQ_gt] at hlog
        have h1mlam : 1 - lam = t / (t + h) := by
          dsimp only [lam]; field_simp [(show (0 : ℝ) < t + h by linarith).ne']; ring
        have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by simp
        have hlog2_lt : Real.log 2 < 1 := by
          rw [Real.log_lt_iff_lt_exp two_pos]; linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
        have hQts_le : tailQ L_law (t / s) ≤ Real.exp (-κ * L / 16) := by
          have hanti : tailQ L_law (t / s) ≤ tailQ L_law t :=
            measureReal_mono fun x hx => lt_of_le_of_lt hts_ge hx
          exact le_trans hanti hQt_le
        have hlog_Qts : Real.log (tailQ L_law (t / s)) ≤ -κ * L / 16 := by
          have := Real.log_le_log hQt_pos hQts_le
          rwa [Real.log_exp] at this
        have hκL : 256 ≤ κ * L := by
          have := (div_le_iff₀ hκ_pos).mp hLκ; linarith
        have hsecant : Real.log (tailQ L_law ((t + h) / s)) ≤
            Real.log (tailQ L_law (t / s)) - (κ * L / (32 * t)) * h := by
          rw [h1mlam, hlog2] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (t + h) / t by positivity)
          have hL1 : (t + h) / t * (lam * -Real.log 2 + t / (t + h) * Real.log (tailQ L_law ((t + h) / s))) =
              -(h / t) * Real.log 2 + Real.log (tailQ L_law ((t + h) / s)) := by
            dsimp only [lam]; field_simp [ht_pos.ne', (show (0 : ℝ) < t + h by linarith).ne']
          have hR1 : (t + h) / t * Real.log (tailQ L_law (t / s)) =
              Real.log (tailQ L_law (t / s)) + (h / t) * Real.log (tailQ L_law (t / s)) := by
            field_simp [ht_pos.ne']
          rw [hL1, hR1] at hmul
          have hcoeff : Real.log (tailQ L_law (t / s)) + Real.log 2 ≤ -κ * L / 32 := by linarith
          have hht : 0 ≤ h / t := div_nonneg hh_pos.le ht_pos.le
          have hmul2 : (h / t) * (Real.log (tailQ L_law (t / s)) + Real.log 2) ≤ (h / t) * (-κ * L / 32) :=
            mul_le_mul_of_nonneg_left hcoeff hht
          have hrew : (h / t) * (-κ * L / 32) = -(κ * L / (32 * t)) * h := by ring
          linarith
        have hexp := Real.exp_le_exp.mpr hsecant
        rw [Real.exp_log hQ_gt, Real.exp_sub, Real.exp_log hQt_pos] at hexp
        have hrew : Real.exp (-(κ * L / (32 * t)) * h) * tailQ L_law (t / s) =
            tailQ L_law (t / s) / Real.exp ((κ * L / (32 * t)) * h) := by
          rw [show -(κ * L / (32 * t)) * h = -((κ * L / (32 * t)) * h) by ring, Real.exp_neg]
          ring
        linarith
  -- Mixed tail q(u) = ∫ s, (if 0 < s then Q(u/s) else 0) dS_law
  let q : ℝ → ℝ := fun u => ∫ s : ℝ, (if 0 < s then tailQ L_law (u / s) else 0) ∂S_law
  have hQ_cont : Continuous (tailQ L_law) := tailQ_continuous hL_iso.1 hL_nd
  have hq_meas : ∀ u : ℝ, Measurable (fun s : ℝ => if 0 < s then tailQ L_law (u / s) else 0) := by
    intro u
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (hQ_cont.measurable.comp (measurable_const.div measurable_id)) measurable_const
  have hq_int : ∀ u : ℝ, Integrable (fun s : ℝ => if 0 < s then tailQ L_law (u / s) else 0) S_law := by
    intro u
    refine Integrable.of_bound (hq_meas u).aestronglyMeasurable 1 (ae_of_all _ fun s => ?_)
    split_ifs
    · unfold tailQ
      rw [Real.norm_of_nonneg measureReal_nonneg, Measure.real_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm)
    · simp
  -- q(t) ≥ (3/4) * exp(-L/16)
  have hqt_ge : (3 / 4 : ℝ) * Real.exp (-L / 16) ≤ q t := by
    have h1 : ∫ s in Icc (1 / 2 : ℝ) 1, (if 0 < s then tailQ L_law (t / s) else 0) ∂S_law ≤ q t := by
      dsimp only [q]
      refine setIntegral_le_integral (hq_int t) (ae_of_all _ fun s => ?_)
      by_cases h : 0 < s
      · simp only [if_pos h]; unfold tailQ; exact measureReal_nonneg
      · simp [h]
    have h2 : (3 / 4 : ℝ) * Real.exp (-L / 16) ≤
        ∫ s in Icc (1 / 2 : ℝ) 1, (if 0 < s then tailQ L_law (t / s) else 0) ∂S_law := by
      calc (3 / 4 : ℝ) * Real.exp (-L / 16)
          ≤ S_law.real (Icc (1 / 2 : ℝ) 1) * Real.exp (-L / 16) :=
            mul_le_mul_of_nonneg_right hS_half (Real.exp_pos _).le
        _ = ∫ _ in Icc (1 / 2 : ℝ) 1, Real.exp (-L / 16) ∂S_law := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ s in Icc (1 / 2 : ℝ) 1, (if 0 < s then tailQ L_law (t / s) else 0) ∂S_law := by
            refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              (hq_int t).integrableOn measurableSet_Icc fun s hs => ?_
            have hs_pos : 0 < s := by linarith [hs.1]
            rw [if_pos hs_pos]
            have hle : t / s ≤ 2 * t := by rw [div_le_iff₀ hs_pos]; nlinarith [hs.1, ht_pos]
            rw [← ht2_eq', ← h2t_eq]
            exact measureReal_mono fun x hx => lt_of_le_of_lt hle hx
    linarith
  -- q(t + h) ≤ exp(-(κ L / (32 t)) * h) * q(t) for all h ≥ 0
  have hq_shift : ∀ h : ℝ, 0 ≤ h → q (t + h) ≤ Real.exp (-(κ * L / (32 * t)) * h) * q t := by
    intro h hh
    dsimp only [q]
    rw [← integral_const_mul]
    refine integral_mono_ae (hq_int (t + h)) ((hq_int t).const_mul _) ?_
    have hae : ∀ᵐ s ∂S_law, s ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]; exact hS_supp
    filter_upwards [hae] with s hs
    split_ifs with hs_pos
    · exact hshift_s s hs_pos hs.2 h hh
    · simp
  -- Upper tail of mixed projection: for u > 0 and s_V > 0, Pr[vᵀ(b + S V^{1/2} Ξ) > m + u * s_V] = q(u)
  have hproj_mixed : ∀ (b₀ : Vec d) (V₀ : Mat d) (hV₀ : V₀.PosSemidef) (v : Vec d) (u : ℝ),
      0 < u → 0 < Real.sqrt (dot v (V₀.mulVec v)) →
      (Measure.map (fun sx : ℝ × Vec d => b₀ + sx.1 • ((CFC.sqrt V₀).mulVec sx.2)) (S_law.prod L_law)).real
        {y : Vec d | dot v b₀ + u * Real.sqrt (dot v (V₀.mulVec v)) < dot v y} = q u := by
    intro b₀ V₀ hV₀ v u hu hsV_pos
    set sV := Real.sqrt (dot v (V₀.mulVec v))
    set w := (CFC.sqrt V₀).mulVec v
    have hw_norm : euclidNorm w = sV := by
      unfold euclidNorm; rw [← quadForm_eq_euclidNormSq_sqrt hV₀ v]
    have hherm : (CFC.sqrt V₀)ᵀ = CFC.sqrt V₀ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V₀)).isHermitian.eq
    have hmeas_aff : Measurable (fun sx : ℝ × Vec d => b₀ + sx.1 • ((CFC.sqrt V₀).mulVec sx.2)) :=
      measurable_const.add (measurable_fst.smul ((measurable_mulVec _).comp measurable_snd))
    have hmeas_dotv : Measurable (fun y : Vec d => dot v y) :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
    have hE_meas : MeasurableSet {y : Vec d | dot v b₀ + u * sV < dot v y} :=
      measurableSet_lt measurable_const hmeas_dotv
    have hpre : (fun sx : ℝ × Vec d => b₀ + sx.1 • ((CFC.sqrt V₀).mulVec sx.2)) ⁻¹'
        {y : Vec d | dot v b₀ + u * sV < dot v y} =
        {sx : ℝ × Vec d | u * sV < sx.1 * dot w sx.2} := by
      ext ⟨s, x⟩
      simp only [mem_preimage, mem_setOf_eq, dot_add_right, dot_smul_right]
      have hdw : dot v ((CFC.sqrt V₀).mulVec x) = dot w x := by
        rw [dot_comm, dot_mulVec_transpose, hherm, dot_comm]
      rw [hdw]; constructor <;> intro h <;> linarith
    have hpre_meas : MeasurableSet {sx : ℝ × Vec d | u * sV < sx.1 * dot w sx.2} :=
      measurableSet_lt measurable_const (measurable_fst.mul
        ((Finset.measurable_sum (s := Finset.univ) (f := fun i (x : Vec d) => w i * x i)
          fun i _ => measurable_const.mul (measurable_pi_apply i)).comp measurable_snd))
    rw [Measure.real_def, Measure.map_apply hmeas_aff hE_meas, hpre, Measure.prod_apply hpre_meas]
    -- For each s ∈ [0, 1], section L_law {x | u * sV < s * dot w x} is Q(u / s) if s > 0, else 0
    have hae : ∀ᵐ s ∂S_law, s ∈ Icc (0 : ℝ) 1 := by rw [ae_iff]; exact hS_supp
    have hsec : ∀ᵐ s ∂S_law,
        L_law (Prod.mk s ⁻¹' {sx : ℝ × Vec d | u * sV < sx.1 * dot w sx.2}) =
        ENNReal.ofReal (if 0 < s then tailQ L_law (u / s) else 0) := by
      filter_upwards [hae] with s hs
      by_cases hs_pos : 0 < s
      · rw [if_pos hs_pos]
        have hsym := map_dot_eq_mul_coord0 hL_sym w
        have hmeas_dotw : Measurable (fun x : Vec d => dot w x) :=
          Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
        have hset : Prod.mk s ⁻¹' {sx : ℝ × Vec d | u * sV < sx.1 * dot w sx.2} =
            (fun x : Vec d => dot w x) ⁻¹' Ioi (u * sV / s) := by
          ext x; simp only [mem_preimage, mem_setOf_eq, mem_Ioi]
          exact (div_lt_iff₀' hs_pos).symm
        have hmeas_sc : Measurable (fun x : Vec d => euclidNorm w * coord0 x) :=
          measurable_const.mul (measurable_pi_apply _)
        rw [hset, ← Measure.map_apply hmeas_dotw measurableSet_Ioi, hsym,
            Measure.map_apply hmeas_sc measurableSet_Ioi, hw_norm]
        have hset2 : (fun x : Vec d => sV * coord0 x) ⁻¹' Ioi (u * sV / s) =
            {x : Vec d | u / s < coord0 x} := by
          ext x; simp only [mem_preimage, mem_Ioi, mem_setOf_eq]
          have hrew : u * sV / s = sV * (u / s) := by ring
          rw [hrew]; constructor <;> intro h <;> nlinarith
        rw [hset2, tailQ, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top L_law _)]
      · have hs0 : s = 0 := le_antisymm (not_lt.mp hs_pos) hs.1
        rw [if_neg hs_pos, ENNReal.ofReal_zero]
        have hset : Prod.mk s ⁻¹' {sx : ℝ × Vec d | u * sV < sx.1 * dot w sx.2} = ∅ := by
          ext x; simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false, hs0, zero_mul]
          linarith [mul_pos hu hsV_pos]
        rw [hset, measure_empty]
    have hnn_q : ∀ s : ℝ, 0 ≤ (if 0 < s then tailQ L_law (u / s) else 0) := fun s => by
      by_cases h : 0 < s
      · simp only [if_pos h]; unfold tailQ; exact measureReal_nonneg
      · simp [h]
    rw [lintegral_congr_ae hsec, ← ofReal_integral_eq_lintegral_ofReal (hq_int u) (ae_of_all _ hnn_q),
        ENNReal.toReal_ofReal (integral_nonneg hnn_q)]
  -- Now replicate the exact sensitivity proof of Part 2 with q and t!
  have hcore : ∀ (b₁ b₂ : Vec d) (V₁ V₂ : Mat d) (hV₁ : V₁.PosSemidef) (hV₂ : V₂.PosSemidef)
      (v : Vec d),
      TwoSidedIndist (3 * ε) (Real.exp (-L / 3))
        (Measure.map (fun sx : ℝ × Vec d => b₁ + sx.1 • ((CFC.sqrt V₁).mulVec sx.2)) (S_law.prod L_law))
        (Measure.map (fun sx : ℝ × Vec d => b₂ + sx.1 • ((CFC.sqrt V₂).mulVec sx.2)) (S_law.prod L_law)) →
      dot v (V₂.mulVec v) ≤ dot v (V₁.mulVec v) →
      dot v b₂ ≤ dot v b₁ →
      (dot v (V₂.mulVec v) = 0 → dot v (V₁.mulVec v) = 0 ∧ dot v b₁ = dot v b₂) ∧
      (0 < dot v (V₂.mulVec v) →
        Real.sqrt (dot v (V₁.mulVec v)) - Real.sqrt (dot v (V₂.mulVec v)) ≤
          (128 * ε / (κ * L)) * Real.sqrt (dot v (V₂.mulVec v)) ∧
        dot v b₁ - dot v b₂ ≤ (64 * ε * tL / (κ * L)) * Real.sqrt (dot v (V₂.mulVec v))) := by
    intro b₁ b₂ V₁ V₂ hV₁ hV₂ v hind12 hs_le hm_le
    set s₁ := Real.sqrt (dot v (V₁.mulVec v))
    set s₂ := Real.sqrt (dot v (V₂.mulVec v))
    set m₁ := dot v b₁
    set m₂ := dot v b₂
    have hs2_le_s1 : s₂ ≤ s₁ := Real.sqrt_le_sqrt hs_le
    have hq2_nn : 0 ≤ dot v (V₂.mulVec v) := by
      rw [quadForm_eq_euclidNormSq_sqrt hV₂ v]; exact euclidNormSq_nonneg _
    have hq1_nn : 0 ≤ dot v (V₁.mulVec v) := le_trans hq2_nn hs_le
    have hmeas_dotv : Measurable (fun y : Vec d => dot v y) :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
    constructor
    · -- Null case: vᵀ V₂ v = 0
      intro hq2_zero
      have hw2_zero : (CFC.sqrt V₂).mulVec v = 0 := by
        rw [← euclidNormSq_eq_zero_iff, ← quadForm_eq_euclidNormSq_sqrt hV₂ v]; exact hq2_zero
      have hherm2 : (CFC.sqrt V₂)ᵀ = CFC.sqrt V₂ :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V₂)).isHermitian.eq
      have hmeas_aff2 : Measurable (fun sx : ℝ × Vec d => b₂ + sx.1 • ((CFC.sqrt V₂).mulVec sx.2)) :=
        measurable_const.add (measurable_fst.smul ((measurable_mulVec _).comp measurable_snd))
      have hq1_zero : dot v (V₁.mulVec v) = 0 := by
        by_contra hne
        have hs1_pos : 0 < s₁ := Real.sqrt_pos.mpr (lt_of_le_of_ne hq1_nn (Ne.symm hne))
        let E : Set (Vec d) := {y : Vec d | m₁ + t * s₁ < dot v y}
        have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hmeas_dotv
        have hprob1 : (Measure.map (fun sx : ℝ × Vec d => b₁ + sx.1 • ((CFC.sqrt V₁).mulVec sx.2))
            (S_law.prod L_law)).real E = q t := hproj_mixed b₁ V₁ hV₁ v t ht_pos hs1_pos
        have hprob2 : (Measure.map (fun sx : ℝ × Vec d => b₂ + sx.1 • ((CFC.sqrt V₂).mulVec sx.2))
            (S_law.prod L_law)).real E = 0 := by
          rw [Measure.real_def, Measure.map_apply hmeas_aff2 hE_meas]
          have hpre : (fun sx : ℝ × Vec d => b₂ + sx.1 • ((CFC.sqrt V₂).mulVec sx.2)) ⁻¹' E = ∅ := by
            ext ⟨s, x⟩; simp only [E, mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false,
                                    dot_add_right, dot_smul_right]
            have h0 : dot v ((CFC.sqrt V₂).mulVec x) = 0 := by
              rw [dot_comm, dot_mulVec_transpose, hherm2, hw2_zero, dot_comm]; simp [dot]
            rw [h0, mul_zero, add_zero]
            linarith [mul_pos ht_pos hs1_pos]
          rw [hpre, measure_empty, ENNReal.toReal_zero]
        have hdp := (hind12 E hE_meas).1
        rw [hprob1, hprob2, mul_zero, zero_add] at hdp
        -- Contradiction: (3/4) * exp(-L/16) ≤ q(t) ≤ exp(-L/3) fails for L ≥ 128
        have hcontra : Real.exp (-L / 3) < (3 / 4 : ℝ) * Real.exp (-L / 16) := by
          have h1 : Real.exp (-13 * L / 48) < 3 / 4 := by
            have h2 : (2 : ℝ) < Real.exp (13 * L / 48) := by linarith [Real.add_one_le_exp (13 * L / 48)]
            have h3 : Real.exp (-13 * L / 48) < 1 / 2 := by
              rw [show -13 * L / 48 = -(13 * L / 48) by ring, Real.exp_neg, one_div]
              exact (inv_lt_inv₀ (Real.exp_pos _) two_pos).mpr h2
            linarith
          have hmul : Real.exp (-L / 3) = Real.exp (-13 * L / 48) * Real.exp (-L / 16) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hmul]; exact mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
        linarith
      refine ⟨hq1_zero, ?_⟩
      -- Both V₁, V₂ null in direction v: singleton {m₂} forces m₁ = m₂
      by_contra hne_m
      have hw1_zero : (CFC.sqrt V₁).mulVec v = 0 := by
        rw [← euclidNormSq_eq_zero_iff, ← quadForm_eq_euclidNormSq_sqrt hV₁ v]; exact hq1_zero
      have hherm1 : (CFC.sqrt V₁)ᵀ = CFC.sqrt V₁ :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V₁)).isHermitian.eq
      have hmeas_aff1 : Measurable (fun sx : ℝ × Vec d => b₁ + sx.1 • ((CFC.sqrt V₁).mulVec sx.2)) :=
        measurable_const.add (measurable_fst.smul ((measurable_mulVec _).comp measurable_snd))
      let E : Set (Vec d) := {y : Vec d | dot v y = m₂}
      have hE_meas : MeasurableSet E := measurableSet_eq_fun hmeas_dotv measurable_const
      have hprob2_one : (Measure.map (fun sx : ℝ × Vec d => b₂ + sx.1 • ((CFC.sqrt V₂).mulVec sx.2))
          (S_law.prod L_law)).real E = 1 := by
        rw [Measure.real_def, Measure.map_apply hmeas_aff2 hE_meas]
        have hpre : (fun sx : ℝ × Vec d => b₂ + sx.1 • ((CFC.sqrt V₂).mulVec sx.2)) ⁻¹' E = Set.univ := by
          ext ⟨s, x⟩; simp only [E, mem_preimage, mem_setOf_eq, mem_univ, iff_true, dot_add_right, dot_smul_right]
          have h0 : dot v ((CFC.sqrt V₂).mulVec x) = 0 := by
            rw [dot_comm, dot_mulVec_transpose, hherm2, hw2_zero, dot_comm]; simp [dot]
          rw [h0, mul_zero, add_zero]
        rw [hpre, measure_univ, ENNReal.toReal_one]
      have hprob1_zero : (Measure.map (fun sx : ℝ × Vec d => b₁ + sx.1 • ((CFC.sqrt V₁).mulVec sx.2))
          (S_law.prod L_law)).real E = 0 := by
        rw [Measure.real_def, Measure.map_apply hmeas_aff1 hE_meas]
        have hpre : (fun sx : ℝ × Vec d => b₁ + sx.1 • ((CFC.sqrt V₁).mulVec sx.2)) ⁻¹' E = ∅ := by
          ext ⟨s, x⟩; simp only [E, mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false, dot_add_right, dot_smul_right]
          have h0 : dot v ((CFC.sqrt V₁).mulVec x) = 0 := by
            rw [dot_comm, dot_mulVec_transpose, hherm1, hw1_zero, dot_comm]; simp [dot]
          rw [h0, mul_zero, add_zero]; exact hne_m
        rw [hpre, measure_empty, ENNReal.toReal_zero]
      have hdp := (hind12 E hE_meas).2
      rw [hprob2_one, hprob1_zero, mul_zero, zero_add] at hdp
      have hlt : Real.exp (-L / 3) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    · -- Positive case: s₁ ≥ s₂ > 0
      intro hq2_pos
      have hs2_pos : 0 < s₂ := Real.sqrt_pos.mpr hq2_pos
      have hs1_pos : 0 < s₁ := lt_of_lt_of_le hs2_pos hs2_le_s1
      set h : ℝ := ((m₁ - m₂) + t * (s₁ - s₂)) / s₂
      have hh_nn : 0 ≤ h := div_nonneg (by nlinarith) hs2_pos.le
      let E : Set (Vec d) := {y : Vec d | m₁ + t * s₁ < dot v y}
      have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hmeas_dotv
      have hprob1 : (Measure.map (fun sx : ℝ × Vec d => b₁ + sx.1 • ((CFC.sqrt V₁).mulVec sx.2))
          (S_law.prod L_law)).real E = q t := hproj_mixed b₁ V₁ hV₁ v t ht_pos hs1_pos
      have hE_eq2 : E = {y : Vec d | m₂ + (t + h) * s₂ < dot v y} := by
        ext y; simp only [E, mem_setOf_eq]
        have hrew : m₂ + (t + h) * s₂ = m₁ + t * s₁ := by
          dsimp only [h]; field_simp [hs2_pos.ne']; ring
        rw [hrew]
      have hprob2 : (Measure.map (fun sx : ℝ × Vec d => b₂ + sx.1 • ((CFC.sqrt V₂).mulVec sx.2))
          (S_law.prod L_law)).real E = q (t + h) := by
        rw [hE_eq2]; exact hproj_mixed b₂ V₂ hV₂ v (t + h) (by linarith) hs2_pos
      have hdp := (hind12 E hE_meas).1
      rw [hprob1, hprob2] at hdp
      have h1 : q t ≤ Real.exp (3 * ε) * (Real.exp (-(κ * L / (32 * t)) * h) * q t) + Real.exp (-L / 3) := by
        linarith [mul_le_mul_of_nonneg_left (hq_shift h hh_nn) (Real.exp_pos (3 * ε)).le]
      have hqt_pos : 0 < q t := lt_of_lt_of_le (by positivity) hqt_ge
      have herr : Real.exp (-L / 3) / q t ≤ ε / 2 := by
        have hstep1 : Real.exp (-L / 3) / q t ≤ (4 / 3 : ℝ) * Real.exp (-13 * L / 48) := by
          have hdiv := div_le_div_of_nonneg_left (Real.exp_pos (-L / 3)).le (by positivity) hqt_ge
          have hrew : Real.exp (-L / 3) / ((3 / 4 : ℝ) * Real.exp (-L / 16)) =
              (4 / 3 : ℝ) * Real.exp (-13 * L / 48) := by
            rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, show (3 / 4 : ℝ)⁻¹ = (4 / 3 : ℝ) by norm_num]
            calc Real.exp (-L / 3) * (4 / 3 * Real.exp (-(-L / 16)))
                = (4 / 3 : ℝ) * (Real.exp (-L / 3) * Real.exp (-(-L / 16))) := by ring
              _ = (4 / 3 : ℝ) * Real.exp (-13 * L / 48) := by
                  rw [← Real.exp_add]; congr 2; ring
          linarith
        have hstep2 : (4 / 3 : ℝ) * Real.exp (-13 * L / 48) ≤ (1 / 2 : ℝ) * Real.exp (-L / 16) := by
          have h2 : (8 / 3 : ℝ) ≤ Real.exp (5 * L / 24) := by
            linarith [Real.add_one_le_exp (5 * L / 24)]
          have h3 : (4 / 3 : ℝ) * Real.exp (-5 * L / 24) ≤ 1 / 2 := by
            rw [show -5 * L / 24 = -(5 * L / 24) by ring, Real.exp_neg]
            have := (inv_le_inv₀ (Real.exp_pos _) (show (0 : ℝ) < 8 / 3 by norm_num)).mpr h2
            linarith
          have hmul : Real.exp (-13 * L / 48) = Real.exp (-5 * L / 24) * Real.exp (-L / 16) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hmul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        linarith
      have h2 : 1 ≤ Real.exp (3 * ε - (κ * L / (32 * t)) * h) + Real.exp (-L / 3) / q t := by
        have hdiv := (div_le_div_iff_of_pos_right hqt_pos).mpr h1
        rw [div_self hqt_pos.ne', add_div] at hdiv
        have ht1 : Real.exp (3 * ε) * (Real.exp (-(κ * L / (32 * t)) * h) * q t) / q t =
            Real.exp (3 * ε - (κ * L / (32 * t)) * h) := by
          rw [mul_div_assoc, mul_div_cancel_right₀ _ hqt_pos.ne', ← Real.exp_add]
          congr 1; ring
        rwa [ht1] at hdiv
      have hexp_neg_eps : Real.exp (-ε) ≤ 1 - ε / 2 := by
        have h1' : 1 + ε + ε ^ 2 / 2 ≤ Real.exp ε := by
          have := Real.sum_le_exp_of_nonneg hε_pos.le 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have hprod : 1 ≤ (1 - ε / 2) * Real.exp ε := by
          have h2' : (1 - ε / 2) * (1 + ε + ε ^ 2 / 2) ≤ (1 - ε / 2) * Real.exp ε :=
            mul_le_mul_of_nonneg_left h1' (by linarith)
          nlinarith [sq_nonneg ε]
        rw [Real.exp_neg]
        have := (div_le_iff₀ (Real.exp_pos ε)).mpr hprod
        rwa [one_div] at this
      have h4 : (κ * L / (32 * t)) * h ≤ 4 * ε := by
        have h3 : Real.exp (-ε) ≤ Real.exp (3 * ε - (κ * L / (32 * t)) * h) := by linarith
        linarith [Real.exp_le_exp.mp h3]
      have hh_bound : h ≤ 128 * ε * t / (κ * L) := by
        have hpos : 0 < κ * L / (32 * t) := by positivity
        have h5 := (le_div_iff₀' hpos).mpr h4
        have hrew : 4 * ε / (κ * L / (32 * t)) = 128 * ε * t / (κ * L) := by
          field_simp [ht_pos.ne', hκ_pos.ne', (show (0 : ℝ) < L by linarith).ne']; ring
        linarith
      have hnum_le : (m₁ - m₂) + t * (s₁ - s₂) ≤ (128 * ε * t / (κ * L)) * s₂ := by
        dsimp only [h] at hh_bound
        exact (div_le_iff₀ hs2_pos).mp hh_bound
      constructor
      · have ht_step : t * (s₁ - s₂) ≤ t * ((128 * ε / (κ * L)) * s₂) := by
          have : (128 * ε * t / (κ * L)) * s₂ = t * ((128 * ε / (κ * L)) * s₂) := by ring
          linarith
        exact le_of_mul_le_mul_left ht_step ht_pos
      · have hs_nn : 0 ≤ t * (s₁ - s₂) := mul_nonneg ht_pos.le (by linarith)
        have h2t_bound : 128 * ε * t / (κ * L) ≤ 64 * ε * tL / (κ * L) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith
        have hmul : (128 * ε * t / (κ * L)) * s₂ ≤ (64 * ε * tL / (κ * L)) * s₂ :=
          mul_le_mul_of_nonneg_right h2t_bound hs2_pos.le
        linarith
  -- Symmetrize exactly as in Part 2
  intro v
  have hordered : ∀ (b₁ b₂ : Vec d) (V₁ V₂ : Mat d) (hV₁ : V₁.PosSemidef) (hV₂ : V₂.PosSemidef),
      TwoSidedIndist (3 * ε) (Real.exp (-L / 3))
        (Measure.map (fun sx : ℝ × Vec d => b₁ + sx.1 • ((CFC.sqrt V₁).mulVec sx.2)) (S_law.prod L_law))
        (Measure.map (fun sx : ℝ × Vec d => b₂ + sx.1 • ((CFC.sqrt V₂).mulVec sx.2)) (S_law.prod L_law)) →
      dot v (V₂.mulVec v) ≤ dot v (V₁.mulVec v) →
      |dot v ((V₁ - V₂).mulVec v)| ≤ (320 * ε / (κ * L)) * dot v (V₂.mulVec v) ∧
      |dot v (b₁ - b₂)| ≤ (64 * ε * tL / (κ * L)) * Real.sqrt (dot v (V₂.mulVec v)) ∧
      (dot v (V₂.mulVec v) = 0 → dot v (V₁.mulVec v) = 0 ∧ dot v b₁ = dot v b₂) := by
    intro b₁ b₂ V₁ V₂ hV₁ hV₂ hind12 hs_le
    have hsign : ∃ w : Vec d, (w = v ∨ w = -v) ∧ dot w b₂ ≤ dot w b₁ := by
      rcases le_or_gt (dot v b₂) (dot v b₁) with h | h
      · exact ⟨v, Or.inl rfl, h⟩
      · exact ⟨-v, Or.inr rfl, by rw [dot_neg_left, dot_neg_left]; linarith⟩
    obtain ⟨w, hw_sign, hwm⟩ := hsign
    have hw_quad : ∀ M : Mat d, dot w (M.mulVec w) = dot v (M.mulVec v) := by
      intro M; rcases hw_sign with rfl | rfl
      · rfl
      · rw [Matrix.mulVec_neg, dot_neg_left, dot_comm, dot_neg_left, neg_neg, dot_comm]
    have hw_b : |dot w (b₁ - b₂)| = |dot v (b₁ - b₂)| := by
      rcases hw_sign with rfl | rfl; rfl; rw [dot_neg_left, abs_neg]
    have hcore_w := hcore b₁ b₂ V₁ V₂ hV₁ hV₂ w hind12 (by rwa [hw_quad, hw_quad]) hwm
    have hnull : dot v (V₂.mulVec v) = 0 → dot v (V₁.mulVec v) = 0 ∧ dot v b₁ = dot v b₂ := by
      intro h0
      have h1 := hcore_w.1 (by rwa [hw_quad])
      rw [hw_quad] at h1
      refine ⟨h1.1, ?_⟩
      rcases hw_sign with rfl | rfl; exact h1.2; rw [dot_neg_left, dot_neg_left] at h1; linarith [h1.2]
    have hq2_nn : 0 ≤ dot v (V₂.mulVec v) := by
      rw [quadForm_eq_euclidNormSq_sqrt hV₂ v]; exact euclidNormSq_nonneg _
    by_cases hq2_zero : dot v (V₂.mulVec v) = 0
    · obtain ⟨hq1_zero, hbm⟩ := hnull hq2_zero
      refine ⟨?_, ?_, hnull⟩
      · rw [Matrix.sub_mulVec, dot_sub_right, hq1_zero, hq2_zero, sub_self, abs_zero, mul_zero]
      · rw [dot_sub_right, hbm, sub_self, abs_zero, hq2_zero, Real.sqrt_zero, mul_zero]
    · have hq2_pos : 0 < dot v (V₂.mulVec v) := lt_of_le_of_ne hq2_nn (Ne.symm hq2_zero)
      obtain ⟨hs_diff, hm_diff⟩ := hcore_w.2 (by rwa [hw_quad])
      rw [hw_quad, hw_quad] at hs_diff; rw [hw_quad] at hm_diff
      set s₁ := Real.sqrt (dot v (V₁.mulVec v))
      set s₂ := Real.sqrt (dot v (V₂.mulVec v))
      have hs2_le_s1 : s₂ ≤ s₁ := Real.sqrt_le_sqrt hs_le
      set η := 128 * ε / (κ * L)
      have hκL : 256 ≤ κ * L := by have := (div_le_iff₀ hκ_pos).mp hLκ; linarith
      have hη_le : η ≤ 1 / 2 := by
        dsimp only [η]; rw [div_le_iff₀ (by positivity)]; linarith
      have hquad_diff : |dot v ((V₁ - V₂).mulVec v)| ≤ (320 * ε / (κ * L)) * dot v (V₂.mulVec v) := by
        rw [Matrix.sub_mulVec, dot_sub_right, abs_of_nonneg (by linarith)]
        have hsq1 : dot v (V₁.mulVec v) = s₁ ^ 2 := (Real.sq_sqrt (le_trans hq2_nn hs_le)).symm
        have hsq2 : dot v (V₂.mulVec v) = s₂ ^ 2 := (Real.sq_sqrt hq2_nn).symm
        rw [hsq1, hsq2]
        have hsum_le : s₁ + s₂ ≤ (2 + η) * s₂ := by linarith
        have hprod : (s₁ + s₂) * (s₁ - s₂) ≤ (2 + η) * η * s₂ ^ 2 := by
          have h1 := mul_le_mul hsum_le hs_diff (by linarith) (by positivity)
          linarith [show (2 + η) * s₂ * (η * s₂) = (2 + η) * η * s₂ ^ 2 by ring]
        have hcoeff : (2 + η) * η ≤ (5 / 2) * η := by nlinarith [show 0 ≤ η by positivity]
        have h52 : (5 / 2) * η = 320 * ε / (κ * L) := by dsimp only [η]; ring
        nlinarith [sq_nonneg s₂]
      have hb_diff : |dot v (b₁ - b₂)| ≤ (64 * ε * tL / (κ * L)) * s₂ := by
        rw [← hw_b, dot_sub_right, abs_of_nonneg (by linarith)]; exact hm_diff
      exact ⟨hquad_diff, hb_diff, hnull⟩
  have hind_sym : TwoSidedIndist (3 * ε) (Real.exp (-L / 3))
      (Measure.map (fun sx : ℝ × Vec d => b' + sx.1 • ((CFC.sqrt V').mulVec sx.2)) (S_law.prod L_law))
      (Measure.map (fun sx : ℝ × Vec d => b + sx.1 • ((CFC.sqrt V).mulVec sx.2)) (S_law.prod L_law)) :=
    fun E hE => (hind E hE).symm
  rcases le_or_gt (dot v (V'.mulVec v)) (dot v (V.mulVec v)) with hle | hlt
  · obtain ⟨h1, h2, h3⟩ := hordered b b' V V' hV hV' hind hle
    refine ⟨h1, h2, ⟨fun h0 => ?_, fun h0 => (h3 h0).1⟩, fun h0 => (h3 h0).2⟩
    have hq'_nn : 0 ≤ dot v (V'.mulVec v) := by
      rw [quadForm_eq_euclidNormSq_sqrt hV' v]; exact euclidNormSq_nonneg _
    linarith
  · obtain ⟨h1, h2, h3⟩ := hordered b' b V' V hV' hV hind_sym hlt.le
    have hq_le : dot v (V.mulVec v) ≤ dot v (V'.mulVec v) := hlt.le
    have h1' : |dot v ((V - V').mulVec v)| ≤ (320 * ε / (κ * L)) * dot v (V'.mulVec v) := by
      have hneg : |dot v ((V - V').mulVec v)| = |dot v ((V' - V).mulVec v)| := by
        rw [Matrix.sub_mulVec, Matrix.sub_mulVec, dot_sub_right, dot_sub_right, abs_sub_comm]
      rw [hneg]; exact le_trans h1 (mul_le_mul_of_nonneg_left hq_le (by positivity))
    have h2' : |dot v (b - b')| ≤ (64 * ε * tL / (κ * L)) * Real.sqrt (dot v (V'.mulVec v)) := by
      have hneg : |dot v (b - b')| = |dot v (b' - b)| := by
        rw [dot_sub_right, dot_sub_right, abs_sub_comm]
      rw [hneg]; exact le_trans h2 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq_le) (by positivity))
    refine ⟨h1', h2', ⟨fun h0 => (h3 h0).1, fun h0 => ?_⟩, fun h0 => ?_⟩
    · have hq_nn : 0 ≤ dot v (V.mulVec v) := by
        rw [quadForm_eq_euclidNormSq_sqrt hV v]; exact euclidNormSq_nonneg _
      linarith
    · have hq_nn : 0 ≤ dot v (V.mulVec v) := by
        rw [quadForm_eq_euclidNormSq_sqrt hV v]; exact euclidNormSq_nonneg _
      have hq0 : dot v (V.mulVec v) = 0 := by linarith
      exact (h3 hq0).2.symm

/-! ### Corollary 1: Universal Doubling for Gaussian Scale Mixtures -/

set_option maxHeartbeats 600000 in
/-- Standard normal upper tail inequality `Q_N(x / 2)^5 ≤ Q_N(x)` for all `x ≥ 0`. -/
theorem stdNormalTail_doubling {x : ℝ} (hx : 0 ≤ x) :
    (stdNormalTail (x / 2)) ^ 5 ≤ stdNormalTail x := by
  -- Express stdNormalTail u as (1/√(2π)) * ∫ t in Ioi u, exp(-t²/2)
  have hrep : ∀ u : ℝ, stdNormalTail u =
      (1 / Real.sqrt (2 * Real.pi)) * ∫ t in Ioi u, Real.exp (-t ^ 2 / 2) := by
    intro u
    unfold stdNormalTail
    rw [Measure.real_def, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ measurableSet_Ioi]
    have hpdf : ∀ t : ℝ, ProbabilityTheory.gaussianPDF 0 1 t =
        ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)) := by
      intro t
      rw [ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal]
      congr 1
      simp only [NNReal.coe_one, mul_one, sub_zero, one_div]
    simp_rw [hpdf]
    have hexp_int : Integrable (fun t : ℝ => Real.exp (-t ^ 2 / 2)) volume := by
      have heq : (fun t : ℝ => Real.exp (-t ^ 2 / 2)) = (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
        ext t; congr 1; ring
      rw [heq]; exact integrable_exp_neg_mul_sq (by norm_num)
    have hint : Integrable (fun t : ℝ => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)) volume :=
      hexp_int.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
          (ae_of_all _ fun t => by positivity),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity),
        integral_const_mul]
  -- Upper bound: Q_N(x / 2) ≤ (1 / 2) * exp(-x² / 8)
  have hupper : stdNormalTail (x / 2) ≤ (1 / 2 : ℝ) * Real.exp (-x ^ 2 / 8) := by
    rw [hrep (x / 2)]
    -- Translate t = x/2 + s: ∫_{Ioi (x/2)} exp(-t²/2) = ∫_{Ioi 0} exp(-(x/2 + s)²/2)
    have htrans : ∫ t in Ioi (x / 2), Real.exp (-t ^ 2 / 2) =
        ∫ s in Ioi (0 : ℝ), Real.exp (-(s + x / 2) ^ 2 / 2) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      rw [← MeasureTheory.integral_add_right_eq_self
        (fun t : ℝ => (Ioi (x / 2)).indicator (fun y => Real.exp (-y ^ 2 / 2)) t) (x / 2)]
      congr 1; funext s
      by_cases hs : 0 < s
      · have hs' : x / 2 < s + x / 2 := by linarith
        simp [Set.indicator, hs, hs']
      · have hs' : ¬ (x / 2 < s + x / 2) := by linarith
        simp [Set.indicator, hs, hs']
    rw [htrans]
    have hint1 : IntegrableOn (fun s : ℝ => Real.exp (-(s + x / 2) ^ 2 / 2)) (Ioi 0) := by
      have heq : (fun s : ℝ => Real.exp (-(s + x / 2) ^ 2 / 2)) =
          (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * (s + x / 2) ^ 2)) := by ext s; congr 1; ring
      rw [heq]; exact (integrable_exp_neg_mul_sq (by norm_num)).comp_add_right (x / 2) |>.integrableOn
    have hint2 : IntegrableOn (fun s : ℝ => Real.exp (-x ^ 2 / 8) * Real.exp (-s ^ 2 / 2)) (Ioi 0) := by
      have heq : (fun s : ℝ => Real.exp (-s ^ 2 / 2)) =
          (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * s ^ 2)) := by ext s; congr 1; ring
      have h : Integrable (fun s : ℝ => Real.exp (-s ^ 2 / 2)) volume := by
        rw [heq]; exact integrable_exp_neg_mul_sq (by norm_num)
      exact (h.const_mul _).integrableOn
    have hle : ∫ s in Ioi (0 : ℝ), Real.exp (-(s + x / 2) ^ 2 / 2) ≤
        ∫ s in Ioi (0 : ℝ), Real.exp (-x ^ 2 / 8) * Real.exp (-s ^ 2 / 2) := by
      refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun s hs => ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hs])
    have hgauss : ∫ s in Ioi (0 : ℝ), Real.exp (-s ^ 2 / 2) = Real.sqrt (2 * Real.pi) / 2 := by
      have hg := integral_gaussian_Ioi (1 / 2 : ℝ)
      have heq : (∫ s in Ioi (0 : ℝ), Real.exp (-s ^ 2 / 2)) =
          ∫ s in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * s ^ 2) := by
        congr 1; ext s; congr 1; ring
      rw [heq, hg]
      have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
      rw [hpi]
    rw [integral_const_mul, hgauss] at hle
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    calc (1 / Real.sqrt (2 * Real.pi)) * ∫ s in Ioi (0 : ℝ), Real.exp (-(s + x / 2) ^ 2 / 2)
        ≤ (1 / Real.sqrt (2 * Real.pi)) * (Real.exp (-x ^ 2 / 8) * (Real.sqrt (2 * Real.pi) / 2)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (1 / 2 : ℝ) * Real.exp (-x ^ 2 / 8) := by field_simp [hsqrt_pos.ne']
  -- Lower bound: Q_N(x) ≥ (1 / √(2π)) * exp(-(x + 1)² / 2)
  have hlower : (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x + 1) ^ 2 / 2) ≤ stdNormalTail x := by
    rw [hrep x]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hint : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (Ioi x) := by
      have heq : (fun t : ℝ => Real.exp (-t ^ 2 / 2)) =
          (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by ext t; congr 1; ring
      rw [heq]; exact (integrable_exp_neg_mul_sq (by norm_num)).integrableOn
    have hsub : Ioc x (x + 1) ⊆ Ioi x := fun t ht => ht.1
    calc Real.exp (-(x + 1) ^ 2 / 2)
        = ∫ _ in Ioc x (x + 1), Real.exp (-(x + 1) ^ 2 / 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc]
          simp
      _ ≤ ∫ t in Ioc x (x + 1), Real.exp (-t ^ 2 / 2) := by
          refine setIntegral_mono_on (integrableOn_const (by simp))
            (hint.mono_set hsub) measurableSet_Ioc fun t ht => ?_
          exact Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
      _ ≤ ∫ t in Ioi x, Real.exp (-t ^ 2 / 2) :=
          setIntegral_mono_set hint (ae_of_all _ fun t => (Real.exp_pos _).le)
            (Filter.Eventually.of_forall hsub)
  -- Numerical comparison: (1/32) * exp(-5x²/8) ≤ (1/√(2π)) * exp(-(x+1)²/2)
  have hpow5 : (stdNormalTail (x / 2)) ^ 5 ≤ (1 / 32 : ℝ) * Real.exp (-5 * x ^ 2 / 8) := by
    have hnn : 0 ≤ stdNormalTail (x / 2) := measureReal_nonneg
    calc (stdNormalTail (x / 2)) ^ 5
        ≤ ((1 / 2 : ℝ) * Real.exp (-x ^ 2 / 8)) ^ 5 := pow_le_pow_left₀ hnn hupper 5
      _ = (1 / 32 : ℝ) * (Real.exp (-x ^ 2 / 8)) ^ 5 := by ring
      _ = (1 / 32 : ℝ) * Real.exp (-5 * x ^ 2 / 8) := by
          rw [← Real.exp_nat_mul]; congr 2; ring
  -- Need √(2π) * exp(5/2) ≤ 32, i.e. 2π * exp(5) ≤ 1024
  have hconst : Real.sqrt (2 * Real.pi) * Real.exp (5 / 2 : ℝ) ≤ 32 := by
    have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d4]
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have he5 : Real.exp 5 < 150 := by
      have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h5]
      have : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      linarith [show (2.72 : ℝ) ^ 5 < 150 by norm_num]
    have hsq : (Real.sqrt (2 * Real.pi) * Real.exp (5 / 2 : ℝ)) ^ 2 ≤ (32 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      norm_num
      nlinarith [Real.pi_pos, Real.exp_pos (5 : ℝ)]
    nlinarith [Real.sqrt_nonneg (2 * Real.pi), Real.exp_pos (5 / 2 : ℝ)]
  have hquad : -(5 : ℝ) / 2 ≤ x ^ 2 / 8 - x - 1 / 2 := by nlinarith [sq_nonneg (x - 4)]
  have hexp_cmp : (1 / 32 : ℝ) * Real.exp (-5 * x ^ 2 / 8) ≤
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x + 1) ^ 2 / 2) := by
    have h1 : Real.sqrt (2 * Real.pi) * Real.exp (-5 * x ^ 2 / 8) ≤
        32 * Real.exp (-(x + 1) ^ 2 / 2) := by
      have h2 : Real.exp (-5 * x ^ 2 / 8) = Real.exp (-(x + 1) ^ 2 / 2) * Real.exp (-(x ^ 2 / 8 - x - 1 / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h2]
      have h3 : Real.exp (-(x ^ 2 / 8 - x - 1 / 2)) ≤ Real.exp (5 / 2 : ℝ) :=
        Real.exp_le_exp.mpr (by linarith)
      have h4 : Real.sqrt (2 * Real.pi) * Real.exp (-(x ^ 2 / 8 - x - 1 / 2)) ≤ 32 :=
        (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)).trans hconst
      nlinarith [Real.exp_pos (-(x + 1) ^ 2 / 2)]
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ (by norm_num) hsqrt_pos]
    linarith
  linarith

/-- **Corollary 1 (Universal Doubling for Gaussian Scale Mixtures, `cor:gsm-doubling`)**:
For any Gaussian scale mixture `Ξ =^d √W * G` (`G ~ 𝓝(0, I_d)` independent of `W > 0`),
`Q(u / 2)^5 ≤ Q(u)` for all `u ≥ 0`, equivalently `Q(u / 2) ≤ Q(u)^(1 / 5)` and
`ψ(u / 2) ≥ (1 / 5) * ψ(u)`. -/
theorem gsm_doubling {d : ℕ} [NeZero d]
    {W_law : Measure ℝ} [IsProbabilityMeasure W_law]
    (hW_pos : W_law (Ioi (0 : ℝ))ᶜ = 0) :
    let L_law : Measure (Vec d) :=
      Measure.map (fun wx : ℝ × Vec d => Real.sqrt wx.1 • wx.2) (W_law.prod (stdGaussian d))
    ∀ u : ℝ, 0 ≤ u →
      (tailQ L_law (u / 2)) ^ 5 ≤ tailQ L_law u ∧
      tailQ L_law (u / 2) ≤ (tailQ L_law u) ^ (1 / 5 : ℝ) := by
  intro L_law u hu
  have hQ_eq : ∀ v : ℝ, tailQ L_law v = ∫ w : ℝ, stdNormalTail (v / Real.sqrt w) ∂W_law := by
    intro v
    unfold tailQ L_law
    have hmeas_smul : Measurable (fun wx : ℝ × Vec d => Real.sqrt wx.1 • wx.2) :=
      (Real.continuous_sqrt.measurable.comp measurable_fst).smul measurable_snd
    have hE_meas : MeasurableSet {x : Vec d | v < coord0 x} :=
      measurableSet_lt measurable_const (measurable_pi_apply _)
    have hpre_meas : MeasurableSet ((fun wx : ℝ × Vec d => Real.sqrt wx.1 • wx.2) ⁻¹' {x : Vec d | v < coord0 x}) :=
      hmeas_smul hE_meas
    rw [Measure.real_def, Measure.map_apply hmeas_smul hE_meas, Measure.prod_apply hpre_meas]
    -- For w > 0, stdGaussian d {x | v < √w * coord0 x} = (gaussianReal 0 1) (Ioi (v / √w))
    have hae : ∀ᵐ w ∂W_law, w ∈ Ioi (0 : ℝ) := by rw [ae_iff]; exact hW_pos
    have hsec : ∀ᵐ w ∂W_law,
        (stdGaussian d) (Prod.mk w ⁻¹' ((fun wx : ℝ × Vec d => Real.sqrt wx.1 • wx.2) ⁻¹'
          {x : Vec d | v < coord0 x})) = ENNReal.ofReal (stdNormalTail (v / Real.sqrt w)) := by
      filter_upwards [hae] with w hw
      have hsw_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
      let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
      have hset : Prod.mk w ⁻¹' ((fun wx : ℝ × Vec d => Real.sqrt wx.1 • wx.2) ⁻¹'
          {x : Vec d | v < coord0 x}) = (fun x : Vec d => x i0) ⁻¹' Ioi (v / Real.sqrt w) := by
        ext x; simp only [mem_preimage, mem_setOf_eq, mem_Ioi, coord0, Pi.smul_apply, smul_eq_mul]
        exact (div_lt_iff₀' hsw_pos).symm
      rw [hset]
      have hmarg : Measure.map (fun x : Vec d => x i0) (stdGaussian d) = ProbabilityTheory.gaussianReal 0 1 := by
        unfold stdGaussian
        exact MeasureTheory.measurePreserving_eval (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) i0 |>.map_eq
      rw [← Measure.map_apply (measurable_pi_apply i0) measurableSet_Ioi, hmarg]
      unfold stdNormalTail
      rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hanti_N' : Antitone stdNormalTail := fun a b hab =>
      measureReal_mono fun x hx => lt_of_le_of_lt hab hx
    have hint_Q : Integrable (fun w : ℝ => stdNormalTail (v / Real.sqrt w)) W_law := by
      have hmeas : Measurable (fun w : ℝ => stdNormalTail (v / Real.sqrt w)) :=
        hanti_N'.measurable.comp (measurable_const.div Real.continuous_sqrt.measurable)
      exact Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun w => by
        unfold stdNormalTail
        rw [Real.norm_of_nonneg measureReal_nonneg, Measure.real_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm))
    rw [lintegral_congr_ae hsec]
    have hofReal := ofReal_integral_eq_lintegral_ofReal hint_Q
      (ae_of_all _ fun w => by unfold stdNormalTail; exact measureReal_nonneg)
    rw [← hofReal, ENNReal.toReal_ofReal (integral_nonneg fun w => by unfold stdNormalTail; exact measureReal_nonneg)]
  have hanti_N : Antitone stdNormalTail := fun a b hab =>
    measureReal_mono fun x hx => lt_of_le_of_lt hab hx
  have hmeas_N : Measurable stdNormalTail := hanti_N.measurable
  -- Apply Jensen on convex function y ↦ y^5 on [0, ∞)
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun y : ℝ => y ^ 5) := convexOn_pow 5
  have hcont5 : ContinuousOn (fun y : ℝ => y ^ 5) (Ici (0 : ℝ)) := (continuous_pow 5).continuousOn
  have hclosed : IsClosed (Ici (0 : ℝ)) := isClosed_Ici
  have hf_int : Integrable (fun w : ℝ => stdNormalTail ((u / 2) / Real.sqrt w)) W_law := by
    have hm : Measurable (fun w : ℝ => stdNormalTail ((u / 2) / Real.sqrt w)) :=
      hmeas_N.comp (measurable_const.div Real.continuous_sqrt.measurable)
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun w => by
      unfold stdNormalTail
      rw [Real.norm_of_nonneg measureReal_nonneg, Measure.real_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm))
  have hf5_int : Integrable (fun w : ℝ => (stdNormalTail ((u / 2) / Real.sqrt w)) ^ 5) W_law := by
    have hm : Measurable (fun w : ℝ => (stdNormalTail ((u / 2) / Real.sqrt w)) ^ 5) :=
      (hmeas_N.comp (measurable_const.div Real.continuous_sqrt.measurable)).pow_const 5
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun w => by
      have h0 : 0 ≤ stdNormalTail ((u / 2) / Real.sqrt w) := measureReal_nonneg
      have h1 : stdNormalTail ((u / 2) / Real.sqrt w) ≤ 1 := by
        unfold stdNormalTail; rw [Measure.real_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm)
      rw [Real.norm_of_nonneg (pow_nonneg h0 5)]
      exact pow_le_one₀ h0 h1)
  have hjensen := hconv.map_integral_le hcont5 hclosed
    (ae_of_all _ fun w => (measureReal_nonneg : 0 ≤ stdNormalTail ((u / 2) / Real.sqrt w)))
    hf_int hf5_int
  have hpow5 : (tailQ L_law (u / 2)) ^ 5 ≤ tailQ L_law u := by
    rw [hQ_eq (u / 2), hQ_eq u]
    refine hjensen.trans ?_
    have hfg_int : Integrable (fun w : ℝ => stdNormalTail (u / Real.sqrt w)) W_law := by
      have hm : Measurable (fun w : ℝ => stdNormalTail (u / Real.sqrt w)) :=
        hmeas_N.comp (measurable_const.div Real.continuous_sqrt.measurable)
      exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun w => by
        unfold stdNormalTail
        rw [Real.norm_of_nonneg measureReal_nonneg, Measure.real_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm))
    refine integral_mono_ae hf5_int hfg_int ?_
    have hae : ∀ᵐ w ∂W_law, w ∈ Ioi (0 : ℝ) := by rw [ae_iff]; exact hW_pos
    filter_upwards [hae] with w hw
    have hdiv : (u / 2) / Real.sqrt w = (u / Real.sqrt w) / 2 := by ring
    rw [hdiv]
    exact stdNormalTail_doubling (div_nonneg hu (Real.sqrt_nonneg w))
  refine ⟨hpow5, ?_⟩
  have hnn : 0 ≤ tailQ L_law (u / 2) := measureReal_nonneg
  have h1 : ((tailQ L_law (u / 2)) ^ (5 : ℝ)) ^ (1 / 5 : ℝ) ≤ (tailQ L_law u) ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hnn _) (by rwa [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]) (by norm_num)
  rw [← Real.rpow_mul hnn] at h1
  norm_num at h1
  exact h1

end InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier
