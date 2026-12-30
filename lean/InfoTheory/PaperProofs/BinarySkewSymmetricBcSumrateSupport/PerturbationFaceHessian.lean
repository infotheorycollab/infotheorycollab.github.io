import Mathlib.Analysis.Calculus.Deriv.Shift
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationActiveLine

/-! # Actual directional Hessians on the full-support chart -/

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

private lemma hasDerivAt_deriv_entropy_row_finite {X : Type*} [Fintype X]
    (K p v : X → ℝ) (hK : ∀ x, 0 ≤ K x) (hp : ∀ x, 0 < p x) :
    HasDerivAt (deriv (fun t : ℝ => negPLogP (∑ x, K x * (p x + t * v x))))
      (-((∑ x, K x * v x) ^ 2 / (Real.log 2 * ∑ x, K x * p x))) 0 := by
  let e := (Fintype.equivFin X).symm
  have hSum (w : X → ℝ) : (∑ i, K (e i) * w (e i)) = ∑ x, K x * w x :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hFun : (fun t : ℝ => negPLogP (∑ i, (K ∘ e) i * ((p ∘ e) i + t * (v ∘ e) i))) =
      (fun t : ℝ => negPLogP (∑ x, K x * (p x + t * v x))) := by
    funext t
    exact congrArg negPLogP (hSum (fun x => p x + t * v x))
  have h := hasDerivAt_deriv_entropyRow_at_fullSupport (K ∘ e) (p ∘ e) (v ∘ e)
    (fun i => hK (e i)) (fun i => hp (e i))
  rw [hFun] at h
  simpa only [Function.comp_def, hSum] using h

/-- The directional quadratic form of the entropy of an actual finite
image of a channel output. -/
noncomputable def imageEntropyQuadratic {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A]
    (T : DMC X Y) (f : X × Y → A) (p v : X → ℝ) : ℝ :=
  ∑ a, -((∑ x, channelOutputRow T f x a * v x) ^ 2 /
    (Real.log 2 * ∑ x, channelOutputRow T f x a * p x))

private lemma affineProbabilityLine_pmf_near {X : Type*} [Fintype X] (p q : ProbDist X) (t₀ : ℝ)
    (hPos : ∀ x, 0 < p.pmf x + t₀ * (q.pmf x - p.pmf x)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x,
      (affineProbabilityLine p q (t + t₀)).pmf x =
        (affineProbabilityLine p q t₀).pmf x + t * (q.pmf x - p.pmf x) := by
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, 0 < p.pmf x + (t + t₀) * (q.pmf x - p.pmf x) :=
    eventually_all.2 fun x => by
      have h : Continuous (fun t : ℝ => p.pmf x + (t + t₀) * (q.pmf x - p.pmf x)) := by fun_prop
      exact h.continuousAt.eventually_const_lt (by simpa only [zero_add] using hPos x)
  filter_upwards [hNear] with t ht x
  rw [affineProbabilityLine_pmf _ _ _ (fun x => (ht x).le),
    affineProbabilityLine_pmf _ _ _ (fun x => (hPos x).le)]
  ring

set_option maxHeartbeats 1400000 in
/-- The second derivative of the actual chart image entropy is its row
quadratic form at every full-support point of the affine line. -/
theorem hasDerivAt_deriv_imageEntropy_affineProbabilityLine {X Y A : Type*}
    [Fintype X] [Fintype Y] [Fintype A] (T : DMC X Y) (f : X × Y → A)
    (p q : ProbDist X) (t₀ : ℝ) (hPos : ∀ x, 0 < p.pmf x + t₀ * (q.pmf x - p.pmf x)) :
    HasDerivAt (deriv (fun t => shannonEntropy ((T.joint (affineProbabilityLine p q t)).map f)))
      (imageEntropyQuadratic T f (affineProbabilityLine p q t₀).pmf (fun x => q.pmf x - p.pmf x)) t₀ := by
  let r := affineProbabilityLine p q t₀
  let v (x : X) := q.pmf x - p.pmf x
  let K (a : A) (x : X) := channelOutputRow T f x a
  let L (a : A) (t : ℝ) := negPLogP (∑ x, K a x * (r.pmf x + t * v x))
  let F (t : ℝ) := ∑ a, L a t
  let E (t : ℝ) := shannonEntropy ((T.joint (affineProbabilityLine p q t)).map f)
  have hr (x : X) : 0 < r.pmf x := by
    dsimp only [r]
    rw [affineProbabilityLine_pmf _ _ _ (fun x => (hPos x).le)]
    exact hPos x
  have hEq : (fun t => E (t + t₀)) =ᶠ[𝓝 0] F := by
    filter_upwards [affineProbabilityLine_pmf_near p q t₀ hPos] with t ht
    simp only [E, F, L, K, v, shannonEntropy, channelOutputRow_joint_map, ht]
    exact Finset.sum_congr rfl fun a _ => congrArg negPLogP
      (Finset.sum_congr rfl fun x _ => mul_comm _ _)
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, 0 < r.pmf x + t * v x :=
    eventually_all.2 fun x => by
      have hc : Continuous (fun t : ℝ => r.pmf x + t * v x) := by fun_prop
      exact hc.continuousAt.eventually_const_lt (by simpa only [zero_mul, add_zero] using hr x)
  have hDiff : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a, DifferentiableAt ℝ (L a) t := by
    filter_upwards [hNear] with t ht a
    by_cases hZ : ∀ x, K a x = 0
    · simp [L, hZ, negPLogP]
    · obtain ⟨x, hx⟩ := not_forall.mp hZ
      have hx' : K a x ≠ 0 := hx
      have hKpos : 0 < K a x := lt_of_le_of_ne (channelOutputRow_nonneg T f x a) hx'.symm
      have hQ : 0 < ∑ y, K a y * (r.pmf y + t * v y) := (mul_pos hKpos (ht x)).trans_le
        (Finset.single_le_sum (fun y _ => mul_nonneg (channelOutputRow_nonneg T f y a) (ht y).le)
          (Finset.mem_univ x))
      have hA : DifferentiableAt ℝ (fun z : ℝ => ∑ x', K a x' * (r.pmf x' + z * v x')) t :=
        DifferentiableAt.fun_sum fun x' _ => by fun_prop
      exact (differentiableAt_negPLogP_of_pos hQ).comp t hA
  have hSumDeriv : deriv F =ᶠ[𝓝 0] fun t => ∑ a, deriv (L a) t := by
    filter_upwards [hDiff] with t ht
    exact deriv_fun_sum (fun a _ => ht a)
  have hSum : HasDerivAt (fun t => ∑ a, deriv (L a) t)
      (imageEntropyQuadratic T f r.pmf v) 0 := by
    exact HasDerivAt.fun_sum fun a _ => hasDerivAt_deriv_entropy_row_finite (K a) r.pmf v
      (fun x => channelOutputRow_nonneg T f x a) hr
  have h := (hSum.congr_of_eventuallyEq hSumDeriv).congr_of_eventuallyEq hEq.deriv
  have hShift : deriv (fun t => E (t + t₀)) = fun t => deriv E (t + t₀) := by
    funext t
    exact deriv_comp_add_const E t₀ t
  rw [hShift] at h
  have hTranslate : HasDerivAt (fun t : ℝ => t - t₀) 1 t₀ :=
    (hasDerivAt_id t₀).sub_const t₀
  have ht := h.comp_of_eq t₀ hTranslate (by simp)
  have hFn : ((fun t => deriv E (t + t₀)) ∘ fun t => t - t₀) = deriv E := by
    funext t
    simp only [Function.comp_def, sub_add_cancel]
  rw [hFn, mul_one] at ht
  exact ht

set_option maxHeartbeats 900000 in
private lemma continuousAt_entropy_row_quadratic {Θ : Type*} [TopologicalSpace Θ] {n : ℕ}
    (K p v : Θ → Fin n → ℝ) (z : Θ)
    (hK : ContinuousAt K z) (hp : ContinuousAt p z) (hv : ContinuousAt v z)
    (hKn : ∀ᶠ t in 𝓝 z, ∀ i, 0 ≤ K t i) (hPos : ∀ i, 0 < p z i) :
    ContinuousAt (fun t => -((∑ i, K t i * v t i) ^ 2 /
      (Real.log 2 * ∑ i, K t i * p t i))) z := by
  have hSq (w : Θ) : (∑ i, K w i * v w i) ^ 2 = ∑ i, ∑ j, (K w i * K w j) * (v w i * v w j) := by
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hEq (t : Θ) :
      (∑ i, ∑ j, (K t i * K t j / (∑ k, K t k * p t k)) * (v t i * v t j)) =
        (∑ i, K t i * v t i) ^ 2 / (∑ k, K t k * p t k) := by
    simp_rw [show ∀ a b c : ℝ, a / b * c = a * c / b by intros; ring,
      ← Finset.sum_div, ← hSq]
  have hSum : ContinuousAt (fun t =>
      ∑ i, ∑ j, (K t i * K t j / (∑ k, K t k * p t k)) * (v t i * v t j)) z := by
    apply tendsto_finsetSum _
    intro i _
    apply tendsto_finsetSum _
    intro j _
    exact (continuousAt_entropy_row_hessian K p i j z hK hp hKn hPos).mul
      (((continuous_apply i).continuousAt.comp hv).mul ((continuous_apply j).continuousAt.comp hv))
  simp_rw [hEq] at hSum
  have hNeg := (hSum.div_const (Real.log 2)).neg
  change ContinuousAt (fun t => -(((∑ i, K t i * v t i) ^ 2 /
      (∑ i, K t i * p t i)) / Real.log 2)) z at hNeg
  simpa only [div_div, mul_comm (Real.log 2)] using hNeg

/-- The actual channel image entropy Hessian varies continuously in channel
rows, full-support laws, and directions, including at zero output rows. -/
theorem continuousAt_imageEntropyQuadratic {Θ X Y A : Type*} [TopologicalSpace Θ]
    [Fintype X] [Fintype Y] [Fintype A]
    (T : Θ → DMC X Y) (f : X × Y → A) (p v : Θ → X → ℝ) (center : Θ)
    (hT : ∀ x y, Continuous (fun t => (T t).trans x y))
    (hp : ContinuousAt p center) (hv : ContinuousAt v center)
    (hPos : ∀ x, 0 < p center x) :
    ContinuousAt (fun t => imageEntropyQuadratic (T t) f (p t) (v t)) center := by
  let e := (Fintype.equivFin X).symm
  let K (a : A) (t : Θ) (i : Fin (Fintype.card X)) := channelOutputRow (T t) f (e i) a
  let p' (t : Θ) (i : Fin (Fintype.card X)) := p t (e i)
  let v' (t : Θ) (i : Fin (Fintype.card X)) := v t (e i)
  have hK (a : A) : Continuous (K a) := by
    apply continuous_pi
    intro i
    classical
    simp only [K, channelOutputRow]
    refine continuous_finsetSum _ fun y _ => ?_
    by_cases h : f (e i, y) = a
    · simpa only [ite_eq_left h] using hT (e i) y
    · simpa only [ite_eq_right h] using (continuous_const : Continuous (fun _ : Θ => (0 : ℝ)))
  have hp' : ContinuousAt p' center := continuousAt_pi.2 fun i => (continuous_apply (e i)).continuousAt.comp hp
  have hv' : ContinuousAt v' center := continuousAt_pi.2 fun i => (continuous_apply (e i)).continuousAt.comp hv
  have hEq (t : Θ) (a : A) (w : X → ℝ) :
      (∑ i, K a t i * w (e i)) = ∑ x, channelOutputRow (T t) f x a * w x :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hC : ContinuousAt (fun t => ∑ a, -((∑ i, K a t i * v' t i) ^ 2 /
      (Real.log 2 * ∑ i, K a t i * p' t i))) center := by
    apply tendsto_finsetSum _
    intro a _
    exact continuousAt_entropy_row_quadratic (K a) p' v' center (hK a).continuousAt hp' hv'
      (Eventually.of_forall fun t i => channelOutputRow_nonneg (T t) f (e i) a)
      (fun i => hPos (e i))
  simpa only [p', v', hEq, imageEntropyQuadratic] using hC

/-- The sum of the five channel-image entropy Hessians of the
deterministic dual objective. The additive input tilt is affine. -/
noncomputable def deterministicDualQuadratic {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (α : ℝ) (u : X → U) (v : X → V) (p d : X → ℝ) : ℝ :=
  (1 - α) * imageEntropyQuadratic T (fun j => j.2.1) p d +
  α * imageEntropyQuadratic T (fun j => j.2.2) p d +
  imageEntropyQuadratic T (fun j => (u j.1, v j.1)) p d -
  imageEntropyQuadratic T (fun j => (u j.1, j.2.1)) p d -
  imageEntropyQuadratic T (fun j => (v j.1, j.2.2)) p d

private lemma imageEntropyQuadratic_smul {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A]
    (T : DMC X Y) (f : X × Y → A) (p d : X → ℝ) (c : ℝ) :
    imageEntropyQuadratic T f p (c • d) = c ^ 2 * imageEntropyQuadratic T f p d := by
  unfold imageEntropyQuadratic
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hSum : (∑ x, channelOutputRow T f x a * (c • d) x) =
      c * ∑ x, channelOutputRow T f x a * d x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hSum]
  ring

private lemma deterministicDualQuadratic_smul {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (α : ℝ) (u : X → U) (v : X → V) (p d : X → ℝ) (c : ℝ) :
    deterministicDualQuadratic T α u v p (c • d) = c ^ 2 * deterministicDualQuadratic T α u v p d := by
  simp only [deterministicDualQuadratic, imageEntropyQuadratic_smul]
  ring

/-- The constrained dual Hessian of the actual deterministic assignment is
continuous at full-support input points. -/
theorem continuousAt_deterministicDualQuadratic {Θ X Y Z U V : Type*} [TopologicalSpace Θ]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : Θ → BroadcastChannel X Y Z) (α : Θ → ℝ) (u : X → U) (v : X → V)
    (p d : Θ → X → ℝ) (center : Θ)
    (hT : ∀ x y, Continuous (fun t => (T t).trans x y)) (hα : Continuous α)
    (hp : ContinuousAt p center) (hd : ContinuousAt d center)
    (hPos : ∀ x, 0 < p center x) :
    ContinuousAt (fun t => deterministicDualQuadratic (T t) (α t) u v (p t) (d t)) center := by
  have hY := continuousAt_imageEntropyQuadratic T (fun j => j.2.1) p d center hT hp hd hPos
  have hZ := continuousAt_imageEntropyQuadratic T (fun j => j.2.2) p d center hT hp hd hPos
  have hUV := continuousAt_imageEntropyQuadratic T (fun j => (u j.1, v j.1)) p d center hT hp hd hPos
  have hUY := continuousAt_imageEntropyQuadratic T (fun j => (u j.1, j.2.1)) p d center hT hp hd hPos
  have hVZ := continuousAt_imageEntropyQuadratic T (fun j => (v j.1, j.2.2)) p d center hT hp hd hPos
  exact (((((continuous_const.sub hα).continuousAt.mul hY).add
    (hα.continuousAt.mul hZ)).add hUV).sub hUY).sub hVZ

/-- Strict negativity of the actual constrained Hessian persists under
perturbations about a full-support chart point. -/
theorem eventually_deterministicDualQuadratic_negative {Θ X Y Z U V : Type*} [TopologicalSpace Θ]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : Θ → BroadcastChannel X Y Z) (α : Θ → ℝ) (u : X → U) (v : X → V)
    (center : Θ) (p₀ : X → ℝ)
    (hT : ∀ x y, Continuous (fun t => (T t).trans x y)) (hα : Continuous α)
    (hp₀ : ∀ x, 0 < p₀ x)
    (hNeg : ∀ d : X → ℝ, (∑ x, d x) = 0 → d ≠ 0 →
      deterministicDualQuadratic (T center) (α center) u v p₀ d < 0) :
    ∀ᶠ z : Θ × (X → ℝ) in 𝓝 (center, p₀), ∀ d : X → ℝ, (∑ x, d x) = 0 → d ≠ 0 →
      deterministicDualQuadratic (T z.1) (α z.1) u v z.2 d < 0 := by
  let Q (z : Θ × (X → ℝ)) (d : X → ℝ) := deterministicDualQuadratic (T z.1) (α z.1) u v z.2 d
  refine eventually_tangent_quadratic_strictly_negative Q (center, p₀) ?_ ?_ hNeg
  · intro d
    exact continuousAt_deterministicDualQuadratic
      (fun t : (Θ × (X → ℝ)) × (X → ℝ) => T t.1.1)
      (fun t => α t.1.1) u v (fun t => t.1.2) Prod.snd ((center, p₀), d)
      (fun x y => (hT x y).comp (continuous_fst.comp continuous_fst))
      (hα.comp (continuous_fst.comp continuous_fst))
      (continuous_snd.comp continuous_fst).continuousAt continuous_snd.continuousAt hp₀
  · intro z c d
    exact deterministicDualQuadratic_smul (T z.1) (α z.1) u v z.2 d c

private lemma hasDerivAt_deriv_affineProbabilityLine_expectation {X : Type*} [Fintype X]
    (p q : ProbDist X) (b : X → ℝ) (t₀ : ℝ)
    (hPos : ∀ x, 0 < p.pmf x + t₀ * (q.pmf x - p.pmf x)) :
    HasDerivAt (deriv (fun t => ∑ x, (affineProbabilityLine p q t).pmf x * b x)) 0 t₀ := by
  let C := ∑ x, (q.pmf x - p.pmf x) * b x
  let E₀ := ∑ x, (affineProbabilityLine p q t₀).pmf x * b x
  let F (t : ℝ) := E₀ + (t - t₀) * C
  let E (t : ℝ) := ∑ x, (affineProbabilityLine p q t).pmf x * b x
  have hTranslate : Tendsto (fun t : ℝ => t - t₀) (𝓝 t₀) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => t - t₀) := by fun_prop
    simpa only [sub_self] using (h.continuousAt (x := t₀)).tendsto
  have hEq : E =ᶠ[𝓝 t₀] F := by
    filter_upwards [hTranslate.eventually (affineProbabilityLine_pmf_near p q t₀ hPos)] with t ht
    have hx (x : X) : (affineProbabilityLine p q t).pmf x =
        (affineProbabilityLine p q t₀).pmf x + (t - t₀) * (q.pmf x - p.pmf x) := by
      simpa only [sub_add_cancel] using ht x
    simp only [E, F, E₀, C, hx, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hF t : HasDerivAt F C t := by
    have hT : HasDerivAt (fun s : ℝ => s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    simpa only [one_mul] using (hT.mul_const C).const_add E₀
  exact (hasDerivAt_const t₀ C).congr_of_eventuallyEq
    (hEq.deriv.trans (Eventually.of_forall fun t => (hF t).deriv))

set_option maxHeartbeats 800000 in
/-- On an affine probability segment through a full-support law, the
actual deterministic dual's second derivative is the chart quadratic form. -/
theorem deriv_deriv_deterministic_dual_line {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ) (u : X → U) (v : X → V)
    (p q : ProbDist X) (t₀ : ℝ)
    (hPos : ∀ x, 0 < p.pmf x + t₀ * (q.pmf x - p.pmf x)) :
    deriv (deriv (fun t => dualFuncG T α b
      ((affineProbabilityLine p q t).map (fun x => (u x, v x, x))))) t₀ =
        deterministicDualQuadratic T α u v (affineProbabilityLine p q t₀).pmf (fun x => q.pmf x - p.pmf x) := by
  let R := affineProbabilityLine p q
  let H_Y (t : ℝ) := shannonEntropy ((T.joint (R t)).map (fun j => j.2.1))
  let H_Z (t : ℝ) := shannonEntropy ((T.joint (R t)).map (fun j => j.2.2))
  let H_UV (t : ℝ) := shannonEntropy ((T.joint (R t)).map (fun j => (u j.1, v j.1)))
  let H_UY (t : ℝ) := shannonEntropy ((T.joint (R t)).map (fun j => (u j.1, j.2.1)))
  let H_VZ (t : ℝ) := shannonEntropy ((T.joint (R t)).map (fun j => (v j.1, j.2.2)))
  let E (t : ℝ) := ∑ x, (R t).pmf x * b x
  let G (t : ℝ) := dualFuncG T α b ((R t).map (fun x => (u x, v x, x)))
  have hG t : G t = (1 - α) * H_Y t + α * H_Z t + H_UV t - H_UY t - H_VZ t + E t :=
    dualFuncG_deterministic_entropy T α b (R t) u v
  have hY := hasDerivAt_deriv_imageEntropy_affineProbabilityLine T (fun j => j.2.1) p q t₀ hPos
  have hZ := hasDerivAt_deriv_imageEntropy_affineProbabilityLine T (fun j => j.2.2) p q t₀ hPos
  have hUV := hasDerivAt_deriv_imageEntropy_affineProbabilityLine T (fun j => (u j.1, v j.1)) p q t₀ hPos
  have hUY := hasDerivAt_deriv_imageEntropy_affineProbabilityLine T (fun j => (u j.1, j.2.1)) p q t₀ hPos
  have hVZ := hasDerivAt_deriv_imageEntropy_affineProbabilityLine T (fun j => (v j.1, j.2.2)) p q t₀ hPos
  have hE := hasDerivAt_deriv_affineProbabilityLine_expectation p q b t₀ hPos
  have hNear : ∀ᶠ t in 𝓝 t₀, ∀ x, 0 < p.pmf x + t * (q.pmf x - p.pmf x) :=
    eventually_all.2 fun x => by
      have hc : Continuous (fun t : ℝ => p.pmf x + t * (q.pmf x - p.pmf x)) := by fun_prop
      exact hc.continuousAt.eventually_const_lt (hPos x)
  have hEq : deriv G =ᶠ[𝓝 t₀] (fun t => (1 - α) * deriv H_Y t + α * deriv H_Z t +
      deriv H_UV t - deriv H_UY t - deriv H_VZ t + deriv E t) := by
    filter_upwards [hNear] with t ht
    have hRp (x : X) : 0 < (R t).pmf x := by
      dsimp only [R]
      rw [affineProbabilityLine_pmf p q t (fun x => (ht x).le)]
      exact ht x
    have hRd (x : X) := (hasDerivAt_affineProbabilityLine_pmf p q t ht x).differentiableAt
    have dY : DifferentiableAt ℝ H_Y t :=
      differentiableAt_joint_map_entropy T R (fun j => j.2.1) t hRp hRd
    have dZ : DifferentiableAt ℝ H_Z t :=
      differentiableAt_joint_map_entropy T R (fun j => j.2.2) t hRp hRd
    have dUV : DifferentiableAt ℝ H_UV t :=
      differentiableAt_joint_map_entropy T R (fun j => (u j.1, v j.1)) t hRp hRd
    have dUY : DifferentiableAt ℝ H_UY t :=
      differentiableAt_joint_map_entropy T R (fun j => (u j.1, j.2.1)) t hRp hRd
    have dVZ : DifferentiableAt ℝ H_VZ t :=
      differentiableAt_joint_map_entropy T R (fun j => (v j.1, j.2.2)) t hRp hRd
    have dE : DifferentiableAt ℝ E t := DifferentiableAt.fun_sum fun x _ => (hRd x).mul_const (b x)
    have hOut := (dY.hasDerivAt.const_mul (1 - α)).add (dZ.hasDerivAt.const_mul α)
    have h := (((hOut.add dUV.hasDerivAt).sub dUY.hasDerivAt).sub dVZ.hasDerivAt).add dE.hasDerivAt
    exact (h.congr_of_eventuallyEq (Eventually.of_forall hG)).deriv
  have hOut := (hY.const_mul (1 - α)).add (hZ.const_mul α)
  have hH := (((hOut.add hUV).sub hUY).sub hVZ).add hE
  have h : HasDerivAt (deriv G)
      (deterministicDualQuadratic T α u v (R t₀).pmf (fun x => q.pmf x - p.pmf x)) t₀ := by
    have hBase : HasDerivAt (fun t => (1 - α) * deriv H_Y t + α * deriv H_Z t +
        deriv H_UV t - deriv H_UY t - deriv H_VZ t + deriv E t)
        (deterministicDualQuadratic T α u v (R t₀).pmf (fun x => q.pmf x - p.pmf x)) t₀ := by
      change HasDerivAt (fun t => (1 - α) * deriv H_Y t + α * deriv H_Z t +
        deriv H_UV t - deriv H_UY t - deriv H_VZ t + deriv E t) _ t₀ at hH
      simpa only [deterministicDualQuadratic, add_zero] using hH
    exact hBase.congr_of_eventuallyEq hEq
  exact h.deriv

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.hasDerivAt_deriv_imageEntropy_affineProbabilityLine,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.continuousAt_imageEntropyQuadratic,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.continuousAt_deterministicDualQuadratic,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_deterministicDualQuadratic_negative,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.deriv_deriv_deterministic_dual_line] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
