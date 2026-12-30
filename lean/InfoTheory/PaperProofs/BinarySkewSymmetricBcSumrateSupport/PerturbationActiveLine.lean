import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationProductFace
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationStability
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationHessian

/-! # Differentiability of finite-channel chart paths at full-support laws -/

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.InsertionDeletionJensenViolations (probDist_map_pair_fst probDist_map_pair_snd)

lemma differentiableAt_negPLogP_of_pos {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ negPLogP r := by
  have h := (Real.hasDerivAt_mul_log hr.ne').neg.div_const (Real.log 2)
  apply (h.congr_of_eventuallyEq _).differentiableAt
  filter_upwards [Ioi_mem_nhds hr] with t ht
  have ht' : 0 < t := ht
  simp only [negPLogP, ite_eq_right (not_le.mpr ht'), log2, Pi.neg_apply]
  ring

private lemma differentiableAt_finite_entropy_row {A : Type*} [Fintype A]
    (p : ℝ → ProbDist A) (K : A → ℝ) (hK : ∀ x, 0 ≤ K x) (t₀ : ℝ)
    (hp : ∀ x, 0 < (p t₀).pmf x) (hDiff : ∀ x, DifferentiableAt ℝ (fun t => (p t).pmf x) t₀) :
    DifferentiableAt ℝ (fun t => negPLogP (∑ x, (p t).pmf x * K x)) t₀ := by
  let s (t : ℝ) := ∑ x, (p t).pmf x * K x
  have hs : DifferentiableAt ℝ s t₀ := DifferentiableAt.fun_sum fun x _ => (hDiff x).mul_const (K x)
  have h₀ : 0 ≤ s t₀ := Finset.sum_nonneg fun x _ => mul_nonneg (hp x).le (hK x)
  rcases h₀.eq_or_lt with he | hpos
  · have hZero (x : A) : K x = 0 := by
      have hLe : (p t₀).pmf x * K x ≤ s t₀ :=
        Finset.single_le_sum (fun y _ => mul_nonneg (hp y).le (hK y)) (Finset.mem_univ x)
      exact le_antisymm (nonpos_of_mul_nonpos_right (hLe.trans_eq he.symm) (hp x)) (hK x)
    simp [hZero, negPLogP]
  · change DifferentiableAt ℝ (negPLogP ∘ s) t₀
    exact (differentiableAt_negPLogP_of_pos hpos).comp t₀ hs

noncomputable def channelOutputRow {X Y A : Type*} [Fintype X] [Fintype Y]
    (T : DMC X Y) (f : X × Y → A) (x : X) (a : A) : ℝ := by
  classical
  exact ∑ y, if f (x, y) = a then T.trans x y else 0

lemma channelOutputRow_nonneg {X Y A : Type*} [Fintype X] [Fintype Y]
    (T : DMC X Y) (f : X × Y → A) (x : X) (a : A) : 0 ≤ channelOutputRow T f x a := by
  classical
  exact Finset.sum_nonneg fun y _ => by
    split_ifs
    · exact T.nonneg x y
    · exact le_rfl

lemma channelOutputRow_joint_map {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A]
    (T : DMC X Y) (p : ProbDist X) (f : X × Y → A) (a : A) :
    ((T.joint p).map f).pmf a = ∑ x, p.pmf x * channelOutputRow T f x a := by
  classical
  simp only [ProbDist.map, DMC.joint, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [channelOutputRow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp

/-- Every finite image entropy through a fixed channel is differentiable
along coordinatewise differentiable paths at a full-support input.
The rows that vanish at the base point are identically zero. -/
theorem differentiableAt_joint_map_entropy {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A]
    (T : DMC X Y) (p : ℝ → ProbDist X) (f : X × Y → A) (t₀ : ℝ)
    (hp : ∀ x, 0 < (p t₀).pmf x) (hDiff : ∀ x, DifferentiableAt ℝ (fun t => (p t).pmf x) t₀) :
    DifferentiableAt ℝ (fun t => shannonEntropy ((T.joint (p t)).map f)) t₀ := by
  simp only [shannonEntropy, channelOutputRow_joint_map]
  exact DifferentiableAt.fun_sum fun a _ =>
    differentiableAt_finite_entropy_row p (fun x => channelOutputRow T f x a)
      (fun x => channelOutputRow_nonneg T f x a) t₀ hp hDiff

/-- The same full-support differentiability applies to actual mutual information. -/
theorem differentiableAt_joint_map_mi {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (T : DMC X Y) (p : ℝ → ProbDist X) (f : X × Y → A) (g : X × Y → B) (t₀ : ℝ)
    (hp : ∀ x, 0 < (p t₀).pmf x) (hDiff : ∀ x, DifferentiableAt ℝ (fun t => (p t).pmf x) t₀) :
    DifferentiableAt ℝ (fun t => mutualInfo ((T.joint (p t)).map (fun j => (f j, g j)))) t₀ := by
  simp only [mutualInfo, probDist_map_pair_fst, probDist_map_pair_snd]
  exact ((differentiableAt_joint_map_entropy T p f t₀ hp hDiff).add
    (differentiableAt_joint_map_entropy T p g t₀ hp hDiff)).sub
      (differentiableAt_joint_map_entropy T p (fun j => (f j, g j)) t₀ hp hDiff)

/-- Each cross-use information term has zero first derivative at a
full-support independent product input. -/
theorem hasDerivAt_bcProd_joint_cross_use_mi_zero {X₁ Y₁ Z₁ X₂ Y₂ Z₂ A B : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂] [Fintype A] [Fintype B]
    (T₁ : BroadcastChannel X₁ Y₁ Z₁) (T₂ : BroadcastChannel X₂ Y₂ Z₂)
    (p : ℝ → ProbDist (X₁ × X₂)) (p₁ : ProbDist X₁) (p₂ : ProbDist X₂)
    (a : X₁ × Y₁ × Z₁ → A) (b : X₂ × Y₂ × Z₂ → B) (t₀ : ℝ)
    (hProd : p t₀ = p₁.prod p₂) (hp : ∀ x, 0 < (p t₀).pmf x)
    (hDiff : ∀ x, DifferentiableAt ℝ (fun t => (p t).pmf x) t₀) :
    HasDerivAt (fun t => mutualInfo (((bcProd T₁ T₂).joint (p t)).map
      (fun j => (a (j.1.1, j.2.1.1, j.2.2.1), b (j.1.2, j.2.1.2, j.2.2.2))))) 0 t₀ := by
  let f := fun t => mutualInfo (((bcProd T₁ T₂).joint (p t)).map
    (fun j => (a (j.1.1, j.2.1.1, j.2.2.1), b (j.1.2, j.2.1.2, j.2.2.2))))
  have hf : DifferentiableAt ℝ f t₀ :=
    differentiableAt_joint_map_mi (bcProd T₁ T₂) p
      (fun j => a (j.1.1, j.2.1.1, j.2.2.1)) (fun j => b (j.1.2, j.2.1.2, j.2.2.2)) t₀ hp hDiff
  have hz : f t₀ = 0 := by
    dsimp only [f]
    rw [hProd]
    exact bcProd_joint_cross_use_mi_zero T₁ T₂ p₁ p₂ a b
  have hmin : IsLocalMin f t₀ := by
    apply Eventually.of_forall
    intro t
    rw [hz]
    exact mutualInfo_nonneg _
  simpa only [hmin.hasDerivAt_eq_zero hf.hasDerivAt] using hf.hasDerivAt

private theorem differentiableAt_deterministic_dual {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ) (p : ℝ → ProbDist X)
    (u : X → U) (v : X → V) (t₀ : ℝ) (hp : ∀ x, 0 < (p t₀).pmf x)
    (hDiff : ∀ x, DifferentiableAt ℝ (fun t => (p t).pmf x) t₀) :
    DifferentiableAt ℝ (fun t => dualFuncG T α b ((p t).map (fun x => (u x, v x, x)))) t₀ := by
  simp_rw [dualFuncG_deterministic_entropy T α b _ u v]
  have hY := differentiableAt_joint_map_entropy T p (fun j => j.2.1) t₀ hp hDiff
  have hZ := differentiableAt_joint_map_entropy T p (fun j => j.2.2) t₀ hp hDiff
  have hUV := differentiableAt_joint_map_entropy T p (fun j => (u j.1, v j.1)) t₀ hp hDiff
  have hUY := differentiableAt_joint_map_entropy T p (fun j => (u j.1, j.2.1)) t₀ hp hDiff
  have hVZ := differentiableAt_joint_map_entropy T p (fun j => (v j.1, j.2.2)) t₀ hp hDiff
  have hB : DifferentiableAt ℝ (fun t => ∑ x, (p t).pmf x * b x) t₀ :=
    DifferentiableAt.fun_sum fun x _ => (hDiff x).mul_const _
  exact (((((hY.const_mul (1 - α)).add (hZ.const_mul α)).add hUV).sub hUY).sub hVZ).add hB

/-- Products of full-support one-letter branch maximizers remain stationary
on the corresponding active product face. This includes the constant-auxiliary
faces and the two-by-two product faces. -/
theorem dualFuncG_product_face_stationary {X₁ Y₁ Z₁ X₂ Y₂ Z₂ U₁ V₁ U₂ V₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    [Fintype U₁] [Fintype V₁] [Fintype U₂] [Fintype V₂]
    (T₁ : BroadcastChannel X₁ Y₁ Z₁) (T₂ : BroadcastChannel X₂ Y₂ Z₂)
    (α : ℝ) (b₁ : X₁ → ℝ) (b₂ : X₂ → ℝ) (p : ℝ → ProbDist (X₁ × X₂))
    (p₁ : ProbDist X₁) (p₂ : ProbDist X₂) (t₀ : ℝ)
    (u₁ : X₁ → U₁) (v₁ : X₁ → V₁) (u₂ : X₂ → U₂) (v₂ : X₂ → V₂)
    (hProd : p t₀ = p₁.prod p₂) (hP₁ : ∀ x, 0 < p₁.pmf x) (hP₂ : ∀ x, 0 < p₂.pmf x)
    (hDiff : ∀ x, DifferentiableAt ℝ (fun t => (p t).pmf x) t₀)
    (hBest₁ : ∀ q : ProbDist X₁, dualFuncG T₁ α b₁ (q.map (fun x => (u₁ x, v₁ x, x))) ≤
      dualFuncG T₁ α b₁ (p₁.map (fun x => (u₁ x, v₁ x, x))))
    (hBest₂ : ∀ q : ProbDist X₂, dualFuncG T₂ α b₂ (q.map (fun x => (u₂ x, v₂ x, x))) ≤
      dualFuncG T₂ α b₂ (p₂.map (fun x => (u₂ x, v₂ x, x)))) :
    HasDerivAt (fun t => dualFuncG (bcProd T₁ T₂) α (fun x => b₁ x.1 + b₂ x.2)
      ((p t).map (fun x => ((u₁ x.1, u₂ x.2), (v₁ x.1, v₂ x.2), x)))) 0 t₀ := by
  let f₁ t := dualFuncG T₁ α b₁ ((p t).fst.map (fun x => (u₁ x, v₁ x, x)))
  let f₂ t := dualFuncG T₂ α b₂ ((p t).snd.map (fun x => (u₂ x, v₂ x, x)))
  have hPprod (x : X₁ × X₂) : 0 < (p t₀).pmf x := by rw [hProd]; exact mul_pos (hP₁ x.1) (hP₂ x.2)
  have hp1 : (p t₀).fst = p₁ := by
    rw [hProd]
    refine probDist_eq_of_pmf_eq fun x => ?_
    simp only [ProbDist.fst, ProbDist.prod, ← Finset.mul_sum, p₂.sum_one, mul_one]
  have hp2 : (p t₀).snd = p₂ := by
    rw [hProd]
    refine probDist_eq_of_pmf_eq fun x => ?_
    simp only [ProbDist.snd, ProbDist.prod, ← Finset.sum_mul, p₁.sum_one, one_mul]
  have hDiff₁ : DifferentiableAt ℝ f₁ t₀ := by
    apply differentiableAt_deterministic_dual
    · intro x
      rw [hp1]
      exact hP₁ x
    · intro x
      exact DifferentiableAt.fun_sum fun y _ => hDiff (x, y)
  have hDiff₂ : DifferentiableAt ℝ f₂ t₀ := by
    apply differentiableAt_deterministic_dual
    · intro x
      rw [hp2]
      exact hP₂ x
    · intro y
      exact DifferentiableAt.fun_sum fun x _ => hDiff (x, y)
  have hf₁ : IsLocalMax f₁ t₀ := by
    refine Eventually.of_forall fun t => ?_
    dsimp only [f₁]
    rw [hp1]
    exact hBest₁ (p t).fst
  have hf₂ : IsLocalMax f₂ t₀ := by
    refine Eventually.of_forall fun t => ?_
    dsimp only [f₂]
    rw [hp2]
    exact hBest₂ (p t).snd
  have h1 : HasDerivAt f₁ 0 t₀ := hf₁.hasDerivAt_eq_zero hDiff₁.hasDerivAt ▸ hDiff₁.hasDerivAt
  have h2 : HasDerivAt f₂ 0 t₀ := hf₂.hasDerivAt_eq_zero hDiff₂.hasDerivAt ▸ hDiff₂.hasDerivAt
  have hY := (hasDerivAt_bcProd_joint_cross_use_mi_zero T₁ T₂ p p₁ p₂
    (fun x => x.2.1) (fun x => x.2.1) t₀ hProd hPprod hDiff).const_mul (1 - α)
  have hZ := (hasDerivAt_bcProd_joint_cross_use_mi_zero T₁ T₂ p p₁ p₂
    (fun x => x.2.2) (fun x => x.2.2) t₀ hProd hPprod hDiff).const_mul α
  have hUV := hasDerivAt_bcProd_joint_cross_use_mi_zero T₁ T₂ p p₁ p₂
    (fun x => (u₁ x.1, v₁ x.1)) (fun x => (u₂ x.1, v₂ x.1)) t₀ hProd hPprod hDiff
  have hUY := hasDerivAt_bcProd_joint_cross_use_mi_zero T₁ T₂ p p₁ p₂
    (fun x => (u₁ x.1, x.2.1)) (fun x => (u₂ x.1, x.2.1)) t₀ hProd hPprod hDiff
  have hVZ := hasDerivAt_bcProd_joint_cross_use_mi_zero T₁ T₂ p p₁ p₂
    (fun x => (v₁ x.1, x.2.2)) (fun x => (v₂ x.1, x.2.2)) t₀ hProd hPprod hDiff
  have h := (((((h1.add h2).sub hY).sub hZ).sub hUV).add hUY).add hVZ
  convert h.congr_of_eventuallyEq (Eventually.of_forall (fun t =>
    dualFuncG_product_face_decomposition T₁ T₂ α b₁ b₂ (p t) u₁ v₁ u₂ v₂)) using 1 <;> simp

/-- Strict negative definiteness on the simplex tangent space persists when
the directional quadratic form varies continuously. -/
theorem eventually_tangent_quadratic_strictly_negative
    {Θ X : Type*} [TopologicalSpace Θ] [Fintype X] (q : Θ → (X → ℝ) → ℝ) (center : Θ)
    (hCont : ∀ v : X → ℝ, ContinuousAt (fun z : Θ × (X → ℝ) => q z.1 z.2) (center, v))
    (hHom : ∀ t c v, q t (c • v) = c ^ 2 * q t v)
    (hNeg : ∀ v : X → ℝ, (∑ i, v i) = 0 → v ≠ 0 → q center v < 0) :
    ∀ᶠ t in 𝓝 center, ∀ v : X → ℝ, (∑ i, v i) = 0 → v ≠ 0 → q t v < 0 := by
  let S := Metric.sphere (0 : X → ℝ) 1 ∩ {v | ∑ i, v i = 0}
  have hSum : Continuous (fun v : X → ℝ => ∑ i, v i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right (isClosed_eq hSum continuous_const)
  have hSneg (v : X → ℝ) (hv : v ∈ S) : q center v < 0 := by
    refine hNeg v hv.2 ?_
    have hnorm : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hv.1
    intro h
    simp [h] at hnorm
  let E := {z : Θ × (X → ℝ) | q z.1 z.2 < 0}
  have hE : ({center} : Set Θ) ×ˢ S ⊆ interior E := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    obtain rfl : t = center := ht
    exact mem_interior_iff_mem_nhds.mpr ((hCont v).eventually_lt_const (hSneg v hv))
  obtain ⟨W, V, hW, _, hCenter, hSV, hWV⟩ :=
    generalized_tube_lemma isCompact_singleton hS isOpen_interior hE
  filter_upwards [hW.mem_nhds (hCenter (Set.mem_singleton _))] with t ht v hv hne
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hne
  let w := ‖v‖⁻¹ • v
  have hw : w ∈ S := by
    constructor
    · change dist w 0 = 1
      rw [dist_zero_right, show w = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    · change (∑ i, ‖v‖⁻¹ * v i) = 0
      rw [← Finset.mul_sum, hv, mul_zero]
  have h : (t, w) ∈ E :=
    interior_subset (hWV (Set.mk_mem_prod ht (hSV hw) : (t, w) ∈ W ×ˢ V))
  change q t (‖v‖⁻¹ • v) < 0 at h
  rw [hHom] at h
  exact neg_of_mul_neg_right h (by positivity)

/-- Extend the affine probability line to all real parameters by returning
the starting law outside the portion where its coordinate masses are nonnegative. -/
noncomputable def affineProbabilityLine {A : Type*} [Fintype A]
    (p q : ProbDist A) (t : ℝ) : ProbDist A := by
  classical
  exact if h : ∀ a, 0 ≤ p.pmf a + t * (q.pmf a - p.pmf a) then
    { pmf := fun a => p.pmf a + t * (q.pmf a - p.pmf a)
      nonneg := h
      sum_one := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, p.sum_one, q.sum_one]
        ring }
    else p

/-- The extension agrees with the affine coordinates wherever they give a law. -/
theorem affineProbabilityLine_pmf {A : Type*} [Fintype A] (p q : ProbDist A) (t : ℝ)
    (h : ∀ a, 0 ≤ p.pmf a + t * (q.pmf a - p.pmf a)) (a : A) :
    (affineProbabilityLine p q t).pmf a = p.pmf a + t * (q.pmf a - p.pmf a) := by
  simp only [affineProbabilityLine, dite_eq_left h]

@[simp] theorem affineProbabilityLine_zero {A : Type*} [Fintype A] (p q : ProbDist A) :
    affineProbabilityLine p q 0 = p := by
  refine probDist_eq_of_pmf_eq fun a => ?_
  rw [affineProbabilityLine_pmf p q 0 (fun x => by simpa using p.nonneg x)]
  simp

@[simp] theorem affineProbabilityLine_one {A : Type*} [Fintype A] (p q : ProbDist A) :
    affineProbabilityLine p q 1 = q := by
  refine probDist_eq_of_pmf_eq fun a => ?_
  rw [affineProbabilityLine_pmf p q 1 (fun x => by
    simp only [one_mul]
    linarith only [q.nonneg x])]
  ring

/-- Every coordinate of the affine probability line has the usual slope
where the line passes through a full-support law. -/
theorem hasDerivAt_affineProbabilityLine_pmf {A : Type*} [Fintype A] (p q : ProbDist A) (t₀ : ℝ)
    (h : ∀ a, 0 < p.pmf a + t₀ * (q.pmf a - p.pmf a)) (a : A) :
    HasDerivAt (fun t => (affineProbabilityLine p q t).pmf a) (q.pmf a - p.pmf a) t₀ := by
  have hNear : ∀ᶠ t in 𝓝 t₀, ∀ a, 0 < p.pmf a + t * (q.pmf a - p.pmf a) :=
    eventually_all.2 fun a =>
      (((continuous_const.add (continuous_id.mul continuous_const)) : Continuous
        (fun t : ℝ => p.pmf a + t * (q.pmf a - p.pmf a))).continuousAt).eventually_const_lt (h a)
  have hD : HasDerivAt (fun t : ℝ => p.pmf a + t * (q.pmf a - p.pmf a)) (q.pmf a - p.pmf a) t₀ := by
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id t₀).mul_const (q.pmf a - p.pmf a)).const_add (p.pmf a))
  apply hD.congr_of_eventuallyEq
  filter_upwards [hNear] with t ht
  exact affineProbabilityLine_pmf p q t (fun x => (ht x).le) a

/-- An active full-support chart with negative second derivative along the
segment from a product of branch maximizers lies below the sum of the dual
values. The branch product supplies the stationary start of the segment. -/
theorem dualFuncG_product_face_le_of_line_curvature
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ U₁ V₁ U₂ V₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    [Fintype U₁] [Fintype V₁] [Fintype U₂] [Fintype V₂]
    [Nonempty X₁] [Nonempty Y₁] [Nonempty Z₁] [Nonempty X₂] [Nonempty Y₂] [Nonempty Z₂]
    (T₁ : BroadcastChannel X₁ Y₁ Z₁) (T₂ : BroadcastChannel X₂ Y₂ Z₂)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) (b₁ : X₁ → ℝ) (b₂ : X₂ → ℝ)
    (p₁ : ProbDist X₁) (p₂ : ProbDist X₂) (q : ProbDist (X₁ × X₂))
    (u₁ : X₁ → U₁) (v₁ : X₁ → V₁) (u₂ : X₂ → U₂) (v₂ : X₂ → V₂)
    (hP₁ : ∀ x, 0 < p₁.pmf x) (hP₂ : ∀ x, 0 < p₂.pmf x) (hQ : ∀ x, 0 < q.pmf x)
    (hBest₁ : ∀ s : ProbDist X₁, dualFuncG T₁ α b₁ (s.map (fun x => (u₁ x, v₁ x, x))) ≤
      dualFuncG T₁ α b₁ (p₁.map (fun x => (u₁ x, v₁ x, x))))
    (hBest₂ : ∀ s : ProbDist X₂, dualFuncG T₂ α b₂ (s.map (fun x => (u₂ x, v₂ x, x))) ≤
      dualFuncG T₂ α b₂ (p₂.map (fun x => (u₂ x, v₂ x, x))))
    (hCurv : q ≠ p₁.prod p₂ →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (deriv (fun t => dualFuncG (bcProd T₁ T₂) α
        (fun x => b₁ x.1 + b₂ x.2) ((affineProbabilityLine (p₁.prod p₂) q t).map
          (fun x => ((u₁ x.1, u₂ x.2), (v₁ x.1, v₂ x.2), x))))) t < 0) :
    dualFuncG (bcProd T₁ T₂) α (fun x => b₁ x.1 + b₂ x.2)
      (q.map (fun x => ((u₁ x.1, u₂ x.2), (v₁ x.1, v₂ x.2), x))) ≤
        dualFuncB T₁ α b₁ + dualFuncB T₂ α b₂ := by
  let p₀ := p₁.prod p₂
  let path := affineProbabilityLine p₀ q
  let u (x : X₁ × X₂) := (u₁ x.1, u₂ x.2)
  let v (x : X₁ × X₂) := (v₁ x.1, v₂ x.2)
  let b (x : X₁ × X₂) := b₁ x.1 + b₂ x.2
  let f (t : ℝ) := dualFuncG (bcProd T₁ T₂) α b ((path t).map (fun x => (u x, v x, x)))
  have hB₀ : f 0 ≤ dualFuncB T₁ α b₁ + dualFuncB T₂ α b₂ := by
    dsimp only [f, path, p₀, u, v, b]
    rw [affineProbabilityLine_zero, dualFuncG_product_face_at_indep T₁ T₂ α b₁ b₂ p₁ p₂ u₁ v₁ u₂ v₂]
    exact add_le_add (dualFuncG_le_dualFuncB T₁ hα.1 hα.2 b₁ _)
      (dualFuncG_le_dualFuncB T₂ hα.1 hα.2 b₂ _)
  by_cases hEq : q = p₀
  · simpa only [hEq, f, path, u, v, b, affineProbabilityLine_zero] using hB₀
  have hPos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : X₁ × X₂) :
      0 < p₀.pmf x + t * (q.pmf x - p₀.pmf x) := by
    have hp : 0 < p₀.pmf x := mul_pos (hP₁ x.1) (hP₂ x.2)
    rcases ht.1.eq_or_lt with hz | hpos
    · simpa only [← hz, zero_mul, add_zero] using hp
    · have hSum := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hp.le) (mul_pos hpos (hQ x))
      linarith only [hSum]
  have hPath (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : X₁ × X₂) :
      0 < (path t).pmf x := by
    change 0 < (affineProbabilityLine p₀ q t).pmf x
    rw [affineProbabilityLine_pmf p₀ q t (fun y => (hPos t ht y).le)]
    exact hPos t ht x
  have hDiff (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : X₁ × X₂) :
      DifferentiableAt ℝ (fun r => (path r).pmf x) t :=
    (hasDerivAt_affineProbabilityLine_pmf p₀ q t (hPos t ht) x).differentiableAt
  have hCont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    exact (differentiableAt_deterministic_dual (bcProd T₁ T₂) α b path u v t (hPath t ht)
      (hDiff t ht)).continuousAt.continuousWithinAt
  have hStationary : HasDerivAt f 0 0 :=
    dualFuncG_product_face_stationary T₁ T₂ α b₁ b₂ path p₁ p₂ 0 u₁ v₁ u₂ v₂
      (affineProbabilityLine_zero p₀ q) hP₁ hP₂ (hDiff 0 ⟨le_rfl, zero_le_one⟩) hBest₁ hBest₂
  have h := active_face_line_le_of_stationary_and_neg_curvature f hCont hStationary (hCurv hEq)
  simpa only [f, path, u, v, b, affineProbabilityLine_one] using h.trans hB₀

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.differentiableAt_joint_map_entropy,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.differentiableAt_joint_map_mi,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.hasDerivAt_bcProd_joint_cross_use_mi_zero,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncG_product_face_stationary,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_tangent_quadratic_strictly_negative,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.hasDerivAt_affineProbabilityLine_pmf,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncG_product_face_le_of_line_curvature] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
