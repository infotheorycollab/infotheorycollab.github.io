import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.EnvelopeCalculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

open Filter Set
open scoped ContDiff Topology

private abbrev Coordinates (m : ℕ) := Fin m → ℝ

private noncomputable def coordinateDirection {m : ℕ} (i : Fin m) : ℝ × Coordinates m :=
  (0, Pi.single i 1)

private noncomputable def decisionGradient {m : ℕ} (F : ℝ × Coordinates m → ℝ)
    (x : ℝ × Coordinates m) (i : Fin m) : ℝ :=
  fderiv ℝ F x (coordinateDirection i)

private theorem apply_decision_direction {m : ℕ}
    (L : ℝ × Coordinates m →L[ℝ] ℝ) (u : Coordinates m) :
    L (0, u) = ∑ i, L (coordinateDirection i) * u i := by
  have hre : (0, u) = ∑ i : Fin m, u i • coordinateDirection i := by
    apply Prod.ext
    · simp [coordinateDirection, Prod.fst_sum]
    · ext j
      simp only [Prod.snd_sum, coordinateDirection, Prod.smul_snd,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
      · simp
  rw [hre, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

private theorem hasDerivAt_shifted_line {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) (a t : ℝ) :
    HasDerivAt (fun s : ℝ => x + (s - a) • v) v t := by
  have h := (hasDerivAt_const t x).fun_add (((hasDerivAt_id' t).sub_const a).smul_const v)
  simpa only [zero_add, one_smul] using h

private theorem decisionGradient_eq_update {m : ℕ} (F : ℝ × Coordinates m → ℝ)
    {p : ℝ} {z : Coordinates m} (h : DifferentiableAt ℝ F (p, z)) (i : Fin m) :
    decisionGradient F (p, z) i =
      deriv (fun t => F (p, Function.update z i t)) (z i) := by
  have ha : HasDerivAt (fun t : ℝ => (p, z) + (t - z i) • coordinateDirection i)
      (coordinateDirection i) (z i) :=
    hasDerivAt_shifted_line (p, z) (coordinateDirection i) (z i) (z i)
  have hd := h.hasFDerivAt.comp_hasDerivAt_of_eq (z i) ha (by simp)
  have heq (t : ℝ) : (p, z) + (t - z i) • coordinateDirection i =
      (p, Function.update z i t) := by
    apply Prod.ext
    · simp [coordinateDirection]
    · ext j
      by_cases hij : j = i
      · subst j
        simp [coordinateDirection]
      · simp [coordinateDirection, Function.update_of_ne hij, Pi.single_eq_of_ne hij]
  simp_rw [heq] at hd
  exact hd.deriv.symm

private theorem hasDerivAt_fderiv_eval_comp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {x : E} {q : ℝ}
    {path : ℝ → E} {v : E}
    (hF : ContDiffAt ℝ 2 F x) (hp : HasDerivAt path v q) (hpx : path q = x) (w : E) :
    HasDerivAt (fun r => fderiv ℝ F (path r) w) (fderiv ℝ (fderiv ℝ F) x v w) q := by
  have hf' := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hf'.hasFDerivAt
  exact hd.comp_hasDerivAt_of_eq q hp hpx.symm

private theorem hessian_along_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {x : E} (hF : ContDiffAt ℝ 2 F x) (v : E) :
    HasDerivAt (deriv (fun t : ℝ => F (x + t • v))) (fderiv ℝ (fderiv ℝ F) x v v) 0 := by
  have ha (t : ℝ) : HasDerivAt (fun t : ℝ => x + t • v) v t := by
    simpa only [sub_zero] using hasDerivAt_shifted_line x v 0 t
  have hpath : ContinuousAt (fun t : ℝ => x + t • v) 0 := (ha 0).continuousAt
  have hfd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y := by
    obtain ⟨s, hs, hFs⟩ := hF.contDiffOn (m := 2) le_rfl (by norm_num)
    obtain ⟨u, hus, hu, hxu⟩ := mem_nhds_iff.mp hs
    filter_upwards [hu.mem_nhds hxu] with y hy
    exact (hFs.contDiffAt (mem_of_superset (hu.mem_nhds hy) hus)).differentiableAt two_ne_zero
  have heq : deriv (fun t : ℝ => F (x + t • v)) =ᶠ[𝓝 0]
      (fun t => fderiv ℝ F (x + t • v) v) := by
    have hnear : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
      simpa only [zero_smul, add_zero] using hpath.tendsto
    filter_upwards [hnear.eventually hfd] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (ha t)).deriv
  exact (hasDerivAt_fderiv_eval_comp hF (ha 0) (by simp) v).congr_of_eventuallyEq heq

private theorem decisionGradient_hasFDerivAt {m : ℕ} {F : ℝ × Coordinates m → ℝ}
    {x : ℝ × Coordinates m} (hF : ContDiffAt ℝ 2 F x) :
    HasFDerivAt (decisionGradient F)
      (ContinuousLinearMap.pi fun i =>
        (ContinuousLinearMap.apply ℝ ℝ (coordinateDirection i)).comp
          (fderiv ℝ (fderiv ℝ F) x)) x := by
  refine hasFDerivAt_pi.mpr fun i => ?_
  have hd := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ (coordinateDirection i)).hasFDerivAt.comp x hd.hasFDerivAt

private theorem decisionGradient_contDiffAt {m : ℕ} {F : ℝ × Coordinates m → ℝ}
    {x : ℝ × Coordinates m} (hF : ContDiffAt ℝ 3 F x) :
    ContDiffAt ℝ 2 (decisionGradient F) x := by
  apply contDiffAt_pi.mpr
  intro i
  exact (ContinuousLinearMap.apply ℝ ℝ (coordinateDirection i)).contDiff.contDiffAt.comp x
    (hF.fderiv_right (m := 2) (by norm_num))

private theorem decision_hessian_quadratic {m : ℕ} {F : ℝ × Coordinates m → ℝ}
    {p lam : ℝ} {z : Coordinates m} (hF : ContDiffAt ℝ 2 F (p, z))
    (hcrit : decisionGradient F (p, z) = 0) (u : Coordinates m)
    (hquad : ∀ᶠ t in 𝓝 (0 : ℝ),
      F (p, fun i => z i + t * u i) ≤ F (p, z) - (lam / 2) * t ^ 2 * (∑ i, (u i) ^ 2)) :
    lam * (∑ i, (u i) ^ 2) ≤ -(fderiv ℝ (fderiv ℝ F) (p, z) (0, u) (0, u)) := by
  let v : ℝ × Coordinates m := (0, u)
  let f : ℝ → ℝ := fun t => F ((p, z) + t • v)
  have hline (t : ℝ) : (p, z) + t • v = (p, fun i => z i + t * u i) := by
    ext <;> simp [v]
  have hAt0 : (p, z) + (0 : ℝ) • v = (p, z) := by simp
  have hcont : ContDiffAt ℝ 2 f 0 := by
    have hpath : ContDiffAt ℝ 2 (fun t : ℝ => (p, z) + t • v) 0 := by fun_prop
    rw [← hAt0] at hF
    exact hF.comp 0 hpath
  have hg : fderiv ℝ F (p, z) v = 0 := by
    rw [show v = (0, u) by rfl, apply_decision_direction]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := congr_fun hcrit i
    exact mul_eq_zero_of_left hi _
  have hstationary : deriv f 0 = 0 := by
    have hpath : HasDerivAt (fun t : ℝ => (p, z) + t • v) v 0 := by
      simpa only [sub_zero] using hasDerivAt_shifted_line (p, z) v 0 0
    exact ((hF.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0
      hpath hAt0.symm).deriv.trans hg
  have hbound : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 - (lam * (∑ i, (u i)^2) / 2) * t ^ 2 := by
    filter_upwards [hquad] with t ht
    dsimp only [f]
    rw [hline, hAt0]
    linarith only [ht, show (lam * (∑ i, (u i) ^ 2) / 2) * t ^ 2 =
        (lam / 2) * t ^ 2 * (∑ i, (u i) ^ 2) by ring]
  have hq := second_deriv_le_of_local_quadratic hcont hstationary hbound
  change deriv (deriv (fun t : ℝ => F ((p, z) + t • v))) 0 ≤ _ at hq
  rw [(hessian_along_line hF v).deriv] at hq
  linarith

private theorem decisionGradient_partial_invertible
    {m : ℕ} {F : ℝ × Coordinates m → ℝ} {p lam : ℝ} {z : Coordinates m}
    (hF : ContDiffAt ℝ 2 F (p, z)) (hlam : 0 < lam)
    (hcrit : decisionGradient F (p, z) = 0)
    (hquad : ∀ u : Coordinates m, ∀ᶠ t in 𝓝 (0 : ℝ),
      F (p, fun i => z i + t * u i) ≤ F (p, z) - (lam / 2) * t ^ 2 * (∑ i, (u i) ^ 2)) :
    (fderiv ℝ (decisionGradient F) (p, z) ∘L
      ContinuousLinearMap.inr ℝ ℝ (Coordinates m)).IsInvertible := by
  let H := fderiv ℝ (decisionGradient F) (p, z) ∘L
    ContinuousLinearMap.inr ℝ ℝ (Coordinates m)
  have hker (u : Coordinates m) (hu : H u = 0) : u = 0 := by
    have hessian_coords (i : Fin m) :
        fderiv ℝ (fderiv ℝ F) (p, z) (0, u) (coordinateDirection i) = 0 := by
      have hi := congr_fun hu i
      simpa only [H, (decisionGradient_hasFDerivAt hF).fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.apply_apply, Pi.zero_apply] using hi
    have hHess0 : fderiv ℝ (fderiv ℝ F) (p, z) (0, u) (0, u) = 0 := by
      rw [apply_decision_direction]
      simp [hessian_coords]
    have hQ := decision_hessian_quadratic hF hcrit u (hquad u)
    rw [hHess0, neg_zero] at hQ
    have hsum : ∑ i, (u i) ^ 2 ≤ 0 := by
      by_contra! hpos
      exact (not_lt_of_ge hQ) (mul_pos hlam hpos)
    funext i
    have hi : (u i) ^ 2 ≤ ∑ j, (u j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
    change u i = 0
    nlinarith only [hi, hsum]
  have hinj : Function.Injective H := by
    intro u v huv
    exact sub_eq_zero.mp (hker (u - v) (by rw [map_sub, huv, sub_self]))
  have hbij : Function.Bijective (H : Coordinates m →ₗ[ℝ] Coordinates m) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨(LinearEquiv.ofBijective (H : Coordinates m →ₗ[ℝ] Coordinates m) hbij).toContinuousLinearEquiv, rfl⟩

private theorem hasDerivAt_parameter_slice {m : ℕ} {F : ℝ × Coordinates m → ℝ}
    {p : ℝ} {z : Coordinates m} (hF : DifferentiableAt ℝ F (p, z)) :
    HasDerivAt (fun q : ℝ => F (q, z)) (fderiv ℝ F (p, z) (1, 0)) p :=
  hF.hasFDerivAt.comp_hasDerivAt p ((hasDerivAt_id p).prodMk (hasDerivAt_const p z))

/-- Second-order envelope bound for a continuous stationary selection with a
local quadratic gap. All smoothness and local optimality conditions needed by
the implicit-function argument are explicit. The partial derivatives are
expressed using the scalar coordinate slices of the objective. -/
theorem stationary_envelope_second_deriv {m : ℕ}
    (F : ℝ × (Fin m → ℝ) → ℝ) (V : ℝ → ℝ) (z : ℝ → Fin m → ℝ)
    (Fpp : ℝ → ℝ) (Fzp : ℝ → Fin m → ℝ) (lam : ℝ → ℝ)
    (U : Set (ℝ × (Fin m → ℝ))) (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U)
    (hz : ContinuousOn z (Ioo 0 1))
    (hmem : ∀ p ∈ Ioo (0 : ℝ) 1, (p, z p) ∈ U)
    (hV : ∀ p ∈ Ioo (0 : ℝ) 1, V p = F (p, z p))
    (hpp : ∀ p ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun q => deriv (fun r => F (r, z p)) q) (Fpp p) p)
    (hzp : ∀ p ∈ Ioo (0 : ℝ) 1, ∀ i : Fin m,
      HasDerivAt (fun q => deriv (fun t => F (q, Function.update (z p) i t)) (z p i)) (Fzp p i) p)
    (hstat : ∀ p ∈ Ioo (0 : ℝ) 1, ∀ i : Fin m,
      deriv (fun t => F (p, Function.update (z p) i t)) (z p i) = 0)
    (hlam : ∀ p ∈ Ioo (0 : ℝ) 1, 0 < lam p)
    (hquad : ∀ p ∈ Ioo (0 : ℝ) 1, ∀ u : Fin m → ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
      F (p, fun i => z p i + t * u i) ≤ F (p, z p) - (lam p / 2) * t ^ 2 * (∑ i, (u i) ^ 2)) :
    ContDiffOn ℝ 2 V (Ioo 0 1) ∧
      ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ deriv (deriv V) p - Fpp p ∧
        deriv (deriv V) p - Fpp p ≤ (1 / lam p) * ∑ i, (Fzp p i) ^ 2 := by
  have hSmooth (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ 3 F (p, z p) :=
    hF.contDiffAt (hU.mem_nhds (hmem p hp))
  have hcrit (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) : decisionGradient F (p, z p) = 0 := by
    funext i
    exact (decisionGradient_eq_update F ((hSmooth p hp).differentiableAt (by norm_num)) i).trans
      (hstat p hp i)
  have hzSmooth (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ 2 z p := by
    apply contDiffAt_critical_selection (decisionGradient_contDiffAt (hSmooth p hp))
      two_ne_zero
      (decisionGradient_partial_invertible ((hSmooth p hp).of_le (by norm_num)) (hlam p hp)
        (hcrit p hp) (hquad p hp))
      ((hz p hp).continuousAt (isOpen_Ioo.mem_nhds hp))
    filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
    rw [hcrit p hp, hcrit q hq]
  have hVe (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
      V =ᶠ[𝓝 p] (fun q => F (q, z q)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq using hV q hq
  have hPath (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun q => (q, z q)) (1, deriv z p) p :=
    (hasDerivAt_id p).prodMk ((hzSmooth p hp).differentiableAt two_ne_zero).hasDerivAt
  have hVderiv (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
      deriv V p = fderiv ℝ F (p, z p) (1, 0) := by
    have hd := (hSmooth p hp).differentiableAt (by norm_num)
    rw [((hd.hasFDerivAt.comp_hasDerivAt p (hPath p hp)).congr_of_eventuallyEq (hVe p hp)).deriv,
      show ((1 : ℝ), deriv z p) = (1, 0) + (0, deriv z p) by simp, map_add,
      apply_decision_direction]
    have hzero (i : Fin m) : fderiv ℝ F (p, z p) (coordinateDirection i) = 0 :=
      congr_fun (hcrit p hp) i
    simp [hzero]
  refine ⟨isOpen_Ioo.contDiffOn_iff.mpr fun p hp => ?_, fun p hp => ?_⟩
  · have hP : ContDiffAt ℝ 2 (fun q => (q, z q)) p :=
      contDiffAt_id.prodMk (hzSmooth p hp)
    have hF2 : ContDiffAt ℝ 2 F (p, z p) := (hSmooth p hp).of_le (by norm_num)
    exact (hF2.comp p hP).congr_of_eventuallyEq (hVe p hp)
  let H := fderiv ℝ (fderiv ℝ F) (p, z p)
  let b := deriv z p
  have hF2 : ContDiffAt ℝ 2 F (p, z p) := (hSmooth p hp).of_le (by norm_num)
  have hHsymm := hF2.isSymmSndFDerivAt (by simp)
  have hSlice : HasDerivAt (fun q : ℝ => (q, z p)) (1, 0) p :=
    (hasDerivAt_id p).prodMk (hasDerivAt_const p (z p))
  have hNearby : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F (q, z p) := by
    have ht : Tendsto (fun q : ℝ => (q, z p)) (𝓝 p) (𝓝 (p, z p)) :=
      hSlice.continuousAt.tendsto
    filter_upwards [ht.eventually (hU.mem_nhds (hmem p hp))] with q hq
    exact (hF.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num)
  have hPP : H (1, 0) (1, 0) = Fpp p := by
    have hd := hasDerivAt_fderiv_eval_comp hF2 hSlice rfl (1, 0)
    have heq : (fun q => deriv (fun r => F (r, z p)) q) =ᶠ[𝓝 p]
        (fun q => fderiv ℝ F (q, z p) (1, 0)) := by
      filter_upwards [hNearby] with q hq using (hasDerivAt_parameter_slice hq).deriv
    exact (hd.congr_of_eventuallyEq heq).unique (hpp p hp)
  have hMixed (i : Fin m) : H (1, 0) (coordinateDirection i) = Fzp p i := by
    have hd := hasDerivAt_fderiv_eval_comp hF2 hSlice rfl (coordinateDirection i)
    have heq : (fun q => deriv (fun t => F (q, Function.update (z p) i t)) (z p i)) =ᶠ[𝓝 p]
        (fun q => fderiv ℝ F (q, z p) (coordinateDirection i)) := by
      filter_upwards [hNearby] with q hq using (decisionGradient_eq_update F hq i).symm
    exact (hd.congr_of_eventuallyEq heq).unique (hzp p hp i)
  have hCriticalDerivative :
      (ContinuousLinearMap.pi fun i =>
        (ContinuousLinearMap.apply ℝ ℝ (coordinateDirection i)).comp H) (1, b) = 0 := by
    have hd := (decisionGradient_hasFDerivAt hF2).comp_hasDerivAt p (hPath p hp)
    have hnear : (fun _ : ℝ => (0 : Coordinates m)) =ᶠ[𝓝 p]
        (fun q => decisionGradient F (q, z q)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq using (hcrit q hq).symm
    exact (hd.congr_of_eventuallyEq hnear).unique (hasDerivAt_const p (0 : Coordinates m))
  have hbcoords (i : Fin m) : H (0, b) (coordinateDirection i) = -Fzp p i := by
    have hi := congr_fun hCriticalDerivative i
    change H (1, b) (coordinateDirection i) = 0 at hi
    rw [show ((1 : ℝ), b) = (1, 0) + (0, b) by simp, map_add,
      add_apply, hMixed] at hi
    linarith
  have hBB : H (0, b) (0, b) = -(∑ i, Fzp p i * b i) := by
    rw [apply_decision_direction]
    simp [hbcoords, neg_mul, Finset.sum_neg_distrib]
  have hcoercive := decision_hessian_quadratic hF2 (hcrit p hp) b (hquad p hp b)
  change lam p * (∑ i, (b i) ^ 2) ≤ -H (0, b) (0, b) at hcoercive
  rw [hBB, neg_neg] at hcoercive
  have hVsecond := hasDerivAt_fderiv_eval_comp hF2 (hPath p hp) rfl (1, 0)
  have hDnear : deriv V =ᶠ[𝓝 p] (fun q => fderiv ℝ F (q, z q) (1, 0)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq using hVderiv q hq
  have hresult := (hVsecond.congr_of_eventuallyEq hDnear).deriv
  change deriv (deriv V) p = H (1, b) (1, 0) at hresult
  have hMixedSum : H (1, 0) (0, b) = ∑ i, Fzp p i * b i := by
    rw [apply_decision_direction]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun r => r * b i) (hMixed i)
  have hSymm : H (0, b) (1, 0) = H (1, 0) (0, b) := hHsymm (0, b) (1, 0)
  rw [show ((1 : ℝ), b) = (1, 0) + (0, b) by simp, map_add, add_apply,
    hPP, hSymm, hMixedSum] at hresult
  rw [hresult, add_sub_cancel_left]
  exact envelope_correction_bound (Fzp p) b (hlam p hp) hcoercive

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← Lean.collectAxioms ``stationary_envelope_second_deriv do
    unless ax ∈ allowed do
      throwError "stationary_envelope_second_deriv uses non-standard axiom: {ax}"

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
