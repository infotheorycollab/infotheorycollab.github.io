import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! Continuous coordinate derivatives give the derivative along a diagonal gain path. -/

noncomputable section

open Filter Set ContinuousLinearMap
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- In finite real coordinates, continuous partial derivatives on an open
set give the Fréchet derivative with those coordinate coefficients. -/
theorem hasFDerivAt_of_finite_coordinate_derivatives {d : ℕ} :
    ∀ {f : (Fin d → ℝ) → ℝ} {D : (Fin d → ℝ) → Fin d → ℝ}
      {S : Set (Fin d → ℝ)} (hS : IsOpen S) {x : Fin d → ℝ} (hx : x ∈ S),
      (∀ y ∈ S, ∀ i, HasDerivAt (fun r => f (Function.update y i r)) (D y i) (y i)) →
      (∀ i, ContinuousOn (fun y => D y i) S) →
      HasFDerivAt f (∑ i : Fin d, D x i • (ContinuousLinearMap.proj i :
        (Fin d → ℝ) →L[ℝ] ℝ)) x := by
  induction d with
  | zero =>
    intro f D S hS x hx hPart hCont
    have hConst : f = fun _ => f x := funext fun y => congrArg f (Subsingleton.elim y x)
    rw [hConst, Finset.univ_eq_empty, Finset.sum_empty]
    exact hasFDerivAt_const _ _
  | succ d ih =>
    intro f D S hS x hx hPart hCont
    let E := Fin d → ℝ
    let C : ℝ × E →L[ℝ] (Fin (d + 1) → ℝ) := ContinuousLinearMap.pi
      (Fin.cases (ContinuousLinearMap.fst ℝ ℝ E)
        (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ E)))
    let U : (Fin (d + 1) → ℝ) →L[ℝ] ℝ × E :=
      (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.pi fun i =>
        ContinuousLinearMap.proj i.succ)
    have hC (p : ℝ × E) : C p = Fin.cons p.1 p.2 := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [C]
      · simp [C]
    have hCU (v : Fin (d + 1) → ℝ) : C (U v) = v := by
      rw [hC]
      change Fin.cons (v 0) (Fin.tail v) = v
      exact Fin.cons_self_tail v
    let V (a : ℝ) (b : E) := f (C (a, b))
    let D₁ (a : ℝ) (b : E) := D (C (a, b)) 0 • ContinuousLinearMap.id ℝ ℝ
    let D₂ (a : ℝ) (b : E) := ∑ i : Fin d, D (C (a, b)) i.succ •
      (ContinuousLinearMap.proj i : E →L[ℝ] ℝ)
    have hOpen : IsOpen (C ⁻¹' S) := hS.preimage C.continuous
    have hx' : U x ∈ C ⁻¹' S := by simpa only [mem_preimage, hCU] using hx
    have h₁ : ∀ᶠ p in 𝓝 (U x), HasFDerivAt (V · p.2) (D₁ p.1 p.2) p.1 := by
      filter_upwards [hOpen.mem_nhds hx'] with p hp
      have h := hPart (C p) hp (0 : Fin (d + 1))
      have hFun : (fun r => f (Function.update (C p) 0 r)) = (fun r => V r p.2) := by
        funext r
        change f (Function.update (C p) 0 r) = f (C (r, p.2))
        rw [hC p, Fin.update_cons_zero, hC (r, p.2)]
      rw [hFun, hC p, Fin.cons_zero] at h
      convert h.hasFDerivAt using 1
      ext z
      simp [D₁, hC, mul_comm]
    have h₂ : ∀ᶠ p in 𝓝 (U x), HasFDerivAt (V p.1 ·) (D₂ p.1 p.2) p.2 := by
      filter_upwards [hOpen.mem_nhds hx'] with p hp
      let T := {b : E | C (p.1, b) ∈ S}
      have hPath : Continuous (fun b : E => C (p.1, b)) :=
        C.continuous.comp (continuous_const.prodMk continuous_id)
      have hT : IsOpen T := hS.preimage hPath
      refine ih (f := V p.1) (D := fun b i => D (C (p.1, b)) i.succ) hT
        (show p.2 ∈ T from hp) ?_ ?_
      · intro b hb i
        have h := hPart (C (p.1, b)) hb i.succ
        have hFun : (fun r => f (Function.update (C (p.1, b)) i.succ r)) =
            (fun r => V p.1 (Function.update b i r)) := by
          funext r
          change f (Function.update (C (p.1, b)) i.succ r) =
            f (C (p.1, Function.update b i r))
          rw [hC (p.1, b), ← Fin.cons_update, hC (p.1, Function.update b i r)]
        rw [hFun, hC (p.1, b), Fin.cons_succ] at h
        simpa only [hC] using h
      · intro i
        exact (hCont i.succ).comp hPath.continuousOn (fun _ hb => hb)
    have hCoeff (i : Fin (d + 1)) : ContinuousAt (fun p => D (C p) i) (U x) := by
      have hAt : ContinuousAt (fun v => D v i) (C (U x)) := by
        rw [hCU]
        exact ((hCont i) x hx).continuousAt (hS.mem_nhds hx)
      exact hAt.comp C.continuous.continuousAt
    have hC₁ : ContinuousAt (Function.uncurry D₁) (U x) := (hCoeff 0).smul continuousAt_const
    have hC₂ : ContinuousAt (Function.uncurry D₂) (U x) := by
      have hSum : ContinuousOn (Function.uncurry D₂) (C ⁻¹' S) :=
        continuousOn_finsetSum Finset.univ fun i _ =>
          ((hCont i.succ).comp C.continuous.continuousOn (fun _ hp => hp)).smul continuousOn_const
      exact (hSum _ hx').continuousAt (hOpen.mem_nhds hx')
    have hProd := (hasStrictFDerivAt_uncurry_coprod (f := V) (u := U x)
      (f₁ := D₁) (f₂ := D₂) h₁ h₂ hC₁ hC₂).hasFDerivAt
    have h := hProd.comp x U.hasFDerivAt
    convert h using 1
    · funext v
      exact (congrArg f (hCU v)).symm
    · ext v
      rw [Fin.sum_univ_succ, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coprod_apply]
      change (D x 0 • (ContinuousLinearMap.proj 0 : (Fin (d + 1) → ℝ) →L[ℝ] ℝ)) v +
        (∑ i : Fin d, D x i.succ • (ContinuousLinearMap.proj i.succ : (Fin (d + 1) → ℝ) →L[ℝ] ℝ)) v =
        (D (C (U x)) 0 • ContinuousLinearMap.id ℝ ℝ) (U v).1 +
          (∑ i : Fin d, D (C (U x)) i.succ • (ContinuousLinearMap.proj i : E →L[ℝ] ℝ)) (U v).2
      have hHead : (U v).1 = v 0 := rfl
      have hTail (i : Fin d) : (U v).2 i = v i.succ := rfl
      rw [hCU x]
      simp only [ContinuousLinearMap.sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.id_apply, hHead, hTail]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
