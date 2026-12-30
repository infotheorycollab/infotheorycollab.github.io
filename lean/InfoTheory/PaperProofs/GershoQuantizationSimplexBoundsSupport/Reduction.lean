import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Persistence
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Edge

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real Filter MeasureTheory Set

theorem primitive_F {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    scalarF w u = scalarH w u + 2*(w-u)*deriv (fun x => scalarH x u) w := by
  rw [H_W hw hu]
  unfold scalarF scalarH
  linear_combination -simplexTau*flagJ_ode hw hu

theorem primitive_Fu {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    deriv (scalarF w) u = deriv (scalarH w) u - 2*deriv (fun x => scalarH x u) w +
      2*(w-u)*deriv (fun x => deriv (scalarH x) u) w := by
  have h := scalarC_identity hw hu
  unfold scalarC at h
  linear_combination 2*h

noncomputable def edgePrimitive (u t z : ℝ) := z * scalarQ (u+z^2) t

noncomputable def edgeTangent (w u t : ℝ) :=
  scalarF w (48/43) + (3*t - 2*u - 48/43)*deriv (scalarF w) (48/43)

theorem primitive_Q {w : ℝ} (hw : 0 < w) (t : ℝ) :
    HasDerivAt (fun x => scalarQ x t)
      (deriv (fun x => scalarH x (48/43)) w +
        (t-48/43)*deriv (fun x => deriv (scalarH x) (48/43)) w) w := by
  have hu : (0:ℝ) < 48/43 := by norm_num
  have dh : HasDerivAt (fun x => scalarH x (48/43))
      (deriv (fun x => scalarH x (48/43)) w) w := by
    rw [H_W hw hu]
    exact ((((hasDerivAt_id' w).div_const 4).add_const (17*(48/43)/16)).sub_const
      (5/2)).add ((flagJ_W hw hu).differentiableAt.hasDerivAt.const_mul simplexTau)
  exact dh.add ((differentiableAt_of_deriv_ne_zero (positive_mixed hw hu).ne').hasDerivAt.const_mul
    (t-48/43))

theorem chain_square {Q : ℝ → ℝ} {u z d : ℝ} (h : HasDerivAt Q d (u+z^2)) :
    HasDerivAt (fun y => y * Q (u+y^2)) (Q (u+z^2)+2*(u+z^2-u)*d) z := by
  have b : HasDerivAt (fun y => u+y^2) (2*z) z := by
    convert (((hasDerivAt_id' z).pow 2).const_add u) using 1 <;> norm_num
  have k := (hasDerivAt_id' z).mul (h.comp z b)
  rw [show Q (u+z^2)+2*(u+z^2-u)*d = 1 * Q (u+z^2) + z*(d*(2*z)) by ring]
  exact k

theorem edgePrimitive_deriv {u : ℝ} (hu : 0 < u) (t z : ℝ) :
    HasDerivAt (edgePrimitive u t)
      (scalarQ (u+z^2) t + 2*((u+z^2)-u)*(deriv (fun x => scalarH x (48/43)) (u+z^2) +
        (t-48/43)*deriv (fun x => deriv (scalarH x) (48/43)) (u+z^2))) z := by
  exact chain_square (Q := fun x => scalarQ x t) (u := u) (z := z)
    (primitive_Q (w := u+z^2) (by positivity) t)

theorem edge_reduction {u t z : ℝ} (hu : 0 < u) (ht : t ≤ u) (hw : u+z^2 ≤ 49/36) :
    deriv (edgePrimitive u t) z ≤ edgeTangent (u+z^2) u t ∧
      (deriv (edgePrimitive u t) z = edgeTangent (u+z^2) u t ↔ u = 48/43 ∧ t = 48/43) := by
  let w := u + z^2
  have hp : 0 < w := by unfold w; positivity
  have hU : (0:ℝ) < 48/43 := by norm_num
  have c := certified_scalars.2.2.2.1 w hp (by rw [show ((7:ℝ)/6)^2=49/36 by norm_num]; exact hw)
  have g := edge_rigidity w u t (48/43) _ _ (by unfold w; nlinarith) ht c.2.1
    (lt_trans (by norm_num) c.2.2.1)
  have k := edge_excess w u t (48/43) _ _ _ _ _ _ (primitive_F hp hU) (primitive_Fu hp hU)
  rw [(edgePrimitive_deriv hu t z).deriv]
  exact ⟨sub_nonneg.mp (le_trans g.2.1 k.symm.le), (eq_comm.trans sub_eq_zero.symm).trans
    ((congrArg (fun x : ℝ => x = 0) k).to_iff.trans g.2.2)⟩

theorem cutoff_Q {t : ℝ} (ht : t ≤ 49/36) : 0.0008 < scalarQ (49/36) t := by
  have h := endpoint_Q
  unfold scalarQ at *
  have hu := endpoint_Hu.2
  nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht) (hu.le.trans (by norm_num))]

theorem vertex_reduction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin 4 → E) {w : ℝ} (hw : 0 < w) (hv : w ≤ 49/36) (hp : ∀ i, ‖p i‖ ^ 2 = w)
    (l : Fin 4 → ℝ) (hl : ∑ i, l i = 1) (hc : ∑ i, l i • p i = 0)
    (K z : Fin 4 → ℝ) {T β : ℝ} (hT : 0 < T) (hb : 0 < β)
    (hz : ∀ i, K i * z i = 3*T*l i) :
    0 ≤ ∑ i, β*K i*z i*scalarQ w (faceParameter p i) ∧
    (∑ i, β*K i*z i*scalarQ w (faceParameter p i) = 0 ↔ w = 54/43 ∧ ∑ j, p j = 0) := by
  have k := vertex_sum p w hp l hl hc K z T β (scalarH w (48/43))
    (deriv (scalarH w) (48/43)) (48/43) hz
  have a := scalar_vertex hw
  have b := vertex_rigidity (∑ i, p i) _ _ T β a.1 ((Hu_negative hw hv).trans (by norm_num)) hT hb
  simp only [primitive] at k
  unfold scalarQ
  rw [k]
  exact ⟨b.1,b.2.trans (and_congr_left' a.2)⟩

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
