import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryKernelArc
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryPgfSymmetry
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricKernelNormalization
import Lean.Util.CollectAxioms

/-! The exact symmetric oblique condition for the stationary queue PGF
on the conjugate kernel contour, independent of the arrival family. -/

open Complex

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

theorem aloha_symmetric_stationary_oblique (P : Params3) (π : PMF (ℕ × ℕ)) (A : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A A) = π)
    (hswap : π.map Prod.swap = π) (hp : P.p3 = P.p2)
    {x : ℂ} (hx : ‖x‖ ≤ 1) (hi : 0 < x.im)
    (hφ : complexArrivalPgf A x * complexArrivalPgf A (starRingEnd ℂ x) ≠ 0)
    (hker : (complexArrivalPgf A x * complexArrivalPgf A (starRingEnd ℂ x))⁻¹ - 1 -
      (P.s2 : ℂ)*(x⁻¹-1) - (P.s3 : ℂ)*((starRingEnd ℂ x)⁻¹-1)=0)
    (hm : (π (0,0)).toReal ≠ 0) :
    let H := (complexQueuePgf π x 0 - (π (0,0)).toReal)/(π (0,0)).toReal
    let u := x⁻¹-1
    let κ := u.re/(-u.im)
    H.im+(2*P.p2-1)*κ*H.re=(1-P.p2)*κ := by
  let H : ℂ := (complexQueuePgf π x 0 - (π (0,0)).toReal)/(π (0,0)).toReal
  let u : ℂ := x⁻¹-1
  let y : ℂ := starRingEnd ℂ x
  have hx0 : x ≠ 0 := fun he => by simp [he] at hi
  have hy0 : y ≠ 0 := (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hx0
  have hy : ‖y‖ ≤ 1 := by simpa [y] using hx
  have hu : u.im < 0 := by
    dsimp only [u]
    rw [Complex.sub_im,Complex.one_im,sub_zero,Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hi) (Complex.normSq_pos.mpr hx0)
  have h := aloha_normalized_kernel_boundary hx0 hy0 hφ hker
    (aloha_stationary_complex_pgf P π A A hinv hx hy) hm
  have hv : y⁻¹-1 = starRingEnd ℂ u := by
    simp only [u,y,map_sub,map_inv₀,map_one]
  have hH : (complexQueuePgf π 0 y - (π (0,0)).toReal)/(π (0,0)).toReal = starRingEnd ℂ H :=
    complex_queue_boundary_symmetry π hswap x
  have hc : P.c = P.r2*P.p2 := by simp [Params3.c,Params3.r2,hp]
  have hs : P.s2 = P.r2*(1-P.p2) := by simp [Params3.s2,Params3.r2,hp]
  have hs' : P.s3 = P.s2 := by simp [Params3.s2,Params3.s3,hp]
  dsimp only at h
  change ((P.c : ℂ)*u-(P.s3 : ℂ)*(y⁻¹-1))*H +
    ((P.c : ℂ)*(y⁻¹-1)-(P.s2 : ℂ)*u)*
      ((complexQueuePgf π 0 y-(π (0,0)).toReal)/(π (0,0)).toReal) -
    ((P.s2 : ℂ)*u+(P.s3 : ℂ)*(y⁻¹-1))=0 at h
  rw [hv,hH,hc,hs',hs] at h
  apply symmetric_normalized_kernel_oblique P.r2_pos hu
  linear_combination h

open Lean Elab Command in
run_cmd do
  let n := ``aloha_symmetric_stationary_oblique
  let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless axioms.isEmpty do
    throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
