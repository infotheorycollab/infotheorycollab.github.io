import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.Defs
import Lean.Util.CollectAxioms

/-! The exact real coordinates of the symmetric Bernoulli and geometric
kernel contours, including the strict positive imaginary radius. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

private theorem positive_circle_radius {u D N B : ℝ} (hu : 0 < u)
    (hD : 0 < D) (hN : 0 < N) (hB : 0 < B)
    (he : D-(1+u)^2*N=u*B) :
    let q := N/D
    let X := (1+u)*q
    0 < q ∧ 0 < q-X^2 := by
  let q := N/D
  have hq : 0 < q := div_pos hN hD
  have hwq : (1+u)^2*q < 1 := by
    dsimp only [q]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hD).2
    have h := mul_pos hu hB
    nlinarith only [he,h]
  have h := mul_pos hq (sub_pos.mpr hwq)
  exact ⟨hq,by nlinarith only [h]⟩

/-- The Bernoulli contour radius has precisely the stated rational
denominator and is strictly above the real-axis square on its open interval. -/
theorem symmetric_bernoulli_arc_coordinates {lam s u : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4)
    (hu : 0 < u) (huK : u < lam*(2-lam)/(2*s*(1-lam)^2)) :
    let D := lam*(1+2*s*u)*(2-lam+2*(1-lam)*u)
    let N := lam*(2-lam)-2*s*(1-lam)^2*u
    let q := N/D
    let X := (1+u)*q
    0 < q ∧ 0 < q-X^2 := by
  have hs0 : 0 < s := hl.trans hls
  have hl1 : 0 < 1-lam := by linarith only [hls,hs]
  have hl2 : 0 < 2-lam := by linarith only [hls,hs]
  let D := lam*(1+2*s*u)*(2-lam+2*(1-lam)*u)
  let N := lam*(2-lam)-2*s*(1-lam)^2*u
  let B := 2*(s-lam)+(4*s*(1-lam)-lam*(2-lam))*u+2*s*(1-lam)^2*u^2
  have hD : 0 < D := by dsimp [D]; positivity
  have hN : 0 < N := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2*s*(1-lam)^2)).mp huK
    dsimp only [N]
    nlinarith only [h]
  have hcoef : 0 < 4*s*(1-lam)-lam*(2-lam) := by
    have h := mul_lt_mul_of_pos_right hls (show 0 < 4*(1-lam) by positivity)
    have ht := mul_pos hl (show 0 < 2-3*lam by linarith only [hls,hs])
    nlinarith only [h,ht]
  have hgap : 0 < s-lam := sub_pos.mpr hls
  have hB : 0 < B := by dsimp [B]; positivity
  exact positive_circle_radius hu hD hN hB (by dsimp [D,N,B]; ring)

/-- The geometric contour radius is strictly above the real-axis square
between its two real intersections. -/
theorem symmetric_geometric_arc_coordinates {lam s u : ℝ}
    (hl : 0 < lam) (hls : lam < s) (hs : s ≤ 1/4)
    (hu : 0 < u) (huK : u < lam*(2+lam)/(2*s)) :
    let D := lam*(2+lam+2*(1+lam)*u)
    let N := lam*(2+lam)-2*s*u
    let q := N/D
    let X := (1+u)*q
    0 < q ∧ 0 < q-X^2 := by
  have hs0 : 0 < s := hl.trans hls
  let D := lam*(2+lam+2*(1+lam)*u)
  let N := lam*(2+lam)-2*s*u
  let B := 2*(s-lam)+(4*s-lam*(2+lam))*u+2*s*u^2
  have hD : 0 < D := by dsimp [D]; positivity
  have hN : 0 < N := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2*s)).mp huK
    dsimp only [N]
    nlinarith only [h]
  have hcoef : 0 < 4*s-lam*(2+lam) := by
    have ht := mul_pos hl (show 0 < 2-lam by linarith only [hls,hs])
    nlinarith only [hls,ht]
  have hgap : 0 < s-lam := sub_pos.mpr hls
  have hB : 0 < B := by dsimp [B]; positivity
  exact positive_circle_radius hu hD hN hB (by dsimp [D,N,B]; ring)

open Lean Elab Command in
run_cmd do
  for n in [``symmetric_bernoulli_arc_coordinates, ``symmetric_geometric_arc_coordinates] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
