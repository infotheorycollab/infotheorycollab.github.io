import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Overflow

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {t : ℕ} {r θ η δ p lam : ℝ} {A : Finset (Word k)} {i : Fin k}

lemma midpoint_comm (P Q : Law (Word n)) : midpoint P Q = midpoint Q P := by
  have he : (midpoint P Q).avg = (midpoint Q P).avg := by
    funext f
    simp only [midpoint,add_comm]
  generalize midpoint P Q = X at *
  generalize midpoint Q P = Y at *
  cases X; cases Y
  congr

lemma Guarantees.le_one {C : Code k n} {D : RandAdaptiveDecoder k n q}
    (h : Guarantees C D i δ p) (hd : 0 ≤ δ) : p ≤ 1 := by
  let x := fun _ : Fin k => false
  exact (h x (C x) (by rw [hammingDist_self]; positivity)).trans (D.successProb_le_one _ _ _)

/-- Proposition 1 with general mode parameters. The two concrete modes are
constructed by modeA and modeB. The input p is any uniform per-index guarantee. -/
theorem adversary (M : MixParams q t r θ) (hr : 0 ≤ r) (hr' : r ≤ 1/4)
    (hn : 0 < n) (he : 0 < η) (he' : η ≤ 1/3)
    (C : Code k n) (D : RandAdaptiveDecoder k n q)
    (ha : A.Nonempty) (hl : 0 ≤ lam)
    (hc : frobNormSq (covMat (signs C) A) ≤ (n:ℝ)^2 * lam * Real.log 2)
    (h : Guarantees C D i δ p) (J : Finset (Fin n))
    (hj : (J.card:ℝ) < η*n) (hd : r + 3*η ≤ δ)
    (hq : Quiet A C i J t η) :
    2*p-1 ≤ θ + 6*2^q*η + 2*(1/n + Real.sqrt lam)/η^2 := by
  have H := balanced ha he' hq.bias
  let P := conditional H C false
  let Q := conditional H C true
  have hs : Small t η P Q J := hq.small H
  have hp := h.le_one (by linarith)
  have hP := thin_side C ha hl hc H false
  have hQ := thin_side C ha hl hc H true
  have h1 := M.repair hr' hn he he' C D H false h hp J hj hd Q hP hQ hs
  have h2 := M.repair hr' hn he he' C D H true h hp J hj hd P hQ hP hs.symm
  dsimp only at h1 h2
  rw [midpoint_comm] at h2
  have ht := errorBound D i _ _ h1 h2 (M.noisyTree P Q J he.le hs)
  rw [← mul_div_assoc] at ht; linarith

open Lean in
run_cmd do
  for nm in #[``midpoint_comm, ``Guarantees.le_one, ``adversary] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
