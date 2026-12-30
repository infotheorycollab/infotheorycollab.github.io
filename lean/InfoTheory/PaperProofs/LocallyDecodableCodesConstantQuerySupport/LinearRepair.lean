import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Realizes
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.LinearUpper

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {v : V} {P : Law (V → Bool)} {r t τ : ℝ}

variable {g : Fin n → V} {δ ε γ : ℝ}

lemma Useful.repair (h : Useful v r t P) (ha : Avoids v (active g))
    (hr : 0 < r) (hg : 0 < γ) (hd : r+γ ≤ δ) (ht : 0 < τ) (hl : Light g τ)
    {C : Code k n} {D : RandAdaptiveDecoder k n q} {i : Fin k} {J : Finset (Fin n)}
    (hj : (J.card:ℝ) < γ*n/2) (hc : Realizes C i g v J) (he : ε ≤ 1/2)
    (hD : AdaptiveLDC C D δ (1/2+ε)) :
    2*ε ≤ P.avg (score g v (reply D i)) + 2*τ/γ^2 := by
  have hp : 0 < γ*n/2 := (Nat.cast_nonneg _).trans_lt hj
  have hn : (0:ℝ) < n := pos_of_mul_pos_right (by linarith : 0 < γ*n) hg.le
  let μ := P.avg (weight g)
  have hu : μ ≤ r*n := h.mean ha hr.le
  have hlow : 2*ε ≤ P.avg (fun B => score g v (reply D i) B +
      2*((weight g B-μ)^2/(γ*n/2)^2)) := by
    apply P.ge
    intro B
    apply sub_le_iff_le_add.mp
    apply Law.ge
    intro X
    obtain ⟨x,hx,hy⟩ := hc.errors B X
    have hsg := successReply D i (noisyWord g B X) (x i)
    rw [hx] at hsg
    unfold char2
    by_cases hwt : weight g B ≤ (r+γ/2)*n
    · have hy' : (hammingDist (noisyWord g B X) (C x) : ℝ) ≤ δ*n := by
        linarith [mul_le_mul_of_nonneg_right hd hn.le]
      have hh := hD i x _ hy'
      rw [hx] at hh
      linarith [show 0 ≤ (weight g B-μ)^2/(γ*n/2)^2 by positivity]
    · have hsq := (one_le_div (sq_pos_of_pos hp)).mpr
        (pow_le_pow_left₀ hp.le (by linarith : γ*n/2 ≤ weight g B-μ) 2)
      linarith [D.successProb_nonneg i (noisyWord g B X) (asBool (X v))]
  rw [P.add,P.scale,P.div] at hlow
  change 2*ε ≤ P.avg (score g v (reply D i)) + 2*(P.var (weight g)/(γ*n/2)^2) at hlow
  refine hlow.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ 2*((τ*n^2/4)/(γ*n/2)^2) := by
      gcongr
      exact h.variance ha ht hl
    _ = _ := by field_simp <;> ring

open Lean in
run_cmd do
  for nm in #[``Useful.repair] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
