import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Orthogonality

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {v : V} {P : Law (V → Bool)} {r t τ : ℝ}

def score (g : Fin n → V) (v : V) (f : Word n → ℝ) (B : V → Bool) :=
  (uniformLaw (Dual2 V)).avg (fun X => char2 (X v) * f (noisyWord g B X))

lemma score_add (g : Fin n → V) (v : V) (f h : Word n → ℝ) (B : V → Bool) :
    score g v (fun y => f y + h y) B = score g v f B + score g v h B := by
  simp only [score,mul_add,Law.add]

lemma score_scale (g : Fin n → V) (v : V) (a : ℝ) (f : Word n → ℝ) (B : V → Bool) :
    score g v (fun y => a*f y) B = a * score g v f B := by
  simp only [score, mul_left_comm _ a,Law.scale]

lemma score_monomial (g : Fin n → V) (v : V) (U : Finset (Fin n)) :
    ∃ S ⊆ active g, S.card ≤ U.card ∧ ∀ B,
      score g v (monoSign U) B =
        if (∑ x ∈ S, x) = v then paritySign S B else 0 := by
  obtain ⟨S,hS,hc,he⟩ := reduceLabels g U
  refine ⟨S,hS,hc,?_⟩
  intro B
  have h (X : Dual2 V) : char2 (X v) * monoSign U (noisyWord g B X) =
      paritySign S B * char2 (X ((∑ u ∈ S, u)+v)) := by
    rw [he,map_add,char2_add,char2_sum]
    simp only [bitSign_xor,prod_mul_distrib,paritySign,char2]
    ring
  simp only [score,h,Law.scale,orthogonal,sumZero]
  split <;> ring

def deviation (g : Fin n → V) (v : V) (P : Law (V → Bool)) (t d : ℝ) : LinearTest n where
  run f := P.avg (score g v f) - (d+t)/2 * score g v f (fun _ => false)
    - (d-t)/2 * score g v f (fun _ => true)
  add f h := by
    rw [show score g v (fun y => f y+h y) = _ from funext (score_add g v f h)]
    rw [P.add]; ring
  scale a f := by
    rw [show score g v (fun y => a*f y) = _ from funext (score_scale g v a f)]
    rw [P.scale]; ring

lemma Useful.mono (h : Useful v r t P) (hv : v ≠ 0) {g : Fin n → V}
    (ha : Avoids v (active g)) (U : Finset (Fin n)) (hu : U.card ≤ 4) :
    (deviation g v P t (D4 r)).run (monoSign U) = 0 := by
  obtain ⟨S,hS,hc,he⟩ := score_monomial g v U
  simp only [deviation,show score g v (monoSign U) = _ from funext he]
  by_cases e : (∑ x ∈ S, x) = v
  · have hm := (ha.mono hS).minimal (hc.trans hu) e
    have hl : ¬ S.card ≤ 2 := by
      intro hh
      rcases S.eq_empty_or_nonempty with h0|h0
      · exact hv (by simpa [h0] using e.symm)
      exact (((ha.mono hS).free hh) _ (Subset.refl _) h0).2 e
    simp only [if_pos e]
    rcases (show S.card = 3 ∨ S.card = 4 by omega) with h3|h4
    · rw [h.triple S hm h3]
      simp only [paritySign,prod_const,h3,bitSign_false,bitSign_true]; ring
    · rw [h.quad S hm h4]
      simp only [paritySign,prod_const,h4,bitSign_false,bitSign_true]; ring
  · simp [e,P.const]

open Lean in
run_cmd do
  for nm in #[``score_add, ``score_scale, ``score_monomial, ``Useful.mono] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
