import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.TwoPoint

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {V W : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype V] [Fintype W]
  {v : V} {S T : Finset V}

variable {a w : W} {b c r : ℝ}

lemma offsetTriple (hv : v ≠ 0) (ha : a ≠ w)
    (hf : ∀ x, 0 ≤ twoPoint w a b c x ∧ twoPoint w a b c x ≤ 1)
    (h : Minimal v S) (hs : S.card = 3) :
    (hashNoise hv w (twoPoint w a b c) hf).avg (allFlip S) =
      (b^3 + 3*b*c^2)*(1/(Fintype.card W:ℝ))^2 := by
  rw [hashNoise_all]
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hs
  have hfree := h.2 {x,y} (by
    refine ⟨by simp,fun he => ?_⟩
    have h' : z ∈ ({x,y} : Finset V) := he (by simp)
    simp [Ne.symm hxz,Ne.symm hyz] at h')
  let P := conditioned hv w
  let F (j l : W) (H : V →ₗ[ZMod 2] W) := atom j (H x) * atom l (H y)
  refine Eq.trans (condition_congr hv w (G := fun H =>
      b^3 * F w w H + (b*c^2)*(F w a H + F a w H + F a a H)) ?_) ?_
  · intro H hH
    have he := h.1
    simp only [sum_insert (show x ∉ ({y,z} : Finset V) by simp [hxy,hxz]),
      sum_insert (show y ∉ ({z} : Finset V) by simp [hyz]),sum_singleton] at he
    have hz : H z = w + (H x + H y) := by
      rw [← hH,← he,map_add,map_add,← add_assoc (H x) (H y) (H z),add_comm (H x + H y) (H z),
        add_assoc,twiceZero,add_zero]
    rw [prod_insert (by simp [hxy,hxz]),prod_insert (by simp [hyz]),prod_singleton,← mul_assoc,hz]
    exact pointTriple ha b c (H x) (H y)
  · simp only [Law.add,Law.scale,F,jointAtom hv w _ _ hfree hxy]
    ring

lemma offsetQuad (hv : v ≠ 0) (e : W →ₗ[ZMod 2] ZMod 2) (hw : e w = 1) (ha : e a = 1)
    (hf : ∀ x, 0 ≤ twoPoint w a b c x ∧ twoPoint w a b c x ≤ 1)
    (h : Minimal v S) (hs : S.card = 4) :
    (hashNoise hv w (twoPoint w a b c) hf).avg (allFlip S) = 0 := by
  rw [hashNoise_all, ← (conditioned hv w).const 0]
  apply condition_congr
  intro H hH
  by_contra hh
  have hh' := (prod_ne_zero_iff.mp hh)
  have he : ∀ x ∈ S, e (H x) = 1 := by
    intro x hx
    by_contra hn
    have hxw : H x ≠ w := fun q => hn (q.symm ▸ hw)
    have hxa : H x ≠ a := fun q => hn (q.symm ▸ ha)
    exact hh' x hx (by simp [twoPoint,atom,hxw,hxa])
  have he' : e (H v) = 0 := by
    rw [← h.1,map_sum,map_sum,sum_congr rfl he,sum_const,hs]
    decide
  rw [hH,hw] at he'
  exact one_ne_zero he'

open Lean in
run_cmd do
  for nm in #[``offsetTriple, ``offsetQuad] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
