import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Offset

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {V W : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype V] [Fintype W]
  {v : V} {S T : Finset V}

structure Useful (v : V) (r t : ℝ) (P : Law (V → Bool)) : Prop where
  low : ∀ S : Finset V, FreeAt v S → P.avg (allFlip S) = r^S.card
  triple : ∀ S : Finset V, Minimal v S → S.card = 3 → P.avg (paritySign S) = t
  quad : ∀ S : Finset V, Minimal v S → S.card = 4 → P.avg (paritySign S) = D4 r

def threeBias (r t : ℝ) := 1 - 6*r + 12*r^2 - 8*t

abbrev HashRange (d : ℕ) := Fin d → ZMod 2

lemma usefulOffset (hv : v ≠ 0) {d : ℕ} (hd : 2 ≤ d) {b c r t : ℝ}
    (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hr : (b+c)/2^d = r)
    (ht : (b^3+3*b*c^2)*(1/2^d)^2 = t) :
    ∃ P : Law (V → Bool), Useful v r (threeBias r t) P := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let e : HashRange d →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i
  let w : HashRange d := fun _ => 1
  let a : HashRange d := fun u => if u = i then 1 else 0
  have hw : e w = 1 := rfl
  have ha : e a = 1 := by change a i = 1; simp [a]
  have hne : a ≠ w := by
    intro h
    have he := congrFun h j
    have hij : j ≠ i := by simp [i,j]
    simp [a,w,hij] at he
  let f := twoPoint w a b c
  have hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := twoPoint_range hne hb hc
  have hcard : (Fintype.card (HashRange d) : ℝ) = 2^d := by
    simp [HashRange,ZMod.card]
  have hm : (uniformLaw (HashRange d)).avg f = r := by
    rw [meanTwoPoint,hcard,hr]
  refine ⟨hashNoise hv w f hf, ⟨?_, ?_, ?_⟩⟩
  · intro S h
    rw [hashNoise_all,freeProd hv w f h,hm]
  · intro S h hs
    have hh := offsetTriple hv hne hf h hs
    rw [hcard,ht] at hh
    have he := hashParity hv w f hf hm h
    dsimp only at he
    rw [he,hs,hh]
    unfold threeBias
    ring
  · intro S h hs
    rw [(hashBarrier hv w f hf hm h hs).1,offsetQuad hv e hw ha hf h hs]
    ring

open Lean in
run_cmd do
  for nm in #[``usefulOffset] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
