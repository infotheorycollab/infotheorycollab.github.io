import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Barrier

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {V W : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype V] [Fintype W]
  {v : V} {S T : Finset V}

variable {x y z : V} {w a : W} {b c : ℝ}

def atom (w x : W) : ℝ := if x = w then 1 else 0

def twoPoint (w a : W) (b c : ℝ) (x : W) : ℝ :=
  b * atom w x + c * atom a x

lemma twoPoint_range (ha : a ≠ w) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (x : W) : 0 ≤ twoPoint w a b c x ∧ twoPoint w a b c x ≤ 1 := by
  by_cases h : x = w
  · simpa [h,twoPoint,atom,ha.symm] using hb
  by_cases g : x = a
  · simpa [g,twoPoint,atom,ha] using hc
  simp [twoPoint,atom,h,g]

lemma meanAtom (w : W) : (uniformLaw W).avg (atom w) = 1 / Fintype.card W := by
  simp [uniformLaw_eq, atom]

lemma meanTwoPoint (w a : W) (b c : ℝ) :
    (uniformLaw W).avg (twoPoint w a b c) = (b+c)/Fintype.card W := by
  unfold twoPoint
  rw [Law.add,Law.scale,Law.scale,meanAtom,meanAtom]
  ring

lemma jointAtom (hv : v ≠ 0) (w j l : W) (h : FreeAt v {x,y}) (hne : x ≠ y) :
    (conditioned hv w).avg (fun H => atom j (H x) * atom l (H y)) =
      (1 / (Fintype.card W : ℝ))^2 := by
  rw [freeFactor hv w h (by simpa using hne) (atom j) (fun L => atom l (L y))
    (fun _ _ e => congrArg _ (e y (by simp)))]
  have hy := freeProd hv w (atom l) (h.mono (show {y} ⊆ ({x,y} : Finset V) by simp))
  simp only [card_singleton,pow_one,prod_singleton,meanAtom] at hy
  rw [hy,meanAtom,sq]

lemma pointTriple (ha : a ≠ w) (b c : ℝ) (p q : W) :
    twoPoint w a b c p * twoPoint w a b c q * twoPoint w a b c (w+(p+q)) =
      b^3*(atom w p*atom w q) +
      (b*c^2)*((atom w p*atom a q) + (atom a p*atom w q) + (atom a p*atom a q)) := by
  have h1 : w + (w + a) = a := by rw [← add_assoc,twiceZero,zero_add]
  have h2 : w + (a + w) = a := by rw [add_comm a,h1]
  by_cases hp : p = w
  · subst p
    by_cases hq : q = w
    · simp [hq,twiceZero,twoPoint,atom,ha.symm]; ring
    by_cases hqa : q = a
    · simp [hqa,h1,twoPoint,atom,ha,ha.symm]; ring
    simp [hq,hqa,twoPoint,atom]
  by_cases hp' : p = a
  · subst p
    by_cases hq : q = w
    · simp [hq,h2,twoPoint,atom,ha,ha.symm]; ring
    by_cases hqa : q = a
    · simp [hqa,twiceZero,twoPoint,atom,ha,ha.symm]; ring
    simp [hq,hqa,twoPoint,atom]
  simp [hp,hp',twoPoint,atom]

open Lean in
run_cmd do
  for nm in #[``twoPoint_range, ``meanAtom, ``meanTwoPoint, ``jointAtom, ``pointTriple] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
