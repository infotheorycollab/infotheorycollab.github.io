import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Conditioned

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {V W : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype V] [Fintype W]
  {v : V} {S T : Finset V}

def Minimal (v : V) (S : Finset V) :=
  (∑ u ∈ S, u) = v ∧ ∀ T ⊂ S, FreeAt v T

lemma minimal_of_split (he : (∑ u ∈ S, u) = v)
    (h : ∀ U ⊂ S, U.Nonempty → FreeAt v U ∨ FreeAt v (S \ U)) :
    Minimal v S := by
  refine ⟨he, ?_⟩
  intro T ht U hu hn
  have hs : U ⊂ S := ⟨hu.trans ht.1,fun e => ht.2 (e.trans hu)⟩
  rcases h U hs hn with e|e
  · exact e U (Subset.refl _) hn
  have hh := e _ (Subset.refl _) (sdiff_nonempty.mpr hs.2)
  have eq := (sum_sdiff hs.1 (f := id)).trans he
  simp only [id_eq] at eq
  constructor
  · intro hz
    rw [hz,add_zero] at eq
    exact hh.2 eq
  · intro hz
    rw [hz] at eq
    exact hh.1 (add_right_cancel (eq.trans (zero_add v).symm))

lemma minimal_of_erase (he : (∑ u ∈ S, u) = v) {x : V}
    (h : FreeAt v (S.erase x)) : Minimal v S := by
  apply minimal_of_split he
  intro U hu _
  by_cases hx : x ∈ U
  · right
    apply h.mono
    intro a ha
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp ha).2 (e.symm ▸ hx),(mem_sdiff.mp ha).1⟩
  · left
    apply h.mono
    intro a ha
    exact mem_erase.mpr ⟨fun e => hx (e ▸ ha),hu.1 ha⟩

def Avoids (v : V) (S : Finset V) :=
  (∀ x ∈ S, x ≠ 0 ∧ x ≠ v) ∧ (∀ x ∈ S, ∀ y ∈ S, x+y ≠ v)

lemma Avoids.mono (h : Avoids v S) (ht : T ⊆ S) : Avoids v T :=
  ⟨fun x hx => h.1 x (ht hx),fun x hx y hy => h.2 x (ht hx) y (ht hy)⟩

lemma Avoids.free (h : Avoids v S) (hs : S.card ≤ 2) : FreeAt v S := by
  intro U hu hn
  have hn' := hn.card_pos
  have ht := card_le_card hu
  rcases (show U.card = 1 ∨ U.card = 2 by omega) with e|e
  · obtain ⟨x,rfl⟩ := card_eq_one.mp e
    simpa using h.1 x (hu (mem_singleton_self x))
  · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp e
    rw [sum_insert (by simpa using hxy),sum_singleton]
    exact ⟨fun e => hxy (sumZero.mp e),h.2 x (hu (by simp)) y (hu (by simp))⟩

lemma Avoids.minimal (h : Avoids v S) (hs : S.card ≤ 4) (he : (∑ u ∈ S, u) = v) :
    Minimal v S := by
  refine minimal_of_split he ?_
  intro U hu _
  by_cases ht : U.card ≤ 2
  · exact Or.inl ((h.mono hu.1).free ht)
  · right
    apply (h.mono sdiff_subset).free
    rw [card_sdiff_of_subset hu.1]
    omega

lemma freeProd (hv : v ≠ 0) (w : W) (f : W → ℝ) (h : FreeAt v S) :
    (conditioned hv w).avg (fun H => ∏ u ∈ S, f (H u)) =
      ((uniformLaw W).avg f)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [Law.const]
  | @insert x S hx ih =>
    simp only [prod_insert hx,card_insert_of_notMem hx,pow_succ']
    rw [freeFactor hv w h hx f (fun L => ∏ u ∈ S, f (L u)) (by
      intro H L e
      exact prod_congr rfl (fun u hu => congrArg f (e u hu)))]
    rw [ih (h.mono (subset_insert _ _))]

open Lean in
run_cmd do
  for nm in #[``minimal_of_split, ``minimal_of_erase, ``Avoids.mono, ``Avoids.free, ``Avoids.minimal, ``freeProd] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
