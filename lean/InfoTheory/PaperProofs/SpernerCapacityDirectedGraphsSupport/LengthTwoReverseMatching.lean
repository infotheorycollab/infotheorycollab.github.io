import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoAndFullAlphabet

/-! Length-two codes as arc-reversing matches between their coordinate alphabets. -/

noncomputable section

open scoped Classical
open InfoTheory

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Each pair of distinct length-two codewords has opposite arc directions in
its two coordinates. -/
theorem lengthTwo_code_arc_reversing {V : Type*} {T : DiGraph V} (hT : IsTournament T)
    {C : Finset (Fin 2 → V)} (hC : IsSpernerCode T 2 C) {x y : Fin 2 → V}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) : T.edge (x 0) (y 0) ↔ T.edge (y 1) (x 1) := by
  have hfin : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  constructor
  · intro h0
    obtain ⟨i, hi⟩ := hC y hy x hx hxy.symm
    rcases hfin i with rfl | rfl
    · exact (hT.1 _ _ h0 hi).elim
    · exact hi
  · intro h1
    obtain ⟨i, hi⟩ := hC x hx y hy hxy
    rcases hfin i with rfl | rfl
    · exact hi
    · exact (hT.1 _ _ h1 hi).elim

/-- The two coordinate images of a length-two code are equally large, and the
bijection given by the code reverses all arcs. -/
theorem lengthTwo_code_image_equivalence {V : Type*} {T : DiGraph V} (hT : IsTournament T)
    {C : Finset (Fin 2 → V)} (hC : IsSpernerCode T 2 C) :
    let A := C.image (fun x => x 0)
    let B := C.image (fun x => x 1)
    ∃ e : A ≃ B, A.card = C.card ∧ B.card = C.card ∧
      IsDiGraphIso (inducedSubdigraph T A) (revDiGraph (inducedSubdigraph T B)) e ∧
      ∀ x ∈ C, ∀ a : A, a.1 = x 0 → (e a).1 = x 1 := by
  intro A B
  have hinj := (length_two_code_injective hT hC).2
  let imageAt (i : Fin 2) := C.image (fun x => x i)
  let proj (i : Fin 2) (x : C) : imageAt i := ⟨x.1 i, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
  have hbij (i : Fin 2) : Function.Bijective (proj i) := by
    constructor
    · intro x y heq
      exact Subtype.ext (hinj i _ x.2 _ y.2 (congrArg Subtype.val heq))
    · rintro ⟨a, ha⟩
      obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp ha
      exact ⟨⟨x, hx⟩, Subtype.ext heq⟩
  let f (i : Fin 2) : C ≃ imageAt i := Equiv.ofBijective (proj i) (hbij i)
  let e : A ≃ B := (f 0).symm.trans (f 1)
  have hcard (i : Fin 2) : (imageAt i).card = C.card :=
    Finset.card_image_of_injOn (fun x hx y hy h => hinj i x hx y hy h)
  refine ⟨e, hcard 0, hcard 1, ?_, ?_⟩
  · intro a a'
    let x := (f 0).symm a
    let y := (f 0).symm a'
    have hx : x.1 0 = a.1 := congrArg Subtype.val ((f 0).apply_symm_apply a)
    have hy : y.1 0 = a'.1 := congrArg Subtype.val ((f 0).apply_symm_apply a')
    change T.edge a.1 a'.1 ↔ T.edge (y.1 1) (x.1 1)
    rw [← hx, ← hy]
    by_cases hxy : x.1 = y.1
    · rw [hxy]
      exact iff_of_false (T.irrefl _) (T.irrefl _)
    · exact lengthTwo_code_arc_reversing hT hC x.2 y.2 hxy
  · intro x hx a ha
    have heq : a = f 0 ⟨x, hx⟩ := Subtype.ext ha
    rw [heq]
    change ((f 1) ((f 0).symm (f 0 ⟨x, hx⟩))).1 = x 1
    rw [Equiv.symm_apply_apply]
    rfl

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
