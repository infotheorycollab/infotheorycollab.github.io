import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeJoin
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.MeshCodes

/-! Project genuine inner lists in a row, and union outer results. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
open InfoTheory.PaperProofs.CssStabilizerGvBarriers Nested Mesh Finset
open scoped Classical

variable {a b w m N L H : ℕ} {p : ℝ} {C U A I : Type} [DecidableEq A]
    {G : Inner a m}

def lists (G : Inner a m) (b : ℕ) (E : A ≃ BitVector w)
    (t : ℝ) (y : Received m N) (i : Fin N) : Finset A :=
  (localSet G (initial a (b+w)) t (y i)).image fun v => E.symm (get b w v)

variable (T : Tree G p b N L U) (E : A ≃ BitVector w) (X : C → Fin N → A)

def dist (G : Inner a m) (x : Fin N → BitVector a) (y : Received m N) (i : Fin N) : ℝ :=
  (hammingDistVec (y i) (showBits (G (x i))):ℝ)/m

lemma sum_dist {x : Fin N → BitVector a} {y : Received m N} (hm : 0 < m) (h : Close G p x y) :
    ∑ i, dist G x y i ≤ p*N := by
  unfold dist
  rw [← sum_div,div_le_iff₀ (Nat.cast_pos.mpr hm)]
  unfold Close at h
  push_cast at h
  exact h.trans_eq (by ring)

lemma lists_mem (ha : b+w ≤ a) (hm : 0 < m) (z : C × U) (y : Received m N) (i : Fin N)
    {t : ℝ} (h : dist G (combine T E X z) y i ≤ t) :
    X z.1 i ∈ lists G b E t y i := by
  refine mem_image.mpr ⟨combine T E X z i,?_,unpack E ha _ (T.support _ _)⟩
  simp only [localSet,mem_filter,Set.mem_toFinset,SetLike.mem_coe,Known.mem_hammingBall]
  exact ⟨sum_mem _ (T.support _ _),Nat.le_floor ((div_le_iff₀ (Nat.cast_pos.mpr hm)).mp h)⟩

structure Recovery (X : C → Fin N → A) (ℓ g : I → ℕ) (H : ℕ) where
  run : I → (Fin N → Finset A) → Finset C
  bound : ∀ j (S : Fin N → Finset A), (∀ i, (S i).card ≤ ℓ j) → (run j S).card ≤ H
  complete : ∀ j (S : Fin N → Finset A), (∀ i, (S i).card ≤ ℓ j) → ∀ x, g j ≤ Pass.agree (X x) S → x ∈ run j S

def exhaustive [Fintype C] (ℓ g : I → ℕ)
    (h : ∀ j, Pass.admissible X (ℓ j) (g j) H) : Recovery X ℓ g H where
  run j S := univ.filter fun x => g j ≤ Pass.agree (X x) S
  bound j S hS := h j S hS
  complete _ _ _ x hx := mem_filter.mpr ⟨mem_univ _,hx⟩

variable [Fintype I] {ℓ g : I → ℕ} (R : Recovery X ℓ g H)
    (t : I → ℝ)

def union (G : Inner a m) (b : ℕ) (y : Received m N) :=
  univ.biUnion fun j => R.run j (lists G b E (t j) y)

lemma union_bound (hl : ∀ j (y : Received m N) i, (lists G b E (t j) y i).card ≤ ℓ j)
    (y : Received m N) :
    (union E X R t G b y).card ≤ Fintype.card I*H := by
  rw [← card_univ]
  exact card_biUnion_le_card_mul _ _ H (fun j _ => R.bound _ _ (hl j y))

open Lean in
run_cmd do
  for n in #[``lists, ``dist, ``sum_dist, ``lists_mem, ``Recovery,
      ``exhaustive, ``union, ``union_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
end
