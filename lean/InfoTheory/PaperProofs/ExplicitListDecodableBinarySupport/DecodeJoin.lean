import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeSlice
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassShell

/-! Composition of successive list decoders, retaining the true branch
and charging the product of the worst-case candidate counts. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
open InfoTheory.PaperProofs.CssStabilizerGvBarriers Nested Finset
open scoped Classical

variable {a b w m N L H : ℕ} {p : ℝ} {C U A : Type}

abbrev Inner (a m : ℕ) := BitVector a →ₗ[ZMod 2] BitVector m
abbrev Received (m N : ℕ) := Fin N → Pass.Bits m

def Close (G : Inner a m) (p : ℝ) (X : Fin N → BitVector a) (y : Received m N) : Prop :=
  ((∑ i, hammingDistVec (y i) (showBits (G (X i)))):ℝ) ≤ p*m*N

structure Tree (G : Inner a m) (p : ℝ) (b N L : ℕ) (C : Type) where
  encode : C → Fin N → BitVector a
  inj : Function.Injective encode
  support : ∀ u i, encode u i ∈ initial a b
  decode : Received m N → Finset C
  bound : ∀ y, (decode y).card ≤ L
  true_mem : ∀ u y, Close G p (encode u) y → u ∈ decode y

def empty (G : Inner a m) (p : ℝ) (N : ℕ) : Tree G p 0 N 1 Unit where
  encode _ _ := 0
  inj := fun _ _ _ => Subsingleton.elim _ _
  support _ _ := Submodule.zero_mem _
  decode _ := {()}
  bound _ := by simp
  true_mem _ _ _ := by simp

variable {G : Inner a m} (T : Tree G p b N L U) (E : A ≃ BitVector w) (X : C → Fin N → A)

def combine (z : C × U) (i : Fin N) := pack E b (X z.1 i) (T.encode z.2 i)

lemma combine_injective (ha : b+w ≤ a) (hX : Function.Injective X) :
    Function.Injective (combine T E X) := by
  rintro ⟨x,u⟩ ⟨x',u'⟩ h
  have he : x = x' := by
    apply hX
    funext i
    have hh := congrArg (fun v => E.symm (get b w v)) (congrFun h i)
    exact (unpack E ha _ (T.support u i)).symm.trans
      (hh.trans (unpack E ha _ (T.support u' i)))
  subst x'
  have hu : u = u' := T.inj (funext fun i => add_left_cancel (congrFun h i))
  rw [hu]

def residual (G : Inner a m) (b : ℕ) (x : C) (y : Received m N) (i : Fin N) :=
  showBits (readBits (y i) - G (put a b (E (X x i))))

lemma subtract_row (z : C × U) (y : Received m N) (h : Close G p (combine T E X z) y) :
    Close G p (T.encode z.2) (residual E X G b z.1 y) := by
  unfold Close at *
  have he (i : Fin N) := translate (G (combine T E X z i)) (G (T.encode z.2 i)) (y i)
  have he' (i : Fin N) : G (combine T E X z i) - G (T.encode z.2 i) =
      G (put a b (E (X z.1 i))) := by simp [combine,pack,map_add]
  simp_rw [he'] at he
  unfold residual
  simp_rw [he]
  exact h

def attach (S : Finset C) (B : C → Finset U) : Finset (C × U) :=
  S.biUnion fun x => (B x).image (Prod.mk x)

lemma attach_bound (S : Finset C) (B : C → Finset U) (hs : S.card ≤ H)
    (hb : ∀ x, (B x).card ≤ L) : (attach S B).card ≤ H*L := by
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum (g:=fun _ => L) fun x _ => card_image_le.trans (hb x)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hs

def join (ha : b+w ≤ a) (hX : Function.Injective X)
    (row : Received m N → Finset C) (hb : ∀ y, (row y).card ≤ H)
    (hc : ∀ z y, Close G p (combine T E X z) y → z.1 ∈ row y) :
    Tree G p (b+w) N (H*L) (C × U) where
  encode := combine T E X
  inj := combine_injective T E X ha hX
  support z i := sum_mem _ (T.support z.2 i)
  decode y := attach (row y) fun x => T.decode (residual E X G b x y)
  bound y := attach_bound _ _ (hb y) fun _ => T.bound _
  true_mem z y hz := mem_biUnion.mpr ⟨z.1,hc z y hz,mem_image.mpr
    ⟨z.2,T.true_mem _ _ (subtract_row T E X z y hz),rfl⟩⟩

open Lean in
run_cmd do
  for n in #[``Inner, ``Received, ``Close, ``Tree, ``empty,
      ``combine, ``combine_injective, ``residual, ``subtract_row, ``attach,
      ``attach_bound, ``join] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
end
