import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupGadgetCode

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

namespace Gadget
namespace Concrete
variable {n : ℕ} [NeZero n] (T : Cosets n)

abbrev Cyclic (A : Finset (Fin n)) := ZMod (Fintype.card (T.View A))
def index (A : Finset (Fin n)) : T.View A ≃ Cyclic T A :=
  Fintype.equivOfCardEq (ZMod.card _).symm

def Alphabet : Label n → Type
  | .inl A => Cyclic T A.val
  | .inr (.v i) => T.X i
  | .inr (.e A) => T.Residual A.val.val univ
  | .inr (.w p) => Cyclic T p.val.1.val
  | .inr (.prime p) => T.Residual p.val.1.val univ
  | .inr (.helper p) => T.Residual {p.val.2} (insert p.val.2 p.val.1.val)

instance finite (l : Label n) : Fintype (Alphabet T l) := by
  cases l with
  | inl A => unfold Alphabet;infer_instance
  | inr j => cases j <;> unfold Alphabet <;> infer_instance

instance inhabited (l : Label n) : Nonempty (Alphabet T l) := by
  cases l with
  | inl A => unfold Alphabet;infer_instance
  | inr j => cases j <;> unfold Alphabet <;> infer_instance

abbrev Source := ∀ A : Part n, Cyclic T A.val

def g (x : Source T) := T.rep univ ((index T univ).symm (x (full n)))

lemma g_eq {x y : Source T} (e : x (full n) = y (full n)) : g T x = g T y := by
  rw [g,g,e]

lemma full_eq {x y : Source T} (h : T.view univ (g T x) = T.view univ (g T y)) :
    x (full n) = y (full n) := by
  rw [g,g,T.rep_view,T.rep_view] at h
  exact (index T _).symm.injective h

def output (x : Source T) : ∀ l, Alphabet T l
  | .inl A => x A
  | .inr (.v i) => T.val i (g T x)
  | .inr (.e A) => T.residual A.val.val univ (g T x)
  | .inr (.w p) => x p.val.1 + index T _ (T.view p.val.1.val (g T x))
  | .inr (.prime p) => T.residual p.val.1.val univ (g T x)
  | .inr (.helper p) => T.residual {p.val.2} (insert p.val.2 p.val.1.val) (g T x)

variable {T} {x y : Source T}

lemma vs_eq {A : Finset (Fin n)} (h : ∀ l ∈ vs A, output T x l = output T y l) :
    T.view A (g T x) = T.view A (g T y) :=
  T.view_eq.mpr fun i hi => h (sig (.v i)) (mem_image_of_mem _ hi)

lemma subset_eq {A B : Finset (Fin n)} {z k : T.G} (h : A ⊆ B)
    (e : T.view B z = T.view B k) : T.view A z = T.view A k :=
  T.view_eq.mpr fun i hi => T.view_eq.mp e i (h hi)

lemma local_rule (j : Sig n) (h : ∀ l ∈ inputs j, output T x l = output T y l) :
    output T x (sig j) = output T y (sig j) := by
  cases j with
  | w p =>
    have e : x p.val.1 = y p.val.1 := h _ (mem_insert_self ..)
    have ev := vs_eq (T:=T) (x:=x) (y:=y) (A:=p.val.1.val)
      (fun l hl => h l (mem_insert_of_mem hl))
    change x p.val.1 + index T _ (T.view p.val.1.val (g T x)) =
      y p.val.1 + index T _ (T.view p.val.1.val (g T y))
    rw [e,ev]
  | helper p =>
    have hv := vs_eq (T:=T) (x:=x) (y:=y) (A:=insert p.val.2 p.val.1.val) h
    exact (T.residual_eq _ _ (subset_eq (singleton_subset_iff.mpr (mem_insert_self ..)) hv)).mpr hv
  | _ =>
    have e := g_eq T (x:=x) (y:=y) (h (src (full n)) (mem_singleton_self _))
    simp only [sig,output,e]
    rfl

lemma decode (p : Sink n) (h : ∀ l ∈ side p, output T x l = output T y l) :
    x (target p) = y (target p) := by
  cases p with
  | all => exact full_eq T (vs_eq h)
  | one A =>
    have hv := vs_eq (T:=T) (x:=x) (y:=y) (A:=A.val.val)
      (fun l hl => h l (mem_insert_of_mem hl))
    exact full_eq T ((T.residual_eq _ univ hv).mp (h _ (mem_insert_self ..)))
  | upper p =>
    have hs : x p.val.1 = y p.val.1 := h (src p.val.1) (by simp [side])
    have hw := h (sig (.w p)) (by simp [side])
    change x p.val.1 + index T _ (T.view p.val.1.val (g T x)) =
      y p.val.1 + index T _ (T.view p.val.1.val (g T y)) at hw
    rw [hs] at hw
    have hv := (index T p.val.1.val).injective (add_left_cancel hw)
    exact full_eq T ((T.residual_eq _ univ hv).mp (h (sig (.prime p)) (by simp [side])))
  | lower p =>
    have he : T.view {p.val.2} (g T x) = T.view {p.val.2} (g T y) := by
      refine T.view_eq.mpr fun i hi => ?_
      rw [mem_singleton.mp hi]
      exact h (sig (.v p.val.2)) (by simp [side])
    have hu := (T.residual_eq _ (insert p.val.2 p.val.1.val) he).mp
      (h (sig (.helper p)) (by simp [side]))
    have hs := subset_eq (subset_insert p.val.2 p.val.1.val) hu
    have hw := h (sig (.w p)) (by simp [side])
    change x p.val.1 + index T _ (T.view p.val.1.val (g T x)) =
      y p.val.1 + index T _ (T.view p.val.1.val (g T y)) at hw
    rw [hs] at hw
    change x p.val.1 = y p.val.1
    exact add_right_cancel hw

def scheme (T : Cosets n) : Scheme n where
  X := Alphabet T
  output := output T
  exactSrc _ _ := rfl
  localRule j _ _ := local_rule j
  decode p _ _ := decode p

lemma scheme_weight (T : Cosets n) (l : Label n) :
    bits ((scheme T).X l) = weight T.rank l := by
  have ht (A : Finset (Fin n)) : bits (Cyclic T A) = T.rank A := by
    unfold bits Cyclic Cosets.rank
    rw [ZMod.card]
    rfl
  change bits (Alphabet T l) = _
  cases l with
  | inl A => exact ht _
  | inr j =>
    cases j with
    | v i => exact (T.singleton i).symm
    | w p => exact ht _
    | e A => exact T.residual_bits _ _ (subset_univ _)
    | prime p => exact T.residual_bits _ _ (subset_univ _)
    | helper p => exact T.residual_bits _ _ (singleton_subset_iff.mpr (mem_insert_self ..))

end Concrete
end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Concrete.scheme, ``Gadget.Concrete.scheme_weight] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
