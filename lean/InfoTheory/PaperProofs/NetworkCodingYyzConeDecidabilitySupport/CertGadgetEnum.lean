import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertIso
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
open Cert InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertRec CertIso
open scoped Classical
variable {X Y A B : Type}

/-- A list need not be duplicate-free until the graph is numbered. -/
structure Enum (f : X → A) (xs : List A) : Prop where
  inj : Function.Injective f
  mem : ∀ a, a ∈ xs ↔ ∃ x, f x = a

namespace Enum
variable {f : X → A} {xs : List A} {g : Y → B} {ys : List B}

lemma at_mem (h : Enum f xs) (x : X) : f x ∈ xs := (h.mem _).mpr ⟨x,rfl⟩

lemma range (n : ℕ) : Enum (@Fin.val n) (List.range n) :=
  ⟨Fin.val_injective,fun a => by
    rw [List.mem_range]
    exact ⟨fun ha => ⟨⟨a,ha⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.isLt⟩⟩

def plus (xs : List A) (ys : List B) := xs.map Sum.inl ++ ys.map Sum.inr

lemma sum (h : Enum f xs) (k : Enum g ys) :
    Enum (Sum.map f g) (plus xs ys) := by
  constructor
  · rintro (x|x) (y|y) e <;> simp at e ⊢
    · exact h.inj e
    exact k.inj e
  rintro (a|b) <;> simp [plus,h.mem,k.mem,Sum.exists]

lemma of_equiv (h : Enum f xs) (e : Y ≃ X) : Enum (fun y => f (e y)) xs := by
  refine ⟨h.inj.comp e.injective,fun a => ?_⟩
  rw [h.mem]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨e.symm x,by rw [e.apply_symm_apply]⟩
  rintro ⟨y,rfl⟩
  exact ⟨e y,rfl⟩

lemma option (h : Enum f xs) : Enum (Option.map f) (none :: xs.map some) := by
  constructor
  · rintro (_|x) (_|y) he <;> simp at he ⊢
    exact h.inj he
  rintro (_|a) <;> simp [h.mem,Option.exists]

def cross (xs : List A) (ys : A → List B) := xs.flatMap fun a => (ys a).map (a,·)

lemma sigma {Z : X → Type} {m : ∀ x, Z x → B} {t : A → List B}
    (h : Enum f xs) (k : ∀ x, Enum (m x) (t (f x))) :
    Enum (fun x : Sigma Z => (f x.1,m x.1 x.2)) (cross xs t) := by
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩ e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    obtain rfl := h.inj e₁
    obtain rfl := (k x).inj e₂
    rfl
  rintro ⟨a,b⟩
  simp only [cross,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨c,hc,d,hd,rfl,rfl⟩
    obtain ⟨x,rfl⟩ := (h.mem _).mp hc
    obtain ⟨i,rfl⟩ := ((k x).mem _).mp hd
    exact ⟨⟨x,i⟩,rfl,rfl⟩
  rintro ⟨⟨x,i⟩,rfl,rfl⟩
  exact ⟨_,h.at_mem x,_,(k x).at_mem i,rfl,rfl⟩

lemma prod (h : Enum f xs) (k : Enum g ys) :
    Enum (Prod.map f g) (cross xs (fun _ => ys)) := by
  let e : X × Y ≃ Σ _ : X, Y := ⟨fun p => ⟨p.1,p.2⟩,fun p => (p.1,p.2),fun _ => rfl,fun _ => rfl⟩
  exact (h.sigma (Z := fun _ => Y) (m := fun _ => g) (t := fun _ => ys) (fun _ => k)).of_equiv e

lemma cut (h : Enum f xs) {p : X → Prop} (q : A → Prop) [DecidablePred q]
    (hq : ∀ x, q (f x) ↔ p x) :
    Enum (fun x : Subtype p => f x.val) (xs.filter (fun a => decide (q a))) := by
  refine ⟨h.inj.comp Subtype.val_injective,fun a => ?_⟩
  rw [List.mem_filter,h.mem,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x,rfl⟩,hx⟩
    exact ⟨⟨x,(hq x).mp hx⟩,rfl⟩
  rintro ⟨x,rfl⟩
  exact ⟨⟨x.val,rfl⟩,(hq _).mpr x.property⟩

variable [DecidableEq A]

def number (h : Enum f xs) (hn : xs.Nodup) : X ≃ Fin xs.length where
  toFun x := ⟨xs.idxOf (f x),List.idxOf_lt_length_of_mem (h.at_mem x)⟩
  invFun i := ((h.mem _).mp (xs.get_mem i)).choose
  left_inv x := h.inj (((h.mem _).mp (xs.get_mem _)).choose_spec.trans (List.idxOf_get _))
  right_inv i := by
    apply List.nodup_iff_injective_get.mp hn
    rw [List.idxOf_get]
    exact ((h.mem _).mp (xs.get_mem i)).choose_spec

lemma dedup (h : Enum f xs) : Enum f xs.dedup :=
  ⟨h.inj,fun _ => List.mem_dedup.trans (h.mem _)⟩
end Enum

open Lean in
run_cmd do
  for n in #[``Enum, ``Enum.at_mem, ``Enum.range, ``Enum.plus, ``Enum.sum, ``Enum.of_equiv, ``Enum.option, ``Enum.cross, ``Enum.sigma, ``Enum.prod, ``Enum.cut, ``Enum.number, ``Enum.dedup] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end
