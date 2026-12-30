import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetLevels
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
open Cert InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertRec CertIso
open scoped Classical
variable {X Y A B : Type}

variable [DecidableEq A] [DecidableEq B]

def relation (xs : List A) (ys : List B) (r : A → B → Prop) : List (ℕ × ℕ) :=
  xs.flatMap fun x => ((ys.filter (fun y => decide (r x y))).map
    fun y => (xs.idxOf x,ys.idxOf y))

lemma relation_iff {xs : List A} {ys : List B} {a : A} {b : B} (ha : a ∈ xs)
    (hb : b ∈ ys) (r : A → B → Prop) :
    (xs.idxOf a,ys.idxOf b) ∈ relation xs ys r ↔ r a b := by
  simp only [relation,List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨x,hx,y,⟨hy,hr⟩,e,f⟩
    obtain rfl := (List.idxOf_inj hx).mp e
    obtain rfl := (List.idxOf_inj hy).mp f
    exact hr
  exact fun h => ⟨a,ha,b,⟨hb,h⟩,rfl,rfl⟩

def render (xs : List A) (ys : List B) (home : B → A) (r : A → A → Prop)
    (req : A → B → Prop) : Graph :=
  (xs.length - 1,ys.map (fun y => xs.idxOf (home y)),relation xs xs r,relation xs ys req)

variable {xs : List A} {ys : List B} {f : X → A} {g : Y → B} {home : B → A}
    {r : A → A → Prop} {req : A → B → Prop}

def number {n : ℕ} (h : Enum f xs) (hn : xs.Nodup) (he : xs.length = n) : X ≃ Fin n :=
  (h.number hn).trans (finCongr he)

lemma val_number {n : ℕ} (h : Enum f xs) (hn : xs.Nodup) (he : xs.length = n) (x : X) :
    (number h hn he x).val = xs.idxOf (f x) := rfl

lemma num_home (hx : Enum f xs) (hy : Enum g ys) (x : X) (y : Y)
    (hs : home (g y) = f x) : source (render xs ys home r req) (ys.idxOf (g y)) = xs.idxOf (f x) := by
  have h := List.idxOf_lt_length_of_mem (hy.at_mem y)
  have hv : vertices (render xs ys home r req) = xs.length :=
    Nat.sub_add_cancel ((Nat.zero_le _).trans_lt (List.idxOf_lt_length_of_mem (hx.at_mem x)))
  rw [source,hv]
  change (ys.map (fun y => xs.idxOf (home y))).getD (ys.idxOf (g y)) 0 % xs.length = _
  have e : ys[ys.idxOf (g y)] = g y := List.idxOf_get h
  simp [List.getD_eq_getElem?_getD,h,e,hs,Nat.mod_eq_of_lt (List.idxOf_lt_length_of_mem (hx.at_mem x))]

/-- Compile annotated lists to a numerical DAG, independently of the choice
of vertex and message numberings in the abstract construction. -/
def compile {V K : ℕ} (D : MultiSourceDAG V K) (u : X ≃ Fin V) (v : Y ≃ Fin K)
    (hx : Enum f xs) (hy : Enum g ys) (hn : xs.Nodup) (hm : ys.Nodup)
    (hp : 0 < xs.length)
    (hr : ∀ x z, (u x).val < (u z).val ∧ D.adj (u x) (u z) = true ↔ r (f x) (f z))
    (ho : ∀ x z, r (f x) (f z) → xs.idxOf (f x) < xs.idxOf (f z))
    (hs : ∀ y, home (g y) = f (u.symm (D.src (v y))))
    (hd : ∀ x y, D.dem (u x) (v y) = true ↔ req (f x) (g y)) :
    Iso D (net (render xs ys home r req)) := by
  let G := render xs ys home r req
  have hv : xs.length = vertices G := (Nat.sub_add_cancel hp).symm
  have hk : ys.length = sources G := by simp [sources,G,render]
  let a := number hx hn hv
  let b := number hy hm hk
  refine ⟨u.symm.trans a,v.symm.trans b,?_,?_,?_⟩
  · intro i j
    obtain ⟨x,rfl⟩ := u.surjective i
    obtain ⟨z,rfl⟩ := u.surjective j
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,hr]
    change r (f x) (f z) ↔ xs.idxOf (f x) < xs.idxOf (f z) ∧
      decide (edge G (xs.idxOf (f x)) (xs.idxOf (f z))) = true
    rw [decide_eq_true_eq]
    have e := relation_iff (hx.at_mem x) (hx.at_mem z) r
    exact ⟨fun h => ⟨ho x z h,e.mpr h⟩,fun h => e.mp h.2⟩
  · intro i
    obtain ⟨y,rfl⟩ := v.surjective i
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact Fin.ext (num_home (r:=r) (req:=req) hx hy _ _ (hs y))
  intro i j
  obtain ⟨x,rfl⟩ := u.surjective i
  obtain ⟨y,rfl⟩ := v.surjective j
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply,hd]
  change req (f x) (g y) ↔ decide (demand G (xs.idxOf (f x)) (ys.idxOf (g y))) = true
  rw [decide_eq_true_eq]
  exact (relation_iff (hx.at_mem x) (hy.at_mem y) req).symm

open Lean in
run_cmd do
  for n in #[``relation, ``relation_iff, ``render, ``number, ``val_number, ``num_home, ``compile] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end
