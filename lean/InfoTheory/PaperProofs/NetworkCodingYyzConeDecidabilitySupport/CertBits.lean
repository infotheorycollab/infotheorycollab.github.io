import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertTest
import InfoTheory.Known.Certificates.NetworkCodingCapacityDecidability
import Lean.Util.CollectAxioms

section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
open Set Filter Topology InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed

variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {V K t M n B : ℕ}

open InfoTheory.Known.Certificates.NetworkCodingCapacityDecidability

/-- Run one bounded search on an input bit string. The last unary field
of the encoding is fixed to zero here because strict queries have no
precision parameter. At stage b, recover candidate descriptions by finite
enumeration and test all diagonals through b. The stages totalize the
verifier even on malformed strings. -/
def stage (input : List Bool) (b : ℕ) : Bool :=
  decide (∃ V K p q k : Fin (b+1), ∃ (a : Fin V.val → Fin V.val → Bool)
      (s : Fin K.val → Fin V.val) (d : Fin V.val → Fin K.val → Bool),
      encodeQuery ⟨a,s,d⟩ p.val q.val 0 = input ∧
        trial ⟨a,s,d⟩ p.val q.val k.val = true)

def PrefixCode {A : Type} (e : A → List Bool) :=
  ∀ {x y : A} {l r : List Bool}, e x ++ l = e y ++ r → x = y ∧ l = r

lemma rows {A : Type} {e : A → List Bool} (he : PrefixCode e) (n : ℕ) :
    PrefixCode (fun f : Fin n → A => (List.ofFn (fun i => e (f i))).flatten) := by
  induction n with
  | zero =>
    intro f g l r h
    exact ⟨Subsingleton.elim _ _,by simpa using h⟩
  | succ n ih =>
    intro f g l r h
    simp only [List.ofFn_succ,List.flatten_cons,List.append_assoc] at h
    obtain ⟨hz,h⟩ := he h
    obtain ⟨ht,hl⟩ := ih (x := fun i => f i.succ) (y := fun i => g i.succ) h
    refine ⟨?_,hl⟩
    funext i
    exact Fin.cases hz (fun j => congrFun ht j) i

lemma bitrow (n : ℕ) : PrefixCode (fun f : Fin n → Bool => List.ofFn f) := by
  induction n with
  | zero =>
    intro f g l r h
    exact ⟨Subsingleton.elim _ _,by simpa using h⟩
  | succ n ih =>
    intro f g l r h
    simp only [List.ofFn_succ,List.cons_append,List.cons.injEq] at h
    obtain ⟨hz,h⟩ := h
    obtain ⟨ht,hl⟩ := ih h
    refine ⟨?_,hl⟩
    funext i
    exact Fin.cases hz (fun j => congrFun ht j) i

lemma vertices (V : ℕ) : PrefixCode (fun x : Fin V => encNat x.val) := by
  intro x y l r h
  obtain ⟨he,e⟩ := encNat_append_inj h
  exact ⟨Fin.ext he,e⟩

lemma query_net {U D : MultiSourceDAG V K} {p q p' q' : ℕ}
    (h : encodeQuery U p q 0 = encodeQuery D p' q' 0) :
    U = D ∧ p = p' ∧ q = q' := by
  unfold encodeQuery at h
  simp only [List.append_assoc,List.append_cancel_left_eq] at h
  obtain ⟨ha,h⟩ := rows (bitrow V) V (x:=U.adj) (y:=D.adj) h
  obtain ⟨hs,h⟩ := rows (vertices V) K (x:=U.src) (y:=D.src) h
  obtain ⟨hd,h⟩ := rows (bitrow K) V (x:=U.dem) (y:=D.dem) h
  obtain ⟨hp,h⟩ := encNat_append_inj h
  obtain ⟨hq,_⟩ := encNat_append_inj h
  refine ⟨?_,hp,hq⟩
  cases U; cases D
  simp only at ha hs hd
  congr

theorem stage_iff (net : MultiSourceDAG V K) (p q : ℕ) :
    (∃ b, stage (encodeQuery net p q 0) b = true) ↔ ∃ k, trial net p q k = true := by
  simp only [stage,decide_eq_true_eq]
  constructor
  · rintro ⟨b,⟨v,hv⟩,⟨k,hk⟩,x,y,z,a,s,d,he,ht⟩
    obtain ⟨rfl,rfl⟩ := encodeQuery_inj_VK _ _ _ _ _ _ _ _ he
    obtain ⟨hne,hp,hq⟩ := query_net he
    exact ⟨z.val,by rw [← hne,← hp,← hq]; exact ht⟩
  rintro ⟨k,hk⟩
  exact ⟨V+K+p+q+k,⟨V,by omega⟩,⟨K,by omega⟩,⟨p,by omega⟩,⟨q,by omega⟩,⟨k,by omega⟩,
    net.adj,net.src,net.dem,rfl,hk⟩

open Lean in
run_cmd do
  for n in #[``stage, ``PrefixCode, ``rows, ``bitrow, ``vertices, ``query_net, ``stage_iff] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
end
