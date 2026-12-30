import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertRecInterprets
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertRec
open Cert InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open scoped Classical
variable {α β : Type} [Primcodable α] [Primcodable β]

def row (d : Data) (i : Rows d) : Messages d :=
  fun k => ⟨msg d i k,Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem interpretable {d : Data} (h : distinct d) :
    ∃ (e : Rows d ≃ Messages d) (F : Encoder d), Interprets d e F := by
  have hi : Function.Injective (row d) := by
    intro j i he
    exact Fin.ext (h i i.isLt j j.isLt fun k hk => congrArg Fin.val (congrFun he ⟨k,hk⟩))
  have hc : Fintype.card (Rows d) = Fintype.card (Messages d) := by
    rw [show Fintype.card (Rows d) = count d from Fintype.card_fin _]
    simp [Messages,Msg,count]
  let e := Equiv.ofBijective (row d) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,hc⟩)
  let F : Encoder d := fun m u v =>
    ⟨out d (e.symm m) u v, Nat.mod_lt _ (by positivity)⟩
  refine ⟨e,F,fun _ _ => rfl,fun i u v => ?_⟩
  simp [F]

omit [Primcodable α] in
lemma get_ofFn {n : ℕ} (f : Fin n → α) (i : Fin n) (a : α) :
    (List.ofFn f).getD i.val a = f i := by
  simp [List.getD_eq_getElem?_getD,i.isLt]

def Good (g : Graph) (p q : ℕ) (w : Table) :=
  distinct (g,w) ∧ (sparse (g,w) ∧ localRule (g,w)) ∧ passes (g,w) p q

theorem good_of_table (g : Graph) (p q t M : ℕ)
    (F : Edge (vertices g) (sources g) (t+1) (M+1)) (hf : valid (net g) F)
    (hs : ∀ v k, (net g).dem v k = true →
      strict (fun x => x k) (view (net g) F v) (p*(t+1)) q = true) :
    ∃ w, Good g p q w := by
  let e : Fin ((M+1)^sources g) ≃ Msg (sources g) (M+1) :=
    Fintype.equivOfCardEq (by simp [Msg])
  let a := List.ofFn (fun i => List.ofFn (fun k => (e i k).val))
  let b := List.ofFn (fun i => List.ofFn (fun u => List.ofFn (fun v => (F (e i) u v).val)))
  let w : Table := (t,M,a,b)
  have h : Interprets (g,w) e F := by
    constructor
    · intro i k
      change Fin ((M+1)^sources g) at i
      change Fin (sources g) at k
      change (a.getD i.val []).getD k.val 0 % (M+1) = (e i k).val
      unfold a
      rw [get_ofFn,get_ofFn,Nat.mod_eq_of_lt (e i k).isLt]
    intro i u v
    change Fin ((M+1)^sources g) at i
    change Fin (vertices g) at u v
    change ((b.getD i.val []).getD u.val []).getD v.val 0 % 2^(t+1) = (F (e i) u v).val
    unfold b
    rw [get_ofFn,get_ofFn,get_ofFn,Nat.mod_eq_of_lt (F (e i) u v).isLt]
  exact ⟨w,h.distinct,h.valid_iff.mpr hf,(h.pass_iff p q).mpr hs⟩

theorem good_iff (g : Graph) (p q : ℕ) :
    (∃ w, Good g p q w) ↔ ∃ b, trial (net g) p q b = true := by
  simp only [trial,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨t,M,a,b⟩,hn,hv,hp⟩
    obtain ⟨e,F,h⟩ := interpretable hn
    refine ⟨M+t,⟨t,by omega⟩,?_⟩
    dsimp only
    rw [show M + t - t = M by omega]
    exact ⟨F,h.valid_iff.mp hv,(h.pass_iff p q).mp hp⟩
  rintro ⟨b,i,F,hv,hp⟩
  exact good_of_table g p q i.val (b-i.val) F hv hp

open Lean in
run_cmd do
  for n in #[``row, ``interpretable, ``get_ofFn, ``Good, ``good_of_table, ``good_iff] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertRec
end
