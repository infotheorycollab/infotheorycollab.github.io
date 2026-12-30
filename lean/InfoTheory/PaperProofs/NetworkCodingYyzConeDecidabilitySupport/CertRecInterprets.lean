import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertRecCheck
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertRec
open Cert InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open scoped Classical
variable {α β : Type} [Primcodable α] [Primcodable β]

abbrev Rows (d : Data) := Fin (count d)
abbrev Messages (d : Data) := Msg (sources d.1) (alphabet d)
abbrev Encoder (d : Data) := Edge (vertices d.1) (sources d.1) (block d) (alphabet d)

/-- The row indexing is an arbitrary permutation of the message alphabet. -/
def Interprets (d : Data) (e : Rows d ≃ Messages d) (F : Encoder d) :=
  (∀ i : Rows d, ∀ k : Fin (sources d.1), msg d i.val k.val = (e i k).val) ∧
  ∀ i : Rows d, ∀ u v : Fin (vertices d.1), out d i.val u.val v.val = (F (e i) u v).val

variable {d : Data} {e : Rows d ≃ Messages d} {F : Encoder d}

lemma Interprets.same_iff (h : Interprets d e F) (i j : Rows d) (k : Fin (sources d.1)) :
    same d i.val j.val k.val ↔ e j k = e i k := by
  rw [same,h.1 i k,h.1 j k,Fin.val_inj]

lemma Interprets.distinct (h : Interprets d e F) : distinct d := by
  intro i hi j hj hm
  have he : (⟨j,hj⟩ : Rows d) = ⟨i,hi⟩ :=
    e.injective (funext fun k => (h.same_iff _ _ k).mp (hm _ k.isLt))
  exact congrArg Fin.val he

lemma Interprets.at_iff (h : Interprets d e F) (i j : Rows d) (v : Fin (vertices d.1)) :
    atVertex d i.val j.val v.val ↔
      (∀ w, F (e j) w v = F (e i) w v) ∧
      ∀ k, (net d.1).src k = v → e j k = e i k := by
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro w
      apply Fin.ext
      rw [← h.2,← h.2]
      exact a w w.isLt
    exact fun k hk => (h.same_iff _ _ k).mp (b k k.isLt (congrArg Fin.val hk))
  rintro ⟨a,b⟩
  constructor
  · intro w hw
    simpa only [← h.2] using congrArg Fin.val (a ⟨w,hw⟩)
  exact fun k hk hs => (h.same_iff i j ⟨k,hk⟩).mpr (b _ (Fin.ext hs))

lemma Interprets.view_iff (h : Interprets d e F) (i j : Rows d) (v : Fin (vertices d.1)) :
    atVertex d i.val j.val v.val ↔ view (net d.1) F v (e j) = view (net d.1) F v (e i) := by
  rw [h.at_iff,view,view,Prod.mk.injEq]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨funext a,?_⟩
    funext k
    by_cases hk : (net d.1).src k = v
    · simp [restrictMsg,hk,b k hk]
    simp [restrictMsg,hk]
  rintro ⟨a,b⟩
  exact ⟨congrFun a,fun k hk => by simpa [restrictMsg,hk] using congrFun b k⟩

lemma Interprets.valid_iff (h : Interprets d e F) :
    sparse d ∧ localRule d ↔ valid (net d.1) F := by
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro m u v hn
      obtain ⟨i,rfl⟩ := e.surjective m
      rw [← h.2]
      exact a i i.isLt u u.isLt v v.isLt (fun t => hn ⟨t.1,decide_eq_true t.2⟩)
    intro m m' u hin hsrc v
    obtain ⟨j,rfl⟩ := e.surjective m
    obtain ⟨i,rfl⟩ := e.surjective m'
    apply Fin.ext
    rw [← h.2,← h.2]
    exact b i i.isLt j j.isLt u u.isLt ((h.at_iff i j u).mpr ⟨hin,hsrc⟩) v v.isLt
  rintro ⟨a,b⟩
  constructor
  · intro i hi u hu v hv hn
    rw [h.2 ⟨i,hi⟩ ⟨u,hu⟩ ⟨v,hv⟩]
    exact a _ _ _ (fun t => hn ⟨t.1,of_decide_eq_true t.2⟩)
  intro i hi j hj u hu hav v hv
  obtain ⟨a',b'⟩ := (h.at_iff ⟨i,hi⟩ ⟨j,hj⟩ ⟨u,hu⟩).mp hav
  simpa only [← h.2] using congrArg Fin.val (b _ _ _ a' b' ⟨v,hv⟩)

lemma Interprets.pass_iff (h : Interprets d e F) (p q : ℕ) :
    passes d p q ↔ ∀ v k, (net d.1).dem v k = true →
      strict (fun x => x k) (view (net d.1) F v) (p*block d) q = true := by
  have hc (v : Fin (vertices d.1)) (k : Fin (sources d.1)) :=
    better_iff e (fun x => x k) (view (net d.1) F v) (p*block d) q
      (R := fun i j => same d i j k) (S := fun i j => atVertex d i j v)
      (fun i j => h.same_iff i j k) (fun i j => h.view_iff i j v)
  constructor
  · exact fun a v k hd => (hc v k).mp (a v v.isLt k k.isLt (of_decide_eq_true hd))
  exact fun a v hv k hk hd => (hc ⟨v,hv⟩ ⟨k,hk⟩).mpr (a _ _ (decide_eq_true hd))

open Lean in
run_cmd do
  for n in #[``Rows, ``Messages, ``Encoder, ``Interprets, ``Interprets.same_iff, ``Interprets.distinct, ``Interprets.at_iff, ``Interprets.view_iff, ``Interprets.valid_iff, ``Interprets.pass_iff] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertRec
end
