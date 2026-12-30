import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ObjectiveProjection
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability StrictLinearIipUndecidability.FM
namespace LP

def opposite (r : Row) : Row :=
  let z := coeff 0 r.2
  ((r.1.2,r.1.1),[(0,(z.2,z.1))])

def active (rs : List Row) (r : Row) : Bool :=
  decide ((coeff 0 r.2).1 < (coeff 0 r.2).2) && test 1 (opposite r :: rs)

def pick (rs : List Row) : Row :=
  rs.foldr (fun r a => if active rs r then r else a) ((0,0),[])

lemma prim_opposite : Primrec opposite := by
  have hc := prim_coeff.comp (Primrec.const 0) (Primrec.snd (α := SignedCode) (β := List IntegerTerm))
  exact ((Primrec.snd.comp Primrec.fst).pair (Primrec.fst.comp Primrec.fst)).pair
    (Primrec.list_cons.comp ((Primrec.const 0).pair
      ((Primrec.snd.comp hc).pair (Primrec.fst.comp hc))) (Primrec.const []))

lemma prim_active : Primrec₂ active := by
  change Primrec (fun x : List Row × Row => active x.1 x.2)
  have hc : Primrec (fun x : List Row × Row => coeff 0 x.2.2) :=
    prim_coeff.comp (Primrec.const 0) (Primrec.snd.comp Primrec.snd)
  exact Primrec.and.comp (Primrec.nat_lt.decide.comp (Primrec.fst.comp hc) (Primrec.snd.comp hc))
    (prim_test.comp (Primrec.const 1) (Primrec.list_cons.comp
      (prim_opposite.comp Primrec.snd) Primrec.fst))

lemma prim_pick : Primrec pick := by
  exact Primrec.list_foldr Primrec.id (Primrec.const ((0,0),[]))
    (Primrec.ite (Primrec.eq.comp (prim_active.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const true))
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

lemma pick_mem {rs : List Row} (h : ∃ r ∈ rs, active rs r = true) :
    pick rs ∈ rs ∧ active rs (pick rs) = true := by
  let f := fun r a : Row => if active rs r then r else a
  suffices ∀ l : List Row, (∃ r ∈ l, active rs r = true) →
      l.foldr f ((0,0),[]) ∈ l ∧ active rs (l.foldr f ((0,0),[])) = true from this _ h
  intro l
  induction l with
  | nil => simp
  | cons r l ih =>
    intro he
    rw [List.foldr_cons]
    by_cases hr : active rs r = true
    · simp [f,hr]
    obtain ⟨a,ha,h'⟩ := he
    have ha' := (List.mem_cons.mp ha).resolve_left (by rintro rfl; contradiction)
    obtain ⟨hm,ht⟩ := ih ⟨a,ha',h'⟩
    simp only [f,if_neg hr]
    exact ⟨List.mem_cons_of_mem r hm,ht⟩

lemma opposite_eval (x : ℕ → ℝ) (r : Row) : eval 1 x (opposite r) = -eval 1 x r := by
  simp [eval,opposite,slope,coeff,SignedCode.add,SignedCode.value]
  <;> ring

def val (r : Row) : ℝ := -(r.1.value:ℝ) / slope 0 r

lemma optimal {rs : List Row} {r : Row} (hr : r ∈ rs) (ha : active rs r = true) :
    IsGreatest {v | Attains 0 rs v} (val r) := by
  obtain ⟨hn,ht⟩ := Bool.and_eq_true _ _ |>.mp ha
  have hs : slope 0 r < 0 := by
    simpa [slope,SignedCode.value,sub_neg] using of_decide_eq_true hn
  obtain ⟨x,hx⟩ := (test_iff _ _).mp ht
  constructor
  · refine ⟨x,?_,fun s h => hx s (List.mem_cons_of_mem _ h)⟩
    have h1 := hx _ (List.mem_cons_self)
    rw [opposite_eval] at h1
    have h2 := hx _ (List.mem_cons_of_mem _ hr)
    rw [val,eq_div_iff hs.ne]
    simp [eval] at h1 h2
    linarith only [h1,h2]
  · rintro _ ⟨y,rfl,hy⟩
    rw [val,le_div_iff_of_neg hs]
    have h := hy r hr
    simp [eval] at h
    linarith only [h]

end LP

open Lean in
run_cmd do
  for n in #[``LP.prim_pick, ``LP.pick_mem, ``LP.optimal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
