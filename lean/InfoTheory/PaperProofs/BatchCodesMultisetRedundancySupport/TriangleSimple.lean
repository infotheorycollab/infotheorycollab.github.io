import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.Triangle
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Finset.Sort

namespace InfoTheory.PaperProofs.BatchCodesMultisetRedundancy.Triangle
variable {D X B : Type*} (f : D → X → B)

def data (u : X × Option D) : Set X :=
  match u.2 with
  | none => {u.1}
  | some d => reads f d u.1

def label (u : X × Option D) := u.2.map fun d => (d, f d u.1)

def Pair (u v : X × Option D) : Prop :=
  Disjoint (data f u) (data f v) ∧ (label f u = label f v → label f u = none)

def Simple (m : Multiset X) : Prop :=
  ∃ l : List (X × Option D), ((l.map Prod.fst : List X) : Multiset X) = m ∧ l.Pairwise (Pair f)

variable {f} [Fintype D] (h : Plane f) (card : Fintype.card D = 5) {P Q R S : X}

include h card

private theorem available (L : List (X × X)) (ne : ∀ u ∈ L, u.1 ≠ u.2) :
    ∃ s : Finset D, 5 ≤ s.card + L.length ∧ ∀ d ∈ s, ∀ u ∈ L, f d u.1 ≠ f d u.2 := by
  classical
  induction L with
  | nil => exact ⟨Finset.univ,by simp [card],by simp⟩
  | cons u l ih =>
    obtain ⟨s,hs,hg⟩ := ih (by grind)
    by_cases e : ∃ i, f i u.1 = f i u.2
    · obtain ⟨i,hi⟩ := e
      refine ⟨s.erase i,?_,?_⟩
      · have := Finset.card_le_card (Finset.erase_subset i s)
        by_cases g : i ∈ s
        · rw [Finset.card_erase_of_mem g,List.length_cons]; omega
        · rw [Finset.erase_eq_of_notMem g,List.length_cons]; omega
      intro d hd v hv
      obtain ⟨di,ds⟩ := Finset.mem_erase.mp hd
      rcases List.mem_cons.mp hv with rfl|mem
      · exact fun g => ne v (by simp) (unique f h di g hi)
      exact hg d ds v mem
    · exact ⟨s,by simp; omega,by grind⟩

theorem singles (P : X) (n : ℕ) (l : List X) (hn : n + l.length = 6) (hp : 0 < n)
    (nd : (P::l).Nodup) : Simple f (Multiset.replicate n P + (l : Multiset X)) := by
  classical
  obtain ⟨np,nl⟩ := List.nodup_cons.mp nd
  obtain ⟨s,hs,hg⟩ := available h card (l.map (P,·)) (by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    change P ≠ x; grind)
  rw [List.length_map] at hs
  obtain ⟨t,ts,ht⟩ := Finset.le_card_iff_exists_subset_card.mp (show n-1 ≤ s.card by omega)
  refine ⟨(P,none) :: (t.toList.map (fun d => (P,some d)) ++ l.map (fun x => (x,none))),?_,?_⟩
  · have hm : t.toList.map (fun _ => P) = List.replicate (n-1) P := by
      rw [List.map_const',Finset.length_toList,ht]
    have hn' : List.replicate n P = P :: List.replicate (n-1) P := by
      cases n <;> simp [List.replicate_succ]; omega
    rw [← Multiset.coe_replicate,Multiset.coe_add,hn']
    simp [List.map_map,Function.comp_def,hm]
  simp only [List.pairwise_cons,List.mem_append,List.mem_map,List.pairwise_append,List.pairwise_map]
  refine ⟨?_,?_,?_,?_⟩
  · rintro u (⟨d,_,rfl⟩|⟨x,hx,rfl⟩)
    · simp [Pair,data,label,reads]
    · have ne : P ≠ x := by grind
      simp [Pair,data,label,ne]
  · apply t.nodup_toList.imp
    intro i j ij
    simp only [Pair,data,label,reads,Set.disjoint_left,Set.mem_ofPred_eq]
    have := @unique X D B f h i j ij
    grind
  · apply nl.imp
    intro x y xy
    simp [Pair,data,label,xy]
  · rintro _ ⟨d,hd,rfl⟩ _ ⟨x,hx,rfl⟩
    have g : f d P ≠ f d x := hg d (ts (Finset.mem_toList.mp hd)) (P,x) (List.mem_map_of_mem hx)
    simp [Pair,data,label,reads,Ne.symm g]


private theorem oneFree (L : List (X × X)) (ne : ∀ u ∈ L, u.1 ≠ u.2)
    (len : L.length ≤ 4) : ∃ d, ∀ u ∈ L, f d u.1 ≠ f d u.2 := by
  obtain ⟨s,hs,hg⟩ := available h card L ne
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  exact ⟨d,hg d hd⟩

local macro "finishSimple" : tactic => `(tactic| (
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Pair, data, label, Set.disjoint_left,
      reads, Set.mem_singleton_iff, Set.mem_ofPred_eq, Option.map_none,
      Option.map_some, Option.some.injEq, Prod.mk.injEq]
  grind (splits := 40)))

theorem triple (pq : P ≠ Q) (pr : P ≠ R) (qr : Q ≠ R) :
    Simple f ([P,P,Q,Q,R,R] : List X) := by
  obtain ⟨d,hd⟩ := oneFree h card [(P,Q),(P,R),(Q,R)] (by simp [pq,pr,qr]) (by simp)
  simp at hd
  refine ⟨[(P,none),(P,some d),(Q,none),(Q,some d),(R,none),(R,some d)],rfl,?_⟩
  finishSimple

theorem caseA (pq : P ≠ Q) (pr : P ≠ R) (qr : Q ≠ R) (j : D)
    (eq : f j P = f j Q) (ne : f j P ≠ f j R) :
    Simple f ([P,P,P,Q,Q,R] : List X) := by
  classical
  obtain ⟨s,hs,hg⟩ := available h card [(P,Q),(P,R)] (by simp [pq,pr])
  simp at hs hg
  obtain ⟨t,ts,ht⟩ := Finset.le_card_iff_exists_subset_card.mp (show 3 ≤ s.card by omega)
  obtain ⟨a,b,c,ab,ac,bc,et⟩ := Finset.card_eq_three.mp ht
  rw [et] at ts
  have ha := hg a (ts (by simp))
  have hb := hg b (ts (by simp))
  have hc := hg c (ts (by simp))
  have aj : a ≠ j := by grind
  have bj : b ≠ j := by grind
  have cj : c ≠ j := by grind
  have u₁ := @unique X D B f h a b ab
  have u₂ := @unique X D B f h a c ac
  have u₃ := @unique X D B f h b c bc
  have u₄ := @unique X D B f h a j aj
  have u₅ := @unique X D B f h b j bj
  have u₆ := @unique X D B f h c j cj
  clear ts et ht hg hs s
  refine ⟨[(P,some a),(P,some b),(P,some c),(Q,none),(Q,some j),(R,none)],rfl,?_⟩
  finishSimple

theorem double (pq : P ≠ Q) (pr : P ≠ R) (ps : P ≠ S) (qr : Q ≠ R) (qs : Q ≠ S)
    (rs : R ≠ S) : Simple f ([P,P,Q,Q,R,S] : List X) := by
  have easy (d : D) (dpq : f d P ≠ f d Q) (dpr : f d P ≠ f d R)
      (dps : f d P ≠ f d S) (dqr : f d Q ≠ f d R) (dqs : f d Q ≠ f d S) :
      Simple f ([P,P,Q,Q,R,S] : List X) := by
    refine ⟨[(P,none),(P,some d),(Q,none),(Q,some d),(R,none),(S,none)],rfl,?_⟩
    finishSimple
  by_cases e : ∃ j, f j P = f j Q ∧ f j P ≠ f j R ∧ f j P ≠ f j S
  · obtain ⟨j,eq,jr,js⟩ := e
    obtain ⟨s,hs,hg⟩ := available h card [(P,Q),(Q,R),(Q,S)] (by simp [pq,qr,qs])
    simp at hs hg
    obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
    have ga := hg a ha
    have gb := hg b hb
    have aj : a ≠ j := by grind
    have bj : b ≠ j := by grind
    have u₁ := @unique X D B f h a b ab
    have u₂ := @unique X D B f h a j aj
    have u₃ := @unique X D B f h b j bj
    refine ⟨[(P,none),(P,some j),(Q,some a),(Q,some b),(R,none),(S,none)],rfl,?_⟩
    finishSimple
  obtain ⟨d,hd⟩ := oneFree h card [(P,R),(P,S),(Q,R),(Q,S)] (by simp [pr,ps,qr,qs]) (by simp)
  simp at hd
  exact easy d (fun g => e ⟨d,g,hd.1,hd.2.1⟩) hd.1 hd.2.1 hd.2.2.1 hd.2.2.2

end InfoTheory.PaperProofs.BatchCodesMultisetRedundancy.Triangle

open Lean InfoTheory.PaperProofs.BatchCodesMultisetRedundancy.Triangle in
run_cmd do
  for decl in [``singles, ``triple, ``double, ``caseA] do
    let axs ← collectAxioms decl
    unless axs.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Untrusted axioms for {decl}: {axs}"
