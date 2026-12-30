import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.Completion
import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.TriangleAvoid

open Finset
namespace InfoTheory.PaperProofs.BatchCodesMultisetRedundancy
noncomputable section
variable {X D B : Type*} [DecidableEq X] [DecidableEq D] [DecidableEq B]
    (f : D → X → B)

abbrev Read (X D B : Type*) := X × Finset (D × B) × Bit

/-- Disjointness on lines, global parity and the forced systematic support. -/
def Apart (u v : Read X D B) :=
  Disjoint u.2.1 v.2.1 ∧ (u.2.2 = 0 ∨ v.2.2 = 0) ∧
    ∀ x, dataBit f u.2.1 u.2.2 u.1 x = 1 → dataBit f v.2.1 v.2.2 v.1 x ≠ 1

def Served (m : Multiset X) := ∃ l : List (Read X D B),
  (↑(l.map Prod.fst) : Multiset X) = m ∧ l.Pairwise (Apart f)

def copies (p : X) (n : ℕ) := Multiset.replicate n p

lemma appendSix {P Q R : X} {L : Fin 5 → Finset (D × B)}
    (lines : Pairwise (fun i j ↦ Disjoint (L i) (L j))) (sep : Separate f L (base P Q))
    (G : Finset (D × B)) (g : Bit)
    (hg : Disjoint (univ.biUnion L) G)
    (hd : ∀ x, Used f L (base P Q) x → dataBit f G g R x = 0) :
    Served f ({R} + copies P 3 + copies Q 2) := by
  let v : Fin 5 → Read X D B := fun i ↦ (base P Q i, L i, 0)
  refine ⟨(R,G,g) :: List.ofFn v, ?_, List.pairwise_cons.mpr ⟨?_,?_⟩⟩
  · simp only [v, List.map_cons,List.ofFn_succ,
      List.ofFn_zero,base,Matrix.cons_val_zero,Matrix.cons_val_succ,
      List.map_nil,← Multiset.cons_coe,Multiset.coe_nil,copies,Multiset.replicate_succ,
      Multiset.replicate_zero,← Multiset.singleton_add,add_zero]
    ac_rfl
  · intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    refine ⟨((disjoint_biUnion_left _ _ _).mp hg i (mem_univ _)).symm, .inr rfl, ?_⟩
    intro x hx hi
    exact zero_ne_one ((hd x ⟨i,hi⟩).symm.trans hx)
  · rw [List.pairwise_ofFn]
    intro i j ij
    exact ⟨lines ij.ne,.inl rfl,fun x hi hj ↦ ij.ne (sep x i j hi hj)⟩

theorem safeServes {P Q R : X} {a b c : D} (plane : Triangle.Plane f)
    (pr : P ≠ R) (qr : Q ≠ R) (safe : Triangle.Safe f P Q R a b c) :
    Served f ({R} + copies P 3 + copies Q 2) := by
  obtain ⟨ab,ac,bc,ha,hb,hc,ra,rb,rc,vb,vc⟩ := safe
  obtain ⟨Vb,Vc,h1,h2,lines,sep⟩ := trianglePack f plane ab ac bc ha hb hc
  have w := (vb _ h1.1 h1.2).symm
  have u := (vc _ h2.1 h2.2).symm
  apply appendSix f lines sep ∅ 0 (by simp)
  rintro x ⟨i,hi⟩
  by_cases h : x = R
  · subst x
    fin_cases i <;> simp [dataBit,base,triLines,delta,Ne.symm pr,Ne.symm qr] at hi
    all_goals
      simp only [cov,sum_singleton] at hi
      try rw [sum_insert (by simp [ab,ac]), sum_insert (by simp [bc]), sum_singleton] at hi
      simp [ra,rb,rc,w,u] at hi
  · simp [dataBit,delta,cov,h]

variable [Fintype B]

theorem serves42 {P Q : X} (pq : P ≠ Q) (plane : Triangle.Plane f)
    {a b c d : D} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ha : f a P ≠ f a Q) (hb : f b P ≠ f b Q) (hc : f c P ≠ f c Q) :
    Served f (copies P 4 + copies Q 2) := by
  obtain ⟨Vb,Vc,_,_,lines,sep⟩ := trianglePack f plane ab ac bc ha hb hc
  let T : Finset D := {a,b,c,d}
  have ht : Even T.card := by simp [T,ab,ac,ad,bc,bd,cd]; decide
  let L := triLines f a b c P Q Vb Vc
  obtain ⟨ok,_⟩ := finishTriangle f pq T ht (by simp [T]) (by simp [T]) (by simp [T])
    ∅ L (show L = triLines f a b c P Q Vb Vc from rfl) lines sep (by simp)
  have hg : Disjoint (univ.biUnion L) (finalLines T L ∅) := by
    apply disjoint_left.mpr
    intro l hl
    simp [finalLines,hl]
  have h := appendSix f lines sep _ _ hg ok
  simpa only [copies,Multiset.replicate_succ,← Multiset.singleton_add] using h

theorem all42 [Fintype D] (card : Fintype.card D = 5) (plane : Triangle.Plane f)
    {P Q : X} (pq : P ≠ Q) : Served f (copies P 4 + copies Q 2) := by
  obtain ⟨j, hj⟩ : ∃ j : D, ∀ i, i ≠ j → f i P ≠ f i Q := by
    by_cases h : ∃ j, f j P = f j Q
    · obtain ⟨j,e⟩ := h
      exact ⟨j, fun _ hij hi ↦ pq (Triangle.unique f plane hij hi e)⟩
    · obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D by omega)
      exact ⟨j,fun i _ hi ↦ h ⟨i,hi⟩⟩
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,e⟩ :=
    Finset.card_eq_four.mp (show (univ.erase j).card = 4 by simp [card])
  have hn : j ∉ ({a,b,c,d} : Finset D) := by rw [←e]; simp
  simp at hn
  exact serves42 f pq plane ab ac ad bc bd cd (hj a (Ne.symm hn.1)) (hj b (Ne.symm hn.2.1))
    (hj c (Ne.symm hn.2.2.1))

theorem serves33 {P Q : X} {L : Fin 5 → Finset (D × B)}
    (T : Finset D) (E : Finset (D × B)) (fit : Fits T L)
    (free : Disjoint (univ.biUnion L) E)
    (lines : Pairwise (fun i j ↦ Disjoint (L i) (L j))) (sep : Separate f L (base P Q))
    (ok : Compatible f T L E (base P Q) Q) :
    Served f (copies P 3 + copies Q 3) := by
  have h := appendSix f lines sep _ _ (complementLines T L E fit free).1 ok
  convert h using 1
  simp only [copies, Multiset.replicate_succ, ← Multiset.singleton_add]
  ac_rfl

end
end InfoTheory.PaperProofs.BatchCodesMultisetRedundancy
