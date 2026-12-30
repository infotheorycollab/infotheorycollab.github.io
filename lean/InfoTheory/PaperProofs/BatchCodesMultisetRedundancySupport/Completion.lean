import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.Reading
import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.Triangle
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open Finset
namespace InfoTheory.PaperProofs.BatchCodesMultisetRedundancy
noncomputable section

variable {X D B : Type*} [DecidableEq X] [DecidableEq D] [DecidableEq B]
    (f : D → X → B)

def base (P Q : X) : Fin 5 → X := ![P,Q,P,P,Q]

def triLines (a b c : D) (P Q Vb Vc : X) : Fin 5 → Finset (D × B) :=
  ![∅, ∅, {(b,f b P)}, {(c,f c P)}, {(a,f a Q),(b,f b Vc),(c,f c Vb)}]

def support (L : Finset (D × B)) (t : X) := {x | dataBit f L 0 t x = 1}

omit [DecidableEq D] in
lemma singleSupport (p : X) : support f ∅ p = {p} := by
  ext x; simp [support,dataBit,cov,delta]

omit [DecidableEq D] in
lemma lineSupport (p : X) (b : D) : support f {(b,f b p)} p = Triangle.reads f b p := by
  ext x
  simp only [support,Set.mem_ofPred_eq,dataBit,cov,sum_singleton]
  by_cases h : x = p
  · subst x; simp [delta,cancelBit,Triangle.reads]
  · simp [delta,h,Triangle.reads]

omit [DecidableEq D] in
lemma fromPairwise {n : ℕ} {L : Fin n → Finset (D × B)} {t : Fin n → X}
    (h : (List.ofFn (fun i ↦ support f (L i) (t i))).Pairwise Disjoint) :
    Separate f L t := by
  rw [List.pairwise_ofFn] at h
  intro x i j hi hj
  rcases lt_trichotomy i j with h'|h'|h'
  · exact False.elim (Set.disjoint_left.mp (h h') hi hj)
  · exact h'
  · exact False.elim (Set.disjoint_left.mp (h h') hj hi)

theorem trianglePack (plane : Triangle.Plane f) {a b c : D}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {P Q : X} (ha : f a P ≠ f a Q) (hb : f b P ≠ f b Q) (hc : f c P ≠ f c Q) :
    ∃ Vb Vc, (f a Vb = f a Q ∧ f b Vb = f b P) ∧
      (f a Vc = f a Q ∧ f c Vc = f c P) ∧
      let L := triLines f a b c P Q Vb Vc
      Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧ Separate f L (base P Q) := by
  obtain ⟨Vb,Vc,Va,hb',hc',_,nd,tri,sets⟩ := Triangle.triangle f plane ab ac bc ha hb hc
  refine ⟨Vb,Vc,hb',hc',?_,?_⟩
  · have h : (List.ofFn (triLines f a b c P Q Vb Vc)).Pairwise Disjoint := by
      simp only [List.ofFn_succ,List.ofFn_zero,triLines,Matrix.cons_val_zero,
        Matrix.cons_val_succ, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq]
      simp at nd
      simp [disjoint_left]
      grind
    rw [List.pairwise_ofFn] at h
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim (fun l ↦ h l) fun l ↦ (h l).symm
  · have ht : support f {(a,f a Q),(b,f b Vc),(c,f c Vb)} Q =
        Triangle.forced f a b c Q Va Vb Vc := by
      ext x
      rw [← tri]
      simp only [support, Set.mem_ofPred_eq, dataBit, cov]
      rw [sum_insert (by simp [ab,ac]), sum_insert (by simp [bc]), sum_singleton]
      simp [delta,Triangle.tri,Triangle.bit,add_assoc]
      split_ifs <;> rfl
    apply fromPairwise
    simpa only [List.ofFn_succ,List.ofFn_zero,base,triLines,Matrix.cons_val_zero,
      Matrix.cons_val_succ, singleSupport,lineSupport,ht] using sets

lemma parity42 (P Q x : X) : multBit (base P Q) P x = 0 := by
  have h : ∀ a b : Bit, a + (b + (a + (a + (b + 0)))) + a = 0 := by decide
  simpa [multBit, base, Fin.sum_univ_succ] using h (delta P x) (delta Q x)

lemma parity33 (P Q : X) (ne : P ≠ Q) (x : X) :
    multBit (base P Q) Q x = if x = P ∨ x = Q then 1 else 0 := by
  have h : ∀ a b : Bit, a + (b + (a + (a + (b + 0)))) + b = a + b := by decide
  have h' : multBit (base P Q) Q x = delta P x + delta Q x := by
    simpa [multBit, base, Fin.sum_univ_succ] using h (delta P x) (delta Q x)
  rw [h']
  by_cases hp : x = P
  · subst x; simp [delta,ne]
  · simp [delta,hp]

variable [Fintype B]

theorem finishTriangle {a b c : D} {P Q Vb Vc : X} (ne : P ≠ Q)
    (T : Finset D) (hT : Even T.card) (at' : a ∈ T) (bt : b ∈ T) (ct : c ∈ T)
    (E : Finset (D × B)) (L : Fin 5 → Finset (D × B))
    (defL : L = triLines f a b c P Q Vb Vc)
    (lines : Pairwise (fun i j ↦ Disjoint (L i) (L j))) (sep : Separate f L (base P Q))
    (free : Disjoint (univ.biUnion L) E) :
    Compatible f T L ∅ (base P Q) P ∧
    (Compatible f T L E (base P Q) Q ↔ cov f E P = 1 ∧ cov f E Q = 1 ∧
      ∀ x, Used f L (base P Q) x → x ≠ P → x ≠ Q → cov f E x = 0) := by
  have fit : Fits T L := by
    intro l hl
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hl
    rw [defL] at hi
    fin_cases i <;> simp [triLines] at hi <;> simp [mem_product] <;> grind
  refine ⟨evenCompletion f T L (base P Q) P hT fit lines sep (parity42 P Q),
    correction33 f T L E (base P Q) Q hT fit free lines sep ?_ ?_ (parity33 P Q ne)⟩
  · exact ⟨0, by simp [defL,triLines,base,dataBit,cov,delta]⟩
  · exact ⟨1, by simp [defL,triLines,base,dataBit,cov,delta]⟩

end
end InfoTheory.PaperProofs.BatchCodesMultisetRedundancy
