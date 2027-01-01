import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Hankel
import Mathlib.Algebra.Polynomial.Roots

/-! Explicit finite-field square-size arcs for the weak Nagata rank bound.
A monomial graph gives a monic matrix polynomial for every pair of
coefficient matrices, simultaneously at all blocklengths. -/
namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MonomialArcs
open Polynomial
open scoped BigOperators Matrix
set_option maxHeartbeats 1500000
noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m K : ℕ}

def chord (m : ℕ) (x y : F) : F[X] :=
  C (y-x)*X^m + (C (x^m-y^m)*X + C (y^m*x-x^m*y))

lemma chord_degree (hm : 2 ≤ m) {x y : F} (h : x ≠ y) : (chord m x y).natDegree = m := by
  have hl : (C (x^m-y^m)*X + C (y^m*x-x^m*y)).natDegree ≤ 1 := by
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · rw [natDegree_C]; decide
  have he := natDegree_C_mul_X_pow m (y-x) (sub_ne_zero.mpr h.symm)
  unfold chord
  rw [natDegree_add_eq_left_of_natDegree_lt (hl.trans_lt (by rw [he]; omega)),he]

def area (m : ℕ) (x y z : F) := x^m*(z-y) + y^m*(x-z) + z^m*(y-x)

lemma choose_arc (hm : 2 ≤ m) (hq : K + K*K*m < Fintype.card F) :
    ∃ S : Finset F, S.card = K ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → area m x y z ≠ 0 := by
  induction K with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ k ih =>
    have hk : k + k*k*m < Fintype.card F := lt_of_le_of_lt (by gcongr <;> omega) hq
    obtain ⟨S,hs,hS⟩ := ih hk
    let B (v : F × F) := (chord m v.1 v.2).roots.toFinset
    have hb (v : F × F) : (B v).card ≤ m := by
      rcases v with ⟨x,y⟩
      by_cases he : x = y
      · subst y; simp [B,chord]
      · exact (Multiset.toFinset_card_le _).trans
          ((card_roots' _).trans_eq (chord_degree hm he))
    have hc : (S ∪ (S ×ˢ S).biUnion B).card < (Finset.univ : Finset F).card := by
      apply lt_of_le_of_lt (Finset.card_union_le _ _)
      refine lt_of_le_of_lt (Nat.add_le_add_left
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ => hb v)) _) ?_
      simpa [hs] using hk
    obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    have hnew (x : F) (hx : x ∈ S) (y : F) (hy : y ∈ S) (hxy : x ≠ y) :
        area m x y t ≠ 0 := by
      intro hz
      apply ht
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,Multiset.mem_toFinset.mpr ?_⟩)
      have hn : chord m x y ≠ 0 := by
        intro hh; have he := chord_degree hm hxy; rw [hh,natDegree_zero] at he; omega
      apply (mem_roots hn).mpr
      unfold IsRoot
      simp only [chord,eval_add,eval_mul,eval_C,eval_X,eval_pow]
      unfold area at hz
      linear_combination hz
    have ht' : t ∉ S := fun h => ht (Finset.mem_union_left _ h)
    refine ⟨insert t S,by rw [Finset.card_insert_of_notMem ht',hs],?_⟩
    intro x hx y hy z hz hxy hxz hyz
    rcases Finset.mem_insert.mp hx with rfl|hxS
    · have ha := hnew y ((Finset.mem_insert.mp hy).resolve_left hxy.symm)
        z ((Finset.mem_insert.mp hz).resolve_left hxz.symm) hyz
      intro he; apply ha; unfold area at *; linear_combination he
    rcases Finset.mem_insert.mp hy with rfl|hyS
    · have ha := hnew x hxS z ((Finset.mem_insert.mp hz).resolve_left hyz.symm) hxz
      intro he; apply ha; unfold area at *; linear_combination -he
    rcases Finset.mem_insert.mp hz with rfl|hzS
    · exact hnew x hxS y hyS hxy
    · exact hS x hxS y hyS z hzS hxy hxz hyz

theorem monic (hm : 2 ≤ m) (t : Fin K → F) (ht : Function.Injective t)
    (L : ℕ) (A : Fin 2 → Matrix (Fin L) (Fin L) F) :
    ∑ i, (L - (squarePencil (t i ^ m) ![1,t i] A).rank) ≤ m * L := by
  let e : Fin 2 ↪ Fin m := Fin.castLEEmb hm
  let B := Function.extend e A (fun _ => 0)
  have he (x : F) : squarePencil (x^m) (fun j : Fin m => x^j.val) B =
      squarePencil (x^m) ![1,x] A := by
    unfold squarePencil
    congr 1
    symm
    apply Fintype.sum_of_injective e e.injective
    · intro j hj
      simp [B,Function.extend_apply' _ _ _ hj]
    · intro i
      rw [show B (e i) = A i from Function.Injective.extend_apply e.injective _ _ _]
      fin_cases i <;> simp [e]
  have h := moment_bound t ht B
  simp_rw [he] at h
  exact h

theorem square_size (m : ℕ) (hm : 4 ≤ m)
    (hq : m^2 + m^2*m^2*m < Fintype.card F) :
    ∃ t : Fin (m^2) → F, Function.Injective t ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        (!![t i^m,1,t i;t j^m,1,t j;t k^m,1,t k] : Matrix (Fin 3) (Fin 3) F).det ≠ 0) ∧
      (∀ i j, i ≠ j →
        (!![1,0,0;t i^m,1,t i;t j^m,1,t j] : Matrix (Fin 3) (Fin 3) F).det ≠ 0) ∧
      ∀ L : ℕ, ∀ A : Fin 2 → Matrix (Fin L) (Fin L) F,
        (m^2-m)*L ≤ ∑ i, (squarePencil (t i ^ m) ![1,t i] A).rank := by
  obtain ⟨S,hS,ha⟩ := choose_arc (m := m) (by omega) hq
  let e := S.equivFinOfCardEq hS
  let t (i : Fin (m^2)) := (e.symm i).val
  have ht : Function.Injective t := fun _ _ h => e.symm.injective (Subtype.ext h)
  refine ⟨t,ht,?_,?_,?_⟩
  · intro i j k hij hik hjk hh
    apply ha (t i) (e.symm i).property (t j) (e.symm j).property (t k) (e.symm k).property
      (ht.ne hij) (ht.ne hik) (ht.ne hjk)
    unfold area
    simp [Matrix.det_fin_three] at hh
    linear_combination hh
  · intro i j hij
    simp [Matrix.det_fin_three,sub_ne_zero.mpr (ht.ne hij.symm),ht.ne hij.symm]
  · intro L A
    let r (i : Fin (m^2)) := (squarePencil (t i ^ m) ![1,t i] A).rank
    have hb : ∑ i, (L-r i) ≤ m*L := monic (by omega) t ht L A
    have he : (∑ i, (L-r i)) + (∑ i, r i) = m^2*L := by
      rw [← Finset.sum_add_distrib]
      have hr (i : Fin (m^2)) : L-r i+r i = L := Nat.sub_add_cancel
        (Matrix.rank_le_height (squarePencil (t i ^ m) ![1,t i] A))
      simp [hr]
    change (m^2-m)*L ≤ ∑ i, r i
    rw [Nat.sub_mul]; omega
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MonomialArcs
