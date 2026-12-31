module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Affine

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset Polynomial Module
variable {F : Type*} [Field F] [Fintype F] {q t m b c : ℕ}

namespace Data
variable (D : Data F q t)

omit [Fintype F] in
theorem polynomial_mask (P L Q : F[X]) (hQ : Q.natDegree < c)
    (S : Submodule F (F → F)) (h : ∀ i < c, ∀ j < c, i+j < c →
      (fun x => (P*L^i).eval x * ((P*L^j).eval x)^q) ∈ S) :
    (fun x => Q.eval (L.eval x + (L.eval x)^q) * P.eval x^(q+1)) ∈ S := by
  let T := fun n : ℕ => fun x : F => (L.eval x + (L.eval x)^q)^n * P.eval x^(q+1)
  have hT : ∀ n < c, T n ∈ S := by
    intro n hn
    let R := fun i : ℕ => fun x : F => (P*L^i).eval x * ((P*L^(n-i)).eval x)^q
    have he : T n = ∑ i ∈ range (n+1), (n.choose i : F) • R i := by
      ext x
      simp only [T,R,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,add_pow,sum_mul,
        eval_mul,eval_pow,mul_pow]
      apply sum_congr rfl
      intro i _
      rw [pow_succ (P.eval x), ← pow_mul, ← pow_mul, Nat.mul_comm q (n-i)]
      ring
    rw [he]
    apply S.sum_mem
    intro i hi
    have := mem_range.mp hi
    exact S.smul_mem _ (h i (by omega) (n-i) (by omega) (by omega))
  have he : (fun x => Q.eval (L.eval x + (L.eval x)^q) * P.eval x^(q+1)) =
      ∑ n ∈ range c, Q.coeff n • T n := by
    ext x
    simp only [T,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eval_eq_sum_range' hQ,sum_mul,mul_assoc]
  rw [he]
  exact S.sum_mem fun n hn => S.smul_mem _ (hT _ (mem_range.mp hn))

theorem masked_lower (hm : m < q) (P L Q : F[X]) (hQ : Q.natDegree < c)
    (hc : 2 ≤ c) (hdeg : ∀ i < c, (P*L^i).natDegree+t ≤ peak q m)
    (hlt : ∀ i, i+1 < c → (P*L^i).natDegree+t < peak q m)
    (hw : ∀ x, D.w x = Q.eval (L.eval x + (L.eval x)^q) * P.eval x^(q+1))
    (ha : D.a = 0) :
    t+1 ≤ finrank F D.hull + c*(m*m) := by
  refine D.affine_lower hm P L hdeg ?_ ?_ ha
  · intro f h
    rw [funext hw]
    exact polynomial_mask P L Q hQ _ h
  intro f hf i hi j hj hij
  by_cases hh : i+1 < c
  · exact .inl (hlt _ hh)
  exact .inr (coeff_eq_zero_of_natDegree_lt
    (natDegree_mul_le.trans_lt ((Nat.add_le_add_left hf _).trans_lt (hlt j (by omega)))))

theorem trace_lower (hq : 4 ≤ q) (P : F[X]) (hdeg : P.natDegree+t < peak q 1)
    (hw : ∀ x, D.w x = (x+x^q)*P.eval x^(q+1))
    (ha : D.a = 0) :
    t+1 ≤ finrank F D.hull + 2 := by
  let T : F[X] →ₗ[F] (Fin 2 × ↥(active q 1) → F) :=
    LinearMap.pi fun i => (lcoeff F i.2.val).comp (LinearMap.mulLeft F (P*X^i.1.val))
  have he : t+1 ≤ finrank F D.hull + Fintype.card (Fin 2 × ↥(active q 1)) := by
    apply D.lower_of_tests T
    intro f hf hz
    have hdeg' : (P*X).natDegree+t ≤ peak q 1 := by have := natDegree_mul_le (p := P) (q := X); rw [natDegree_X] at this; omega
    have hprod : (P*f).natDegree < peak q 1 :=
      natDegree_mul_le.trans_lt ((Nat.add_le_add_left hf _).trans_lt hdeg)
    have hxprod : (P*X*f).natDegree ≤ peak q 1 :=
      natDegree_mul_le.trans ((Nat.add_le_add_left hf _).trans hdeg')
    have hzero : ∀ i ∈ active q 1, (P*f).coeff i = 0 := by
      intro i hi
      have hh : (P*X^0*f).coeff i = 0 := congrFun hz (0,⟨i,hi⟩)
      simpa using hh
    have hxzero : ∀ i ∈ active q 1, (P*X*f).coeff i = 0 := by
      intro i hi
      have hh : (P*X^1*f).coeff i = 0 := congrFun hz (1,⟨i,hi⟩)
      simpa using hh
    apply D.of_admissible hf ha
    have h1 := D.higher_pair (by omega : 1 < q) hdeg' hprod.le hzero
      (.inr (coeff_eq_zero_of_natDegree_lt hprod))
    have h2 := D.higher_pair (by omega : 1 < q) hdeg.le hxprod hxzero (.inl hdeg)
    have heq : D.w = (fun x => (P*X).eval x * P.eval x ^ q) +
        (fun x => P.eval x * (P*X).eval x ^ q) := by
      ext x
      rw [hw,Pi.add_apply,eval_mul,eval_X,mul_pow,pow_succ]
      ring
    rw [heq]
    exact (admissible q t f).add_mem h1 h2
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,active_count (by omega)] at he
  exact he

theorem boundary_lower (hq : 4 ≤ q) (P : F[X]) (hdeg : P.natDegree+t ≤ peak q 1)
    (hw : ∀ x, D.w x = P.eval x^(q+1)) (ha : D.a = 0) :
    t+1 ≤ finrank F D.hull + 2 := by
  let A := insert (peak q 1) (active q 1)
  let T : F[X] →ₗ[F] (↥A → F) :=
    LinearMap.pi fun i => (lcoeff F i.val).comp (LinearMap.mulLeft F P)
  have he : t+1 ≤ finrank F D.hull + Fintype.card ↥A := by
    apply D.lower_of_tests T
    intro f hf hz
    apply D.of_admissible hf ha
    have hw' : D.w = fun x => P.eval x * (P.eval x)^q := by
      ext x
      rw [hw,pow_succ,mul_comm]
    rw [hw']
    apply D.higher_pair (by omega : 1 < q) hdeg
      (natDegree_mul_le.trans ((Nat.add_le_add_left hf _).trans hdeg))
    · exact fun i hi => congrFun hz ⟨i,mem_insert_of_mem hi⟩
    · exact .inr (congrFun hz ⟨_,mem_insert_self _ _⟩)
  rw [Fintype.card_coe] at he
  have hc := card_insert_le (peak q 1) (active q 1)
  rw [active_count (by omega)] at hc
  exact he.trans (Nat.add_le_add_left hc _)

end Data
end InfoTheory.PaperProofs.MaximalHermitianHullMds
