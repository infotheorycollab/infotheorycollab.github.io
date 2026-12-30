module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Projected
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs

/-! Specialization of the isolated simple zero bound to normalized low-weight supports. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module MvPolynomial Function

variable {K L Q : Type} [Field K] [Field L] [Field Q] {n : ℕ}

/-- Literature input, independent of the code: Bafna, Sudan, Velusamy and Xiang,
Corollary 1.3, with the Jacobian convention of Definition 1.1. -/
def SimpleBezout (L : Type) [Field L] : Prop :=
  ∀ {n : ℕ} (f : Fin n → MvPolynomial (Fin n) L) (d : Fin n → ℕ),
    (∀ i, totalDegree (f i) ≤ d i) →
    ∀ {b : ℕ} (z : Fin b → V L n), Injective z →
    (∀ i j, eval (z i) (f j) = 0) →
    (∀ i, (Matrix.of fun j t => eval (z i) (pderiv j (f t))).det ≠ 0) →
    b ≤ ∏ i, d i

def stepSize (n : ℕ) := ∏ p ∈ (n+1).primeFactors, p ^ Nat.log p n.factorial

theorem period_dvd {s b : ℕ} (hs : stepSize n ∣ s) (hb : b ∣ (n+1)*s)
    (hb' : 0 < b) (h : b ≤ n.factorial) : b ∣ s := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  by_cases hm : p ∣ n+1
  · have hk := (Nat.le_log_iff_pow_le hp.one_lt n.factorial_pos.ne').mpr
      ((Nat.le_of_dvd hb' hd).trans h)
    exact (pow_dvd_pow p hk).trans ((dvd_prod_of_mem (fun r => r ^ Nat.log r n.factorial)
      (Nat.mem_primeFactors.mpr ⟨hp,hm,by omega⟩)).trans hs)
  exact ((hp.coprime_iff_not_dvd.mpr hm).pow_left k).dvd_of_dvd_mul_left (hd.trans hb)

def system (u : V L n) (a : L) (j : Fin n) : MvPolynomial (Fin n) L :=
  ∑ i, C (u i) * X i ^ (j.val+1) + C a

theorem degree_system (u : V L n) (a : L) (j : Fin n) :
    totalDegree (system u a j) ≤ j.val+1 := by
  unfold system
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)) (by simp)
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  exact (totalDegree_pow _ _).trans (by simp)

theorem jacobian_system (u z : V L n) (a : L) (hu : ∀ i, u i ≠ 0) (hz : Injective z)
    (hc : ∀ i : Fin n, ((i.val+1 : ℕ) : L) ≠ 0) :
    (Matrix.of fun j t => eval z (pderiv j (system u a t))).det ≠ 0 := by
  have h : (Matrix.of fun j t => eval z (pderiv j (system u a t))) =
      Matrix.diagonal u * Matrix.vandermonde z *
        Matrix.diagonal (fun i : Fin n => ((i.val+1 : ℕ) : L)) := by
    ext i j
    simp [system,pderiv_X,Pi.single_apply,Matrix.mul_diagonal,
      Matrix.diagonal_mul,Matrix.vandermonde_apply,Finset.sum_ite_eq',mul_ite]
    ring
  rw [h,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  exact mul_ne_zero (mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => hu i)
    (Matrix.det_vandermonde_ne_zero_iff.mpr hz)) (prod_ne_zero_iff.mpr fun i _ => hc i)

theorem prod_degrees (n : ℕ) : (∏ i : Fin n, (i.val+1)) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc,Nat.factorial_succ,mul_comm]
    simpa using congrArg (fun a => (n+1)*a) ih

theorem orbit_descent [Algebra K Q] [Algebra Q L] [Algebra K L] [IsScalarTower K Q L]
    [Fintype K] [Fintype Q] [Fintype L] (hB : SimpleBezout L)
    (hc : n < ringChar K) (hm : finrank Q L = n+1) (hs : stepSize n ∣ finrank K Q)
    (u : V K n) (a : K) (hu : ∀ i, u i ≠ 0) (z : V L n) (hz : Injective z)
    (hz' : ∀ j : Fin n, ∑ i, algebraMap K L (u i) * z i ^ (j.val+1) + algebraMap K L a = 0)
    (i : Fin n) : z i ∈ Set.range (algebraMap Q L) := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  let g : V L n → V L n := fun x => σ ∘ x
  have he (k : ℕ) (j : Fin n) : g^[k] z j = z j ^ (Fintype.card K ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply',pow_succ,pow_mul,← ih]
      rfl
  have hp : IsPeriodicPt g (finrank K L) z := by
    change g^[finrank K L] z = z
    ext j
    rw [he,← Module.card_eq_pow_finrank,FiniteField.pow_card]
  have hi (k : ℕ) : Injective (g^[k] z) := by
    induction k with
    | zero => exact hz
    | succ k ih =>
      rw [iterate_succ_apply']
      exact σ.injective.comp ih
  have hr (k : ℕ) (j : Fin n) :
      ∑ i, algebraMap K L (u i) * g^[k] z i ^ (j.val+1) + algebraMap K L a = 0 := by
    induction k with
    | zero => exact hz' j
    | succ k ih =>
      rw [iterate_succ_apply']
      simpa [g,map_sum] using congrArg σ ih
  have hchar (j : Fin n) : ((j.val+1 : ℕ) : L) ≠ 0 := by
    have h : ((j.val+1 : ℕ) : K) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff K (ringChar K)]
      exact fun h => by have := Nat.le_of_dvd (by omega) h; omega
    simpa using ((map_ne_zero (algebraMap K L)).mpr h)
  have hb : minimalPeriod g z ≤ n.factorial := by
    rw [← prod_degrees]
    refine hB (system (algebraMap K L ∘ u) (algebraMap K L a)) _ (degree_system _ _)
      (fun k : Fin (minimalPeriod g z) => g^[k.val] z) ?_ ?_ ?_
    · exact fun k l h => Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
        k.isLt l.isLt).mp h)
    · intro k j
      simpa [system,map_sum] using hr k j
    · exact fun k => jacobian_system _ _ _ (fun j =>
        (map_ne_zero (algebraMap K L)).mpr (hu j)) (hi _) hchar
  have hd := isPeriodicPt_iff_minimalPeriod_dvd.mp hp
  rw [← finrank_mul_finrank K Q L,hm,mul_comm] at hd
  have ht : g^[finrank K Q] z = z := isPeriodicPt_iff_minimalPeriod_dvd.mpr
    (period_dvd hs hd (hp.minimalPeriod_pos (finrank_pos)) hb)
  apply frob_fixed
  rw [Module.card_eq_pow_finrank (K := K),← he,ht]

end InfoTheory.PaperProofs.LinearFccStructuralGaps
