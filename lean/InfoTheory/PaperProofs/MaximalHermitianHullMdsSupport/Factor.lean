module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Monomial
public import Mathlib.RingTheory.EuclideanDomain
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset Polynomial Module
variable {F : Type*} [Field F] {a b d : ℕ} {G : ℕ → F[X]} {P Q U : F[X]}

theorem power_factor (h₀ : G 0 ≠ 0) (h₁ : G 1 ≠ 0)
    (he : ∀ j < a, G 0*G (j+1) = G 1*G j) :
    ∃ P Q U : F[X], P ≠ 0 ∧ Q ≠ 0 ∧ U ≠ 0 ∧ IsCoprime P Q ∧
      ∀ j ≤ a, G j = U*(P^(a-j)*Q^j) := by
  classical
  let := EuclideanDomain.gcdMonoid F[X]
  let D := GCDMonoid.gcd (G 0) (G 1)
  let P := G 0 / D
  let Q := G 1 / D
  have hD : D ≠ 0 := gcd_ne_zero_of_right h₁
  have hP : D*P = G 0 := EuclideanDomain.mul_div_cancel' hD (gcd_dvd_left _ _)
  have hQ : D*Q = G 1 := EuclideanDomain.mul_div_cancel' hD (gcd_dvd_right _ _)
  have hp : P ≠ 0 := fun h => h₀ (hP.symm.trans (by rw [h,mul_zero]))
  have hq : Q ≠ 0 := fun h => h₁ (hQ.symm.trans (by rw [h,mul_zero]))
  have hc : IsCoprime P Q := isCoprime_div_gcd_div_gcd h₁
  have hr : ∀ j < a, P*G (j+1) = Q*G j := by
    intro j hj
    apply mul_left_cancel₀ hD
    rw [← mul_assoc,← mul_assoc,hP,hQ,he j hj]
  have hh : ∀ j ≤ a, P^j*G j = Q^j*G 0 := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,mul_assoc,hr j hj,mul_left_comm,ih (by omega),pow_succ']
      ring
  have hd : P^a ∣ G 0 :=
    (show IsCoprime (P^a) (Q^a) from hc.pow).dvd_of_dvd_mul_left
      ⟨G a,(hh a le_rfl).symm⟩
  obtain ⟨U,hu⟩ := hd
  refine ⟨P,Q,U,hp,hq,fun h => h₀ (hu.trans (by rw [h,mul_zero])),hc,?_⟩
  intro j hj
  apply mul_left_cancel₀ (pow_ne_zero j hp)
  rw [hh j hj,hu]
  calc
    _ = Q^j * (P^(j+(a-j))*U) := by rw [Nat.add_sub_of_le hj]
    _ = _ := by rw [pow_add];ring

theorem factor_bound (hp : P ≠ 0) (hq : Q ≠ 0) (hu : U ≠ 0)
    (hf : ∀ j ≤ a, G j = U*(P^(a-j)*Q^j))
    (hd : ∀ j ≤ a, (G j).natDegree ≤ b) :
    U.natDegree + a*max P.natDegree Q.natDegree ≤ b := by
  have h0 := hd 0 (by omega)
  have ha := hd a le_rfl
  rw [hf _ (by omega),Nat.sub_zero,pow_zero,mul_one,
    natDegree_mul hu (pow_ne_zero _ hp),natDegree_pow] at h0
  rw [hf _ le_rfl,Nat.sub_self,pow_zero,one_mul,
    natDegree_mul hu (pow_ne_zero _ hq),natDegree_pow] at ha
  rcases le_total P.natDegree Q.natDegree with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem factor_degrees (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (hu : U.natDegree + a*d ≤ b) {j : ℕ} (hj : j ≤ a) :
    (U*(P^(a-j)*Q^j)).natDegree ≤ b := by
  refine natDegree_mul_le.trans ((Nat.add_le_add_left (natDegree_mul_le.trans ?_) _).trans hu)
  rw [natDegree_pow,natDegree_pow]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hq)).trans
    (by rw [← Nat.add_mul,Nat.sub_add_cancel hj])

theorem factor_point (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (hu : U.natDegree + a*d ≤ b) {j : ℕ} (hj : j ≤ a) (z : Option F) :
    point b (U*(P^(a-j)*Q^j)) z = point (b-a*d) U z *
      (point d P z ^(a-j) * point d Q z ^j) := by
  have hp' : (P^(a-j)).natDegree ≤ (a-j)*d := by rw [natDegree_pow];gcongr
  have hq' : (Q^j).natDegree ≤ j*d := by rw [natDegree_pow];gcongr
  have he : b-a*d + ((a-j)*d+j*d) = b := by rw [← Nat.add_mul,Nat.sub_add_cancel hj];omega
  conv => lhs; arg 1; rw [← he]
  rw [point_mul (by omega : U.natDegree ≤ b-a*d) (natDegree_mul_le.trans (Nat.add_le_add hp' hq')),
    point_mul hp' hq',point_pow hp,point_pow hq]

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
