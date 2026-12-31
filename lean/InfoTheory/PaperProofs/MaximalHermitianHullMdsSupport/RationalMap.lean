module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Factor

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset Polynomial Module
variable {F I : Type*} [Field F] {a b d : ℕ} {α β : I → Option F} {u v : I → F}

def Represents (x y : F) (z : Option F) : Prop :=
  ∃ t : F, t ≠ 0 ∧ x = t * point 1 1 z ∧ y = t * point 1 X z

theorem Represents.inj {x y : F} {z z' : Option F} (h : Represents x y z) (h' : Represents x y z') :
    z = z' := by
  obtain ⟨t,ht,hx,hy⟩ := h
  obtain ⟨s,hs,hx',hy'⟩ := h'
  have e := hx.symm.trans hx'
  have e' := hy.symm.trans hy'
  cases z <;> cases z' <;> simp [point,coeff_one] at e e' ⊢
  · exact (hs e.symm).elim
  · exact (ht e).elim
  · subst s; exact mul_left_cancel₀ ht e'

theorem recover {p q w r : F} (ha : 1 ≤ a) (hr : r ≠ 0) (z : Option F)
    (he : ∀ j ≤ a, w*(p^(a-j)*q^j) = r*point a (X^j) z) : w ≠ 0 ∧ Represents p q z := by
  have h0 := he 0 (by omega)
  have h1 := he 1 ha
  have ha' := he a le_rfl
  cases z with
  | none =>
    simp only [Nat.sub_self,pow_zero,one_mul,point,coeff_X_pow,ite_true,mul_one] at ha'
    have hh : w*q^a ≠ 0 := ha'.trans_ne hr
    have hw := left_ne_zero_of_mul hh
    have hq : q ≠ 0 := by intro h; simp [h,zero_pow (by omega : a ≠ 0)] at hh
    have hp : p = 0 := by
      by_contra hn
      apply mul_ne_zero hw (pow_ne_zero a hn)
      simpa [point,coeff_one,show a ≠ 0 by omega] using h0
    exact ⟨hw,q,hq,by simp [point,hp,coeff_one],by simp [point]⟩
  | some z =>
    simp [point] at h0 h1
    have hh : w*p^a ≠ 0 := h0.trans_ne hr
    have hw := left_ne_zero_of_mul hh
    have hp : p ≠ 0 := by intro h; simp [h,zero_pow (by omega : a ≠ 0)] at hh
    refine ⟨hw,p,hp,by simp [point],?_⟩
    change q = p * X.eval z
    rw [eval_X]
    apply mul_left_cancel₀ (mul_ne_zero hw (pow_ne_zero (a-1) hp))
    rw [mul_assoc,h1,← h0]
    conv => lhs; arg 1; arg 2; arg 2; rw [show a = a-1+1 by omega]
    rw [pow_succ]
    ring

/-- Homogeneous coprimality is ordinary coprimality after dehomogenization,
together with the condition that the two top coefficients do not both vanish. -/
def ProjectiveMap (α β : I → Option F) (d : ℕ) : Prop :=
  ∃ (π : Equiv.Perm I) (P Q : F[X]), IsCoprime P Q ∧ max P.natDegree Q.natDegree = d ∧
    ∀ i, Represents (point d P (β i)) (point d Q (β i)) (α (π i))

def Avoids (β : I → Option F) (d : ℕ) : Prop :=
  ∃ U : F[X], U.natDegree ≤ d ∧ ∀ i, point d U (β i) ≠ 0

variable [Fintype I]

theorem ProjectiveMap.pos (h : ProjectiveMap α β d) (ha : Function.Injective α)
    (hn : 1 < Fintype.card I) : 1 ≤ d := by
  obtain ⟨π,P,Q,_,hd,he⟩ := h
  by_contra! hzero
  have hconst : ∀ (f : F[X]), f.natDegree ≤ d → ∀ z, point d f z = f.coeff 0 := by
    intro f hf z
    rw [show d = 0 by omega,eq_C_of_natDegree_le_zero (by omega : f.natDegree ≤ 0)]
    cases z <;> simp [point]
  have hh : ∀ i, Represents (P.coeff 0) (Q.coeff 0) (α (π i)) := by
    intro i
    rw [← hconst P (by omega) (β i),← hconst Q (by omega) (β i)]
    exact he i
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff_nontrivial.mp hn |>.exists_pair_ne
  exact hij (π.injective (ha ((hh i).inj (hh j))))

theorem rational_map (hα : Function.Injective α) (hβ : Function.Injective β)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (ha : 1 ≤ a) (hab : a ≤ b) (hn : b+b < Fintype.card I) :
    best (grs α u a) (grs β v b) = finrank F (grs α u a) ↔
      ∃ d, 1 ≤ d ∧ a*d ≤ b ∧ ProjectiveMap α β d ∧ Avoids β (b-a*d) := by
  rw [interpolation hu hv]
  constructor
  · rintro ⟨π,r,G,hr,h⟩
    obtain ⟨P,Q,U,hp,hq,hw,hc,hf⟩ := power_factor
      (h.ne hα hr (by omega) (by omega : 0 ≤ a)) (h.ne hα hr (by omega) ha)
      (fun _ hj => h.recurrence hβ hn hj)
    let d := max P.natDegree Q.natDegree
    have hd : U.natDegree + a*d ≤ b := factor_bound hp hq hw hf (fun _ hj => (h _ hj).1)
    have hh : ∀ i, point (b-a*d) U (β i) ≠ 0 ∧
        Represents (point d P (β i)) (point d Q (β i)) (α (π i)) := by
      intro i
      apply recover ha (hr i)
      intro j hj
      rw [← factor_point (le_max_left _ _) (le_max_right _ _) hd hj,← hf j hj]
      exact (h j hj).2 i
    have hm : ProjectiveMap α β d := ⟨π,P,Q,hc,rfl,fun i => (hh i).2⟩
    exact ⟨d,hm.pos hα (by omega),by omega,hm,U,by omega,fun i => (hh i).1⟩
  · rintro ⟨d,_,hd,⟨π,P,Q,_,hpq,he⟩,⟨U,hw,hw'⟩⟩
    unfold Represents at he
    choose t ht hP hQ using he
    have hp : P.natDegree ≤ d := by omega
    have hq : Q.natDegree ≤ d := by omega
    have hu' : U.natDegree+a*d ≤ b := by omega
    refine ⟨π,fun i => point (b-a*d) U (β i)*t i^a,
      fun j => U*(P^(a-j)*Q^j),fun i => mul_ne_zero (hw' i) (pow_ne_zero _ (ht i)),?_⟩
    intro j hj
    refine ⟨factor_degrees hp hq hu' hj,?_⟩
    intro i
    rw [factor_point hp hq hu' hj,hP,hQ,point_X hj,mul_pow,mul_pow]
    have hh : t i^a = t i^(a-j)*t i^j := by rw [← pow_add,Nat.sub_add_cancel hj]
    dsimp only
    rw [hh]
    ring

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
