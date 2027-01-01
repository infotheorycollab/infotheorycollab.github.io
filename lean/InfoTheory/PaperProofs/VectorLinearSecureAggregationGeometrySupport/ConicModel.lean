import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ProjectedBezout
import Mathlib.Algebra.MvPolynomial.Division

/-! Direct rational Bézout for the split conic, including the point at infinity.
The kernel computation clears the first coordinate by homogeneity. -/
namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
open MvPolynomial MovingLines ArcBounds
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {K L : ℕ}

def Q : Plane F := X 0 * X 2 - X 1 ^ 2
def f : Fin 3 → Binary F := ![X 0 ^ 2, X 0 * X 1, X 1 ^ 2]

lemma hQ : (Q : Plane F).IsHomogeneous 2 :=
  ((isHomogeneous_X F 0).mul (isHomogeneous_X F 2)).sub
    (by simpa using (isHomogeneous_X F (1 : Fin 3)).pow 2)

lemma hf (i : Fin 3) : (f i : Binary F).IsHomogeneous 2 := by
  fin_cases i
  · simpa [f] using (isHomogeneous_X F (0 : Fin 2)).pow 2
  · exact (isHomogeneous_X F 0).mul (isHomogeneous_X F 1)
  · simpa [f] using (isHomogeneous_X F (1 : Fin 2)).pow 2

lemma ne : (Q : Plane F) ≠ 0 := by
  intro hz
  have h := congrArg (eval ![0,1,0]) hz
  simp [Q] at h

lemma aeval_difference (a b : Fin 3 → Plane F) (h : ∀ i, Q ∣ a i-b i)
    (P : Plane F) : Q ∣ aeval a P - aeval b P := by
  induction P using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,aeval_X,aeval_X]
    have he : aeval a p * a i - aeval b p * b i =
        aeval a p * (a i-b i) + (aeval a p-aeval b p)*b i := by ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right (h _) _) (dvd_mul_of_dvd_left hp _)

lemma kernel {P : Plane F} (hP : P.IsHomogeneous L) (h : aeval (f (F := F)) P = 0) : Q ∣ P := by
  let a (i : Fin 3) : Plane F := X 0 * X i
  let b (i : Fin 3) : Plane F := aeval ![X 0,X 1] (f i : Binary F)
  have he : ∀ i, Q ∣ a i-b i := by
    intro i; fin_cases i
    · simp [a,b,f,pow_two]
    · simp [a,b,f]
    · simpa [a,b,f,Q] using dvd_refl (Q : Plane F)
  have hb : aeval b P = 0 := by
    have ht := congrArg (aeval (![X 0,X 1] : Fin 2 → Plane F)) h
    rw [map_zero,aeval_comp_aeval] at ht
    exact ht
  have ha : aeval a P = X 0 ^ L * P := by
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have he : ∑ i ∈ m.support, m i = L := by
      change m.degree = L
      rw [Finsupp.degree_eq_weight_one]; exact hP (mem_support_iff.mp hm)
    rw [monomial_eq,map_mul,aeval_C,algebraMap_eq,map_finsuppProd]
    simp only [map_pow,aeval_X,a,mul_pow,Finsupp.prod,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum,he]
    ring
  have hd := aeval_difference a b he P
  rw [ha,hb,sub_zero] at hd
  have hp : IsRelPrime (X 0 : Plane F) Q := by
    apply prime_X.irreducible.isRelPrime_iff_not_dvd.mpr
    rintro ⟨g,hg⟩
    have he' := congrArg (eval ![0,1,0]) hg
    simp [Q] at he'
  exact hp.symm.pow_right.dvd_of_dvd_mul_left hd

lemma coprime (z : Binary F) (hz : ∀ i, z ∣ f i) : IsUnit z := by
  have hp : IsRelPrime (X 0 : Binary F) (X 1) := by
    apply prime_X.irreducible.isRelPrime_iff_not_dvd.mpr
    rintro ⟨g,hg⟩
    have he := congrArg (eval ![0,1]) hg
    simp at he
  exact (hp.pow (m := 2) (n := 2)) (hz 0) (hz 2)

lemma order_one {p : Fin 3 → F} (hp : p ≠ 0) (he : eval p Q = 0) :
    mvPolyMult Q p = 1 := by
  refine le_antisymm ?_ ((mvPolyMult_pos_iff ne).mpr he)
  have hs : shiftPoly Q p = (X 0 + C (p 0)) * (X 2 + C (p 2)) -
      (X 1 + C (p 1)) * (X 1 + C (p 1)) := by simp [shiftPoly,Q,pow_two]
  have hz (i : Fin 3) : 0 ≠ (Finsupp.single i 1 : Fin 3 →₀ ℕ) := by
    intro h; have he := DFunLike.congr_fun h i; simp at he
  have hd (i j : Fin 3) (hi : i ≠ j) :
      (Finsupp.single i 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single j 1 := by
    intro h; have he := DFunLike.congr_fun h i; simp [Finsupp.single_apply,hi,hi.symm] at he
  by_cases h0 : p 0 = 0
  · have h2 : p 2 ≠ 0 := by
      intro hz
      have h1 : p 1 = 0 := by simpa [Q,h0] using he
      exact hp (by ext i; fin_cases i <;> assumption)
    have hm : Finsupp.single 0 1 ∈ (shiftPoly Q p).support := by
      rw [mem_support_iff,hs]
      simp [hz,hd 1 0 (by decide),hd 2 0 (by decide),hd 1 2 (by decide),add_mul,mul_add,coeff_X_mul',coeff_C_mul,coeff_X,coeff_C,h2]
    exact (mvPolyMult_le_of_mem_support hm).trans_eq (monomDeg_single _ _)
  · have hm : Finsupp.single 2 1 ∈ (shiftPoly Q p).support := by
      rw [mem_support_iff,hs]
      simp [hz,hd 1 0 (by decide),hd 2 0 (by decide),hd 1 2 (by decide),add_mul,mul_add,coeff_X_mul',coeff_C_mul,coeff_X,coeff_C,h0]
    exact (mvPolyMult_le_of_mem_support hm).trans_eq (monomDeg_single _ _)

lemma line_factor {p : Fin 3 → F} (he : eval p Q = 0) :
    ∃ h : Binary F, h ≠ 0 ∧ h.IsHomogeneous 1 ∧ Projects f p h := by
  simp only [Q,map_sub,map_mul,map_pow,eval_X,sub_eq_zero] at he
  by_cases h0 : p 0 = 0
  · have h1 : p 1 = 0 := by simpa [h0] using he.symm
    refine ⟨X 0,X_ne_zero _,isHomogeneous_X _ _,?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f,h0,h1,pow_two] <;> exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · let u := p 1 / p 0
    have h1 : p 1 = p 0 * u := (mul_div_cancel₀ _ h0).symm
    have h2 : p 2 = p 0 * u^2 := by
      apply mul_left_cancel₀ h0
      rw [he,h1]; ring
    let h : Binary F := X 1 - C u * X 0
    have hn : h ≠ 0 := by
      intro hz
      have hh := congrArg (eval ![0,1]) hz
      simp [h] at hh
    have hv : h.IsHomogeneous 1 :=
      (isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul u)
    let a : Fin 3 → F := ![1,u,u^2]
    have ha (i : Fin 3) : p i = p 0 * a i := by
      fin_cases i <;> simp [a,h1,h2]
    have hh (i : Fin 3) : h ∣ (f i : Binary F) - C (a i) * X 0 ^ 2 := by
      fin_cases i
      · simp [a,f]
      · exact ⟨X 0,by simp [a,f,h];ring⟩
      · exact ⟨X 1 + C u * X 0,by simp [a,f,h];ring⟩
    refine ⟨h,hn,hv,fun i j => ?_⟩
    have hd := dvd_sub (dvd_mul_of_dvd_right (hh i) (C (p j)))
      (dvd_mul_of_dvd_right (hh j) (C (p i)))
    convert hd using 1
    rw [ha i,ha j,map_mul,map_mul];ring

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.ConicModel
