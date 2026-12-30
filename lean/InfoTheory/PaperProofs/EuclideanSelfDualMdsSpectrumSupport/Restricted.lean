module
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Barriers
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Restricted
open Finset MvPolynomial
open scoped Nat
variable {k : ℕ} {K : Type*} [Field K]

def expo (σ : Equiv.Perm (Fin k)) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (σ i).val

@[simp] theorem expo_apply (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    expo σ i = (σ i).val := by simp [expo]

def alternant (K : Type*) [Field K] (k : ℕ) : MvPolynomial (Fin k) K :=
  ∑ σ : Equiv.Perm (Fin k), monomial (expo σ) ((Equiv.Perm.sign σ : ℤ) : K)

theorem eval_alternant (s : Fin k → K) :
    eval s (alternant K k) = (Matrix.vandermonde s).det := by
  rw [alternant,map_sum,← Matrix.det_transpose,Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Matrix.vandermonde_apply]

theorem expo_degree (σ : Equiv.Perm (Fin k)) :
    (expo σ).degree = ∑ i : Fin k, i.val := by
  rw [Finsupp.degree_eq_sum]
  simp_rw [expo_apply]
  exact Equiv.sum_comp σ Fin.val

theorem factorial_identity (s t : Fin k →₀ ℕ) (h : s ≤ t) :
    (∏ i, (t i)!) * (t-s).multinomial =
      ((t-s).degree)! * ∏ i, (t i).descFactorial (s i) := by
  have he (i) : (t i)! = ((t-s) i)! * (t i).descFactorial (s i) := by
    rw [Finsupp.tsub_apply,Nat.factorial_mul_descFactorial (h i)]
  simp_rw [he]
  rw [prod_mul_distrib,mul_right_comm,Finsupp.multinomial_eq_of_support_subset (subset_univ _),
    Nat.multinomial_spec,Finsupp.degree_eq_sum]

/-- Clear denominators before reducing in the field. -/
theorem top_term (s t : Fin k →₀ ℕ) (d : ℕ) (hd : 0 < d)
    (ht : t.degree = s.degree + d) (c : K) :
    (∏ i, ((t i)! : K)) *
      (monomial s c * ((∑ i, X i : MvPolynomial (Fin k) K)^d - 1)).coeff t =
      (d.factorial : K) * (c * ∏ i, ((t i).descFactorial (s i) : K)) := by
  rw [coeff_monomial_mul']
  by_cases h : s ≤ t
  · have he : (t-s).degree = d := by
      have hm := congrArg Finsupp.degree (tsub_add_cancel_of_le h)
      rw [map_add] at hm
      omega
    have hn : t-s ≠ 0 := by intro hh; rw [hh,map_zero] at he; omega
    rw [ite_eq_left h,coeff_sub,coeff_one,ite_eq_right (Ne.symm hn),sub_zero,coeff_sum_X_pow_of_fintype]
    have hs : (t-s).sum (fun _ i => i) = d := he
    rw [ite_eq_left hs]
    have hb := factorial_identity s t h
    rw [he] at hb
    have hh := congrArg (Nat.cast : ℕ → K) hb
    push_cast at hh
    rw [mul_left_comm,hh,mul_left_comm]
  · have hh : ∃ i, t i < s i := by
      by_contra! hh
      exact h hh
    obtain ⟨i,hi⟩ := hh
    rw [ite_eq_right h,prod_eq_zero (f := fun j => ((t j).descFactorial (s j) : K)) (mem_univ i) (by rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi,
      Nat.cast_zero])]
    ring

def testPoly (K : Type*) [Field K] (k d : ℕ) :=
  alternant K k * ((∑ i, X i : MvPolynomial (Fin k) K)^d - 1)

theorem test_coeff (t : Fin k →₀ ℕ) (d : ℕ) (hd : 0 < d)
    (ht : t.degree = (∑ i : Fin k, i.val) + d) :
    (∏ i, ((t i)! : K)) * (testPoly K k d).coeff t =
      (d.factorial : K) * (Matrix.vandermonde (fun i => (t i : K))).det := by
  rw [testPoly,alternant,sum_mul,coeff_sum,mul_sum,
    Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _
      (fun i => descPochhammer K i) (fun i => descPochhammer_natDegree K i)
      (fun i => monic_descPochhammer K i),← Matrix.det_transpose,Matrix.det_apply',mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [top_term _ _ _ hd (by rw [expo_degree,ht])]
  simp [descPochhammer_eval_eq_descFactorial]

theorem test_degree (d : ℕ) :
    (testPoly K k d).totalDegree ≤ (∑ i : Fin k, i.val) + d := by
  unfold testPoly alternant
  apply (totalDegree_mul _ _).trans
  apply Nat.add_le_add
  · apply totalDegree_finsetSum_le
    intro σ _
    exact (totalDegree_monomial_le _ _).trans_eq (expo_degree σ)
  apply (totalDegree_sub _ _).trans
  apply max_le
  · have hl : (∑ i, X i : MvPolynomial (Fin k) K).totalDegree ≤ 1 :=
      totalDegree_finsetSum_le (fun _ _ => (totalDegree_X _).le)
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left d hl)
  simp


/-- Distribute d increments to the k consecutive indices, keeping them
distinct by assigning the last partial layer to the largest indices. -/
theorem exponents {N d : ℕ} (hk : 0 < k) (hn : k ≤ N) (hd : d ≤ k*(N-k)) :
    ∃ t : Fin k →₀ ℕ, t.degree = (∑ i : Fin k, i.val) + d ∧
      (∀ i, t i < N) ∧ Function.Injective t := by
  let r := d % k
  let a := d / k
  have hdiv : r+k*a = d := Nat.mod_add_div d k
  have hr : r < k := Nat.mod_lt d hk
  have ha : a ≤ N-k := le_of_mul_le_mul_left (by omega : k*a ≤ k*(N-k)) hk
  have hb : r > 0 → a < N-k := by
    intro hr'
    by_contra! he
    have := Nat.mul_le_mul_left k he
    omega
  let z (i : Fin k) := if k-r ≤ i.val then 1 else 0
  have hz : ∑ i, z i = r := by
    by_cases hr0 : r = 0
    · simp [z,hr0]
    let b : Fin k := ⟨k-r,by omega⟩
    have he : ∑ i, z i = ∑ _i ∈ Ici b, 1 := by
      have hu : (univ.filter fun i => i ∈ Ici b) = Ici b := by ext; simp
      rw [← hu,sum_filter]
      refine sum_congr rfl fun i _ => ?_
      simp [z,b,Fin.le_def]
    rw [he,sum_const,nsmul_eq_mul,mul_one,Fin.card_Ici]
    unfold b
    simp
    omega
  let t := Finsupp.equivFunOnFinite.symm (fun i : Fin k => i.val+a+z i)
  have ht (i) : t i = i.val+a+z i := by simp [t]
  refine ⟨t,?_,?_,?_⟩
  · rw [Finsupp.degree_eq_sum]
    simp_rw [ht,sum_add_distrib,hz,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (∑ i : Fin k, i.val) + k*a + r = (∑ i : Fin k, i.val) + d
    omega
  · intro i
    rw [ht]
    unfold z
    split <;> omega
  intro i j h
  rw [ht,ht] at h
  unfold z at h
  apply Fin.ext
  split_ifs at h <;> omega

variable [Fintype K] [DecidableEq K]

theorem zero_target (hp : Nat.Prime (Fintype.card K)) (T : Finset K)
    (hk : 0 < k) (hn : k ≤ T.card) (hd : Fintype.card K-1 ≤ k*(T.card-k)) :
    ∃ s : Fin k → K, (∀ i, s i ∈ T) ∧ Function.Injective s ∧ ∑ i, s i = 0 := by
  let p := Fintype.card K
  let : Fact p.Prime := ⟨hp⟩
  let : CharP K p := charP_of_card_eq_prime rfl
  have hp' := hp.one_lt
  obtain ⟨t,hdeg,ht,hi⟩ := exponents hk hn hd
  have ht' (i) : t i < p := (ht i).trans_le (card_le_univ T)
  have hd' : 0 < p-1 := by unfold p; omega
  have hne : (testPoly K k (p-1)).coeff t ≠ 0 := by
    have h1 : ((p-1).factorial : K) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff K p,hp.dvd_factorial]
      unfold p
      omega
    have h2 : Function.Injective (fun i => (t i : K)) := by
      intro i j he
      exact hi (CharP.natCast_injOn_Iio K p (ht' i) (ht' j) he)
    intro he
    have h := test_coeff (K := K) t (p-1) hd' hdeg
    rw [he,mul_zero] at h
    exact mul_ne_zero h1 (Matrix.det_vandermonde_ne_zero_iff.mpr h2) h.symm
  have htot : (testPoly K k (p-1)).totalDegree = t.degree := by
    apply le_antisymm
    · exact (test_degree _).trans_eq hdeg.symm
    exact le_totalDegree (mem_support_iff.mpr hne)
  obtain ⟨s,hs,hv⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero _ _ hne htot (fun _ => T) ht
  rw [testPoly,map_mul,eval_alternant,map_sub,map_pow,map_sum,map_one] at hv
  simp only [eval_X] at hv
  have h := (mul_ne_zero_iff.mp hv)
  refine ⟨s,hs,Matrix.det_vandermonde_ne_zero_iff.mp h.1,?_⟩
  by_contra hc
  exact h.2 (sub_eq_zero.mpr (FiniteField.pow_card_sub_one_eq_one _ hc))

/-- Restricted sums cover every target over prime fields once k(N-k) ≥ p-1.
This is the saturation case of Dias da Silva–Hamidoune. -/
theorem saturation (hp : Nat.Prime (Fintype.card K)) (T : Finset K)
    (hk : 0 < k) (hn : k ≤ T.card) (hd : Fintype.card K-1 ≤ k*(T.card-k)) (g : K) :
    ∃ S ∈ T.powersetCard k, ∑ x ∈ S, x = g := by
  let p := Fintype.card K
  let : Fact p.Prime := ⟨hp⟩
  let : CharP K p := charP_of_card_eq_prime rfl
  have hk' : k < p := by
    have h := card_le_univ T
    have h' := hp.one_lt
    unfold p
    by_contra! hx
    rw [Nat.sub_eq_zero_of_le (by omega : T.card ≤ k),mul_zero] at hd
    omega
  have hk0 : (k:K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt hk hk'
  let a := g/k
  let U := T.image (fun x => x-a)
  have hu : U.card = T.card := card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  obtain ⟨s,hs,hi,hz⟩ := zero_target hp U hk (by rwa [hu]) (by rwa [hu])
  let f (i : Fin k) := s i + a
  have hf : Function.Injective f := fun _ _ h => hi (add_right_cancel h)
  refine ⟨univ.image f,mem_powersetCard.mpr ⟨?_,by rw [card_image_of_injective _ hf,
    card_univ,Fintype.card_fin]⟩,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,he⟩ := mem_image.mp (hs i)
    unfold f
    rw [← he,sub_add_cancel]
    exact hb
  rw [sum_image hf.injOn]
  unfold f a
  rw [sum_add_distrib,hz,zero_add,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ hk0]

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Restricted

namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum
open Finset Polynomial Real
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] {T : Finset K} {k : ℕ}

theorem additive_prime (hp : (Fintype.card K).Prime) (hk : 1 ≤ k)
    (hl : 2*k ≤ T.card + 1) {η : K} (hη : η ≠ 0)
    (hc : FiniteColumns T k (OneTwist k (k-1) η)) :
    (2*k : ℝ) ≤ 1 + √(4*Fintype.card K - 7) := by
  have h : k*(T.card-k) < Fintype.card K-1 := by
    by_contra! he
    obtain ⟨S,hS,hs⟩ := Restricted.saturation hp T hk (by omega) he (-η⁻¹)
    exact avoid_add hk hη hc S hS hs
  have hh : k*(k-1)+2 ≤ Fintype.card K := by
    have := Nat.mul_le_mul_left k (show k-1 ≤ T.card-k by omega)
    omega
  have ht : (k:ℝ)*((k-1:ℕ):ℝ)+2 ≤ Fintype.card K := by exact_mod_cast hh
  rw [Nat.cast_sub hk,Nat.cast_one] at ht
  rw [← sub_le_iff_le_add']
  apply Real.le_sqrt_of_sq_le
  linarith

theorem roth_prime (hp : (Fintype.card K).Prime) (hk : 2 ≤ k) (hn : T.card + 2 = 2*k)
    (δ : K) (hc : ∀ f : K[X], f.degree < k → f ≠ 0 →
      f.coeff (k-2) + δ * f.coeff (k-1) = 0 →
      (T.filter fun a => f.eval a = 0).card + 1 < k) :
    (2*k : ℝ) ≤ 2 + 2*√(Fintype.card K - 2) := by
  have h : (k-1)*(T.card-(k-1)) < Fintype.card K-1 := by
    by_contra! he
    obtain ⟨S,hS,hs⟩ := Restricted.saturation hp T (by omega) (by omega) he δ
    exact avoid_roth hk δ hc S hS hs
  rw [show T.card-(k-1) = k-1 by omega, ← sq] at h
  have ht : ((k-1:ℕ):ℝ)^2 + 2 ≤ Fintype.card K := by
    exact_mod_cast show (k-1)^2+2 ≤ Fintype.card K by omega
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at ht
  linarith [Real.le_sqrt_of_sq_le (show ((k:ℝ)-1)^2 ≤ Fintype.card K-2 by linarith)]

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum
