module
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Counting
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Serre

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Cuts

open Finset Polynomial Real
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The external curve input is Serre's bound for a smooth odd-degree
hyperelliptic model. The affine fibers are counted directly. The degree
d case has one point at infinity and genus (d-1)/2 by Riemann–Hurwitz. -/
def CurveBound (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Prop :=
  ∀ R : Finset K, Odd R.card →
    let points : ℤ := 1 + ∑ x : K,
      (({y : K | y^2 = (Lagrange.nodal R id).eval x}.toFinset.card : ℕ) : ℤ)
    |points - (Fintype.card K + 1)| ≤
      (((R.card-1)/2 : ℕ) : ℤ) * (⌊2 * √(Fintype.card K)⌋₊ : ℤ)

theorem split_serre (h : CurveBound K) (ho : Odd (Fintype.card K)) : SplitSerre K := by
  have h2 : ringChar K ≠ 2 := fun he => by
    have := FiniteField.even_card_of_char_two he
    rw [Nat.odd_iff] at ho
    omega
  intro R hr
  have hh := h R hr
  dsimp only at hh
  simp_rw [quadraticChar_card_sqrts h2,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_one] at hh
  rw [show 1 + ((∑ x : K, quadraticChar K ((Lagrange.nodal R id).eval x)) + Fintype.card K) -
      (Fintype.card K+1) = ∑ x : K, quadraticChar K ((Lagrange.nodal R id).eval x) by ring] at hh
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℤ) ≤ 2)).trans_eq ?_
  rw [← mul_assoc,show 2*(((R.card-1)/2:ℕ):ℤ) = R.card-1 by rw [Nat.odd_iff] at hr; omega]

theorem odd_weil (hs : SplitSerre K) {A : Finset K} (ha : Odd A.card) :
    |discrepancySum A| ≤ A.card * √(Fintype.card K) := by
  have hh := hs A ha
  have h1 : 2 * |discrepancySum A| ≤ ((A.card:ℝ)-1) * (⌊2*√(Fintype.card K)⌋₊ : ℝ) := by
    unfold discrepancySum
    simp_rw [population_eval,chi]
    simp only [Lagrange.eval_nodal,id_eq] at hh
    exact_mod_cast hh
  have hp : 1 ≤ (A.card:ℝ) := by exact_mod_cast (show 1 ≤ A.card by rw [Nat.odd_iff] at ha; omega)
  linarith [mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity :
    (0:ℝ) ≤ 2*√(Fintype.card K))) (sub_nonneg.mpr hp),Real.sqrt_nonneg (Fintype.card K)]

theorem population_le (A : Finset K) (y : K) : |population A y| ≤ 1 := by
  rw [population_eval]
  by_cases h : (∏ x ∈ A, (y-x)) = 0
  · simp [h,chi]
  rcases sq_eq_one_iff.mp (chi_sq h) with h|h <;> simp [h]

/-- Invert around a root of an even-degree polynomial. Removing this
root leaves an odd-degree model with one omitted affine term. -/
theorem distinct_weil (hs : SplitSerre K) : Adaptive.DistinctWeil K := by
  intro A ha
  rcases Nat.even_or_odd A.card with he|ho
  · obtain ⟨a,ha⟩ := ha
    let U := A.erase a
    let f (x : K) := (x-a)⁻¹
    have hi : Function.Injective f := fun x y h => sub_left_inj.mp (inv_injective h)
    let B := U.image f
    have hc : B.card + 1 = A.card := by
      unfold B U
      rw [card_image_of_injective _ hi,card_erase_add_one ha]
    have hb : Odd B.card := by rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega
    have hu : |population U a| ≤ 1 := population_le _ _
    have hp (x : K) (hx : x ≠ a) :
        population A x = population U a * population B (f x) := by
      rw [population_eval,population_eval,population_eval]
      have hv (y : K) (hy : y ∈ U) : x-y = (x-a)*((a-y)*(f x-f y)) := by
        have := sub_ne_zero.mpr hx
        have := sub_ne_zero.mpr (mem_erase.mp hy).1
        unfold f
        field_simp
        ring
      have hU : U.card+1 = A.card := card_erase_add_one ha
      rw [← mul_prod_erase A _ ha, prod_congr rfl hv,prod_mul_distrib,
        prod_mul_distrib,prod_const,← mul_assoc,mul_comm (x-a) ((x-a)^U.card),← pow_succ,hU]
      unfold B chi
      rw [prod_image hi.injOn,map_mul,map_mul,map_pow]
      obtain ⟨j,hj⟩ := he
      rw [hj,← two_mul,pow_mul,quadraticChar_sq_one (sub_ne_zero.mpr hx),one_pow,one_mul,Int.cast_mul]
    have ht : discrepancySum A = population U a * ∑ y ∈ univ.erase 0, population B y := by
      unfold discrepancySum
      rw [← add_sum_erase _ _ (mem_univ a),show population A a = 0 by
        rw [population_eval,prod_eq_zero ha (sub_self a)]; simp [chi],zero_add,mul_sum]
      apply sum_bij (fun x _ => f x)
      · exact fun x hx => mem_erase.mpr
          ⟨inv_ne_zero (sub_ne_zero.mpr (mem_erase.mp hx).1),mem_univ _⟩
      · exact fun _ _ _ _ h => hi h
      · intro y hy
        refine ⟨y⁻¹+a,mem_erase.mpr ⟨?_,mem_univ _⟩,by simp [f]⟩
        exact fun h => inv_ne_zero (mem_erase.mp hy).1 (add_right_cancel (h.trans (zero_add a).symm))
      exact fun x hx => hp x (mem_erase.mp hx).1
    have hd : (∑ y ∈ univ.erase 0, population B y) = discrepancySum B - population B 0 := by
      unfold discrepancySum
      rw [← add_sum_erase _ _ (mem_univ 0)]
      ring
    rw [ht,abs_mul,hd]
    have hq : 1 ≤ √(Fintype.card K) := Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
    refine (mul_le_of_le_one_left (abs_nonneg _) hu).trans ((abs_sub _ _).trans ?_)
    rw [← hc,Nat.cast_add,Nat.cast_one]
    linarith [odd_weil hs hb,population_le B 0]
  exact odd_weil hs ho

theorem paired_all {α : Type*} [Fintype α] [DecidableEq α] (X : α → K)
    (h : ∀ x, Even (univ.filter fun i => X i = x).card) : X ∈ paired K univ :=
  mem_filter.mpr ⟨mem_univ _,by simp,h⟩

/-- Discard even multiplicities, allowing one unit of error per discarded root. -/
theorem tuple_weil (hs : SplitSerre K) : TupleWeil K := by
  intro t X hx
  let S := univ.image X
  let m (x : K) := (univ.filter fun i => X i = x).card
  let A := S.filter fun x => Odd (m x)
  have sub : A ⊆ S := filter_subset _ _
  have ha : A.Nonempty := by
    by_contra h
    apply hx
    apply paired_all
    intro x
    change Even (m x)
    by_contra he
    have ho := Nat.not_even_iff_odd.mp he
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < m x from ho.pos)
    exact h ⟨x,mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_filter.mp hi⟩,ho⟩⟩
  have hz (y : K) (hy : y ∈ S) : wordSign X y = 0 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact prod_eq_zero hi (by simp [chi])
  have he (y : K) (hy : y ∉ S) : wordSign X y = population A y := by
    unfold wordSign population A
    simp_rw [show ∀ i, chi (X i-y) = tau K * chi (y-X i) from fun i => reverse_chi _ _]
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_mul,tau_sq,one_pow,one_mul,
      ← prod_fiberwise_of_maps_to' (show ∀ i ∈ univ, X i ∈ S from fun i hi =>
        mem_image_of_mem X hi) (fun x => chi (y-x)),prod_filter]
    refine prod_congr rfl fun x h => ?_
    rw [prod_const]
    have h2 := chi_sq (sub_ne_zero.mpr (show y ≠ x from fun e => hy (e.symm ▸ h)))
    change chi (y-x) ^ m x = _
    split
    · next ho => obtain ⟨k,hk⟩ := ho; rw [hk,pow_succ,pow_mul,h2,one_pow,one_mul]
    next ho =>
      obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp ho
      rw [hk,← two_mul,pow_mul,h2,one_pow]
  have hd : (∑ y, wordSign X y) = discrepancySum A - ∑ y ∈ S \ A, population A y := by
    have za : ∑ y ∈ A, population A y = 0 := sum_eq_zero fun y hy =>
      prod_eq_zero hy (by simp [chi])
    have zs : ∑ y ∈ S, wordSign X y = 0 := sum_eq_zero hz
    unfold discrepancySum
    rw [← sum_sdiff (subset_univ S),zs,add_zero,← sum_sdiff (f := population A) (subset_univ S),
      sum_congr rfl (show ∀ y ∈ univ \ S, wordSign X y = population A y from fun y h =>
        he y (mem_sdiff.mp h).2),← sum_sdiff sub,za]
    ring
  have hb : |∑ y ∈ S \ A, population A y| ≤ ((S \ A).card : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun y _ => population_le A y)).trans ?_)
    simp
  have hc : (A.card : ℝ) + (S \ A).card ≤ 2*t := by
    have h : S.card ≤ 2*t := card_image_le.trans (by simp)
    exact_mod_cast (show A.card + (S \ A).card ≤ 2*t by
      rw [card_sdiff_of_subset sub]; have := card_le_card sub; omega)
  have hq : 1 ≤ √(Fintype.card K) := Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  rw [hd]
  refine (abs_sub _ _).trans ?_
  linarith [distinct_weil hs A ha,mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (Fintype.card K)),
    mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) (S \ A).card)]

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Cuts
