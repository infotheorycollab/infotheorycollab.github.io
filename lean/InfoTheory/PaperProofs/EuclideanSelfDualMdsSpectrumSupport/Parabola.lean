module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Barriers
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Covering
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum

open Finset Real
open scoped ComplexConjugate Classical

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def pair (χ φ : AddChar K ℂ) : AddChar (K × K) ℂ where
  toFun p := χ p.1 * φ p.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' p q := by simp [AddChar.map_add_eq_mul]; ring

omit [Fintype K] [DecidableEq K] in
@[simp] theorem pair_apply (χ φ : AddChar K ℂ) (p : K × K) :
    pair χ φ p = χ p.1 * φ p.2 := rfl

omit [DecidableEq K] in
theorem pair_sum (f : AddChar (K × K) ℂ → ℂ) :
    ∑ ψ, f ψ = ∑ φ : AddChar K ℂ, ∑ χ : AddChar K ℂ, f (pair χ φ) := by
  let F := fun p : AddChar K ℂ × AddChar K ℂ => pair p.2 p.1
  have hb : Function.Bijective F := by
    apply (Fintype.bijective_iff_injective_and_card F).mpr
    refine ⟨?_,by simp [Fintype.card_prod]⟩
    intro p q h
    apply Prod.ext
    · ext y
      simpa [F] using DFunLike.congr_fun h (0,y)
    · ext x
      simpa [F] using DFunLike.congr_fun h (x,0)
  rw [← Equiv.sum_comp (Equiv.ofBijective F hb) f, Fintype.sum_prod_type]
  rfl

omit [DecidableEq K] in
/-- Complete quadratic sum by autocorrelation. For any nonzero translation
the phase difference is a nontrivial character times a constant. -/
theorem parabola_gauss (χ φ : AddChar K ℂ) (hφ : φ ≠ 0) (h2 : (2 : K) ≠ 0)
    {c : K} (hc : c ≠ 0) :
    ‖∑ x : K, χ (c*x) * φ (c*x^2)‖ = √(Fintype.card K) := by
  let f : K → ℂ := fun x => χ (c*x) * φ (c*x^2)
  have hcorr (u : K) (hu : u ≠ 0) : ∑ x : K, f (u+x) * conj (f x) = 0 := by
    have he (x : K) : f (u+x) * conj (f x) = f u * φ ((2*c*u)*x) := by
      unfold f
      rw [map_mul (starRingEnd ℂ), ← χ.inv_apply_eq_conj, ← φ.inv_apply_eq_conj,
        ← χ.map_neg_eq_inv, ← φ.map_neg_eq_inv, mul_mul_mul_comm,
        ← χ.map_add_eq_mul, ← φ.map_add_eq_mul, show c*(u+x) + -(c*x) = c*u by ring,
        show c*(u+x)^2 + -(c*x^2) = c*u^2 + (2*c*u)*x by ring,
        φ.map_add_eq_mul, mul_assoc (χ _)]
    simp_rw [he, ← mul_sum]
    have h := Equiv.sum_comp (Equiv.mulLeft₀ (2*c*u) (mul_ne_zero (mul_ne_zero h2 hc) hu)) φ
    rw [show ∑ x : K, φ (2*c*u*x) = 0 from h.trans (AddChar.sum_eq_zero_iff_ne_zero.mpr hφ),mul_zero]
  have hprod : (∑ x, f x) * conj (∑ x, f x) = (Fintype.card K : ℂ) := by
    calc
      _ = ∑ x : K, ∑ u : K, f (u+x) * conj (f x) := by
        rw [map_sum, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_mul, show ∑ u : K, f (u+x) = ∑ u : K, f u from Equiv.sum_comp (Equiv.addRight x) f]
      _ = _ := by
        rw [sum_comm, sum_eq_single_of_mem 0 (mem_univ _) (fun u _ hu => hcorr u hu)]
        simp only [zero_add, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp [f, χ.norm_apply, φ.norm_apply]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_natCast,
    Complex.ofReal_inj] at hprod
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hprod)

omit [DecidableEq K] in
theorem target_gauss (χ φ : AddChar K ℂ) (hφ : φ ≠ 0) (h2 : (2 : K) ≠ 0) (a : K) :
    ‖∑ u : K, pair χ φ (-(u,a-u^2))‖ = √(Fintype.card K) := by
  have he (u : K) : pair χ φ (-(u,a-u^2)) = φ (-a) * ((-χ) u * φ (u^2)) := by
    simp only [pair_apply,Prod.fst_neg,Prod.snd_neg,AddChar.neg_apply,
      show -(a-u^2) = -a + u^2 by ring, AddChar.map_add_eq_mul]
    ring
  simp_rw [he, ← mul_sum, norm_mul, φ.norm_apply, one_mul]
  simpa using parabola_gauss (-χ) φ hφ h2 one_ne_zero

/-- If no k-subset hits the target parabola, the total must be bounded by
the nontrivial vertical Fourier modes. The ambient point set can be arbitrary. -/
theorem parabola_missing (T : Finset (K × K)) (k : ℕ) (a : K) (h2 : (2 : K) ≠ 0)
    (ha : ∀ u, count T k (u,a-u^2) = 0)
    (B : ℝ) (hb : ∀ χ φ : AddChar K ℂ, φ ≠ 0 → ‖coeff T k (pair χ φ)‖ ≤ B) :
    (T.card.choose k : ℝ) ≤ √(Fintype.card K) * ((Fintype.card K : ℝ) - 1) * B := by
  let f (φ χ : AddChar K ℂ) :=
    (∑ u : K, pair χ φ (-(u,a-u^2))) * coeff T k (pair χ φ)
  have hs : ∑ φ, ∑ χ, f φ χ = 0 := by
    unfold f
    simp_rw [sum_mul]
    rw [show (∑ φ : AddChar K ℂ, ∑ χ : AddChar K ℂ, ∑ u : K,
        pair χ φ (-(u,a-u^2)) * coeff T k (pair χ φ)) =
      ∑ u : K, ∑ φ : AddChar K ℂ, ∑ χ : AddChar K ℂ,
        pair χ φ (-(u,a-u^2)) * coeff T k (pair χ φ) by
      rw [sum_comm (s := univ) (t := univ) (f := fun u φ => ∑ χ : AddChar K ℂ,
        pair χ φ (-(u,a-u^2)) * coeff T k (pair χ φ))]
      exact sum_congr rfl fun _ _ => sum_comm]
    apply sum_eq_zero
    intro u _
    rw [← pair_sum (fun ψ => ψ (-(u,a-u^2)) * coeff T k ψ), ← inversion, ha, Nat.cast_zero, mul_zero]
  have hz : ∑ χ, f 0 χ = (Fintype.card K : ℂ) * T.card.choose k := by
    rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · simp [f,coeff]
    intro χ _ hχ
    have h : ∑ u : K, χ (-u) = 0 :=
      Equiv.sum_comp (Equiv.neg K) χ |>.trans (AddChar.sum_eq_zero_iff_ne_zero.mpr hχ)
    simp [f,h]
  rw [← sum_erase_add _ _ (mem_univ (0 : AddChar K ℂ)),hz] at hs
  have h : ‖∑ φ ∈ univ.erase (0 : AddChar K ℂ), ∑ χ, f φ χ‖ ≤
      ∑ _φ ∈ univ.erase (0 : AddChar K ℂ), ∑ _χ : AddChar K ℂ, √(Fintype.card K) * B := by
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun φ hφ => (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
    unfold f
    rw [norm_mul, target_gauss χ φ (mem_erase.mp hφ).1 h2]
    exact mul_le_mul_of_nonneg_left (hb χ φ (mem_erase.mp hφ).1) (by positivity)
  rw [eq_neg_of_add_eq_zero_left hs, norm_neg, norm_mul, Complex.norm_natCast,
    Complex.norm_natCast, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_erase_of_mem (mem_univ _),card_univ,AddChar.card_eq, Nat.cast_sub
    (show 1 ≤ Fintype.card K from Fintype.card_pos), Nat.cast_one] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card K by exact_mod_cast Fintype.card_pos)
  exact h.trans_eq (by ring)


omit [Field K] [Fintype K] [DecidableEq K] in
theorem amgm_product (T : Finset K) (hT : 0 < T.card) (f : K → ℂ) (B : ℝ)
    (hs : ∑ x ∈ T, ‖f x‖ ^ 2 ≤ T.card * B) :
    ‖∏ x ∈ T, f x‖ ≤ B ^ ((T.card : ℝ) / 2) := by
  have ha := Real.geom_mean_le_arith_mean T (fun _ => 1) (fun x => ‖f x‖ ^ 2)
    (by simp) (by simp [hT]) (by intro i _; positivity)
  simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one, prod_pow,
    ← norm_prod] at ha
  have hb := ha.trans ((div_le_iff₀ (by positivity)).mpr (hs.trans_eq (mul_comm _ _)))
  have hp := Real.rpow_le_rpow (by positivity) hb (show 0 ≤ (T.card : ℝ) / 2 by positivity)
  rw [← Real.rpow_mul (by positivity), inv_mul_eq_div, div_right_comm,
    div_self (by exact_mod_cast hT.ne' : (T.card : ℝ) ≠ 0), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (norm_nonneg _)] at hp
  exact hp

omit [DecidableEq K] in
theorem parabola_moments (χ φ : AddChar K ℂ) (hφ : φ ≠ 0) (h2 : (2 : K) ≠ 0)
    (z : ℂ) (hz : ‖z‖ = 1) :
    let f := fun x : K => pair χ φ (x,x^2) * z
    ‖∑ x, f x‖ = √(Fintype.card K) ∧ ‖∑ x, f x ^ 2‖ = √(Fintype.card K) := by
  intro f
  constructor
  · unfold f
    rw [← sum_mul,norm_mul,hz,mul_one]
    simpa using parabola_gauss χ φ hφ h2 one_ne_zero
  have he (x : K) : f x ^ 2 = χ (2*x) * φ (2*x^2) * z^2 := by
    simp only [f,pair_apply,two_mul,AddChar.map_add_eq_mul,sq]
    ring
  simp_rw [he,← sum_mul,norm_mul,norm_pow,hz,one_pow,mul_one]
  exact parabola_gauss χ φ hφ h2 h2

omit [Field K] [DecidableEq K] in
theorem unit_second_moment (f : K → ℂ) (hf : ∀ x, ‖f x‖ = 1)
    (h1 : ‖∑ x, f x‖ = √(Fintype.card K)) (h2 : ‖∑ x, f x^2‖ = √(Fintype.card K)) :
    ∑ x, (1 + 2 * (f x).re)^2 ≤ 3 * ((Fintype.card K : ℝ) + 2 * √(Fintype.card K)) := by
  have he (x : K) : (1 + 2 * (f x).re)^2 = 3 + 4 * (f x).re + 2 * (f x^2).re := by
    have hn := Complex.normSq_eq_norm_sq (f x)
    rw [hf,one_pow,Complex.normSq_apply] at hn
    rw [sq (f x),Complex.mul_re]
    nlinarith
  simp_rw [he,sum_add_distrib,← mul_sum,← Complex.re_sum]
  rw [sum_const,card_univ,nsmul_eq_mul]
  linarith [Complex.re_le_norm (∑ x, f x),Complex.re_le_norm (∑ x, f x^2)]

omit [Field K] in
theorem phase_bounds (T : Finset K) (hT : 0 < T.card)
    (f : K → ℂ) (hf : ∀ x, ‖f x‖ = 1)
    (h1 : ‖∑ x, f x‖ = √(Fintype.card K)) (h2 : ‖∑ x, f x^2‖ = √(Fintype.card K)) :
    ‖∏ x ∈ T, (1 + f x)‖ ≤
      min ((1 + √(3 * ((Fintype.card K : ℝ) + 2 * √(Fintype.card K)) / T.card)) ^
        ((T.card : ℝ)/2))
        ((2 * ((Fintype.card K : ℝ) + √(Fintype.card K)) / T.card) ^ ((T.card : ℝ)/2)) := by
  let Q := (Fintype.card K : ℝ)
  let b := 3 * (Q + 2 * √Q)
  let g := fun x => 1 + 2 * (f x).re
  have he (x : K) : ‖1 + f x‖ ^ 2 = 1 + g x := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    simp [g,hf]
    ring
  have ht : 0 < (T.card : ℝ) := by exact_mod_cast hT
  apply le_min
  · apply amgm_product T hT
    simp_rw [he,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
    have hs : (∑ x ∈ T, g x) ^ 2 ≤ (T.card : ℝ) * b := by
      have h := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) g
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul,mul_one] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ ht.le)
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => sq_nonneg _)).trans
        (unit_second_moment f hf h1 h2)
    have hb : 0 ≤ b := by unfold b Q; positivity
    have hu : ∑ x ∈ T, g x ≤ T.card * √(b/T.card) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      exact hs.trans_eq (by field_simp)
    rw [mul_add,mul_one]
    exact add_le_add le_rfl hu
  · apply amgm_product T hT
    have hc : ‖∑ x ∈ Tᶜ, f x‖ ≤ Q - T.card := by
      apply (norm_sum_le _ _).trans
      simp [Q,hf,card_compl,Nat.cast_sub (card_le_univ T)]
    have hl : ‖∑ x ∈ T, f x‖ ≤ √Q + (Q - T.card) := by
      rw [show ∑ x ∈ T, f x = ∑ x, f x - ∑ x ∈ Tᶜ, f x by rw [← sum_add_sum_compl T,add_sub_cancel_right]]
      exact (norm_sub_le _ _).trans (add_le_add h1.le hc)
    have hu := (Complex.re_le_norm _).trans hl
    simp_rw [he,g,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,← Complex.re_sum]
    rw [mul_div_cancel₀ _ ht.ne']
    unfold Q at hu
    linarith


open Polynomial

section Algebra

omit [Fintype K]

omit [DecidableEq K] in
theorem nodal_previous (S : Finset K) :
    (X * Lagrange.nodal S id).coeff S.card = -∑ x ∈ S, x := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp
  have h := card_pos.mpr hs
  rw [show S.card = S.card - 1 + 1 by omega,coeff_X_mul,Lagrange.nodal_eq,
    prod_X_sub_C_coeff_card_pred S id h]
  rfl

theorem nodal_second (S : Finset K) :
    2 * (X * (X * Lagrange.nodal S id)).coeff S.card =
      (∑ x ∈ S, x)^2 - ∑ x ∈ S, x^2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha,coeff_X_mul,Lagrange.nodal_eq,prod_insert ha,id_eq,
      ← Lagrange.nodal_eq,sub_mul,mul_sub,show X * (C a * Lagrange.nodal S id) =
        C a * (X * Lagrange.nodal S id) by ring, coeff_sub, coeff_C_mul, nodal_previous,
      sum_insert ha,sum_insert ha]
    linear_combination ih

/-- Exact description by the two leading coefficient constraints. -/
def QuadraticTwist (k : ℕ) (η : K) (f : K[X]) : Prop :=
  f.natDegree ≤ k+1 ∧ f.coeff k = 0 ∧ f.coeff (k+1) = η * f.coeff (k-1)

theorem quadratic_avoid {T : Finset K} {k : ℕ} (hk : 1 ≤ k) (h2 : (2 : K) ≠ 0)
    {η : K} (hη : η ≠ 0) (hc : FiniteColumns T k (QuadraticTwist k η))
    {S : Finset K} (hs : S ∈ T.powersetCard k) :
    ∑ x ∈ S, x^2 ≠ -2 * η⁻¹ - (∑ x ∈ S, x)^2 := by
  intro he
  obtain ⟨hsub,hS⟩ := mem_powersetCard.mp hs
  let u := ∑ x ∈ S, x
  let g := Lagrange.nodal S id
  let f := (X + C u) * g
  have hdeg : g.natDegree = k := Lagrange.natDegree_nodal.trans hS
  have hg : g.coeff k = 1 := by rw [← hdeg]; exact Lagrange.nodal_monic
  have hp : (X * g).coeff k = -u := by rw [← hS]; exact nodal_previous S
  have hf : f.coeff (k+1) = 1 := by
    unfold f
    rw [add_mul,coeff_add,coeff_X_mul,coeff_C_mul,hg,
      coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < k+1)]
    simp
  have ht : QuadraticTwist k η f := by
    refine ⟨natDegree_mul_le.trans ?_,?_,?_⟩
    · rw [hdeg,natDegree_X_add_C,add_comm]
    · unfold f
      rw [add_mul,coeff_add,coeff_C_mul,hg,hp,mul_one,neg_add_cancel]
    · rw [hf]
      have hprev : g.coeff (k-1) = -u := by
        rw [← coeff_X_mul,Nat.sub_add_cancel hk,hp]
      have hnext : 2 * (X * g).coeff (k-1) = u^2 - (-2 * η⁻¹ - u^2) := by
        have h := nodal_second S
        rw [he,hS] at h
        rw [show k = k-1+1 by omega,coeff_X_mul] at h
        exact h
      unfold f
      rw [add_mul,coeff_add,coeff_C_mul,hprev]
      apply mul_left_cancel₀ h2
      have heq : 1 = η * η⁻¹ := (mul_inv_cancel₀ hη).symm
      linear_combination -η * hnext + 2 * heq
  have hu := hc _ ht (fun hz => by rw [hz,coeff_zero] at hf; exact zero_ne_one hf)
  have hl : S.card ≤ (T.filter fun a => f.eval a = 0).card := by
    apply card_le_card
    intro x hx
    refine mem_filter.mpr ⟨hsub hx,?_⟩
    unfold f g
    rw [eval_mul,show eval x (Lagrange.nodal S id) = 0 from Lagrange.eval_nodal_at_node (v := id) hx,mul_zero]
  omega
end Algebra

def liftParabola (x : K) := (x,x^2)

omit [Fintype K] in
theorem quadratic_target_empty {T : Finset K} {k : ℕ} (hk : 1 ≤ k) (h2 : (2 : K) ≠ 0)
    {η : K} (hη : η ≠ 0) (hc : FiniteColumns T k (QuadraticTwist k η)) (u : K) :
    count (T.image liftParabola) k (u,-2 * η⁻¹ - u^2) = 0 := by
  unfold count
  rw [card_eq_zero]
  by_contra h
  obtain ⟨R,hR⟩ := nonempty_iff_ne_empty.mpr h
  obtain ⟨hr,he⟩ := mem_filter.mp hR
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hr
  let S := R.image Prod.fst
  have hi : S.image liftParabola = R := by
    unfold S
    rw [image_image]
    apply image_congr (g := id) (s := R) ?_ |>.trans image_id
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp (hsub hp)
    rfl
  have hinj : Function.Injective (liftParabola (K := K)) := fun _ _ h => congrArg Prod.fst h
  rw [← hi, card_image_of_injective _ hinj] at hcard
  have ht : S ⊆ T := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hsub hp)
    exact hx
  rw [← hi,sum_image hinj.injOn] at he
  have hu : ∑ x ∈ S, x = u := by simpa [liftParabola] using congrArg (AddMonoidHom.fst K K) he
  apply quadratic_avoid hk h2 hη hc (mem_powersetCard.mpr ⟨ht,hcard⟩)
  rw [hu]
  simpa [liftParabola] using congrArg (AddMonoidHom.snd K K) he


/-- The finite character inequality of Theorem 3(c) after imposing the MDS
condition. Both branches are valid simultaneously. -/
theorem quadratic_exact {T : Finset K} {k : ℕ} (hk : 1 ≤ k) (h2 : (2 : K) ≠ 0)
    (hn : T.card ≤ 2*k) (hl : 2*k ≤ T.card + 1)
    {η : K} (hη : η ≠ 0) (hc : FiniteColumns T k (QuadraticTwist k η)) :
    let q := (Fintype.card K : ℝ)
    let N := (T.card : ℝ)
    (T.card.choose k : ℝ) ≤ √q * (q - 1) *
      min ((1 + √(3 * (q + 2 * √q) / N)) ^ (N / 2)) ((2 * (q + √q) / N) ^ (N / 2)) := by
  intro q N
  have hinj : Function.Injective (liftParabola (K := K)) := fun _ _ h => congrArg Prod.fst h
  have ht : 0 < T.card := by omega
  have he := parabola_missing _ _ _ h2 (quadratic_target_empty hk h2 hη hc)
  rw [card_image_of_injective _ hinj] at he
  apply he
  intro χ φ hφ
  apply coeff_le _ _ (by rw [card_image_of_injective _ hinj]; omega)
  intro z hz
  rw [prod_image hinj.injOn]
  have hm := parabola_moments χ φ hφ h2 z hz
  exact phase_bounds T ht (fun x => pair χ φ (x,x^2) * z)
    (fun x => by rw [norm_mul, (pair χ φ).norm_apply, hz, one_mul]) hm.1 hm.2

/-- The linear term and the logarithmic correction in the quadratic bound.
We majorize the logarithm by its tangent at 4 and the square root by its
tangent at 9. Equality in both estimates would force the prefactor to be 1. -/
theorem quadratic_log {N Q A : ℝ} (hN : 0 < N) (hQ : 0 < Q) (hA : 1 < A)
    (hb : (2 : ℝ) ^ N ≤ A * (1 + √(3 * Q / N)) ^ (N / 2)) :
    N < Q / 3 + (16 / 3) * log A := by
  let y := √(3 * Q / N)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y ^ 2 * N = 3 * Q := by
    unfold y
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hN.ne']
  have ha : 0 < A := by linarith
  have hl := Real.log_le_log (by positivity) hb
  change log ((2:ℝ)^N) ≤ log (A * (1+y)^(N/2)) at hl
  rw [log_rpow (by positivity),log_mul (by positivity) (by positivity),log_rpow (by positivity)] at hl
  have hlog := log_le_sub_one_of_pos (show 0 < (1+y)/2^2 by positivity)
  rw [log_div (by positivity) (by positivity),log_pow] at hlog
  norm_num at hlog
  by_cases he : y = 3
  · rw [he] at hy2
    linarith [Real.log_pos hA]
  have ht := mul_pos hN (sq_pos_of_ne_zero (sub_ne_zero.mpr he))
  linarith [mul_le_mul_of_nonneg_left hlog hN.le]

/-- Theorem 3(c), analytic rate-one-half ceiling, valid already for q ≥ 3. -/
theorem quadratic_bound {T : Finset K} {k : ℕ} (hk : 1 ≤ k) (h2 : (2 : K) ≠ 0)
    (hq : 3 ≤ Fintype.card K) (hn : T.card ≤ 2*k) (hl : 2*k ≤ T.card + 1)
    {η : K} (hη : η ≠ 0) (hc : FiniteColumns T k (QuadraticTwist k η)) :
    let q := (Fintype.card K : ℝ)
    (2*k : ℝ) < (q + 2*√q)/3 + 1 + (16/3) * log (√q * (q-1) * (2*k + 1)) ∧
      (q + 2*√q)/3 + 1 + (16/3) * log (√q * (q-1) * (2*k + 1)) ≤
      (q + 2*√q)/3 + 1 + (16/3) * log (√q * (q-1) * (q + 2)) := by
  intro q
  have hq' : 3 ≤ q := by unfold q; exact_mod_cast hq
  have hp : 1 < √q := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hp' : 1 < √q * (q-1) := one_lt_mul_of_lt_of_le hp (by linarith)
  have hn' : (T.card : ℝ) ≤ 2*k := by exact_mod_cast hn
  have hl' : (2*k : ℝ) ≤ T.card + 1 := by exact_mod_cast hl
  have ht : (T.card : ℝ) ≤ q := by unfold q; exact_mod_cast card_le_univ T
  have hb : 1 < √q * (q-1) * (2*k + 1 : ℝ) :=
    one_lt_mul_of_lt_of_le hp' (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hm : T.card.choose (T.card/2) = T.card.choose k := by
    by_cases he : T.card / 2 = k
    · rw [he]
    exact Nat.choose_symm_of_eq_add (by omega)
  have hg := middle_lower T.card
  rw [hm] at hg
  have he := quadratic_exact hk h2 hn hl hη hc
  have hB : (T.card.choose k : ℝ) ≤ √q * (q-1) *
      (1 + √(3 * (q + 2 * √q) / T.card)) ^ ((T.card : ℝ) / 2) :=
    he.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))
  have ht' : 0 < (T.card : ℝ) := by exact_mod_cast show 0 < T.card by omega
  have hN := quadratic_log ht' (show 0 < q + 2*√q by linarith) hb (by
    rw [Real.rpow_natCast]
    refine hg.trans ?_
    rw [mul_assoc (√q * (q-1)), mul_left_comm]
    exact mul_le_mul (by linarith) hB (by positivity) (by positivity))
  constructor
  · linarith
  have hu := Real.log_le_log (show 0 < √q * (q-1) * (2*k + 1 : ℝ) by linarith)
    (mul_le_mul_of_nonneg_left (show (2*k + 1 : ℝ) ≤ q+2 by linarith) (by linarith))
  linarith


/-- Interface to the exact integer checks, with any upward rounding of 2√q. -/
theorem quadratic_integer_bound {T : Finset K} {k : ℕ} (hk : 1 ≤ k) (h2 : (2 : K) ≠ 0)
    (hn : T.card ≤ 2*k) (hl : 2*k ≤ T.card + 1)
    {η : K} (hη : η ≠ 0) (hc : FiniteColumns T k (QuadraticTwist k η))
    (r : ℕ) (hr : 2 * √(Fintype.card K) ≤ r) :
    let q := Fintype.card K
    let N := T.card
    (N.choose k)^2 * N^N ≤ q * (q-1)^2 * (2*q + r)^N := by
  intro q N
  have hq : 1 ≤ q := Fintype.card_pos
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hN : 0 < N := by unfold N; omega
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  let x := 2 * ((q : ℝ) + √q) / N
  have hx : 0 ≤ x := by unfold x; positivity
  have hs : (N.choose k : ℝ) ≤ √q * ((q : ℝ)-1) * x ^ ((N : ℝ)/2) :=
    (quadratic_exact hk h2 hn hl hη hc).trans (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr hq')))
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2)
    (show 0 ≤ (N : ℝ)^N by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hx,
    Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.rpow_natCast,
    mul_assoc, ← mul_pow] at hb
  have hxr : x * N ≤ 2 * (q : ℝ) + r := by
    unfold x
    rw [div_mul_cancel₀ _ hN'.ne']
    change 2 * √q ≤ r at hr
    linarith
  have ht := hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hx hN'.le) hxr N) (by positivity))
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hq] at ht
  exact_mod_cast ht

theorem quadratic_large_real (q n : ℝ) (hq : 150 ≤ q) (hn : 2 ≤ n) (hnq : n ≤ q) :
    (q + 2*√q)/3 + 1 + (16/3) * log (√q * (q-1) * (n+1)) < q - √q := by
  have hq' : 0 < q := by linarith
  have hs : √q ≤ q / 12 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hq'.le]
    nlinarith
  have hlog := Real.log_le_sub_one_of_pos (show 0 < q/2^7 by positivity)
  rw [log_div hq'.ne' (by norm_num),log_pow] at hlog
  norm_num at hlog
  have hl : log (√q * (q-1) * (n+1)) ≤ log (√q * q^2) := by
    apply Real.log_le_log (mul_pos (mul_pos (sqrt_pos.mpr hq') (by linarith)) (by linarith))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    nlinarith
  rw [log_mul (sqrt_pos.mpr hq').ne' (by positivity),log_sqrt hq'.le,log_pow] at hl
  norm_num at hl
  linarith [Real.log_two_lt_d9]

/-- The analytic part of the quadratic-twist Weil-gap exclusion. -/
theorem quadratic_large {T : Finset K} {k : ℕ} (hk : 1 ≤ k) (h2 : (2 : K) ≠ 0)
    (hq : 150 ≤ Fintype.card K) (hn : T.card ≤ 2*k) (hl : 2*k ≤ T.card + 1)
    (hgap : 2*k < Fintype.card K + 1)
    {η : K} (hη : η ≠ 0) (hc : FiniteColumns T k (QuadraticTwist k η)) :
    (2*k : ℝ) < Fintype.card K - √(Fintype.card K) := by
  exact (quadratic_bound hk h2 (by omega) hn hl hη hc).1.trans (quadratic_large_real _ _
    (by exact_mod_cast hq) (by exact_mod_cast show 2 ≤ 2*k by omega)
    (by exact_mod_cast show 2*k ≤ Fintype.card K by omega))


/-- Weight formulation of the MDS condition for a dimension-k evaluation
encoder. There are 2k columns, with multipliers v on T and m extra columns.
The weight condition already forces injectivity if the encoding is linear.
Allowing arbitrary extra coordinates only strengthens the converse. -/
def RateHalfMDS (T : Finset K) (k : ℕ) (V : K[X] → Prop) (v : K → K)
    {m : ℕ} (extra : K[X] → Fin m → K) : Prop :=
  T.card + m = 2*k ∧ ∀ f, V f → f ≠ 0 →
    k+1 ≤ (T.filter fun x => v x * f.eval x ≠ 0).card +
      (univ.filter fun j => extra f j ≠ 0).card

omit [Fintype K] in
theorem RateHalfMDS.columns {T : Finset K} {k m : ℕ} {V : K[X] → Prop} {v : K → K}
    {extra : K[X] → Fin m → K} (hc : RateHalfMDS T k V v extra) : FiniteColumns T k V := by
  intro f hf hne
  have h := hc.2 f hf hne
  have hm : (univ.filter fun j => extra f j ≠ 0).card ≤ m := by
    simpa using card_le_univ (univ.filter fun j => extra f j ≠ 0)
  have hl : (T.filter fun x => v x * f.eval x ≠ 0).card ≤
      (T.filter fun x => f.eval x ≠ 0).card := by
    apply card_le_card
    intro x hx
    obtain ⟨ht,hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ht,fun hz => hx (by rw [hz,mul_zero])⟩
  have hs := card_filter_add_card_filter_not (s := T) (fun x => f.eval x = 0)
  change (T.filter fun x => f.eval x = 0).card +
    (T.filter fun x => f.eval x ≠ 0).card = T.card at hs
  have ht := hc.1
  omega

/-- Theorem 3(c), analytic bounds directly in terms of the MDS encoder. -/
theorem quadratic_mds {T : Finset K} {k m : ℕ} {v : K → K}
    {extra : K[X] → Fin m → K} (hm : m ≤ 1) (hk : 1 ≤ k)
    (h2 : (2 : K) ≠ 0) (hq : 3 ≤ Fintype.card K) {η : K} (hη : η ≠ 0)
    (hc : RateHalfMDS T k (QuadraticTwist k η) v extra) :
    let q := (Fintype.card K : ℝ)
    (2*k : ℝ) < (q + 2*√q)/3 + 1 + (16/3) * log (√q * (q-1) * (2*k + 1)) ∧
      (q + 2*√q)/3 + 1 + (16/3) * log (√q * (q-1) * (2*k + 1)) ≤
      (q + 2*√q)/3 + 1 + (16/3) * log (√q * (q-1) * (q + 2)) := by
  have ht := hc.1
  exact quadratic_bound hk h2 hq (by omega) (by omega) hη hc.columns

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum
