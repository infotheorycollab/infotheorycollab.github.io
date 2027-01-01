module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Square
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
noncomputable section
open Finset
open scoped Classical

/-- Standard zeta data over a field of size t². The coefficient formula
is the product P(T) · ∑ᵢ Tⁱ · ∑ⱼ t²ʲ Tʲ. -/
structure ZetaData (g : ℕ) (t : ℝ) where
  c : ℕ → ℝ
  constant : c 0 = 1
  weil : ∀ j ≤ 2*g, |c j| ≤ (2*g).choose j * t^j
  divisors : ℕ
  coefficient : (divisors:ℝ) =
    ∑ p ∈ ((range g ×ˢ range g).filter fun p => p.1+p.2 < g), c p.1 * t^(2*p.2)
  classes : ℕ
  lower : (t-1)^(2*g) ≤ (classes:ℝ)
  effective : Fin divisors → Fin classes

def zetaCost (g : ℕ) : ℝ := (g:ℝ)^2 * 2^(2*g)
def densityCost (g : ℕ) : ℝ := 2*(zetaCost g + 2*(g:ℝ))

variable {g : ℕ} {t : ℝ}

theorem zeta_coefficient (Z : ZetaData g t) (hg : 2 ≤ g) (ht : 1 ≤ t) :
    |(Z.divisors:ℝ)-t^(2*g-2)| ≤ zetaCost g * t^(2*g-3) := by
  let S := (range g ×ˢ range g).filter fun p => p.1+p.2 < g
  let f (p : ℕ × ℕ) := Z.c p.1 * t^(2*p.2)
  let a : ℕ × ℕ := (0,g-1)
  have ha : a ∈ S := by simp [S,a]; omega
  have hf : f a = t^(2*g-2) := by
    change Z.c 0*t^(2*(g-1)) = _
    rw [Z.constant, one_mul, show 2*(g-1)=2*g-2 by omega]
  have he : (Z.divisors:ℝ) - t^(2*g-2) = ∑ p ∈ S.erase a, f p := by
    rw [Z.coefficient, ← hf]
    exact sub_eq_of_eq_add (sum_erase_add S f ha).symm
  have hp : 0 < t := by linarith
  have hb (p : ℕ × ℕ) (h : p ∈ S.erase a) : |f p| ≤ 2^(2*g)*t^(2*g-3) := by
    obtain ⟨hne,hm⟩ := mem_erase.mp h
    have hsum := (mem_filter.mp hm).2
    have hex : p.1 + 2*p.2 ≤ 2*g-3 := by
      have hneq : p.1 ≠ 0 ∨ p.2 ≠ g-1 := by
        by_contra! he'
        exact hne (Prod.ext he'.1 he'.2)
      omega
    rw [show f p = Z.c p.1 * t^(2*p.2) by rfl, abs_mul, abs_of_pos (by positivity : 0 < t^(2*p.2))]
    refine (mul_le_mul_of_nonneg_right (Z.weil _ (by omega : p.1 ≤ 2*g)) (by positivity)).trans ?_
    rw [mul_assoc, ← pow_add]
    exact mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow (2*g) p.1) (pow_le_pow_right₀ ht hex)
      (by positivity) (by positivity)
  have hc : (S.erase a).card ≤ g*g := by
    refine (card_le_card ((erase_subset _ _).trans (filter_subset _ _))).trans_eq ?_
    rw [card_product, card_range]
  rw [he]
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hb)).trans ?_
  rw [sum_const, nsmul_eq_mul, zetaCost, sq, mul_assoc ((g:ℝ)*g)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

lemma jacobian_low (Z : ZetaData g t) (hg : 2 ≤ g) (ht : 4*(g:ℝ) ≤ t) :
    t^(2*g) - 2*g*t^(2*g-1) ≤ (Z.classes:ℝ) := by
  have hg' : 2 ≤ (g:ℝ) := by exact_mod_cast hg
  have ht' : 0 < t := by linarith
  have hu : -2 ≤ -(1:ℝ)/t := (le_div_iff₀ ht').mpr (by linarith)
  have h := mul_le_mul_of_nonneg_right (one_add_mul_le_pow hu (2*g)) (pow_nonneg ht'.le (2*g))
  rw [← mul_pow, add_mul 1 _ t, one_mul, div_mul_cancel₀ _ ht'.ne', ← sub_eq_add_neg] at h
  refine le_trans (le_of_eq ?_) (h.trans Z.lower)
  push_cast
  nth_rw 1 [show t^(2*g)=t^(2*g-1)*t by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  rw [show t^(2*g)=t^(2*g-1)*t by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  field_simp
  ring

/-- Lemma 1. The image of the effective divisor class map is the theta
locus. The estimate also holds for the full divisor count. -/
theorem theta_density (Z : ZetaData g t) (hg : 2 ≤ g) (ht : 4*(g:ℝ) ≤ t) :
    (univ.image Z.effective).card ≤ Z.divisors ∧
    |(Z.divisors:ℝ)-t^(2*g-2)| ≤ zetaCost g * t^(2*g-3) ∧
    (Z.divisors:ℝ)*t^2 ≤ (Z.classes:ℝ)*(1+densityCost g/t) := by
  have hg' : 2 ≤ (g:ℝ) := by exact_mod_cast hg
  have ht' : 1 ≤ t := by linarith
  have hp : 0 < t := by linarith
  have hc := zeta_coefficient Z hg ht'
  refine ⟨by simpa using card_image_le (s := univ) (f := Z.effective), hc, ?_⟩
  have h := mul_le_mul_of_nonneg_right (abs_le.mp hc).2 (sq_nonneg t)
  rw [sub_mul, mul_assoc, ← pow_add, ← pow_add, show 2*g-2+2=2*g by omega,
    show 2*g-3+2=2*g-1 by omega] at h
  have hj := jacobian_low Z hg ht
  have hh : t^(2*g) ≤ 2*(Z.classes:ℝ) := by
    have he : t^(2*g-1)*t = t^(2*g) := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    linarith [mul_le_mul_of_nonneg_right ht (pow_nonneg hp.le (2*g-1))]
  have hx : (zetaCost g + 2*g) * t^(2*g-1) ≤ Z.classes * (densityCost g / t) := by
    rw [← mul_div_assoc, le_div_iff₀ hp, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega),
      densityCost]
    have hz : 0 ≤ zetaCost g := by unfold zetaCost; positivity
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ zetaCost g + 2*g by positivity)]
  linarith

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths

namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
noncomputable section
open Finset
open scoped Classical

/-- The base Jacobian order evaluated using the functional equation at 1.
R² is the base size, R^(2d) the extension size. -/
structure BaseJacobian (g : ℕ) (R a h : ℝ) where
  c : ℕ → ℝ
  coefficients : ∀ j ≤ 2*g-2, |c j| ≤ (2*g).choose j * R^j
  functional : h = R^(2*g)-a*R^(2*g-2) + ∑ j ∈ range (2*g-1), c j
  weil : h ≤ (R+1)^(2*g)

def lowerCost (g : ℕ) : ℝ := 2*(g:ℝ)*2^(2*g)
def extensionThreshold (g : ℕ) :=
  2*(lowerCost g + densityCost g + 2^(2*g) + 1)

variable {g d n : ℕ} {R a h ρ : ℝ}

lemma BaseJacobian.small (D : BaseJacobian g R a h) (hr : 1 ≤ R) :
    h ≤ R^(2*g) - (a-lowerCost g)*R^(2*g-2) := by
  have hr' : 0 < R := by linarith
  have ht (j : ℕ) (hj : j ∈ range (2*g-1)) : D.c j ≤ 2^(2*g)*R^(2*g-2) := by
    have hm : j ≤ 2*g-2 := by have := mem_range.mp hj; omega
    exact ((le_abs_self _).trans (D.coefficients j hm)).trans
      (mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow (2*g) j) (pow_le_pow_right₀ hr hm)
      (by positivity) (by positivity))
  have he := sum_le_sum ht
  rw [sum_const, card_range, nsmul_eq_mul] at he
  have hc : ((2*g-1:ℕ):ℝ) ≤ 2*(g:ℝ) := by exact_mod_cast Nat.sub_le (2*g) 1
  rw [D.functional, lowerCost]
  linarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (2:ℝ)^(2*g)*R^(2*g-2))]

lemma extension_gap (D : BaseJacobian g R a h) (hg : 2 ≤ g) (hr : 1 ≤ R)
    (hbig : extensionThreshold g ≤ R) (hh : 0 ≤ h)
    (hd : g ≤ d) (ha : d=g → R/2 ≤ a) :
    h*(1+densityCost g/R^d) < (R^d)^2 := by
  have hp : 0 < R := by linarith
  have hl : 0 ≤ lowerCost g := by unfold lowerCost; positivity
  have hc : 0 ≤ densityCost g := by unfold densityCost zetaCost; positivity
  have hp2 : 0 < (2:ℝ)^(2*g) := by positivity
  have hd' : R^2 ≤ R^d := pow_le_pow_right₀ hr (by omega)
  have hr2 : R ≤ R^2 := by nlinarith
  unfold extensionThreshold at hbig
  have hcost : densityCost g/R^d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rcases hd.eq_or_lt with hgd|hgd
  · subst d
    have hs := D.small hr
    have ht : a-lowerCost g > densityCost g := by linarith [ha rfl]
    have hlt : h + densityCost g * R^(2*g-2) < R^(2*g) := by
      linarith [mul_lt_mul_of_pos_right ht (pow_pos hp (2*g-2))]
    have hu : h ≤ R^(2*g) := by linarith [mul_nonneg hc (pow_nonneg hp.le (2*g-2))]
    have hco : h*(densityCost g / R^g) ≤ densityCost g * R^(2*g-2) := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_assoc, ← pow_add]
      exact (mul_le_mul_of_nonneg_right hu hc).trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) hc)
    rw [← pow_mul, mul_comm g 2]
    linarith
  have hu : h ≤ 2^(2*g)*R^(2*g) := by
    rw [← mul_pow]
    exact D.weil.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have ht : 2*(2:ℝ)^(2*g) < R^2 := by linarith
  have he := mul_lt_mul_of_pos_right ht (pow_pos hp (2*g))
  rw [mul_comm (R^2), ← pow_add] at he
  rw [← pow_mul]
  linarith [pow_le_pow_right₀ hr (show 2*g+2 ≤ d*2 by omega),
    mul_le_mul_of_nonneg_left hcost hh]

lemma extension_count (D : BaseJacobian g R a h) (Z : ZetaData g (R^d)) (hg : 2 ≤ g)
    (hr : 4*((g:ℝ)+1) ≤ R) (hbig : extensionThreshold g ≤ R) (hh : 0 ≤ h)
    (hd : g ≤ d) (ha : d=g → R/2 ≤ a) (hJ : 0 < Z.classes) :
    h*Z.divisors < Z.classes := by
  have h1 : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) g]
  have h2 : R ≤ R^d := by simpa using pow_le_pow_right₀ h1 (by omega : 1 ≤ d)
  have ht := (theta_density Z hg (by linarith)).2.2
  have hu := extension_gap D hg h1 hbig hh hd ha
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (R^d)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_left ht hh,
    mul_lt_mul_of_pos_left hu (show 0 < (Z.classes:ℝ) by exact_mod_cast hJ)]

variable {J F : Type*} [AddCommGroup J] [Fintype J] [Field F]

/-- Both cases of the extension-field construction. The prescribed trace
is positive at the threshold d=g and negative for d>g. -/
theorem extension_code (H : AddSubgroup J) (D : BaseJacobian g R a (Fintype.card H))
    (Z : ZetaData g (R^d)) (hg : 2 ≤ g) (hr : LowerRange g ρ R)
    (hbig : extensionThreshold g ≤ R) (hd : g ≤ d)
    (ha : d=g → R/2 ≤ a) (hb : g < d → a ≤ -R/2) (hw : a ≤ 2*g*R)
    (hn : (n:ℝ) = R^2+1-a) (hJ : Fintype.card J = Z.classes)
    {θ : Finset J} (hθ : θ.card = (univ.image Z.effective).card)
    {x : Fin n → J} (hx : ∀ i, x i ∈ H)
    (A : Evaluations F ⌊ρ*n⌋₊ x Set.univ (θ : Set J)) :
    g+2 ≤ min ⌊ρ*n⌋₊ (n-⌊ρ*n⌋₊) ∧ R^2+1-2*g*R ≤ (n:ℝ) ∧
    (g < d → R^2+1+R/2 ≤ (n:ℝ)) ∧ ∃ b, MeetsSingleton (A.space b) ⌊ρ*n⌋₊ := by
  have hN : R^2+1-2*g*R ≤ (n:ℝ) := by linarith
  have hdim := hr.dimension hN
  refine ⟨hdim,hN,fun h => by linarith [hb h],coset_code H hx A (by omega) ?_⟩
  have hs := extension_count D Z hg hr.size hbig (Nat.cast_nonneg _) hd ha
    (by rw [← hJ]; exact Fintype.card_pos)
  have hu : θ.card ≤ Z.divisors := by rw [hθ]; simpa using card_image_le (s := univ) (f := Z.effective)
  rw [hJ]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hu) (by exact_mod_cast hs)

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths

namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
noncomputable section
open Finset Real
open scoped Classical

variable {F M : Type*} [Field F] [Fintype F] [Fintype M] {g : ℕ}

/-- For odd characteristic M is the monic polynomial family and χ the
quadratic character. In even characteristic M is the two affine coefficients
of the Artin–Schreier family and χ the trace sign. Affine translation in the
input is the only symmetry required. -/
structure MomentData (F M : Type*) [Field F] [Fintype F] where
  eval : M → F → F
  translate : F → F → M ≃ M
  shift : ∀ u v i x, eval (translate u v i) x = eval i x + (u*x+v)
  χ : F → ℝ
  zero : ∑ x, χ x = 0
  energy : (Fintype.card F:ℝ) - 1 ≤ ∑ x, χ x ^ 2

namespace MomentData

variable (D : MomentData F M)

def trace (i : M) := ∑ x, D.χ (D.eval i x)

lemma diagonal (x : F) :
    (Fintype.card F:ℝ) * ∑ i, D.χ (D.eval i x)^2 =
      (Fintype.card M:ℝ) * ∑ y, D.χ y ^ 2 := by
  calc
    _ = ∑ v : F, ∑ i, D.χ (D.eval i x + v) ^ 2 := by
      have he (v : F) : ∑ i, D.χ (D.eval i x + v)^2 = ∑ i, D.χ (D.eval i x)^2 := by
        simpa only [D.shift, zero_mul, zero_add] using
          Equiv.sum_comp (D.translate 0 v) (fun i => D.χ (D.eval i x)^2)
      simp only [he, sum_const, card_univ, nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      have he (i : M) : ∑ v, D.χ (D.eval i x + v)^2 = ∑ v, D.χ v ^ 2 :=
        Equiv.sum_comp (Equiv.addLeft (D.eval i x)) (fun v => D.χ v^2)
      simp only [he, sum_const, card_univ, nsmul_eq_mul]

lemma off_diagonal (x y : F) (hne : x ≠ y) :
    ∑ i, D.χ (D.eval i x)*D.χ (D.eval i y) = 0 := by
  have h (t : F) : ∑ i, D.χ (D.eval i x + t)*D.χ (D.eval i y) =
      ∑ i, D.χ (D.eval i x)*D.χ (D.eval i y) := by
    let u := t/(x-y)
    have he : u*x + -(u*y) = t := by
      rw [← sub_eq_add_neg, ← mul_sub, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
    simpa only [D.shift, add_neg_cancel, add_zero, he] using
      Equiv.sum_comp (D.translate u (-(u*y))) (fun i => D.χ (D.eval i x)*D.χ (D.eval i y))
  have hz : ∑ t, ∑ i, D.χ (D.eval i x + t)*D.χ (D.eval i y) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    have he : ∑ t, D.χ (D.eval i x+t) = 0 :=
      (Equiv.sum_comp (Equiv.addLeft (D.eval i x)) D.χ).trans D.zero
    rw [← sum_mul, he, zero_mul]
  simp only [h, sum_const, card_univ, nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

theorem second_moment :
    ∑ i, D.trace i ^ 2 = (Fintype.card M:ℝ) * ∑ y, D.χ y ^ 2 := by
  have hx (i : M) : D.trace i ^ 2 = ∑ x, ∑ y, D.χ (D.eval i x)*D.χ (D.eval i y) := by
    unfold trace
    rw [sq, sum_mul]
    simp_rw [mul_sum]
  simp_rw [hx]
  rw [sum_comm]
  have h (x : F) : ∑ i, ∑ y, D.χ (D.eval i x)*D.χ (D.eval i y) =
      ∑ i, D.χ (D.eval i x)^2 := by
    rw [sum_comm, sum_eq_single_of_mem x (mem_univ _) (fun y _ h => D.off_diagonal _ _ h.symm)]
    simp [sq]
  simp_rw [h]
  apply mul_left_cancel₀ (show (Fintype.card F:ℝ) ≠ 0 by positivity)
  rw [mul_sum]
  simp only [D.diagonal, sum_const, card_univ, nsmul_eq_mul]

variable [Nonempty M]

/-- Lemma 6. Excluding at most 1/(r−1) of the family suffices. In the odd
case these are the non-squarefree polynomials. In even characteristic
the excluded set is empty. -/
theorem large_trace (hg : 2 ≤ g) (hr : 6*(g:ℝ)^2 < Fintype.card F)
    (bad : Finset M) (hbad : bad.card * (Fintype.card F-1) ≤ Fintype.card M)
    (hwe : ∀ i ∈ bad, |D.trace i| ≤ 2*g*√(Fintype.card F:ℝ)) :
    ∃ i ∉ bad, √(Fintype.card F:ℝ)/2 ≤ |D.trace i| := by
  let r : ℝ := Fintype.card F
  have hp : 0 < r := by unfold r; positivity
  have hr2 := Real.sq_sqrt hp.le
  have hS : (Fintype.card M:ℝ)*(r-1) ≤ ∑ i, D.trace i^2 :=
    (mul_le_mul_of_nonneg_left D.energy (Nat.cast_nonneg _)).trans_eq D.second_moment.symm
  by_contra! hn
  have hu (i : M) : D.trace i ^ 2 ≤ r/4 + (if i ∈ bad then 4*(g:ℝ)^2*r else 0) := by
    split_ifs with h
    · have hw : |D.trace i| ≤ 2*g*√r := hwe i h
      have hs := pow_le_pow_left₀ (abs_nonneg _) hw 2
      rw [sq_abs, mul_pow, hr2] at hs
      linarith
    · have he : |D.trace i| < √r/2 := hn i h
      nlinarith [sq_abs (D.trace i), abs_nonneg (D.trace i)]
  have ht := hS.trans (sum_le_sum fun i _ => hu i)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_filter,
    show univ.filter (fun i => i ∈ bad) = bad by ext; simp,
    sum_const, nsmul_eq_mul] at ht
  have h1 : (bad.card:ℝ)*(r-1) ≤ Fintype.card M := by
    unfold r; rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub Fintype.card_pos]; exact_mod_cast hbad
  have h2 : (2:ℝ) ≤ g := by exact_mod_cast hg
  have h3 : 4*(g:ℝ)^2 + 2 < 3*r/4 := by unfold r; nlinarith
  have h4 : 4*(g:ℝ)^2 ≤ r-1 := by unfold r; nlinarith
  linarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 4*(g:ℝ)^2+1 by positivity),
    mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) bad.card),
    mul_lt_mul_of_pos_left h3 (by positivity : 0 < (Fintype.card M:ℝ))]

theorem signed_trace (hg : 2 ≤ g) (hr : 6*(g:ℝ)^2 < Fintype.card F)
    (bad : Finset M) (hbad : bad.card * (Fintype.card F-1) ≤ Fintype.card M)
    (hwe : ∀ i ∈ bad, |D.trace i| ≤ 2*g*√(Fintype.card F:ℝ))
    (occurs : ℝ → Prop) (htwist : ∀ i ∉ bad, occurs (D.trace i) ∧ occurs (-D.trace i))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ a, occurs a ∧ √(Fintype.card F:ℝ)/2 ≤ σ*a := by
  obtain ⟨i,hi,hh⟩ := D.large_trace hg hr bad hbad hwe
  obtain ⟨h1,h2⟩ := htwist i hi
  rcases le_total 0 (D.trace i) with h|h
  · rw [abs_of_nonneg h] at hh
    rcases hσ with rfl|rfl
    · exact ⟨_,h1,by simpa using hh⟩
    exact ⟨_,h2,by simpa using hh⟩
  rw [abs_of_nonpos h] at hh
  rcases hσ with rfl|rfl
  · exact ⟨_,h2,by simpa using hh⟩
  exact ⟨_,h1,by simpa using hh⟩

end MomentData
end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
