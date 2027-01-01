module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
noncomputable section
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {n k : ℕ} {p u : ℝ}

def mass (n : ℕ) (p u : ℝ) (j : ℕ) : ℝ := n.choose j * p^j * u^(n-j)

lemma mass_step (n j : ℕ) (hj : j < n) (p u : ℝ) :
    mass n p u (j+1) * (((j:ℝ)+1)*u) = mass n p u j * (((n:ℝ)-j)*p) := by
  have he : (n.choose (j+1):ℝ) * ((j:ℝ)+1) = (n.choose j:ℝ) * ((n:ℝ)-j) := by
    rw [← Nat.cast_sub hj.le]
    norm_cast
    exact Nat.choose_succ_right_eq _ _
  unfold mass
  rw [pow_succ, show n-j=n-(j+1)+1 by omega, pow_succ]
  linear_combination p^j * p * u^(n-(j+1)) * u * he

lemma mass_mode (_hk : 0 < k) (hkn : k < n) (hp : 0 < p) (hu : 0 < u)
    (hs : p + u = 1) (he : n * p = (k:ℝ)) (j : ℕ) (hj : j ≤ n) :
    mass n p u j ≤ mass n p u k := by
  have hm (i : ℕ) : 0 ≤ mass n p u i := by unfold mass; positivity
  rcases le_total j k with h|h
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj' ih =>
      refine le_trans ?_ (ih (by omega))
      apply le_of_mul_le_mul_right _ (show 0 < ((j:ℝ)+1)*u by positivity)
      rw [mass_step _ _ (by omega)]
      apply mul_le_mul_of_nonneg_left _ (hm _)
      have : (j:ℝ)+1 ≤ k := by exact_mod_cast hj'
      nlinarith
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hkj ih =>
      refine le_trans ?_ (ih (by omega))
      apply le_of_mul_le_mul_right _ (show 0 < ((j:ℝ)+1)*u by positivity)
      rw [mass_step _ _ (by omega)]
      apply mul_le_mul_of_nonneg_left _ (hm _)
      have : (k:ℝ) ≤ j := by exact_mod_cast hkj
      nlinarith

lemma mass_lower (hk : 0 < k) (hkn : k < n) (hp : 0 < p) (hu : 0 < u)
    (hs : p + u = 1) (he : n * p = (k:ℝ)) :
    1 ≤ ((n:ℝ)+1) * mass n p u k := by
  have h := sum_le_sum (s := range (n+1)) (fun j hj =>
    mass_mode hk hkn hp hu hs he j (Nat.lt_succ_iff.mp (mem_range.mp hj)))
  have hsum : ∑ j ∈ range (n+1), mass n p u j = 1 := by
    rw [← one_pow n (M := ℝ), ← hs, add_pow]
    apply sum_congr rfl
    intro j _
    unfold mass
    ring
  simpa only [hsum, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using h

/-- Coefficient extraction by an exact finite Fourier average. -/
lemma coefficient_bound (a : ℕ → ℂ) (hk : k ≤ n) {B : ℝ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ j ∈ range (n+1), a j * z^j‖ ≤ B) : ‖a k‖ ≤ B := by
  obtain ⟨ζ,hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (n+1) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _)⟩
  have hz := hζ.ne_zero (Nat.succ_ne_zero _)
  have hn := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (Nat.succ_ne_zero _)
  let f (i j : ℕ) := (a j * (ζ^i)^j) / (ζ^i)^k
  have hsum (j : ℕ) (hj : j < n+1) (hjk : j ≠ k) :
      ∑ i ∈ range (n+1), f i j = 0 := by
    have he : ζ^j / ζ^k ≠ 1 := fun e =>
      hjk (hζ.pow_inj hj (by omega) ((div_eq_one_iff_eq (pow_ne_zero _ hz)).mp e))
    have hz' : (ζ^j/ζ^k)^(n+1) = 1 := by
      rw [div_pow, pow_right_comm, pow_right_comm ζ k, hζ.pow_eq_one, one_pow, one_pow, div_one]
    have hf (i : ℕ) : f i j = a j * (ζ^j / ζ^k)^i := by
      unfold f
      rw [div_pow, pow_right_comm ζ i j, pow_right_comm ζ i k, mul_div_assoc]
    simp_rw [hf]
    rw [← mul_sum, geom_sum_eq he, hz', sub_self, zero_div, mul_zero]
  have hid : ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), f i j = ((n:ℂ)+1)*a k := by
    rw [sum_comm, sum_eq_single_of_mem k (mem_range.mpr (by omega))
      (fun j hj hjk => hsum j (mem_range.mp hj) hjk)]
    have hfk (i : ℕ) : f i k = a k := mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ hz))
    simp [hfk]
  have hb (i : ℕ) : ‖∑ j ∈ range (n+1), f i j‖ ≤ B := by
    unfold f
    rw [← sum_div, norm_div, norm_pow, norm_pow, hn, one_pow, one_pow, div_one]
    exact h _ (by rw [norm_pow, hn, one_pow])
  have hu := (norm_sum_le (range (n+1)) (fun i => ∑ j ∈ range (n+1), f i j)).trans
    (sum_le_sum fun i _ => hb i)
  rw [hid, norm_mul, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    show ‖(n:ℂ)+1‖ = (n:ℝ)+1 by exact_mod_cast Complex.norm_natCast (n+1)] at hu
  exact le_of_mul_le_mul_left hu (by positivity)

def subsetSum (x : ι → ℂ) (j : ℕ) :=
  ∑ s ∈ powersetCard j (univ : Finset ι), ∏ i ∈ s, x i

lemma generating (x : ι → ℂ) (p u z : ℂ) :
    ∏ i, (p * z * x i + u) =
    ∑ j ∈ range (Fintype.card ι + 1),
      (p^j * u^(Fintype.card ι - j) * subsetSum x j) * z^j := by
  rw [prod_add, sum_powerset, card_univ]
  apply sum_congr rfl
  intro j _
  rw [subsetSum, mul_sum, sum_mul]
  apply sum_congr rfl
  intro s hs
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
  rw [prod_mul_distrib, prod_const, prod_const, card_sdiff_of_subset hsub, card_univ,
    hcard, mul_pow]
  ring

lemma factor_bound (p u : ℝ) (hs : p+u = 1) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(p:ℂ)*z + (u:ℂ)‖ ≤ Real.exp (p*u*(z.re-1)) := by
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, map_mul, Complex.normSq_ofReal,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.conj_ofReal,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.ofReal_im,
    Complex.ofReal_re, sq (Real.exp _), ← Real.exp_add]
  refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
  linear_combination congrArg (fun t : ℝ => t^2) hs

lemma generating_bound (x : ι → ℂ) (hx : ∀ i, ‖x i‖ = 1)
    (hp : 0 ≤ p) (hu : 0 ≤ u) (hs : p+u = 1) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖∏ i, ((p:ℂ)*z*x i + (u:ℂ))‖ ≤
      Real.exp (p*u*(‖∑ i, x i‖ - Fintype.card ι)) := by
  rw [norm_prod]
  simp_rw [mul_assoc (p:ℂ)]
  refine (prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ =>
    factor_bound p u hs (z*x i) (by rw [norm_mul, hz, hx, one_mul]))).trans ?_
  rw [← Real.exp_sum, ← mul_sum, sum_sub_distrib, ← Complex.re_sum, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul, mul_one]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp hu)
  exact sub_le_sub (by simpa [norm_mul, hz] using Complex.re_le_norm (z * ∑ i, x i)) le_rfl

def subsetMean (x : ι → ℂ) (j : ℕ) : ℂ := subsetSum x j / ((Fintype.card ι).choose j : ℂ)

/-- Lemma 2. A uniform subset contributes the product of its phases.
For a character, that product is its value on the subset sum. -/
theorem subset_decay (x : ι → ℂ) (hx : ∀ i, ‖x i‖ = 1) (hn : Fintype.card ι = n)
    (hk : 0 < k) (hkn : k < n) :
    ‖subsetMean x k‖ ≤ ((n:ℝ)+1) *
      Real.exp (-((n:ℝ)-‖∑ i, x i‖) * (min k (n-k):ℕ) / (2*n)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (lt_trans hk hkn)
  let p := (k:ℝ)/n
  let u := 1-p
  have hp : 0 < p := by unfold p; positivity
  have hu : 0 < u := sub_pos.mpr ((div_lt_one hn').mpr (by exact_mod_cast hkn))
  have hs : p+u=1 := by unfold u; ring
  have he : (n:ℝ)*p=k := by unfold p; field_simp
  have hb := mass_lower hk hkn hp hu hs he
  have hprod := coefficient_bound
    (fun j => (p:ℂ)^j * (u:ℂ)^(Fintype.card ι-j) * subsetSum x j)
    (show k ≤ Fintype.card ι from hn.symm ▸ hkn.le)
    (fun z hz => by rw [← generating]; exact generating_bound x hx hp.le hu.le hs z hz)
  have hchoose : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have hmul : mass n p u k * ‖subsetMean x k‖ ≤
      Real.exp (p*u*(‖∑ i, x i‖ - n)) := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos hu, hn] at hprod
    rw [subsetMean, norm_div, Complex.norm_natCast, hn, mass]
    convert hprod using 1
    field_simp
  have hde : 0 ≤ (n:ℝ)-‖∑ i, x i‖ := sub_nonneg.mpr <|
    (norm_sum_le _ _).trans_eq (by simp [hx, hn])
  have hpu : ((min k (n-k):ℕ):ℝ) / (2*n) ≤ p*u := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*n), Nat.cast_min, Nat.cast_sub hkn.le]
    have heu : (n:ℝ)*u=n-k := by nlinarith
    rcases le_total p u with h|h
    · exact (min_le_left _ _).trans (by
        rw [← he]
        nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ 2*u by linarith)
          (mul_nonneg hn'.le hp.le)])
    · exact (min_le_right _ _).trans (by
        rw [← heu]
        nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ 2*p by linarith)
          (mul_nonneg hn'.le hu.le)])
  have hfinal := (mul_le_mul_of_nonneg_left hpu hde)
  rw [show -((n:ℝ)-‖∑ i, x i‖) * (min k (n-k):ℕ) / (2*n) =
      -(((n:ℝ)-‖∑ i, x i‖)*((min k (n-k):ℕ):ℝ)/(2*n)) by ring]
  refine le_trans (le_of_eq (one_mul ‖subsetMean x k‖).symm)
    ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply hmul.trans
  rw [Real.exp_le_exp, mul_div_assoc]
  linarith

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
