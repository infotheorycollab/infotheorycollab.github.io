module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Spectrum

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

def multiplier (r a : ℝ) (s w : ℂ) : ℂ :=
  w / (r:ℂ)^2 - s^2 / (4*(r:ℂ)^2) - (a:ℂ)*s/r + 2*(a:ℂ)^2

/-- The degree-two multiplier bound (30), including its linear gain. -/
lemma multiplier_bound {r : ℝ} (hr : 0 < r) (a : ℝ) (s w : ℂ) (u : Fin 4 → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) (hs : s = r * ∑ i, u i)
    (hw : w = (r:ℂ)^2 * ((∑ i, u i)^2 - ∑ i, u i^2)/2) :
    ‖multiplier r a s w‖ ≤ 2*(1+a^2) - a*(s/r).re := by
  let z (i : Fin 4) := u i - (a:ℂ)
  let μ : ℂ := (∑ i, z i) / 4
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have he : multiplier r a s w = 2*μ^2 - (∑ i, (z i-μ)^2)/2 := by
    rw [multiplier, hs, hw]
    dsimp [μ,z]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    field_simp
    ring
  have hnorm : ∑ i, ‖z i-μ‖^2 = ∑ i, ‖z i‖^2 - 4*‖μ‖^2 := by
    have hμ : ∑ i, z i = (4:ℂ)*μ := by unfold μ; ring
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, sum_sub_distrib,
      sum_add_distrib, ← mul_sum, ← Complex.re_sum, ← sum_mul, hμ, mul_assoc,
      Complex.mul_conj, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  have hsum : ∑ i, ‖z i‖^2 = 4*(1+a^2)-2*a*(s/r).re := by
    rw [hs, mul_div_cancel_left₀ _ hr']
    simp only [z, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq (u _), hu, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero, sum_sub_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul,
      Complex.re_sum]
    norm_num
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_pow, Complex.norm_ofNat, norm_div _ (2:ℂ), Complex.norm_ofNat]
  have h := norm_sum_le (univ : Finset (Fin 4)) (fun i => (z i-μ)^2)
  simp only [norm_pow] at h
  linarith

variable {ι G : Type*} [Fintype ι] [Group G] [Fintype G]
variable {k : ℕ} {r : ℝ} {e : ι → G →* Circle}

/-- Extra classical data in genus three. At each base point the degree-two
Euler coefficient is a sum over rational effective divisors, with the
standard cardinality from the first two point counts. Avoidance includes
all padded effective divisors and all ordered rational pairs. -/
structure GenusThree (e : ι → G →* Circle) (r : ℝ) (k : ℕ) extends CodeData e r 3 k where
  count : ℕ
  count_eq : 2*count = (size 0)^2 + size 1
  lower₂ : r^4+1-6*r^2 ≤ size 1
  effective : ι → Fin count → G →* Circle
  shift : ι → G →* Circle
  zero : ∀ p, Avoids (eval p 0 ∘ points) (eval p 0) (shift p) k 0
  one : ∀ p, Avoids (eval p 0 ∘ points) (eval p 0) (shift p) k 1
  two : ∀ p, Avoids (eval p 0 ∘ points) (effective p) (shift p) k 1
  ordered : ∀ p, Avoids (eval p 0 ∘ points) (eval p 0) (shift p) k 2
  roots : ∀ p x, x ≠ 1 → ∃ u : Fin 4 → ℂ, (∀ i, ‖u i‖ = 1) ∧
    charSum (eval p 0) x = r * ∑ i, u i ∧
    charSum (effective p) x = (r:ℂ)^2 * ((∑ i, u i)^2 - ∑ i, u i^2)/2

def GenusThree.factor (D : GenusThree e r k) (p : ι) (a : ℝ) (x : G) :=
  multiplier r a (charSum (D.eval p 0) x) (charSum (D.effective p) x)

lemma multiplier_zero (D : GenusThree e r k) (p : ι) (a : ℝ) :
    ∑ x, conj (D.shift p x : ℂ) * coeff (D.eval p 0 ∘ D.points) k x * D.factor p a x = 0 := by
  have h0 := fourier_zero (D.zero p)
  have h1 := fourier_zero (D.one p)
  have h2 := fourier_zero (D.two p)
  have ho := fourier_zero (D.ordered p)
  simp only [pow_zero, pow_one, mul_one] at h0 h1 h2
  let f (x : G) := conj (D.shift p x : ℂ) * coeff (D.eval p 0 ∘ D.points) k x
  have he (x : G) : f x * D.factor p a x =
      (f x*charSum (D.effective p) x)/ (r:ℂ)^2 -
      (f x*charSum (D.eval p 0) x ^ 2)/(4*(r:ℂ)^2) -
      (f x*charSum (D.eval p 0) x)*((a:ℂ)/r) + f x*(2*(a:ℂ)^2) := by
    rw [GenusThree.factor, multiplier]
    ring
  change ∑ x, f x * D.factor p a x = 0
  simp_rw [he]
  unfold f
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_div, ← sum_div, ← sum_mul,
    ← sum_mul, h0, h1, h2, ho]
  simp


lemma GenusThree.size_upper (D : GenusThree e r k) (hr : 6 ≤ r) :
    (D.size 0:ℝ) ≤ 3*r^2 := by
  have h := D.weil 0
  norm_num at h
  nlinarith

lemma multiplier_main (D : GenusThree e r k) (hr : 6 ≤ r) (p : ι) {a : ℝ} (_ha : 0 ≤ a)
    (ha' : a ≤ 1) : 3/4*r^2 - 10*r ≤ ‖D.factor p a 1‖ := by
  have hr' : 0 < r := by linarith
  have hN : r^2+1-6*r ≤ (D.size 0:ℝ) := by have h := D.lower; norm_num at h; linarith
  have hN' := D.size_upper hr
  have hc : 2*(D.count:ℝ) = (D.size 0:ℝ)^2 + D.size 1 := by exact_mod_cast D.count_eq
  have h2 : r^4+1-6*r^2 ≤ (D.size 1:ℝ) := D.lower₂
  have hs : r^4-12*r^3 ≤ (D.size 0:ℝ)^2 := by
    have hpos : 0 ≤ r^2-6*r := by nlinarith
    nlinarith [pow_le_pow_left₀ hpos (show r^2-6*r ≤ (D.size 0:ℝ) by linarith) 2]
  have haN := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (D.size 0)) ha'
  have he : D.factor p a 1 =
      Complex.ofReal ((D.count:ℝ)/r^2 - (D.size 0:ℝ)^2/(4*r^2) - a*D.size 0/r + 2*a^2) := by
    simp [GenusThree.factor, multiplier, charSum]
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (haN.trans hN') hr'.le,
    mul_nonneg (sq_nonneg a) (sq_nonneg r), mul_le_mul_of_nonneg_right (by linarith : 1 ≤ r)
      (sq_nonneg r)]

lemma centred_deficit (D : GenusThree e r k) (p : ι) (x : G) :
    deficit (D.eval p 0 ∘ D.points) x = deficit e x := by
  have he : charSum (D.eval p 0 ∘ D.points) x = charSum e x * conj (e p x : ℂ) := by
    simp only [charSum, Function.comp_apply, D.base, sum_mul]
  simp [deficit, he]

def price (D : GenusThree e r k) (p : ι) (a : ℝ) (x : G) : ℝ :=
  2*(1+a^2) - a*(charSum (D.eval p 0) x / r).re

lemma factor_price (D : GenusThree e r k) (hr : 0 < r) (p : ι) {a : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 1) (x : G) (hx : x ≠ 1) :
    ‖D.factor p a x‖ ≤ price D p a x ∧ price D p a x ≤ 8 := by
  obtain ⟨u,hu,hs,hw⟩ := D.roots p x hx
  refine ⟨multiplier_bound hr _ _ _ u hu hs hw, ?_⟩
  have he : -4 ≤ (∑ i, u i).re := by
    have h : ‖∑ i, u i‖ ≤ 4 := (norm_sum_le _ _).trans_eq (by simp [hu])
    have hh := Complex.abs_re_le_norm (∑ i, u i)
    linarith [(abs_le.mp hh).1]
  rw [price, hs, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
  nlinarith

lemma price_one (D : GenusThree e r k) (hr : 6 ≤ r) (p : ι) {a : ℝ} (ha' : a ≤ 1) :
    -3*r ≤ price D p a 1 := by
  have hpos : 0 < r := by linarith
  have h : (charSum (D.eval p 0) 1 / r).re = (D.size 0:ℝ)/r := by
    simp [charSum, Complex.div_ofReal_re]
  rw [price, h]
  have hn : (D.size 0:ℝ)/r ≤ 3*r :=
    (div_le_iff₀ hpos).mpr (by linarith [D.size_upper hr])
  nlinarith [mul_le_of_le_one_left (show 0 ≤ (D.size 0:ℝ)/r by positivity) ha']

lemma price_total (D : GenusThree e r k) (hr : 6 ≤ r) (p : ι) {a : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 1) (T : Finset G)
    (hT : near e (threshold 3 (Fintype.card ι) k r) ⊆ T) :
    3/4*r^2 - 4700*r ≤ ∑ x ∈ T, price D p a x := by
  have hr' : 0 < r := by linarith
  let eps := ((Fintype.card ι:ℝ)+1)/r^8
  have hep : 0 ≤ eps := by unfold eps; positivity
  let y := D.eval p 0 ∘ D.points
  let f (x : G) := conj (D.shift p x : ℂ) * coeff y k x * D.factor p a x
  have hz : ∑ x, f x = 0 := multiplier_zero D p a
  rw [← sum_erase_add _ _ (mem_univ (1:G)), add_eq_zero_iff_eq_neg] at hz
  have h1 : ‖f 1‖ = ‖D.factor p a 1‖ := by simp [f, coeff_one y D.codimension.le]
  have ht1 : (1:G) ∈ T := hT (near_one e (threshold_nonneg (by linarith) _ _ _))
  let w (x : G) := if x ∈ T.erase 1 then price D p a x else 0
  have hw (x : G) : 0 ≤ w x := by
    unfold w
    split_ifs with h
    · exact (norm_nonneg _).trans (factor_price D hr' p ha ha' x (mem_erase.mp h).1).1
    exact le_rfl
  have hf (x : G) (hx : x ∈ univ.erase (1:G)) : ‖f x‖ ≤ w x + eps*8 := by
    have hn := (mem_erase.mp hx).1
    obtain ⟨hb,hb'⟩ := factor_price D hr' p ha ha' x hn
    simp only [f, norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul]
    by_cases h : x ∈ T
    · rw [show w x = price D p a x from ite_eq_left (mem_erase.mpr ⟨hn,h⟩)]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (coeff_bound y D.codimension.le x)).trans hb).trans
        (le_add_of_nonneg_right (by positivity))
    have hd : threshold 3 (Fintype.card ι) k r < deficit y x := by
      rw [show deficit y x = _ from centred_deficit D p x]
      exact lt_of_not_ge (fun he => h (hT (mem_filter.mpr ⟨mem_univ _,he⟩)))
    exact (mul_le_mul (coeff_tail hr' D.dimension D.codimension x hd) (hb.trans hb')
      (norm_nonneg _) hep).trans (le_add_of_nonneg_left (hw x))
  have hu := ((norm_sum_le _ _).trans (sum_le_sum hf)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => add_nonneg (hw i) (by positivity : 0 ≤ eps*8)))
  rw [hz, norm_neg, h1, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hu
  have he : ∑ x, w x = ∑ x ∈ T.erase 1, price D p a x := by
    unfold w
    rw [← sum_filter]
    congr 1
    ext x
    simp
  rw [he] at hu
  have hn : (Fintype.card ι:ℝ) ≤ r^2+1+2*(3:ℕ)*r := by
    have hi := Fintype.card_le_of_injective _ D.points.injective
    rw [Fintype.card_fin] at hi
    exact (Nat.cast_le.mpr hi).trans (by simpa using D.weil 0)
  have htail : (Fintype.card G:ℝ)*eps ≤ 576*r := by
    refine (tail_estimate (by decide : 2 ≤ 3) (by linarith)
      (Nat.cast_nonneg _) D.jacobian hn).trans_eq ?_
    norm_num [tailFactor]
    field_simp
  rw [← sum_erase_add _ _ ht1]
  linarith [multiplier_main D hr p ha ha', price_one D hr p ha']

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
