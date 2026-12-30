module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Gauss
public import Mathlib.Tactic.LinearCombination

/-! Exact small-denominator evaluations using phase rotations and lag sums. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Real Finset
open Complex (I)
open scoped ComplexConjugate

theorem unit_c (z : ℂ) (h : ‖z‖ = 1) : z*conj z = 1 := by
  rw [Complex.mul_conj',h]
  norm_num

theorem lag_three (z u v : ℂ) (hz : ‖z‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖1+u*z+v*z^2‖^2 = 3 + 2*((u+v*conj u)*z+v*z^2).re := by
  let a := u*z
  let b := v*z^2
  have ha : a*conj a = 1 := unit_c a (by simp [a,hu,hz])
  have hb : b*conj b = 1 := unit_c b (by simp [b,hv,hz])
  have he : (u+v*conj u)*z+v*z^2 = a+b*conj a+b := by
    unfold a b
    rw [map_mul]
    linear_combination -v*conj u*z * (unit_c z hz)
  rw [he]
  change ‖1+a+b‖^2 = _
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← Complex.mul_conj',Complex.ofReal_add,
    Complex.ofReal_ofNat, ← Complex.add_conj]
  simp only [map_add,map_mul,map_one,starRingEnd_self_apply]
  linear_combination ha + hb

theorem lag_four (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1+(-I)*z+(-I)*z^2+z^3‖^2 = ‖1+z^3‖^2 + ‖z+z^2‖^2 := by
  let a := 1+z^3
  let b := z+z^2
  have h : a*conj b = b*conj a := by
    unfold a b
    simp only [map_add,map_one,map_pow]
    linear_combination (z^2 - conj z^2 + (z-conj z)*(z*conj z+1)) * (unit_c z hz)
  rw [show 1+(-I)*z+(-I)*z^2+z^3 = a-I*b by unfold a b;ring]
  change ‖a-I*b‖^2 = ‖a‖^2 + ‖b‖^2
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_pow, ← Complex.mul_conj',
    map_sub,map_mul,Complex.conj_I]
  linear_combination I*h - b*conj b * Complex.I_sq

theorem gaussian_three (b : ℝ) :
    gaussian 3 (1/3) b = 1+ph (-1/6)*ph (b+1/3)+1*ph (b+1/3)^2 := by
  simp only [gaussian,sum_range_succ,sum_range_zero,Nat.cast_zero,Nat.cast_one,
    Nat.cast_ofNat,mul_zero,zero_add]
  rw [← ph_add,← ph_scalar]
  push_cast
  ring_nf
  rw [show ph 0 = 1 by simp [ph]]

theorem negative_quarter : ph (3/4) = -I := by
  rw [show (3:ℝ)/4 = -(1/4)+(↑(1:ℤ):ℝ) by norm_num,ph_add,ph_integer,mul_one,ph_neg]
  have hh : ph (1/4) = I := by
    unfold ph
    rw [show 2*π*(1/4) = π/2 by ring,Complex.ofReal_div,Complex.ofReal_ofNat]
    exact Complex.exp_pi_div_two_mul_I
  rw [hh,Complex.conj_I]

theorem gaussian_four_three (b : ℝ) :
    gaussian 3 (1/4) b = 1+(-I)*ph (b-5/8)+(-I)*ph (b-5/8)^2 := by
  simp only [gaussian,sum_range_succ,sum_range_zero,Nat.cast_zero,Nat.cast_one,
    Nat.cast_ofNat,mul_zero,zero_add]
  rw [← negative_quarter,← ph_scalar,← ph_add,← ph_add]
  push_cast
  rw [show 1/4*(2:ℝ)^2/2+b*2 = (3/4+2*(b-5/8)) + (↑(1:ℤ):ℝ) by push_cast;ring,
    ph_add (3/4+2*(b-5/8)), ph_integer,mul_one]
  ring_nf
  rw [show ph 0 = 1 by simp [ph]]

theorem gaussian_four (b : ℝ) :
    gaussian 4 (1/4) b = 1+(-I)*ph (b-5/8)+(-I)*ph (b-5/8)^2+ph (b-5/8)^3 := by
  rw [gaussian,sum_range_succ]
  change gaussian 3 _ _ + _ = _
  rw [gaussian_four_three, ← ph_scalar 3]
  push_cast
  rw [show 1/4*(3:ℝ)^2/2+b*3 = 3*(b-5/8) + (↑(3:ℤ):ℝ) by push_cast;ring,
    ph_add (3*(b-5/8)),ph_integer,mul_one]

theorem three_max (b : ℝ) :
    ‖gaussian 3 (1/3) b‖^2 = 3+2*(ph (b+1/3)+ph (b+1/3)^2).re := by
  have h : ph (-1/6)+conj (ph (-1/6)) = 1 := by
    rw [Complex.add_conj]
    have hr : (ph (-1/6)).re = 1/2 := by
      unfold ph
      rw [Complex.exp_ofReal_mul_I_re,show 2*π*(-1/6) = -(π/3) by ring, cos_neg,cos_pi_div_three]
    rw [hr]
    norm_num
  rw [gaussian_three,lag_three _ _ _ (ph_norm _) (ph_norm _) norm_one,one_mul,h,one_mul,one_mul]

theorem four_max (b : ℝ) {m : ℕ} (hm : m ≤ 4) : ‖gaussian m (1/4) b‖^2 ≤ 8 := by
  have h : ‖ph (b-5/8)‖ = 1 := ph_norm _
  by_cases h4 : m = 4
  · rw [h4,gaussian_four,lag_four _ h]
    have he (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖u+v‖^2 ≤ 4 :=
      le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _) (by rw [hu,hv];norm_num)
    linarith [he 1 (ph (b-5/8)^3) norm_one (by simp [h]),
      he (ph (b-5/8)) (ph (b-5/8)^2) h (by simp [h])]
  by_cases h3 : m = 3
  · rw [h3,gaussian_four_three,lag_three _ _ _ h (by simp) (by simp)]
    let z := ph (b-5/8)
    have he : ‖-I+ -I*conj (-I)‖ ≤ 3/2 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      norm_num
    have hh := norm_add_le ((-I+ -I*conj (-I))*z) (-I*z^2)
    rw [norm_mul,norm_mul,norm_pow,show ‖z‖ = 1 from h] at hh
    simp only [one_pow,mul_one,norm_neg,Complex.norm_I] at hh he
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)))
    unfold z at hh
    linarith
  have ht := gaussian_trivial m (1/4) b
  have h2 : (m:ℝ) ≤ 2 := by exact_mod_cast show m ≤ 2 by omega
  nlinarith [norm_nonneg (gaussian m (1/4) b)]

theorem gauss_exact {q a : ℕ} {r : ℝ} (hq : 0 < (q:ℝ)) (hr : 0 ≤ r)
    (hu : ∀ m ≤ q, ∀ b : ℝ, ‖gaussian m (a/q) b‖^2 ≤ r*q)
    (b : ℝ) (hl : ‖gaussian q (a/q) b‖^2 = r*q) : gauss q a = √r := by
  have hs := sqrt_pos.mpr hq
  have he : (√r * √q)^2 = r*q := by rw [mul_pow,sq_sqrt hr,sq_sqrt hq.le]
  apply le_antisymm
  · apply csSup_le ⟨_,values_nonempty _ _⟩
    rintro _ ⟨m,t,hm,rfl⟩
    rw [div_le_iff₀ hs,← sq_le_sq₀ (norm_nonneg _) (by positivity),he]
    exact hu m hm t
  apply le_trans _ (to_gauss le_rfl a b)
  rw [le_div_iff₀ hs,← sq_le_sq₀ (by positivity) (norm_nonneg _),he,hl]

theorem initial_three : gauss 3 1 = √(7/3) := by
  apply gauss_exact (by norm_num) (by norm_num) _ (-1/3)
  · norm_num [three_max,ph]
  intro m hm b
  norm_num
  by_cases he : m = 3
  · rw [he,three_max]
    have h := norm_add_le (ph (b+1/3)) (ph (b+1/3)^2)
    rw [norm_pow,ph_norm] at h
    linarith [Complex.re_le_norm (ph (b+1/3)+ph (b+1/3)^2)]
  have hh := gaussian_trivial m (1/3) b
  have h2 : (m:ℝ) ≤ 2 := by exact_mod_cast show m ≤ 2 by omega
  nlinarith [norm_nonneg (gaussian m (1/3) b)]

theorem initial_four : gauss 4 1 = √2 := by
  apply gauss_exact (by norm_num) (by norm_num) _ (5/8)
  · norm_num [gaussian_four,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,ph]
  intro m hm b
  norm_num
  exact four_max b hm

theorem initial_two : gauss 2 1 = √2 := by
  apply le_antisymm (by simpa using gauss_trivial 2 1)
  apply le_trans _ (to_gauss le_rfl 1 (-1/4))
  norm_num [gaussian,sum_range_succ,ph]

theorem initial_one : gauss 1 0 = 1 := by
  apply le_antisymm (by simpa using gauss_trivial 1 0)
  apply le_trans _ (to_gauss le_rfl 0 0)
  norm_num [gaussian,ph]

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
