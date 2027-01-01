module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Dispersion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite.Laplace
open Real Finset ProbabilityTheory MeasureTheory

def density := (√(2*π))⁻¹

theorem density_pos : 0 < density := by unfold density; positivity

theorem interval (a u : ℝ) (hu : 0 ≤ u) :
    u*(density*(1-a^2-u^2)) ≤ gaussian (a+u) - gaussian a ∧
    gaussian (a+u) - gaussian a ≤ u*density := by
  have h : a ≤ a+u := by linarith
  let I := Set.Ico a (a+u)
  have he : Set.Iio (a+u) = Set.Iio a ∪ I := by
    ext z
    simp only [I,Set.mem_Iio,Set.mem_union,Set.mem_Ico]
    grind
  have hd : Disjoint (Set.Iio a) I := Set.disjoint_left.mpr fun _ h h' => h.not_ge h'.1
  have hf (x : ℝ) : gaussianPDFReal 0 1 x = density * exp (-x^2/2) := by
    simp [gaussianPDFReal,density]
  have h₁ : (∫ _ in I,density*(1-a^2-u^2)) ≤ ∫ x in I, gaussianPDFReal 0 1 x := by
    refine setIntegral_mono_on (integrableOn_const measure_Ico_lt_top.ne)
      (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Ico ?_
    intro x hx
    rw [hf]
    apply mul_le_mul_of_nonneg_left _ density_pos.le
    refine le_trans ?_ (add_one_le_exp _)
    have hx' : x^2 ≤ 2*(a^2+(x-a)^2) := by nlinarith [sq_nonneg (2*a-x)]
    nlinarith [sq_le_sq₀ (by linarith [hx.1] : 0 ≤ x-a) hu |>.mpr (by linarith [hx.2])]
  have h₂ : (∫ x in I, gaussianPDFReal 0 1 x) ≤ ∫ _ in I,density := by
    refine setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
      (integrableOn_const measure_Ico_lt_top.ne) measurableSet_Ico ?_
    intro x _
    rw [hf]
    exact mul_le_of_le_one_right density_pos.le (exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
  unfold gaussian
  rw [he,measureReal_union hd measurableSet_Ico,add_sub_cancel_left,
    measureReal_def,gaussianReal_apply_eq_integral _ one_ne_zero,ENNReal.toReal_ofReal
      (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  unfold I at *
  rw [setIntegral_const,Real.volume_real_Ico_of_le h,smul_eq_mul,add_sub_cancel_left] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem moment (k : ℕ) :
    IntegrableOn (fun r : ℝ => exp (-r)*r^k) (Set.Ioi 0) ∧
    (∫ r in Set.Ioi (0:ℝ), exp (-r)*r^k) = k.factorial := by
  have h : (0:ℝ) < k+1 := by positivity
  simpa only [add_sub_cancel_right,rpow_natCast] using
    And.intro (GammaIntegral_convergent h)
      ((Gamma_eq_integral h).symm.trans (Gamma_nat_eq_factorial k))

variable {α : Type*} [Fintype α]

def window (P U : α → ℝ) (a b r : ℝ) :=
  ∑ x, if a ≤ U x ∧ U x < a+r/b then P x else 0

def tail (P U : α → ℝ) (a b : ℝ) :=
  ∑ x, if a ≤ U x then P x * exp (-(b*(U x-a))) else 0

theorem kernel (p x a b : ℝ) (hb : 0 < b) :
    let f := fun r : ℝ => exp (-r)*(if a ≤ x ∧ x < a+r/b then p else 0)
    IntegrableOn f (Set.Ioi 0) ∧
    (∫ r in Set.Ioi (0:ℝ), f r) = if a ≤ x then p * exp (-(b*(x-a))) else 0 := by
  by_cases h : a ≤ x
  · have he : (fun r : ℝ => exp (-r)*(if a ≤ x ∧ x < a+r/b then p else 0)) =
        (Set.Ioi (b*(x-a))).indicator (fun r => p * exp (-r)) := by
      ext r
      simp [h,Set.indicator,← sub_lt_iff_lt_add',lt_div_iff₀ hb,mul_comm]
    have hi : Set.Ioi (b*(x-a)) ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi
      (mul_nonneg hb.le (sub_nonneg.mpr h))
    dsimp only
    rw [he,ite_eq_left h,integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,Set.inter_eq_left.mpr hi,
      setIntegral_indicator measurableSet_Ioi,Set.inter_eq_right.mpr hi,integral_const_mul,
      integral_exp_neg_Ioi]
    exact ⟨(integrableOn_exp_neg_Ioi _).const_mul _,rfl⟩
  simp [h]

theorem identity (P U : α → ℝ) (a b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun r => exp (-r)*window P U a b r) (Set.Ioi 0) ∧
    (∫ r in Set.Ioi (0:ℝ), exp (-r)*window P U a b r) = tail P U a b := by
  simp only [window,mul_sum]
  constructor
  · exact integrable_finsetSum _ fun x _ => (kernel (P x) (U x) a b hb).1
  rw [integral_finsetSum _ (fun x _ => (kernel (P x) (U x) a b hb).1)]
  exact sum_congr rfl (fun x _ => (kernel (P x) (U x) a b hb).2)

def poly (A B C r : ℝ) := exp (-r)*(A + B*r+C*r^3)

theorem poly_integral (A B C : ℝ) :
    IntegrableOn (poly A B C) (Set.Ioi 0) ∧
    (∫ r in Set.Ioi (0:ℝ), poly A B C r) = A+B+C*6 := by
  have h₀ := (integrableOn_exp_neg_Ioi 0).const_mul A
  have h₁ := (moment 1).1.const_mul B
  have h₃ := (moment 3).1.const_mul C
  have h : poly A B C = fun r => A*exp (-r)+B*(exp (-r)*r^1)+C*(exp (-r)*r^3) := by
    ext r
    unfold poly
    ring
  rw [h]
  refine ⟨(h₀.add h₁).add h₃,?_⟩
  erw [integral_add (h₀.add h₁) h₃,integral_add h₀ h₁,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_exp_neg_Ioi_zero,(moment 1).2,(moment 3).2]
  norm_num [Nat.factorial]

def Approx (P U : α → ℝ) (ε : ℝ) :=
  ∀ t, |(∑ x, if U x < t then P x else 0) - gaussian t| ≤ ε

variable {P U : α → ℝ} {ε : ℝ}

/-- Quantitative Laplace estimate, uniform in the cutoff. The use of a strict CDF
makes the conclusion valid even for an atom at the threshold. -/
theorem estimate (h : Approx P U ε) (a b : ℝ) (hb : 0 < b) :
    density/b*(1-a^2-6/b^2)-2*ε ≤ tail P U a b ∧
    tail P U a b ≤ density/b+2*ε := by
  have hw (r : ℝ) (hr : 0 < r) :
      window P U a b r = (∑ x, if U x < a+r/b then P x else 0) -
        (∑ x, if U x < a then P x else 0) := by
    rw [← sum_sub_distrib]
    have h' : 0 < r/b := by positivity
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> grind
  obtain ⟨hi,he⟩ := identity P U a b hb
  obtain ⟨hl,hl'⟩ := poly_integral (-2*ε) (density/b*(1-a^2)) (-density/b^3)
  obtain ⟨hu,hu'⟩ := poly_integral (2*ε) (density/b) 0
  rw [← he]
  constructor
  · refine le_trans (le_of_eq (Eq.trans ?_ hl'.symm))
      (setIntegral_mono_on hl hi measurableSet_Ioi ?_)
    · field_simp
      ring
    intro r hr
    unfold poly
    rw [hw r hr]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have heq : density/b*(1-a^2)*r + -density/b^3*r^3 =
        r/b*(density*(1-a^2-(r/b)^2)) := by ring
    rw [add_assoc,heq]
    linarith only [(interval a (r/b) (div_nonneg (le_of_lt hr) hb.le)).1,
      (abs_le.mp (h a)).2,(abs_le.mp (h (a+r/b))).1]
  refine le_trans (setIntegral_mono_on hi hu measurableSet_Ioi ?_) (le_of_eq (hu'.trans ?_))
  · intro r hr
    unfold poly
    rw [hw r hr]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [show density/b*r = r/b*density by ring]
    linarith only [(interval a (r/b) (div_nonneg (le_of_lt hr) hb.le)).2,
      (abs_le.mp (h a)).1,(abs_le.mp (h (a+r/b))).2]
  ring


def excess (P U : α → ℝ) (a b : ℝ) :=
  ∑ x, if a ≤ U x then P x*exp (-(b*(U x-a)))*(U x-a) else 0

theorem excess_estimate (h : Approx P U ε) (hp : ∀ x, 0 ≤ P x)
    (a b : ℝ) (hb : 0 < b) :
    excess P U a b ≤ 2/b*(density/(b/2)+2*ε) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (estimate h a (b/2) (by positivity)).2
    (show 0 ≤ 2/b by positivity))
  rw [tail,mul_sum]
  refine sum_le_sum fun x _ => ?_
  split
  · have he := add_one_le_exp (b/2*(U x-a))
    have hu : U x-a ≤ 2/b * exp (b/2*(U x-a)) := by
      field_simp
      rw [show b/2*(U x-a) = (U x-a)*b/2 by ring] at he
      linarith
    apply le_trans (mul_le_mul_of_nonneg_left hu (mul_nonneg (hp x) (exp_pos _).le))
    rw [show -(b/2*(U x-a)) = -(b*(U x-a))+b/2*(U x-a) by ring,exp_add]
    exact le_of_eq (by ring)
  simp

/-- Return from the tilted distribution to the original measure. -/
theorem untilt {R T : α → ℝ} (h : Approx P U ε) (hp : ∀ x, 0 ≤ P x)
    (a b s K : ℝ) (hb : 0 < b) (hs : 0 < s) (hK : 0 < K)
    (hT : ∀ x, T x = s*(U x-a))
    (hR : ∀ x, R x = K * (P x * exp (-(b*(U x-a))))) :
    K * (density/b*(1-a^2-6/b^2)-2*ε) ≤ (∑ x, if 0 ≤ T x then R x else 0) ∧
    (∑ x, if 0 ≤ T x then R x else 0) ≤ K * (density/b+2*ε) ∧
    (∑ x, R x * max (T x) 0) ≤ K*s*(2/b*(density/(b/2)+2*ε)) := by
  have he : (∑ x, if 0 ≤ T x then R x else 0) = K * tail P U a b := by
    rw [tail,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [hT,hR,mul_nonneg_iff_of_pos_left hs,sub_nonneg,mul_ite,mul_zero]
  rw [he]
  refine ⟨mul_le_mul_of_nonneg_left (estimate h a b hb).1 hK.le,
    mul_le_mul_of_nonneg_left (estimate h a b hb).2 hK.le,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (excess_estimate h hp a b hb)
    (mul_pos hK hs).le)
  rw [excess,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [hT,hR]
  split
  · next h => rw [max_eq_left (mul_nonneg hs.le (sub_nonneg.mpr h))];exact le_of_eq (by ring)
  next h => rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hs.le
    (sub_nonpos.mpr (le_of_not_ge h)))];simp

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite.Laplace
