module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.LogRadius

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {ε η θ t u v : ℝ}

def upperSlope (ε η θ : ℝ) := log (1-ε)-logUp η θ
def lowerSlope (ε η θ : ℝ) := logDown η θ-log ε
def interiorPoint (ε η θ : ℝ) := (log (lowerSlope ε η θ/upperSlope ε η θ) -
  (logUp η θ - logDown η θ))/(upperSlope ε η θ + lowerSlope ε η θ)

theorem interior_equation (hu : 0 < upperSlope ε η θ) (hl : 0 < lowerSlope ε η θ) :
    let s := interiorPoint ε η θ
    exp (firstLog ε η θ s) * upperSlope ε η θ =
      exp (secondLog ε η θ s) * lowerSlope ε η θ := by
  let s := interiorPoint ε η θ
  have he : firstLog ε η θ s - secondLog ε η θ s =
      log (lowerSlope ε η θ/upperSlope ε η θ) := by
    have hh := (div_eq_iff (add_pos hu hl).ne').mp (show s = _ from rfl)
    unfold upperSlope lowerSlope at *
    unfold firstLog secondLog
    linarith
  have hh := congrArg exp he
  rw [exp_sub,exp_log (div_pos hl hu),div_eq_div_iff (exp_pos _).ne' hu.ne'] at hh
  exact hh.trans (mul_comm _ _)

theorem interior_line (hu : 0 < upperSlope ε η θ) (hl : 0 < lowerSlope ε η θ)
    (ht : t ≠ interiorPoint ε η θ) :
    southProfile ε η θ (symmetricTilt t) < southProfile ε η θ (symmetricTilt (interiorPoint ε η θ)) := by
  let s := interiorPoint ε η θ
  have h : upperSlope ε η θ * (t-s) ≠ 0 := mul_ne_zero hu.ne' (sub_ne_zero.mpr ht)
  have h₁ : firstLog ε η θ t = firstLog ε η θ s + upperSlope ε η θ * (t-s) := by
    unfold firstLog upperSlope; ring
  have h₂ : secondLog ε η θ t = secondLog ε η θ s + -lowerSlope ε η θ * (t-s) := by
    unfold secondLog lowerSlope; ring
  have hc : exp (firstLog ε η θ s) * upperSlope ε η θ = exp (secondLog ε η θ s) * lowerSlope ε η θ :=
    interior_equation hu hl
  rw [balanced_profile,balanced_profile,neg_lt_neg_iff]
  apply log_lt_log (by positivity)
  rw [h₁,h₂,exp_add,exp_add]
  have ha := mul_lt_mul_of_pos_left (Real.add_one_lt_exp h) (exp_pos (firstLog ε η θ s))
  have hb := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-lowerSlope ε η θ*(t-s)))
    (exp_pos (secondLog ε η θ s)).le
  change exp (firstLog ε η θ s) + exp (secondLog ε η θ s) < _
  linarith [congrArg (fun x => x*(t-s)) hc]

theorem interior_unique (hu : 0 < upperSlope ε η θ) (hl : 0 < lowerSlope ε η θ)
    (ht : interiorPoint ε η θ ∈ Set.Ioo (0:ℝ) 1) (hx : artanh η * sin θ ≠ 0) :
    let s := symmetricTilt (interiorPoint ε η θ)
    law s ∧ (∀ i, 0 < s i) ∧ southLE ε η θ = southProfile ε η θ s ∧
      ∀ p, law p → p ≠ s → southProfile ε η θ p < southProfile ε η θ s := by
  let s := symmetricTilt (interiorPoint ε η θ)
  have hs : law s := symmetricTilt_law ⟨ht.1.le,ht.2.le⟩
  have he (p : Option Bool → ℝ) (hp : law p) (hne : p ≠ s) :
      southProfile ε η θ p < southProfile ε η θ s := by
    have h : southProfile ε η θ (symmetricTilt (p none)) ≤ southProfile ε η θ s := by
      by_cases h : p none = interiorPoint ε η θ
      · rw [h]
      exact (interior_line hu hl h).le
    by_cases hd : p (some true) = p (some false)
    · have hk := hp.2
      rw [Fintype.sum_option,Fintype.sum_bool] at hk
      have hg : p = symmetricTilt (p none) := by
        funext i; rcases i with _|(_|_) <;> simp [symmetricTilt] <;> linarith
      conv_lhs => rw [hg]
      exact interior_line hu hl (fun h => hne (hg.trans (congrArg symmetricTilt h)))
    apply lt_of_lt_of_le _ h
    rw [balanced_profile,← profile_diagonal]
    exact profile_strict _ _ (mul_ne_zero (sub_ne_zero.mpr hd) hx)
  refine ⟨hs,?_,?_,he⟩
  · rintro (_|(_|_)) <;> simp [symmetricTilt] <;> linarith [ht.1,ht.2]
  apply IsGreatest.csSup_eq
  refine ⟨Set.mem_image_of_mem _ hs,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  rcases eq_or_ne p s with h|h
  · rw [h]
  exact (he p hp h).le

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
