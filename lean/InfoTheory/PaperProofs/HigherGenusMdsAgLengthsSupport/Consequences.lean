module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Branches

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
noncomputable section
open Real

variable {g n k : ℕ} {P ε r ρ : ℝ}

lemma lead_three : lead 3 = 4 := by norm_num [lead, Real.cos_pi_div_three]

lemma lead_four : lead 4 = 3*√2 := by
  norm_num [lead, Real.cos_pi_div_four]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma explicit_four (hP : 0 ≤ P) :
    (√((P+6)*(P+30))-(P+6))/2 = 12/(√(1+24/(P+6))+1) := by
  have he : (P+6)*(P+30)=(P+6)^2*(1+24/(P+6)) := by field_simp; ring
  rw [he, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    eq_div_iff (by positivity)]
  have h := Real.sq_sqrt (show 0 ≤ 1+24/(P+6) by positivity)
  have hh := congrArg (fun z : ℝ => z*(P+6)) h
  rw [add_mul, div_mul_cancel₀ _ (by positivity)] at hh
  linarith

lemma strict_improvement (hg : 3 ≤ g) : nextLead g < lead g := by
  have hn : 3 ≤ (g:ℝ) := by exact_mod_cast hg
  have hp : 0 < (g:ℝ) := by linarith
  have hx : π/((g:ℝ)+1) < π/(g:ℝ) :=
    div_lt_div_of_pos_left pi_pos hp (by linarith)
  have hy : π/(g:ℝ) ≤ π := div_le_self pi_pos.le (by linarith)
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hy hx
  exact div_lt_div_of_pos_left (by linarith : 0 < (g:ℝ)-1) (cos_pos hg) hc

lemma next_one (hg : 3 ≤ g) : 1 ≤ nextLead g := by
  have hp : 0 < cos (π/((g:ℝ)+1)) := by
    rw [← angle_next (by omega), ← corr_first]
    exact (corr_bound _ _ (by omega)).1
  rw [nextLead, le_div_iff₀ hp]
  have hn : 3 ≤ (g:ℝ) := by exact_mod_cast hg
  linarith [cos_le_one (π/((g:ℝ)+1))]

lemma phi_one (hg : 3 ≤ g) (hP : 0 ≤ P) : 1 ≤ phi g P := by
  apply Mix.optimized _ hg hP
  intro a ha hs _
  have hg' : 1 ≤ (g:ℝ)-1 := by have : 3 ≤ (g:ℝ) := (by exact_mod_cast hg); linarith
  rw [one_mul]
  refine (corr_general a ha (by omega : 1 < g)).2.trans ?_
  exact (le_mul_of_one_le_left hs.le hg').trans (le_add_of_nonneg_right
    (mul_nonneg hP (mul_nonneg (ha _ (by omega)) (ha _ (by omega)))))

/-- A uniform gap whenever P stays a fixed distance below the threshold.
Together with the two explicit errors this gives the saturation window. -/
theorem uniform_gap (hg : 3 ≤ g) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ nextLead g ≤ lead g - δ ∧
      ∀ P : ℝ, 0 ≤ P → P ≤ lead g - ε → phi g P ≤ lead g - δ := by
  suffices ∃ y : ℝ, y < lead g ∧ ∀ P : ℝ, 0 ≤ P → P ≤ lead g - ε → phi g P ≤ y by
    obtain ⟨y,hy,hu⟩ := this
    refine ⟨lead g - max y (nextLead g), sub_pos.mpr (max_lt hy (strict_improvement hg)),
      by rw [sub_sub_cancel]; exact le_max_right _ _, ?_⟩
    intro P hp hp'
    rw [sub_sub_cancel]
    exact (hu P hp hp').trans (le_max_left _ _)
  by_cases hbig : lead g < ε
  · exact ⟨lead g-1, by linarith, fun P hp hp' => by linarith⟩
  have hC : 0 ≤ lead g - ε := sub_nonneg.mpr (le_of_not_gt hbig)
  by_cases h3 : g=3
  · subst g
    refine ⟨2*√((lead 3-ε)/2+2), ?_, ?_⟩
    · rw [lead_three] at *
      nlinarith [Real.sq_sqrt (show 0 ≤ (4-ε)/2+2 by linarith)]
    intro P hp hp'
    rw [phi, ite_eq_left rfl]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (by linarith)) (by norm_num))
  by_cases h4 : g=4
  · subst g
    refine ⟨12/(√(1+24/(lead 4-ε+6))+1), ?_, ?_⟩
    · rw [← explicit_four hC, lead_four] at *
      have hu := Real.sq_sqrt (show 0 ≤ (3*√2-ε+6)*(3*√2-ε+30) by positivity)
      have hv := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      have hw : 0 < 3*√2-ε+6+2*(3*√2) := by positivity
      nlinarith [mul_pos hε (show 0 < 6-3*√2 by nlinarith [Real.sqrt_nonneg 2])]
    intro P hp hp'
    simp only [phi, show (4:ℕ) ≠ 3 by decide, ite_false, ite_true]
    apply (min_le_right _ _).trans
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (add_le_add
      (Real.sqrt_le_sqrt (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (by linarith)))) le_rfl)
  have ha : 0 < alpha g := by
    rw [← weight_zero (show 2 ≤ g by omega)]
    exact weight_pos (Nat.zero_le _)
  have hc := cos_pos hg
  have hG : 0 < (g:ℝ)-1 := by have : 3 ≤ (g:ℝ) := (by exact_mod_cast hg); linarith
  have hl : 0 < lead g := lt_of_lt_of_le one_pos (lead_one hg)
  refine ⟨lead g-ε^2*alpha g^2/(4*((g:ℝ)-1)*cos (π/(g:ℝ))+2*lead g*alpha g^2),
    sub_lt_self _ (by positivity), ?_⟩
  intro P hp hp'
  rw [phi, ite_eq_right h3, ite_eq_right h4]
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
  rw [perturb, max_eq_left (by linarith : 0 ≤ lead g - P)]
  apply sub_le_sub le_rfl
  have hd : 0 < lead g-P := by linarith
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le (by linarith : ε ≤ lead g-P) _)
    (sq_nonneg _)) (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))


def rateRoot (ρ : ℝ) := (2/min ρ (1-ρ))^(1/3:ℝ)
def fixedError (r : ℝ) := (r^2*log (r^2))^(1/3:ℝ)

/-- Conversion common to both alternatives, including the case n < √q. -/
theorem fixed_transfer (hρ : 0 < ρ) (hρ' : ρ < 1) (hk : 0 < k) (hkn : k < n)
    (hrate : k = ⌊ρ*n⌋₊) (hr : 1 ≤ r) {c K : ℝ} (hc : 1 ≤ c) (hK : 0 ≤ K)
    (hu : (n:ℝ) ≤ c*r + K*(rootError n k r*r)) :
    (n:ℝ) ≤ c*r + K*rateRoot ρ*fixedError r := by
  have hr' : 0 < r := by linarith
  have hμ := lt_min hρ (sub_pos.mpr hρ')
  have hL := log_nonneg (one_le_pow₀ hr (n := 2))
  have hH : 0 < ((min k (n-k):ℕ):ℝ) := by exact_mod_cast lt_min hk (Nat.sub_pos_of_lt hkn)
  have hc' : 0 ≤ rateRoot ρ := by unfold rateRoot; positivity
  have he : 0 ≤ fixedError r := by unfold fixedError; positivity
  by_cases hsmall : (n:ℝ) ≤ r
  · exact (hsmall.trans (le_mul_of_one_le_left hr'.le hc)).trans
      (le_add_of_nonneg_right (by positivity))
  rw [mul_assoc K]
  refine hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hK))
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [mul_pow, mul_pow, rootError, rateRoot, fixedError, cubeRoot _ (by positivity),
    cubeRoot _ (by positivity), cubeRoot _ (by positivity)]
  have hm := (mul_le_mul_of_nonneg_left (not_le.mp hsmall).le hμ.le).trans
    (min_dimension hρ hρ' hk hkn hrate)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hH hμ]
  linarith [mul_le_mul_of_nonneg_right hm (mul_nonneg hL (sq_nonneg r))]

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
