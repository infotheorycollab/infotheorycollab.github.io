module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.TrineCap

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology Spectral
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {J : Type} [Fintype J] [DecidableEq J] {U : Op J} {n : ℕ}
variable {δ : ℝ} {a : Fin 3}

theorem endpoint_cut (n : ℕ) : xCut n (1/2) = ket (beam n 0 0) := by
  rw [xCut,Spectral.expand,sum_eq_single (fun _ => 0)]
  · have h : total spinX (fun _ : Fin n => 0) = n*(1/2:ℝ) := by
      simp [total,spinX,pairValues]
    rw [flag,h,ite_eq_left le_rfl,Complex.ofReal_one,one_smul,beam_zero]
    rfl
  · intro i _ hi
    have hh : total spinX i < n*(1/2:ℝ) := by
      obtain ⟨k,hk⟩ := Function.ne_iff.mp hi
      have he : i k = 1 := by change i k ≠ 0 at hk; omega
      calc
        _ < ∑ _ : Fin n, (1/2:ℝ) := sum_lt_sum (fun l _ => by
          generalize i l = j; fin_cases j <;> norm_num [spinX,pairValues])
            ⟨k,mem_univ _,by rw [he]; norm_num [spinX,pairValues]⟩
        _ = _ := by simp
    rw [flag,ite_eq_right hh.not_ge,Complex.ofReal_zero,zero_smul]
  · simp

theorem sectorMass_pos (n : ℕ) : 0 < sectorMass n := by
  by_cases h : n = 0
  · subst n; norm_num [sectorMass]
  by_cases he : n = 1
  · subst n; rw [overlap_formula]; norm_num [Real.cos_pi_div_three]
  rw [overlap_formula]
  have ht : (1/2:ℝ)^n ≤ (1/2:ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hk := neg_one_le_cos (n*π/3)
  apply div_pos _ (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 2*(1/2:ℝ)^n)]

theorem endpoint_score (n : ℕ) : plateau (1/2) n = sectorMass n := by
  unfold plateau
  rw [endpoint_cut]
  apply le_antisymm
  · apply csSup_le (score_nonempty _)
    rintro r ⟨v,_,hi,hv,rfl⟩
    have h := ket_cauchy (orbitSum n 0) v
    rw [orbit_norm,hv,Q,ket_quad,Complex.ofReal_re,orbitSum,star_sum,sum_dotProduct] at h
    simp_rw [invariant_pair n 0 hi] at h
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,norm_mul] at h
    norm_num at h
    rw [Q,ket_quad,Complex.ofReal_re]
    linarith
  · have hv : 0 < sizeSq (orbitSum n 0) := by rw [orbit_norm]; exact mul_pos (by norm_num) (sectorMass_pos n)
    refine le_trans ?_ (score_witness (show ket (beam n 0 0) ≤ 1 by
      rw [← endpoint_cut]; exact (xCut_props _ _).2.1) (orbit_symmetric n 0) (orbit_fixed n 0) hv)
    rw [le_div_iff₀ hv,orbit_norm,Q,ket_quad,Complex.ofReal_re]
    have h := (orbit_first n 0).symm.le.trans (Complex.re_le_norm _)
    nlinarith [sq_le_sq₀ (mul_nonneg (by norm_num) (sectorMass_pos n).le) (norm_nonneg _) |>.mpr h]

theorem plateau_attain (hd : δ ≤ 1/2) (n : ℕ) : sectorMass n ≤ plateau δ n := by
  rw [← endpoint_score]
  apply csSup_le (score_nonempty _)
  rintro r ⟨v,hs,hi,hv,rfl⟩
  have he : xCut n (1/2) ≤ xCut n δ := by
    apply Spectral.functional_mono
    intro i
    unfold flag
    split
    · rw [ite_eq_left ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)).trans ‹_›)]
    · split <;> norm_num
  exact (Q_mono he _).trans (le_csSup (score_bound (xCut_props n δ).2.1) ⟨v,hs,hi,hv,rfl⟩)

theorem phase_positive (hd : 1/4 < δ) : ∃ t, 0 < t ∧ 0 < phaseRate t δ := by
  by_contra! h
  have hm : IsMaxOn (fun t => phaseRate t δ) (Set.Icc 0 1) 0 := by
    intro x hx
    rcases hx.1.eq_or_lt with h'|h'
    · exact le_of_eq (by rw [h'])
    simpa [phaseRate,phaseLoss] using h x h'
  have he : HasDerivAt (fun t => phaseRate t δ) (2*δ-1/2) 0 := by
    have hg := (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const δ).sub
      (((Real.hasDerivAt_sinh 0).div_const 2).arsinh)
    exact hg.congr_deriv (by simp)
  have hk := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos he.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc _ _).segment_subset
      (show (0:ℝ) ∈ Set.Icc 0 1 by simp) (show (1:ℝ) ∈ Set.Icc 0 1 by simp)))
  simp only [ContinuousLinearMap.toSpanSingleton_apply,sub_zero,one_smul] at hk
  linarith

theorem upper_plateau (hd : 1/4 < δ) (hu : δ ≤ 1/2) :
    Tendsto (plateau δ) atTop (𝓝 (1/3)) := by
  obtain ⟨t,ht,hc⟩ := phase_positive hd
  have he : Tendsto (fun n : ℕ => exp (-(phaseRate t δ)*n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  have hh := ((he.const_mul 2).const_add 1).div_const 3
  rw [mul_zero,add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le overlap_limit hh (plateau_attain hu) (fun n => ?_)
  apply csSup_le (score_nonempty _)
  rintro r ⟨v,_,hi,hv,rfl⟩
  exact trine_exponential ht δ 0 (by simpa [chargedGate,root3] using hi 1) hv

def topProfile (u : ℝ) := (1-u^2)/4 + √(u^2 + ((1-u^2)/4)^2)

theorem top_identity (t : ℝ) : exp (-phaseRate t (1/2)) = topProfile (exp (-t)) := by
  have he : exp (-t)*(sinh t/2) = (1-exp (-t)^2)/4 := by
    rw [sinh_eq]
    have h : exp (-t) * exp t = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
    linear_combination 1/4 * h
  rw [phaseRate,phaseLoss,show -(2*t*(1/2)-arsinh (sinh t/2)) = -t + arsinh (sinh t/2) by ring,
    exp_add,exp_arsinh,mul_add,he,topProfile,← he]
  congr 1
  rw [show exp (-t)^2 + (exp (-t)*(sinh t/2))^2 = exp (-t)^2 * (1+(sinh t/2)^2) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq (exp_pos _).le]

theorem top_supremum :
    IsLUB ((fun t => phaseRate t (1/2)) '' Set.Ioi (0:ℝ)) (log 2) := by
  constructor
  · rintro _ ⟨t,_,rfl⟩
    rw [← neg_le_neg_iff,← exp_le_exp,top_identity,exp_neg,exp_log (by norm_num),topProfile]
    have h : (1+exp (-t)^2)/4 ≤ √(exp (-t)^2+((1-exp (-t)^2)/4)^2) := by
      apply le_of_sq_le_sq _ (sqrt_nonneg _)
      rw [sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (exp (-t))]
    linarith
  · intro u hu
    have ht : Tendsto (fun t => exp (-phaseRate t (1/2))) atTop (𝓝 (1/2)) := by
      have h : ContinuousAt topProfile 0 := by unfold topProfile; fun_prop
      simp_rw [top_identity]
      have he : topProfile 0 = 1/2 := by
        unfold topProfile
        rw [show (1-(0:ℝ)^2)/4 = 1/4 by norm_num,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,sqrt_sq (by norm_num)]
        norm_num
      rw [← he]
      exact h.tendsto.comp tendsto_exp_neg_atTop_nhds_zero
    rw [← neg_le_neg_iff,← exp_le_exp,exp_neg (log 2),exp_log (by norm_num),show (2:ℝ)⁻¹ = 1/2 by norm_num]
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    filter_upwards [eventually_gt_atTop 0] with t hh
    exact exp_le_exp.mpr (neg_le_neg (hu (Set.mem_image_of_mem _ hh)))

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
