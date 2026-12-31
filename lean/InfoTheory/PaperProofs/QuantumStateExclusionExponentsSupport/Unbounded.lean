module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.FullRank

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {ε η θ t u v : ℝ}
variable {p : Option Bool → ℝ}

theorem base_tilt_upper (hη : η ∈ Set.Ioo (0:ℝ) 1) : baseline η ≤ artanh η + log 2 := by
  rw [baseline,Real.artanh_eq_half_log ⟨by linarith [hη.1],hη.2.le⟩,
    show 1-η^2 = (1+η)*(1-η) by ring,log_mul (by linarith [hη.1]) (by linarith [hη.2]),
    log_div (by linarith [hη.1]) (by linarith [hη.2])]
  linarith [log_nonneg (show 1 ≤ 1+η by linarith [hη.1])]

theorem tuned_family (ht : 0 < t) :
    let ε := (1+exp (6*t))⁻¹
    let η := tanh t
    ε ∈ Set.Ioo (0:ℝ) (1/2) ∧ η ∈ Set.Ioo (0:ℝ) 1 ∧ log ε = log (1-ε)-6*t := by
  dsimp only
  have he : 1 < exp (6*t) := Real.one_lt_exp_iff.mpr (by linarith)
  have hh : 1 - (1+exp (6*t))⁻¹ = exp (6*t)/(1+exp (6*t)) := by field_simp; ring
  refine ⟨⟨by positivity,?_⟩,⟨?_,Real.tanh_lt_one _⟩,?_⟩
  · rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  · rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr ht) (cosh_pos t)
  · rw [hh,log_div (exp_pos _).ne' (by positivity),log_exp,log_inv]
    ring

theorem south_lower (hc : cos θ = -1/2) (ht : log ε = log (1-ε)-6*artanh η) :
    (6*baseline η + 3*artanh η - log (1-ε))/7 - log 2 ≤ southLE ε η θ := by
  have h : firstLog ε η θ (1/7) = secondLog ε η θ (1/7) := by
    rw [firstLog,secondLog,logUp,logDown,ht,hc]
    ring
  refine le_trans ?_ (southLE_lower ε η θ (show (1/7:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num))
  rw [← h,← two_mul,log_mul (by norm_num) (exp_pos _).ne',log_exp,firstLog,logUp,hc]
  exact le_of_eq (by ring)

/-- A one-parameter family with an explicit, divergent separation.
The prior may be chosen after the states. -/
theorem faithful_unbounded (M : ℝ) :
    ∃ ε η θ, ε ∈ Set.Ioo (0:ℝ) (1/2) ∧ η ∈ Set.Ioo (0:ℝ) 1 ∧
      (∀ i, (southFamily ε η θ i).PosDef ∧ (southFamily ε η θ i).trace = 1) ∧
      ¬ Commute (noisy ε) (polar η θ) ∧ ¬ Commute (noisy ε) (polar η (-θ)) ∧
      ¬ Commute (polar η θ) (polar η (-θ)) ∧
      ∀ p, (∀ i, p i ∈ Set.Ioc (0:ℝ) 1) →
        M < southLE ε η θ - limsup (rate (errorProb (southFamily ε η θ) p)) atTop := by
  obtain ⟨t,ht⟩ := exists_gt (max 0 (7*(M+2*log 2+artanh (1/2))/2))
  obtain ⟨ht₀,ht'⟩ := max_lt_iff.mp ht
  let η := tanh t
  let ε := (1+exp (6*t))⁻¹
  let θ := π-π/3
  have hc : cos θ = -1/2 := by rw [show θ = _ from rfl,cos_pi_sub,cos_pi_div_three]; ring
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by unfold θ; linarith [pi_pos])
    (by unfold θ; linarith [pi_pos])
  obtain ⟨hε,hη,he⟩ := tuned_family ht₀
  have hm : cos θ < 0 := by rw [hc]; norm_num
  obtain ⟨ha,hb,hd,hf⟩ := south_states hε hη hm hs
  refine ⟨ε,η,θ,hε,hη,ha,hb,hd,hf,fun p hp => ?_⟩
  have hu := south_converse (ε := ε) (η := η) ⟨hε.1,by linarith [hε.2]⟩ hη hm.le hp
  have hg := south_lower (ε := ε) (η := η) hc (by rw [show artanh η = t from artanh_tanh t]; exact he)
  have hv := base_tilt_upper (η := η) hη
  have hq : artanh (-η*cos θ) < artanh (1/2) := by
    rw [hc]
    apply Real.artanh_lt_artanh _ (by norm_num)
    · have heη : η < 1 := hη.2
      linarith
    · linarith [show 0 < η from hη.1]
  have hl : -log 2 ≤ log (1-ε) := by
    rw [← log_inv]
    apply log_le_log (by norm_num)
    have heε : ε < 1/2 := hε.2
    linarith
  have hh : artanh η = t := artanh_tanh t
  linarith

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
