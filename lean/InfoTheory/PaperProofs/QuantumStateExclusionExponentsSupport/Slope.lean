module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Planar
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {η θ : ℝ}

theorem artanh_derivative {x : ℝ} (hx : x ∈ Set.Ioo (-1:ℝ) 1) :
    HasDerivAt artanh (1/(1-x^2)) x := by
  have hp : 0 < 1+x := by linarith [hx.1]
  have hq : 0 < 1-x := by linarith [hx.2]
  have hm : 0 < 1-x^2 := by nlinarith [mul_pos hp hq]
  have ha := ((hasDerivAt_id' x).const_add 1).log hp.ne'
  have hb := ((hasDerivAt_id' x).const_sub 1).log hq.ne'
  refine (((ha.sub hb).const_mul (1/2)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · field_simp
    ring
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  rw [artanh_eq_half_log ⟨hy.1.le,hy.2.le⟩,log_div (by linarith [hy.1]) (by linarith [hy.2])]
  rfl

theorem slope_jump (hη : η ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivWithinAt (phase η) (-η) (Set.Iic (0:ℝ)) 0 ∧
    HasDerivWithinAt (phase η) (-artanh η) (Set.Ici (0:ℝ)) 0 ∧
    -η - -artanh η = artanh η - η ∧ 0 < artanh η - η := by
  refine ⟨?_,?_,by ring,?_⟩
  · have hd := ((artanh_derivative (show -η*(0:ℝ) ∈ Set.Ioo (-1:ℝ) 1 by norm_num)).comp 0
      ((hasDerivAt_id' (0:ℝ)).const_mul (-η))).const_add (baseline η)
    refine (hd.congr_deriv (show _ = -η by simp)).hasDerivWithinAt.congr_of_mem ?_ le_rfl
    intro x hx
    rcases (show x ≤ 0 from hx).eq_or_lt with h|h
    · subst x; simp [phase]
    · simp [phase,h.not_ge]
  · have hd := ((hasDerivAt_id' (0:ℝ)).mul_const (artanh η)).const_sub (baseline η)
    refine (hd.congr_deriv (show _ = -artanh η by simp)).hasDerivWithinAt.congr_of_mem ?_ le_rfl
    exact fun x hx => ite_eq_left hx
  let f (x : ℝ) := artanh x - x
  have hd (x : ℝ) (hx : x ∈ Set.Icc 0 η) : HasDerivAt f (1/(1-x^2)-1) x :=
    (artanh_derivative ⟨by linarith [hx.1],hx.2.trans_lt hη.2⟩).sub (hasDerivAt_id' x)
  have hm : StrictMonoOn f (Set.Icc 0 η) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x hx =>
      (hd x hx).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro x hx
    rw [(hd x ⟨hx.1.le,hx.2.le⟩).deriv]
    have ht := hx.2.trans hη.2
    have hp : 0 < 1-x^2 := by nlinarith [hx.1]
    exact sub_pos.mpr ((lt_div_iff₀ hp).mpr (by nlinarith [sq_pos_of_pos hx.1]))
  simpa [f] using hm (Set.left_mem_Icc.mpr hη.1.le) (Set.right_mem_Icc.mpr hη.1.le) hη.1

theorem phase_minimum (hη : η ∈ Set.Ioo (0:ℝ) 1) (θ : ℝ) :
    phase η (cos θ) = min (exponentInf (harmonic north (polarFamily η θ)))
      (baseline η - cos θ*artanh η) := by
  have hw : (1/3:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by constructor <;> norm_num
  have ht := polar_phase hη θ hw (p := fun _ => 1/3) (fun _ => hw)
  have hρ (x : Bool) : (polarFamily η θ x).PosDef := by
    cases x
    · exact polar_pd hη _
    · exact polar_pd hη _
  have he (x : Bool) : (polarFamily η θ x).trace = 1 := by cases x <;> exact polar_trace _ _
  have h₁ := (harmonic_exponent hρ (fun x => state_contraction (hρ x).posSemidef (he x))
    north_unit hw.1 hw.2 (p := fun _ => 1/3) (fun _ => hw.1)).2.2.2
  rw [ht.limsup_eq] at h₁
  have h₂ : phase η (cos θ) ≤ baseline η - cos θ*artanh η := by
    let D := planarData hη hη θ θ
    have hd x : Q (D x).hamiltonian north ≤ baseline η - cos θ * artanh η := by
      cases x
      · change Q (polarData hη (-θ)).hamiltonian north ≤ _
        rw [Q,polar_log,meridian_quad,Complex.ofReal_re,cos_neg]; exact le_of_eq (by ring)
      · change Q (polarData hη θ).hamiltonian north ≤ _
        rw [Q,polar_log,meridian_quad,Complex.ofReal_re]; exact le_of_eq (by ring)
    have hs x : ∀ j, 0 < (D x).s j := by
      cases x
      · exact polar_eigen hη (-θ)
      · exact polar_eigen hη θ
    by_contra! h
    obtain ⟨S,hS,hR⟩ := exists_between h
    obtain ⟨n,hn,hv,h₀⟩ := ((barycentric_bound D hρ he hs north_unit hd hw.1 (p := fun _ => 1/3)
      (fun _ => hw.1) hS).and ((ht.eventually (lt_mem_nhds hR)).and
      (eventually_gt_atTop 0))).exists
    have hh := log_lt_log (exp_pos _) hn
    rw [log_exp] at hh
    change S < -log (optimal north (polarFamily η θ) (1/3) (fun _ => 1/3) n) / n at hv
    have hk := (lt_div_iff₀ (show 0 < (n:ℝ) by positivity)).mp hv
    change -↑n*S < log (optimal north (polarFamily η θ) (1/3) (fun _ => 1/3) n) at hh
    linarith
  refine le_antisymm (le_min h₁ h₂) ?_
  unfold phase
  split
  · exact min_le_right _ _
  · rw [polar_harmonic hη]; exact min_le_left _ _

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
