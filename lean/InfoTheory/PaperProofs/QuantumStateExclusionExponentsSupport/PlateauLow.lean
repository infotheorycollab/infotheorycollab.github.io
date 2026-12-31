module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Coherent

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology Spectral
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {J : Type} [Fintype J] [DecidableEq J] {U : Op J} {n : ℕ}
variable {δ : ℝ} {a : Fin 3}

theorem beam_project (hd : δ < 1/4) (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, sizeSq (beam n 1 a - xCut n δ *ᵥ beam n 1 a) ≤ ε := by
  let v := phaseGate a *ᵥ wave 1
  let q := weights (xData.Uᴴ *ᵥ v)
  have hq := xData.weights_law (beam_unit' 1 a)
  have hm : average q spinX = 1/4 := by rw [← xData.functional_eval]; exact beam_mean ha
  filter_upwards [concentration hq spinX (sub_pos.mpr hd) hε] with n hn
  let g : (Fin n → Fin 2) → ℝ := flag (total spinX) (n*δ)
  have hg : ∀ i, 1 - g i ≤ 1 := fun i => by unfold g flag; split <;> norm_num
  have hh := hn _ 0 le_rfl hg (fun i => by
    unfold g flag
    split
    · exact Or.inr (by norm_num)
    · exact Or.inl (le_trans (by rw [centered_total,hm]; linarith) (neg_le_abs _)))
  simp only [average,mul_sub,mul_one,sum_sub_distrib,(mass_law hq n).2] at hh
  rw [cut_residual (xCut_props n δ).1.isHermitian (xCut_props n δ).2.2,beam_unit,
    xCut,Spectral.functional_eval]
  simp only [Spectral.lift,← tensor_adjoint,beam,tensor_vec,average,copies_weights]
  simpa only [g,zero_add] using hh

theorem orbit_low (hd : 0 < δ) (hu : δ < 1/4) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 3*sectorMass n + 1 - 4*ε ≤ Q (xCut n δ) (orbitSum n 1) := by
  filter_upwards [beam_project (a := 1) hu (by decide) hε,beam_project (a := 2) hu (by decide) hε,
    eventually_gt_atTop 0] with n h₁ h₂ hn
  let v := orbitSum n 1
  let b := beam n 1 0
  let P := xCut n δ
  have hh := xCut_props n δ
  have hz : P *ᵥ b = 0 := by
    rw [show P = _ from rfl,show b = _ from rfl,xCut_eigen,ite_eq_right ?_,Complex.ofReal_zero,zero_smul]
    change ¬(n:ℝ)*δ ≤ n*(-1/2)
    have hn' : (0:ℝ) < n := by positivity
    nlinarith
  have he : Q P (v-b) = Q P v := by
    rw [Q,Q,quad,quad,mulVec_sub,hz,sub_zero,star_sub,sub_dotProduct,
      orthogonal_image hh.1.isHermitian hz,sub_zero]
  have hw : v-b = beam n 1 1 + beam n 1 2 := by
    unfold v orbitSum b
    rw [Fin.sum_univ_three]
    abel
  have h : sizeSq (v-b - P *ᵥ (v-b)) ≤ 4*ε := by
    rw [hw,mulVec_add,add_sub_add_comm]
    exact (size_triangle _ _).trans (by unfold P; linarith)
  rw [cut_residual hh.1.isHermitian hh.2.2,he,size_sub,pairing_comm] at h
  unfold v b P at h
  rw [orbit_norm,beam_unit,orbit_first] at h
  linarith

theorem low_attainment (hd : 0 < δ) (hu : δ < 1/4) {r : ℝ} (hr : r < 2/3) :
    ∀ᶠ n : ℕ in atTop, r < plateau δ n := by
  let ε := (2/3-r)/2
  have hp : 0 < ε := by unfold ε; linarith
  have he : Tendsto (fun n => 3*sectorMass n + 1 - 4*ε - r*(9*sectorMass n))
      atTop (𝓝 (3*(1/3) + 1 - 4*ε - r*(9*(1/3)))) := by
    exact (((overlap_limit.const_mul 3).add_const 1).sub_const (4*ε)).sub
      ((overlap_limit.const_mul 9).const_mul r)
  filter_upwards [orbit_low hd hu hp,overlap_limit.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/3)),
    he.eventually (lt_mem_nhds (by unfold ε; linarith : (0:ℝ) < 3*(1/3) + 1 - 4*ε - r*(9*(1/3))))]
    with n hn hp' h
  have hv : 0 < sizeSq (orbitSum n 1) := by rw [orbit_norm]; exact mul_pos (by norm_num) hp'
  refine lt_of_lt_of_le ?_ (score_witness (xCut_props n δ).2.1 (orbit_symmetric n 1)
    (orbit_fixed n 1) hv)
  rw [lt_div_iff₀ hv,orbit_norm]
  linarith

theorem plateau_barrier (hd : 0 < δ) (n : ℕ) :
    plateau δ n ≤ 2/3 + 2*√(exp (-(δ/6*δ)*n)) := by
  apply csSup_le (score_nonempty _)
  rintro r ⟨v,_,hi,hv,rfl⟩
  exact trine_barrier hd hv hi

theorem barrier_limit (hd : 0 < δ) {r : ℝ} (hr : 2/3 < r) :
    ∀ᶠ n : ℕ in atTop, plateau δ n < r := by
  have ht : Tendsto (fun n : ℕ => exp (-(δ/6*δ)*n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by
      exact neg_neg_of_pos (by positivity : 0 < δ/6*δ)))
  have he := (ht.sqrt.const_mul 2).const_add (2/3)
  rw [Real.sqrt_zero,mul_zero,add_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds hr)] with n hn
  exact (plateau_barrier hd n).trans_lt hn

theorem lower_plateau (hd : 0 < δ) (hu : δ < 1/4) : Tendsto (plateau δ) atTop (𝓝 (2/3)) :=
  tendsto_order.mpr ⟨fun _ => low_attainment hd hu,fun _ => barrier_limit hd⟩

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
