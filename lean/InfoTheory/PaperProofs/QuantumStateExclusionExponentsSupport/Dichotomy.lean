module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Monotonicity

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable {p : ℝ} {E : Op (Fin 2)}

variable [Fintype X] {M : X → Op (Fin 2)} {s : Option Bool → ℝ}

theorem pure_overlap (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (hs : law s)
    (hM : M ∈ fullPOVM X (Fin 2)) :
    exp (-measurementMax p 0) ≤ ∑ x, overlapCoeff s (fun i => obs (equator p i) (M x)) := by
  let f x i := log (Q (M x) north)-log (obs (equator p i) (M x))
  let g x := ∑ i, s i * f x i
  have hv x : obs (equator p none) (M x) = Q (M x) north := by
    change obs (ket north) (M x) = _
    rw [obs,trace_ket]; rfl
  have hw k x : obs (equator p (some k)) (M x) = obs (noiseLaw p 0 k) (M x) := by
    cases k <;> rfl
  have hu i : ∑ x, Q (M x) north * f x i ≤ measurementMax p 0 := by
    cases i
    · simpa [f,hv] using (measurement_gap hp).1
    rename_i i
    have he := noise_pos hp 0 i
    have hh : information (noiseLaw p 0 i) north M ≤ measured (noiseLaw p 0 i) north := by
      obtain ⟨μ,hμ,hm⟩ := spectral_floor he
      let D := spectral (adj_pd north_unit hμ.le he).posSemidef
      have hb : BddAbove (scores (noiseLaw p 0 i) north) := by
        refine ⟨Q D.hamiltonian north,?_⟩
        rintro r ⟨Y,k,N,hN,rfl⟩
        let := k
        exact measured_adjusted D north_unit he hμ hm (adj_pd north_unit hμ.le he).eigenvalues_pos hN
      exact le_csSup hb ⟨X,inferInstance,M,hM,rfl⟩
    simp only [f,hw]
    apply hh.trans
    cases i
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hg : ∑ x, Q (M x) north*g x ≤ measurementMax p 0 := by
    unfold g
    simp_rw [Finset.mul_sum,mul_left_comm (Q _ _) (s _)]
    rw [sum_comm]
    simp_rw [← Finset.mul_sum]
    exact mean_bound hs hu
  apply (exp_expectation (measured_pure_law hM north_unit) hg).trans
  refine sum_le_sum fun x _ => ?_
  rcases (Q_nonneg (hM.1 x) north).eq_or_lt with hx|hx
  · rw [← hx,zero_mul]; exact overlap_nonneg _ _
  have hh : ∀ i, 0 < obs (equator p i) (M x) := by
    rintro (_|i)
    · rwa [hv]
    · rw [hw]; exact likelihood_positive north_unit (noise_pos hp 0 i) (hM.1 x) hx
  rw [overlapCoeff,ite_eq_left hh]
  conv_lhs => lhs; rw [← exp_log hx]
  rw [← exp_add]
  unfold g
  simp only [f,mul_sub,sum_sub_distrib,← Finset.sum_mul,hs.2,one_mul,average,Function.comp_apply]
  exact le_of_eq (congrArg exp (by ring))

theorem one_copy_gap (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) {R : ℝ} (h : R ∈ blockRates (equator p) 1) :
    R ≤ measurementMax p 0 := by
  have hh := single_comparison (exp_pos (-measurementMax p 0)) (fun _ _ _ _ ht hf =>
    pure_overlap hp ht hf) h
  rwa [log_exp,neg_neg] at hh

theorem eventual_advantage (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) :
    ∀ᶠ n : ℕ in atTop, ∃ R ∈ blockRates (equator p) n, ∃ S < R,
      ∀ U ∈ blockRates (equator p) 1, U ≤ S := by
  obtain ⟨S,hS,hS'⟩ := exists_between (measurement_gap hp).2
  filter_upwards [poly_small (sub_pos.mpr hS') 1 1,eventually_gt_atTop 0] with n hn hn'
  refine ⟨_,equator_dicke hp hn',_,?_,fun _ hu => one_copy_gap hp hu⟩
  rw [one_mul,pow_one] at hn
  have hh := log_le_log (by positivity) hn
  rw [log_exp] at hh
  apply hS.trans_le
  rw [le_sub_comm,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith

theorem exact_gain (hp : p ∈ Set.Ioc (0:ℝ) endpoint) :
    -(1/2)*log (3*p*(1-p)) - -log (starQ p/2*exp (binaryEntropy (thetaQ p))) = gain p := by
  have h := hp.1
  have hq : 0 < 1-p := by linarith [hp.2,endpoint_mem.2]
  have ha : 0 < 1-2*p := by linarith [hp.2,endpoint_mem.2]
  have he : starQ p/2 = (1-2*p)*√(p*(1-p)) := by rw [small_starQ hp]; ring
  rw [he,log_mul (by positivity) (exp_pos _).ne',log_exp,log_mul ha.ne' (by positivity),
    log_sqrt (mul_pos h hq).le,mul_assoc (3:ℝ),log_mul (by norm_num) (mul_pos h hq).ne',gain]
  ring

/-- The only numerical input is the single endpoint verified by
the directed-rounding check, using the same gap formula. -/
theorem two_copy_gain (hcert : 0 < gain endpoint) (hp : p ∈ Set.Ioc (0:ℝ) endpoint) :
    ∃ R ∈ blockRates (equator p) 2, ∃ S < R, ∀ U ∈ blockRates (equator p) 1, U ≤ S := by
  have h : p ∈ Set.Ioo (0:ℝ) (1/2) := ⟨hp.1,hp.2.trans_lt endpoint_mem.2⟩
  refine ⟨_,two_copy h,_,?_,fun _ hu => single_copy h hu⟩
  rw [← sub_pos,exact_gain hp]
  exact hcert.trans_le (gain_min hp)

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
