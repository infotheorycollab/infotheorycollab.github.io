module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Renyi

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable [Fintype J] [DecidableEq J] [Fintype X] {a : J → ℂ} {M : X → Op J} {μ : ℝ}
variable {t p q : ℝ}

def envelope (μ : ℝ) := log μ ^ 2 * exp (-log μ)

theorem exp_tangent (x : ℝ) : exp x - 1 ≤ x*exp x := by
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hh
  linarith

theorem exp_quadratic {x : ℝ} (hx : x ≤ 0) : exp x ≤ 1+x+x^2 := by
  nlinarith only [exp_tangent x,mul_le_mul_of_nonpos_left (add_one_le_exp x) hx]

theorem exp_quadratic' {x : ℝ} (hx : 0 ≤ x) : exp x ≤ 1+x+x^2*exp x := by
  linarith only [exp_tangent x,mul_le_mul_of_nonneg_left (exp_tangent x) hx]

theorem neg_log_square {x : ℝ} (hx : x ≤ 0) : x^2 ≤ 4*exp (-x) := by
  have he : -x/2 ≤ exp (-x/2) := by linarith [add_one_le_exp (-x/2)]
  have hk := pow_le_pow_left₀ (by linarith : 0 ≤ -x/2) he 2
  rw [sq (exp _),← exp_add,show -x/2 + -x/2 = -x by ring] at hk
  linarith

theorem contribution_upper (hμ : 0 < μ) (hp : 0 ≤ p) (h : μ*p ≤ q)
    (ht : 0 < t) (ht' : t ≤ 1) :
    contribution t p q ≤ p + t*(p*(log p-log q)) + t^2*(p*envelope μ + 4*q) := by
  have hq := (mul_nonneg hμ.le hp).trans h
  rcases hp.eq_or_lt with he|he
  · subst p; simp [contribution]; positivity
  let x := log p-log q
  have hv : 0 ≤ envelope μ := by unfold envelope; positivity
  change p*exp (t*x) ≤ p+t*(p*x)+t^2*(p*envelope μ + 4*q)
  rcases le_total x 0 with hx|hx
  · have he' : p*exp (-x) = q := by
      unfold x
      rw [neg_sub,exp_sub,exp_log ((mul_pos hμ he).trans_le h),exp_log he]
      field_simp
    have hh : p*x^2 ≤ 4*q := by
      linarith only [mul_le_mul_of_nonneg_left (neg_log_square hx) hp,he']
    linarith only [mul_le_mul_of_nonneg_left (exp_quadratic
        (mul_nonpos_of_nonneg_of_nonpos ht.le hx)) hp,
      mul_le_mul_of_nonneg_left hh (sq_nonneg t),
      mul_nonneg (sq_nonneg t) (mul_nonneg hp hv)]
  have hk : x ≤ -log μ := log_ratio_floor hμ he h
  have hh : x^2 * exp (t*x) ≤ envelope μ := by
    have hs : x^2 ≤ log μ^2 := (pow_le_pow_left₀ hx hk 2).trans_eq (neg_sq _)
    exact mul_le_mul hs (exp_le_exp.mpr ((mul_le_of_le_one_left hx ht').trans hk))
      (exp_pos _).le (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (exp_quadratic' (mul_nonneg ht.le hx)) hp,
    mul_le_mul_of_nonneg_left hh (mul_nonneg (sq_nonneg t) hp),mul_nonneg (sq_nonneg t) hq]

theorem moment_taylor (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) (hT : A.trace = 1)
    (hM : M ∈ fullPOVM X J) (hμ : 0 < μ) (h : (μ:ℂ) • (1:Op J) ≤ A)
    (ht : 0 < t) (ht' : t ≤ 1) :
    moment t A a M ≤ 1+t*information A a M + t^2*(envelope μ+4) := by
  have hp := (measured_pure_law hM ha).2
  have hq : ∑ x, obs A (M x) = 1 := (obs_law hM hA.posSemidef hT).2
  have hh := sum_le_sum (s := univ) (fun x _ => contribution_upper hμ (Q_nonneg (hM.1 x) a)
    (likelihood_floor ha hμ.le h (hM.1 x)) ht ht')
  simp only [sum_add_distrib,← mul_sum,← sum_mul,hp,hq,one_mul,mul_one] at hh
  exact hh

theorem measured_error (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) (hT : A.trace = 1)
    (hμ : 0 < μ) (h : (μ:ℂ) • (1:Op J) ≤ A) (ht : 0 < t) (ht' : t ≤ 1) :
    measuredR t A a ≤ measured A a + t*(envelope μ+4) := by
  apply csSup_le ⟨_,renyi_zero ha hT t⟩
  rintro r ⟨Y,i,N,hn,rfl⟩
  let := i
  have hb : BddAbove (scores A a) := by
    let B := spectral (adj_pd ha hμ.le hA).posSemidef
    refine ⟨Q B.hamiltonian a,?_⟩
    rintro s ⟨Z,k,F,hF,rfl⟩
    let := k
    exact measured_adjusted B ha hA hμ h (adj_pd ha hμ.le hA).eigenvalues_pos hF
  have hk : information A a N ≤ measured A a := le_csSup hb ⟨Y,i,N,hn,rfl⟩
  have hh := log_le_sub_one_of_pos ((exp_pos _).trans_le (moment_jensen ha hn A t))
  rw [div_le_iff₀ ht]
  linarith only [hh,moment_taylor ha hA hT hn hμ h ht ht',mul_le_mul_of_nonneg_left hk ht.le]

theorem measured_limit (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) (hT : A.trace = 1) :
    Tendsto (fun t => measuredR t A a) (𝓝[>] 0) (𝓝 (measured A a)) := by
  let := anchor_nonempty ha
  obtain ⟨μ,hμ,h⟩ := spectral_floor hA
  have hh : Tendsto (fun t : ℝ => measured A a + t*(envelope μ+4)) (𝓝[>] 0)
      (𝓝 (measured A a)) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0))).mul_const
      (envelope μ+4)).const_add (measured A a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact measured_le_R hA ha hT ht
  · filter_upwards [self_mem_nhdsWithin,Ioc_mem_nhdsGT (show (0:ℝ)<1 from one_pos)] with t ht ht'
    exact measured_error ha hA hT hμ h ht ht'.2

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
