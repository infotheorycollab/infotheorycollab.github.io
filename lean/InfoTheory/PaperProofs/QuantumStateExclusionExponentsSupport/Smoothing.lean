module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Variance

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable [Fintype J] [DecidableEq J] [Fintype X] {a : J → ℂ} {M : X → Op J} {μ : ℝ}

variable [Fintype K] {t : ℝ} {p q : J → ℝ} {u v : K → ℝ}

def logMean (p q : J → ℝ) (t : ℝ) := ∑ j, p j * log (q j + t)

def inverseMean (p q : J → ℝ) (t : ℝ) := ∑ j, p j / (q j + t)

omit [DecidableEq J] in
theorem logMean_deriv (p : J → ℝ) (hq : ∀ j, 0 < q j) (ht : 0 ≤ t) :
    HasDerivAt (logMean p q) (inverseMean p q t) t := by
  unfold logMean inverseMean
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hp : 0 < q j + t := add_pos_of_pos_of_nonneg (hq j) ht
  exact ((((hasDerivAt_id' t).const_add (q j)).log hp.ne').const_mul (p j)).congr_deriv
    (by ring)

omit [DecidableEq J] in
theorem logMean_limit (hp : law p) (hq : ∀ j, 0 < q j) :
    Tendsto (fun t => logMean p q t - log t) atTop (𝓝 0) := by
  have ht (j : J) : Tendsto (fun t : ℝ => p j * log (q j/t + 1)) atTop (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => q j/t + 1) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := q j)).div_atTop ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)) |>.add_const 1
    simpa using (hh.log one_ne_zero).const_mul (p j)
  have hk : Tendsto (fun t : ℝ => ∑ j, p j * log (q j/t + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum univ (fun j _ => ht j))
  apply hk.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht'
  have he j : log (q j/t + 1) = log (q j + t) - log t := by
    rw [← log_div (add_pos (hq j) ht').ne' ht'.ne',add_div,div_self ht'.ne']
  simp only [logMean,he,mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul]

omit [DecidableEq J] in
/-- Pointwise inverse comparison implies logarithmic comparison. Equality
forces equality at every positive shift. -/
theorem logMean_compare (hp : law p) (hu : law u) (hq : ∀ j, 0 < q j) (hv : ∀ k, 0 < v k)
    (h : ∀ t : ℝ, 0 ≤ t → inverseMean p q t ≤ inverseMean u v t) :
    -logMean p q 0 ≤ -logMean u v 0 ∧
      (-logMean p q 0 = -logMean u v 0 → inverseMean p q 1 = inverseMean u v 1) := by
  let f t := logMean p q t - logMean u v t
  let g t := inverseMean p q t - inverseMean u v t
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (g t) t :=
    (logMean_deriv p hq ht).sub (logMean_deriv u hv ht)
  have hm : AntitoneOn f (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (f' := g)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => sub_nonpos.mpr (h t (interior_subset ht)))
  have hf : Tendsto f atTop (𝓝 0) := by
    simpa only [sub_sub_sub_cancel_right,sub_zero,f] using
      (logMean_limit hp hq).sub (logMean_limit hu hv)
  have hh t (ht : 0 ≤ t) : 0 ≤ f t := by
    apply le_of_tendsto hf
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hm ht (ht.trans hs) hs
  have he := hh 0 le_rfl
  unfold f at he
  refine ⟨by linarith,fun h₀ => ?_⟩
  have hk : HasDerivAt (fun _ => (0:ℝ)) (g 1) (1:ℝ) := by
    apply (hd 1 zero_le_one).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    exact le_antisymm (hh t ht.le) ((hm le_rfl ht.le ht.le).trans_eq (by unfold f; linarith))
  exact sub_eq_zero.mp (hk.unique (hasDerivAt_const _ _))

theorem Spectral.inverse_mean (D : Spectral A) (he : ∀ j, 0 < D.s j)
    (a : J → ℂ) (ht : 0 ≤ t) :
    Q (shifted A t)⁻¹ a = inverseMean (weights (D.Uᴴ *ᵥ a)) D.s t := by
  have hh : shifted A t = D.functional (fun j => D.s j + t) := by
    have ht' : diagR (fun j => D.s j + t) = diagR D.s + diagR (fun _ => t) := by
      simp [diagR,diagonal_add]
    rw [shifted,← D.functional_const]
    conv_lhs => lhs; rw [D.eq]
    simp only [Spectral.functional,rotate,ht',Matrix.mul_add,Matrix.add_mul]
  rw [hh,Spectral.functional,rotate_inverse D.left D.right,
    diag_inv (fun j => add_pos_of_pos_of_nonneg (he j) ht)]
  simpa only [Spectral.functional,average,inverseMean,div_eq_mul_inv] using
    D.functional_eval (fun j => (D.s j+t)⁻¹) a

theorem Spectral.log_mean (D : Spectral A) (a : J → ℂ) :
    Q D.hamiltonian a = -logMean (weights (D.Uᴴ *ᵥ a)) D.s 0 := by
  rw [Spectral.hamiltonian,Spectral.functional_eval]
  simp [average,Spectral.energyLevel,logMean]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
