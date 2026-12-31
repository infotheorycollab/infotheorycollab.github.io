module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Separation

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {p ε δ μ : ℝ}

theorem collective_bound {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X]
    {ρ : X → Op J} (hρ : ∀ x, (ρ x).PosSemidef) (ht : ∀ x, (ρ x).trace = 1)
    (hh : commonSupport ρ)
    {w : X → ℝ} (hw : ∀ i, w i ∈ Set.Ioc (0:ℝ) 1)
    {R : ℝ} (h : R ∈ regularizedRates ρ) :
    R ≤ liminf (rate (errorProb ρ w)) atTop := by
  have h₁ := (dual_one_support hρ).mpr hh
  have hd := (dual_exponent hρ ht h₁ hw).1
  obtain ⟨x,_,hx⟩ := exists_min_image univ w univ_nonempty
  have hg := dual_pos hρ h₁
  have hc := (hw x).1
  have he := errorProb_ge hρ hc (fun i => hx i (mem_univ i))
  have hv : Tendsto (fun n : ℕ => -log (w x) / n + rate (dual ρ) n) atTop
      (𝓝 (exponentInf (dual ρ))) := by
    simpa using ((tendsto_const_nhds (x := -log (w x))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).add hd
  refine regularized_bound hρ ht hw h (Eventually.of_forall fun n =>
    (mul_pos hc (hg n)).trans_le (he n)) (hv.isBoundedUnder_le.mono_le ?_)
  exact Eventually.of_forall fun n => by
    have hk := log_le_log (mul_pos hc (hg n)) (he n)
    rw [log_mul hc.ne' (hg n).ne'] at hk
    dsimp only [rate]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

def candidate (p s ε δ : ℝ) :=
  pivotRate ((1+δ/p)*p*(1-p)) (1+(ε*(1-ε))^s) s

def localBound (p ε δ : ℝ) :=
  measurementMax p 0 - log (1-δ/p) + log (1-ε)⁻¹

theorem open_gap (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, ∃ r : ℝ, 0 < r ∧
      ∀ ε δ : ℝ, ε ∈ Set.Ioo 0 r → δ ∈ Set.Ioo 0 r →
      localBound p ε δ < candidate p s ε δ := by
  obtain ⟨h₀,h₁⟩ := measurement_gap hp
  have hd := h₀.trans_lt h₁
  let s := (binaryD p - measurementMax p 0)/(2*binaryD p)
  have hs : 0 < s := div_pos (sub_pos.mpr h₁) (by positivity)
  have hs' : s < 1 := (div_lt_one (by positivity : 0 < 2*binaryD p)).mpr (by linarith)
  have hh : localBound p 0 0 < candidate p s 0 0 := by
    have he : s*(2*binaryD p) = binaryD p - measurementMax p 0 := div_mul_cancel₀ _ (by positivity)
    simp only [localBound,candidate,pivotRate,zero_div,add_zero,zero_mul,sub_zero,one_mul,
      log_inv,log_one,zero_rpow hs.ne']
    unfold binaryD at he h₁
    linarith
  let f (x : ℝ × ℝ) := localBound p x.1 x.2
  let g (x : ℝ × ℝ) := candidate p s x.1 x.2
  let o : ℝ × ℝ := (0,0)
  have hp' := hp.1
  have hq : 0 < 1-p := by linarith [hp.2]
  have hf : ContinuousAt f o := by
    unfold f localBound o
    fun_prop (disch := simp [hp'.ne'])
  have hg : ContinuousAt g o := by
    unfold g candidate pivotRate o
    fun_prop (disch := first | exact Or.inr hs.le | simp [hp'.ne',hq.ne',zero_rpow hs.ne'])
  have hn : {x | f x < g x} ∈ 𝓝 ((0,0):ℝ × ℝ) :=
    (hf.eventually_lt hg hh)
  obtain ⟨u,hu,v,hv,h⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨a,ha,hu⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨b,hb,hv⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨s,⟨hs,hs'⟩,min a b,lt_min ha hb,fun ε δ hε hδ => h (a := (ε,δ)) ⟨hu ?_,hv ?_⟩⟩
  · simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hε.1] using (lt_min_iff.mp hε.2).1
  · simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hδ.1] using (lt_min_iff.mp hδ.2).2

theorem collective_gap (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε δ : ℝ, ε ∈ Set.Ioo 0 r → δ ∈ Set.Ioo 0 r →
    ∀ w : Option Bool → ℝ, (∀ i, w i ∈ Set.Ioc (0:ℝ) 1) →
    ∃ R ∈ regularizedRates (triple p ε δ),
      limsup (rate (sepError (triple p ε δ) w)) atTop < R ∧
      R ≤ liminf (rate (errorProb (triple p ε δ) w)) atTop := by
  obtain ⟨s,hs,r,hr,hh⟩ := open_gap hp
  refine ⟨min r p,lt_min hr hp.1,?_⟩
  intro ε δ hε hδ w hw
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hε.2
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hδ.2
  have he : ε ∈ Set.Ioo (0:ℝ) 1 := ⟨hε.1,by linarith [hp.2]⟩
  have hd : 0 < 1+δ/p := add_pos one_pos (div_pos hδ.1 hp.1)
  obtain ⟨R,hR,hR'⟩ := exists_between (hh ε δ ⟨hε.1,h₁⟩ ⟨hδ.1,h₃⟩)
  have hk := collective_witness hp he hd (perturb_order hp hδ.1.le).1 hs hR'
  refine ⟨R,hk,((triple_sep hp he δ hw).trans
    (add_le_add (measured_near hp ⟨hδ.1.le,h₄⟩) le_rfl)).trans_lt hR,?_⟩
  have hρ := triple_pos hp he δ
  have hc : commonSupport (triple p ε δ) :=
    ⟨north,by intro h; have hh := north_unit; simp [h] at hh,
      fun i => ⟨_,inverse_apply (hρ i) north⟩⟩
  exact collective_bound (fun i => (hρ i).posSemidef) (triple_trace _ _ _) hc hw hk

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
