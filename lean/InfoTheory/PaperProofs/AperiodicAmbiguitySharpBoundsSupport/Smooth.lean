module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Free
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Smoothness of the scalar parametrization and its local inverse. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real Set Filter
open scoped ContDiff Topology

variable {v t : ℝ}

theorem p_smooth (hv : v ∈ arc) : ContDiffAt ℝ ∞ P v := by
  have hd := (denom_pos hv).ne'
  unfold P
  exact (show ContDiffAt ℝ ∞ (fun x => -cos x) v by fun_prop).div (show ContDiffAt ℝ ∞ denom v by unfold denom;fun_prop) hd

theorem f_smooth (hv : v ∈ arc) : ContDiffAt ℝ ∞ F v := by
  have hp := p_smooth hv
  have hr : ContDiffAt ℝ ∞ R v := contDiffAt_id.mul hp
  unfold F
  fun_prop

theorem b_smooth (hv : v ∈ arc) : ContDiffAt ℝ ∞ B v := by
  have hf := f_smooth hv
  have hd := (disc hv).ne'
  unfold B
  apply ContDiffAt.div
  · fun_prop
  · exact contDiffAt_const.add ((contDiffAt_const.sub (contDiffAt_const.mul hf)).sqrt hd)
  positivity

theorem mass_smooth (hv : v ∈ arc) : ContDiffAt ℝ ∞ massParam v := by
  have hp := p_smooth hv
  have hb := b_smooth hv
  unfold massParam
  fun_prop

theorem b_deriv_pos (hv : v ∈ Ioo (π/2) π) :
    ∃ d, 0 < d ∧ HasDerivAt B d v := by
  have h := Ioo_subset_Icc_self hv
  have hp := p_deriv h
  let z := sin v^2/denom v^2
  have hz : 0 < z := div_pos (sq_pos_of_pos (sin_pos_of_mem_Ioo ⟨arc_pos h,hv.2⟩))
    (sq_pos_of_pos (denom_pos h))
  have hr : HasDerivAt R (1*P v + v*z) v := (hasDerivAt_id' v).mul hp
  have hf : HasDerivAt F ((3*(1-R v)^2*(P v+v*z))/6+(2*P v*z)/2) v := by
    convert ((((hr.const_sub 1).pow 3).const_sub 1).div_const 6).add
      ((hp.pow 2).div_const 2) using 1
    · rfl
    unfold z
    norm_num
    ring
  have hr' := p_pos hv
  have hv' := arc_pos h
  have h₁ : 0 < 3*(1-R v)^2*(P v+v*z)/6 + 2*P v*z/2 := by positivity
  have h₂ := disc h
  have hs := (((hf.const_mul 4).const_sub 1).sqrt h₂.ne').const_add 1
  refine ⟨_,?_,(hasDerivAt_const v (4:ℝ)).div hs (by dsimp; positivity)⟩
  simp only [zero_mul,zero_sub,mul_neg,neg_div,neg_neg]
  positivity

theorem inverse_smooth {f g : ℝ → ℝ} {d : ℝ} (hf : ContDiffAt ℝ ∞ f v)
    (hd : HasDerivAt f d v) (hp : d ≠ 0) (hg : ∀ᶠ y in 𝓝 v, g (f y) = y) :
    ContDiffAt ℝ ∞ g (f v) := by
  have hd' := hd.hasFDerivAt_equiv hp
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hf.toOpenPartialHomeomorph f hd' hn
  have hv : v ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hd' hn
  have hx : f v ∈ e.target := e.map_source hv
  have he : ContDiffAt ℝ ∞ e.symm (f v) := hf.to_localInverse hd' hn
  have ht : Tendsto e.symm (𝓝 (f v)) (𝓝 v) := by
    simpa only [show e.symm (f v) = v from e.left_inv hv] using he.continuousAt.tendsto
  apply he.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hx,ht.eventually hg] with y hy hy'
  rwa [show f (e.symm y) = y from e.right_inv hy] at hy'

theorem angle_smooth (hv : v ∈ Ioo (π/2) π) : ContDiffAt ℝ ∞ angle (B v) := by
  obtain ⟨d,hp,hd⟩ := b_deriv_pos hv
  apply inverse_smooth (b_smooth (Ioo_subset_Icc_self hv)) hd hp.ne'
  filter_upwards [Ioo_mem_nhds hv.1 hv.2] with x hx
  exact angle_b (Ioo_subset_Icc_self hx)

theorem branch_smooth (ht : t ∈ Ioo (π/2) π) :
    ContDiffOn ℝ ∞ branchK (Ioo (4-B t) 2) := by
  intro x hx
  obtain ⟨hu,he⟩ := branch_range ht hx
  have hh := angle_smooth (show angle (4-x) ∈ Ioo (π/2) π from ⟨hu.1,hu.2.trans ht.2⟩)
  rw [he] at hh
  have h₁ : ContDiffAt ℝ ∞ (fun x => angle (4-x)) x :=
    hh.comp x (contDiffAt_const.sub contDiffAt_id)
  have h₂ : ContDiffAt ℝ ∞ (fun x => massParam (angle (4-x))) x :=
    ContDiffAt.comp (g := massParam) (f := fun y => angle (4-y)) x (mass_smooth (on_arc ht hu)) h₁
  exact (h₂.inv (from_arc ht hu).2.2.ne').contDiffWithinAt

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
