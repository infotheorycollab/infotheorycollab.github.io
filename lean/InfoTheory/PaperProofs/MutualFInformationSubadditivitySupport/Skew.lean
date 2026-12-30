import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.AtInfinity

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


def skew (f : ℝ → ℝ) (x : ℝ) := f x - x*f x⁻¹

def LinearSkew (f : ℝ → ℝ) (a : ℝ) := ∀ x, 0 < x → skew f x = a*(x-1)

theorem skew_deriv (h1 : f 1 = 0) (hd : DifferentiableAt ℝ f 1) :
    HasDerivAt (skew f) (2*deriv f 1) 1 := by
  have hi : HasDerivAt (fun x : ℝ => x⁻¹) (-1) 1 := by
    simpa using! (hasDerivAt_id' (1:ℝ)).inv (by simp)
  have he := hd.hasDerivAt.comp_of_eq 1 hi (by simp)
  have e := hd.hasDerivAt.fun_sub ((hasDerivAt_id' (1:ℝ)).mul he)
  convert e using 1
  · rfl
  · simp [h1];ring

theorem LinearSkew.coeff {a : ℝ} (hs : LinearSkew f a) (h1 : f 1 = 0)
    (hd : DifferentiableAt ℝ f 1) : a = 2*deriv f 1 := by
  have ha : HasDerivAt (fun x => a*(x-1)) a 1 := by
    simpa using ((hasDerivAt_id' (1:ℝ)).sub_const 1).const_mul a
  exact ha.unique ((skew_deriv h1 hd).congr_of_eventuallyEq
    (by filter_upwards [lt_mem_nhds one_pos] with x hx using (hs x hx).symm))

theorem LinearSkew.limit {a z : ℝ} (hs : LinearSkew f a) (hz : Tendsto f (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun x => f x/x) atTop (𝓝 (z+a)) := by
  have ht := (hz.comp tendsto_inv_atTop_nhdsGT_zero).add
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_sub 1 |>.const_mul a)
  rw [sub_zero,mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have he := hs x hx
  unfold skew at he
  simp only [Function.comp_apply]
  rw [eq_div_iff hx.ne']
  field_simp
  rw [one_div]
  linarith

theorem LinearSkew.flat {a z : ℝ} (hs : LinearSkew f a) (hg : Generator f)
    (h : Subadd f) (hz : Tendsto f (𝓝[>] 0) (𝓝 z)) : deriv (deriv f) 1 = 0 := by
  have hc := hs.coeff hg.2 (Binary.smooth (Subadd.binary h) hg 1 one_pos)
  have hb := bounded_slope hg h hz (hs.limit hz)
  linarith [curvature_nonneg hg h]

theorem self_dual_flat {z : ℝ} (hs : ∀ x : ℝ, 0 < x → f x = x*f (1/x))
    (hg : Generator f) (h : Subadd f) (hz : Tendsto f (𝓝[>] 0) (𝓝 z)) :
    deriv (deriv f) 1 = 0 := by
  have he : LinearSkew f 0 := by
    intro x hx
    rw [skew,hs x hx,one_div,sub_self,zero_mul]
  exact he.flat hg h hz

open Lean in
run_cmd do
  for n in #[``skew, ``LinearSkew, ``skew_deriv, ``LinearSkew.coeff, ``LinearSkew.limit, ``LinearSkew.flat, ``self_dual_flat] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
