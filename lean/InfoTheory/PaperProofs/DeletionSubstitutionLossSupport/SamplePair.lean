import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ModeCovariance
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RawIntegral
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open InfoTheory Real MeasureTheory ProbabilityTheory Filter Topology
variable {b m : ℕ} {δ s T B : ℝ}
noncomputable section

variable {k : ℕ} {H h ρ : ℝ}

/-- Sampled integrand before multiplying by the mesh factor. -/
def samplePair (g : Test) (H h : ℝ) (z : Word k) : Test :=
  step k H h (fun i d => (if i.val+d.val+1 < k then
    g (((i.val:ℝ)+1)/H,((d.val:ℝ)+1)/h) else 0) * signs z i.val d.val)

theorem sampled_value (hH : 0 < H) (hh : 0 < h) (g : Test) (z : Word k) (t : ℝ × ℝ) :
    samplePair g H h z t =
      if 0 ≤ t.1 ∧ 0 ≤ t.2 ∧ ⌊t.1*H⌋₊ + ⌊t.2*h⌋₊ + 1 < k then
        g (corner H t.1,corner h t.2) * tileSigns z H h t else 0 := by
  unfold samplePair
  by_cases ht : 0 ≤ t.1 ∧ 0 ≤ t.2 ∧ ⌊t.1*H⌋₊ < k ∧ ⌊t.2*h⌋₊ < k
  · rw [step_value hH hh _ _ ⟨ht.1,ht.2.1⟩ ht.2.2.1 ht.2.2.2]
    simp only [ht.1,ht.2.1,true_and,corner,tileSigns,ite_mul,zero_mul]
  · rw [step_zero hH hh _ _ ht,if_neg (fun ⟨ha,hb,hc⟩ => ht ⟨ha,hb,by omega,by omega⟩)]

theorem sampled_off (hH : 0 < H) (hh : 0 < h) {g : Test} (hg : Regular g T B)
    (z : Word k) (t : ℝ × ℝ) (ht : t ∉ Set.Ico 0 T ×ˢ Set.Ico 0 B) :
    samplePair g H h z t = 0 := by
  rw [sampled_value hH hh]
  split
  next hx =>
    rw [hg.support,zero_mul]
    exact fun hy => ht ⟨⟨hx.1,(corner_lt hH).trans hy.1.2⟩,⟨hx.2.1,(corner_lt hh).trans hy.2.2⟩⟩
  next => rfl

theorem sampled_bound (hH : 0 < H) (hh : 0 < h) {g : Test} {D : ℝ} (hD : 0 ≤ D)
    (hg : ∀ t, |g t| ≤ D) (z : Word k) (t : ℝ × ℝ) :
    |samplePair g H h z t| ≤ D := by
  rw [sampled_value hH hh]
  split
  · rw [abs_mul,tileSigns,signs_abs,mul_one]
    exact hg _
  · rwa [abs_zero]

theorem sampled_integral {J : Type} [Fintype J] [DecidableEq J] (z : Word k)
    (hH : 0 < H) (hh : 0 < h) (g : J → Test) (u : J) :
    Integrable (samplePair (g u) H h z) ∧
    ρ^4*H*h*(∫ t, samplePair (g u) H h z t) = meanStat g H h ρ z u := by
  refine ⟨(step_integral hH hh _).1,?_⟩
  rw [samplePair,(step_integral hH hh _).2,← mul_assoc,
    show ρ^4*H*h*(1/H*(1/h)) = ρ^4 by field_simp]
  change _ = ρ^2 * statistic (pairForm k (g u) H h ρ) (fair _) z
  rw [centered_fair,pair_quad,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold forward
  rw [signs_lag z i (fun r => ρ^2 * g u (((i.val:ℝ)+1)/H,r/h))]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  split <;> ring

def modeTarget (s : ℝ) (P : Profile.Space b m) (u : Modes b m) (t : ℝ × ℝ) :=
  Profile.interpolate (P u.1) u.2.1 (t.2/s-u.2.1.val)

theorem target_integral (hd : 0 < δ) (hs : 0 < s) (P : Profile.Space b m) (u : Modes b m) :
    (∫ t, modeTest δ s u t * modeTarget s P u t) = Profile.signal δ s P u := by
  let g (t : ℝ) := Profile.interpolate (P u.1) u.2.1 t * mode u.2.2 t
  have hi (t) : modeTest δ s u t * modeTarget s P u t =
      (boxSet δ s (binOf u)).indicator (fun z => g (z.2/s-u.2.1.val) / √(δ*s)) t := by
    by_cases ht : t ∈ boxSet δ s (binOf u)
    · simp only [modeTest,modeTarget,Set.indicator_of_mem ht,g]
      ring
    simp [modeTest,ht]
  simp_rw [hi]
  rw [integral_indicator (show MeasurableSet (boxSet δ s (binOf u))
    from measurableSet_Ico.prod measurableSet_Ico),integral_div]
  erw [
    integrate_box hd hs (binOf u) g]
  have he : (∫ t in (0:ℝ)..1, g t) = Profile.coeff
      (Profile.knot (P u.1) u.2.1.castSucc) (Profile.knot (P u.1) u.2.1.succ) u.2.2 :=
    lag_mode _ _ _
  rw [he,← mul_assoc]
  let c := Profile.coeff (Profile.knot (P u.1) u.2.1.castSucc)
    (Profile.knot (P u.1) u.2.1.succ) u.2.2
  change δ*s*c / √(δ*s) = √(δ*s)*c
  rw [div_eq_iff (by positivity),mul_right_comm _ c,mul_self_sqrt (by positivity)]

end

run_cmd do
  for result in #[``sampled_value, ``sampled_off, ``sampled_bound, ``sampled_integral, ``target_integral] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
