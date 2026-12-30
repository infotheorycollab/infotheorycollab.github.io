import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalTail

/-! The complete forecast sum has the same leading area as the
unperturbed triangular profile. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter Finset
open scoped Topology
noncomputable section

variable {ι : Type*} {l : Filter ι} {L : ι → ℕ} {F : ℝ → ℝ} {J : ℝ}

def forecastArea (F : ℝ → ℝ) (n L : ℕ) :=
  (∑ j ∈ range (2*forecastHalf n L), F (renewalEnvelope n L (mixResidual n L) (j+1)))/(L:ℝ)

lemma forecast_area_limit (hF : ShortProfile F J) (hf : ∀ x, 0 ≤ x → x ≤ 1 → F x ≤ x)
    (n : ℕ) (hl : Tendsto L l atTop) :
    Tendsto (fun i => forecastArea F n (L i)) l (𝓝 (renewalJ F (n+1))) := by
  let v := fun i => renewalEnvelope n (L i) (mixResidual n (L i))
  let e := fun i => renewalError n (L i) (mixResidual n (L i))
  have he : Tendsto e l (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (9:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp hl)).add
      (((mixResidual_zero n hl).add (renewal_delta_zero n hl)).const_mul 16)
    simpa only [e,renewalError,Function.comp_apply,add_zero,mul_zero] using h
  have hs := (mixResidual_small n hl).eventually (gt_mem_nhds zero_lt_one)
  have hJ := renewal_area_limit hF n hl v he (by
    filter_upwards [forecast_ready n hl,hs] with i hi hu k
    have ha := (renewal_error_estimate n hi.pos hi.nn (le_of_lt hu)).1
    have hx := (profileAt_mem n (L i) k).2
    unfold v renewalEnvelope e
    rw [abs_of_nonneg (sub_nonneg.mpr (le_min hx (le_add_of_nonneg_right ha)))]
    exact sub_le_iff_le_add'.mpr (min_le_right _ _))
  have hu := hJ.add ((forecast_square n hl).mul_const (errorConstant n))
  rw [zero_mul,add_zero] at hu
  have h : ∀ᶠ i in l, (∑ j ∈ range (2*L i), F (v i (j+1)))/(L i:ℝ) ≤ forecastArea F n (L i) ∧
      forecastArea F n (L i) ≤ (∑ j ∈ range (2*L i), F (v i (j+1)))/(L i:ℝ) +
      ((2*forecastHalf n (L i):ℕ):ℝ)^2/(L i:ℝ)^3 * errorConstant n := by
    filter_upwards [forecast_ready n hl,hs] with i hi hh
    have hh' := tail_estimate hF hf n hi.pos (Nat.mul_le_mul_left 2 (forecastHalf_le n _ hi.pos))
      hi.nn (le_of_lt hh)
    dsimp only at hh'
    rw [sub_div] at hh'
    exact ⟨sub_nonneg.mp hh'.1,sub_le_iff_le_add'.mp hh'.2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hJ hu (h.mono fun _ hi => hi.1)
    (h.mono fun _ hi => hi.2)

end
run_cmd do
  for result in #[``forecast_area_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
