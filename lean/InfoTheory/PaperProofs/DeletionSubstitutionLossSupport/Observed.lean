import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LocatedPair
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Profile (Cell Space knot knot_bound knot_left knot_end prob pair pair_lag interpolate intensity)
open Quadratic (sign)
variable {b m k n R L : ℕ}
noncomputable section

open Translation (row cost energyAt avgEnergy retained coupled mix_energy)
open InfoTheory.Bridge (sum_pmf_mul_comp)
variable [NeZero b] [NeZero L] [NeZero R] {ρ q : ℝ}

open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Quadratic (lagMesh tScale timeMesh meshes)
variable {s T δ : ℝ}

open Quadratic (profileCurve curve_on corner_limit rankPair)
variable {x y : ℝ}


theorem close_limit {ι : Type} {l : Filter ι} {f g e : ι → ℝ} {c : ℝ}
    (hg : Tendsto g l (𝓝 c)) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, |f i - g i| ≤ e i) : Tendsto f l (𝓝 c) := by
  have hu := hg.add he
  have hl := hg.sub he
  rw [add_zero] at hu
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [h] with i hi
    linarith [(abs_le.mp hi).1]
  filter_upwards [h] with i hi
  linarith [(abs_le.mp hi).2]

theorem observed_limit (p : Path) (hT : 0 < T) (hd : 0 < δ) (hs : 0 < s)
    (ht : (b:ℝ)*δ = T) (P : Space b m) (hx : x ∈ Set.Ico 0 T) (hy : 0 ≤ y)
    (i : Fin b) (j : Fin (m+1)) (hi : inside δ i.val x) (hj : inside s j.val y) :
    Tendsto (fun a : MaskIndex p T =>
      ∑ z, (family p T s P a.1).pmf z * observed p T x y a z)
      (typical p T) (𝓝 (interpolate (P i) j (y/s-j.val))) := by
  have he := (gap_ratios p hT hs hx hy).2.const_mul 2
  rw [mul_zero] at he
  apply close_limit (corr_limit p hT hs hx hy (P i) j hj) he
  filter_upwards [located_pair p hT hd ht hx hy i hi] with a ha
  obtain ⟨u,v,_,hu,hu',hv',hv⟩ := ha
  rw [hv,← hu']
  exact input_moment P u v hu (hu'.trans hv'.symm)

variable {x' y' : ℝ}

theorem observed_product (p : Path) (hT : 0 < T) (hd : 0 < δ) (hs : 0 < s)
    (ht : (b:ℝ)*δ = T) (P : Space b m) (hx : x ∈ Set.Ico 0 T) (hy : 0 ≤ y)
    (hx' : x' ∈ Set.Ico 0 T) (hy' : 0 ≤ y') (hne : x ≠ x')
    (i i' : Fin b) (j j' : Fin (m+1)) (hi : inside δ i.val x) (hj : inside s j.val y)
    (hi' : inside δ i'.val x') (hj' : inside s j'.val y') :
    Tendsto (fun a : MaskIndex p T =>
      ∑ z, (family p T s P a.1).pmf z * (observed p T x y a z * observed p T x' y' a z))
      (typical p T) (𝓝 (interpolate (P i) j (y/s-j.val) * interpolate (P i') j' (y'/s-j'.val))) := by
  have he := ((gap_ratios p hT hs hx hy).2.const_mul 2).add
    ((gap_ratios p hT hs hx' hy').2.const_mul 2)
  rw [mul_zero,add_zero] at he
  apply close_limit ((corr_limit p hT hs hx hy (P i) j hj).mul
    (corr_limit p hT hs hx' hy' (P i') j' hj')) he
  filter_upwards [located_pair p hT hd ht hx hy i hi,located_pair p hT hd ht hx' hy' i' hi',
    separate p hT hx hx' hne] with a ha hb hc
  obtain ⟨u,v,hu,hd₁,hu',hv',hv⟩ := ha
  obtain ⟨r,t,hr,hd₂,hr',ht',ht₁⟩ := hb
  rw [hv,ht₁,← hu',← hr']
  exact input_product P u v r t hd₁ hd₂ (hu'.trans hv'.symm) (hr'.trans ht'.symm) (hc u r hu hr)

end

run_cmd do
  for result in #[``close_limit, ``observed_limit, ``observed_product] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
