import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GapScales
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


def inside (δ : ℝ) (i : ℕ) (x : ℝ) := x/δ ∈ Set.Ioo (i:ℝ) (i+1)

theorem integer_cell {i d N : ℕ} (hN : 0 < N)
    (h : (d:ℝ)/N ∈ Set.Ioo (i:ℝ) (i+1)) : d/N=i := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr hN
  have hl : i*N ≤ d := by exact_mod_cast (le_div_iff₀ hn).mp h.1.le
  have hu : d < (i+1)*N := by exact_mod_cast (div_lt_iff₀ hn).mp h.2
  have h1 := (Nat.le_div_iff_mul_le hN).mpr hl
  have := (Nat.div_lt_iff_lt_mul hN).mpr hu
  omega

theorem location_cell (p : Path) (hT : 0 < T) (hd : 0 < δ) (ht : (b:ℝ)*δ = T)
    (i : Fin b) (hx : x < T) (hi : inside δ i.val x) (r : ℕ → ℕ)
    (hr : Tendsto (fun j => ((r j:ℝ)+1)/timeMesh p T j) atTop (𝓝 x)) :
    ∀ᶠ a : MaskIndex p T in typical p T, ∀ h : r a.1 < count a.2,
      cellAt b (siteAt a.2 ⟨r a.1,h⟩) = i := by
  have hl := (present_limit p hT hx r hr).2.div_const δ
  filter_upwards [(likely_index (samples p T)).eventually p.survival,
    hl.eventually (Ioo_mem_nhds hi.1 hi.2)] with a ha hu h
  have he : (location a.2 (r a.1):ℝ)*p.q a.1/timeMesh p T a.1/δ =
      ((siteAt a.2 ⟨r a.1,h⟩).val*b:ℕ)/(sites p T a.1:ℝ) := by
    have hq := ha.1
    rw [location,dif_pos h,timeMesh]
    conv_lhs => lhs; rhs; rhs; rw [← ht]
    push_cast
    field_simp <;> ring
  rw [he] at hu
  exact Fin.ext (integer_cell (Nat.zero_lt_of_lt (siteAt a.2 ⟨_,h⟩).isLt) hu)

theorem corr_limit (p : Path) (hT : 0 < T) (hs : 0 < s)
    (hx : x ∈ Set.Ico 0 T) (hy : 0 ≤ y) (P : Cell m) (j : Fin (m+1))
    (hj : inside s j.val y) :
    Tendsto (fun a : MaskIndex p T => corr (tick p s a.1) P (gap p T x y a))
      (typical p T) (𝓝 (interpolate P j (y/s-j.val))) := by
  have h := (gap_ratios p hT hs hx hy).1
  have hc : Continuous (fun t => interpolate P j (t-j.val)) := by unfold interpolate; fun_prop
  apply (hc.continuousAt.tendsto.comp h).congr'
  filter_upwards [h.eventually (Ioo_mem_nhds hj.1 hj.2)] with a ha
  exact (corr_on P (NeZero.pos _) j (integer_cell (NeZero.pos _) ha)).symm

end

run_cmd do
  for result in #[``integer_cell, ``location_cell, ``corr_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
