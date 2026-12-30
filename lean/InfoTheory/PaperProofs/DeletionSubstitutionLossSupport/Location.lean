import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MaskLimit
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.CubicRemainder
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


def location (u : Word n) (r : ℕ) :=
  if h : r < count u then (siteAt u ⟨r,h⟩).val else 0

def initial (p : Path) (T x : ℝ) (j : ℕ) := ⌊x*timeMesh p T j⌋₊
def finalRank (p : Path) (T x y : ℝ) (j : ℕ) :=
  initial p T x j + ⌊y*lagMesh p j⌋₊ + 1

theorem present_limit (p : Path) (hT : 0 < T) {x : ℝ} (hx : x < T) (r : ℕ → ℕ)
    (hr : Tendsto (fun j => ((r j:ℝ)+1)/timeMesh p T j) atTop (𝓝 x)) :
    (∀ᶠ a : MaskIndex p T in typical p T, r a.1 < count a.2) ∧
    Tendsto (fun a : MaskIndex p T => (location a.2 (r a.1):ℝ) * p.q a.1 / timeMesh p T a.1)
      (typical p T) (𝓝 x) := by
  have hi := likely_index (samples p T)
  have hh := meshes p hT
  have hp : ∀ᶠ a : MaskIndex p T in typical p T, r a.1 < count a.2 := by
    filter_upwards [hi.eventually (hh.1.eventually (eventually_gt_atTop 0)),
      ((count_limit p hT).sub (hr.comp hi)).eventually (lt_mem_nhds (sub_pos.mpr hx))] with a ha hb
    dsimp only [Function.comp_apply] at hb
    have hu := (div_lt_div_iff_of_pos_right ha).mp (sub_pos.mp hb)
    exact_mod_cast (lt_trans (lt_add_one _) hu)
  refine ⟨hp,?_⟩
  have h := ((hr.comp hi).sub ((stop_limit p hT r).mul (hh.2.2.2.2.1.comp hi))).sub
    ((survival_div p hh.1).comp hi)
  rw [zero_mul,sub_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [hp,hi.eventually (hh.2.1.eventually (eventually_gt_atTop 0))] with a ha hb
  dsimp only [Function.comp_apply]
  rw [stop,dif_pos ha,location,dif_pos ha,div_mul_div_cancel₀ hb.ne']
  ring

variable {x y : ℝ}

theorem final_limit (p : Path) (hT : 0 < T) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun j => ((finalRank p T x y j:ℝ)+1)/timeMesh p T j) atTop (𝓝 x) := by
  have hh := meshes p hT
  have h := (Quadratic.corner_limit hx hh.1).add
    ((Quadratic.corner_limit hy hh.2.1).mul hh.2.2.2.2.1)
  rw [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [hh.2.1.eventually (eventually_gt_atTop 0)] with j hj
  unfold Quadratic.corner finalRank initial
  rw [div_mul_div_cancel₀ hj.ne']
  push_cast
  ring

def gap (p : Path) (T x y : ℝ) (a : MaskIndex p T) :=
  location a.2 (finalRank p T x y a.1) - location a.2 (initial p T x a.1)

theorem gap_limit (p : Path) (hT : 0 < T) (hx : x ∈ Set.Ico 0 T) (hy : 0 ≤ y) :
    Tendsto (fun a : MaskIndex p T => (gap p T x y a:ℝ) * p.q a.1 / lagMesh p a.1)
      (typical p T) (𝓝 y) := by
  have hi := likely_index (samples p T)
  have hh := meshes p hT
  have hp := (present_limit p hT hx.2 _ (final_limit p hT hx.1 hy)).1
  have h := (((Quadratic.corner_limit hy hh.2.1).comp hi).add
    (stop_limit p hT (initial p T x))).sub (stop_limit p hT (finalRank p T x y))
  rw [add_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [hp] with a ha
  have hl : initial p T x a.1 < finalRank p T x y a.1 := by unfold finalRank; omega
  have hu := hl.trans ha
  have hv : (siteAt a.2 ⟨_,hu⟩).val ≤ (siteAt a.2 ⟨_,ha⟩).val :=
    (siteAt a.2).monotone (Fin.mk_le_mk.mpr hl.le)
  dsimp only [Function.comp_apply]
  rw [stop,dif_pos hu,stop,dif_pos ha,gap,location,dif_pos ha,location,dif_pos hu,
    Nat.cast_sub hv,Quadratic.corner]
  rw [show (finalRank p T x y a.1:ℝ) = (initial p T x a.1:ℝ) + ⌊y*lagMesh p a.1⌋₊ + 1
    by unfold finalRank; push_cast; rfl]
  ring

end

run_cmd do
  for result in #[``present_limit, ``final_limit, ``gap_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
