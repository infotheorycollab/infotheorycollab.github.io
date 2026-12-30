import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.EncoderCost
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Mesh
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

def rounded (x : ℝ) := max 1 ⌈x⌉₊
def tick (p : Path) (s : ℝ) (j : ℕ) := rounded (s * lagMesh p j / p.q j)
def root (p : Path) (j : ℕ) := √(√(tScale p j))
def span (p : Path) (j : ℕ) := rounded (lagMesh p j / root p j / p.q j)
def sizeRatio (p : Path) (N : ℕ → ℕ) (j : ℕ) := (N j:ℝ) * p.q j / lagMesh p j

instance (x : ℝ) : NeZero (rounded x) :=
  ⟨(show 0 < rounded x from lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)).ne'⟩
instance (p : Path) (s : ℝ) (j : ℕ) : NeZero (tick p s j) := by unfold tick; infer_instance
instance (p : Path) (j : ℕ) : NeZero (span p j) := by unfold span; infer_instance

theorem rounding {x h : ℝ} (hh : 0 < h) (hq : q ∈ Interior) (hx : 0 < x) :
    x ≤ (rounded (x*h/q):ℝ)*q/h ∧ (rounded (x*h/q):ℝ)*q/h ≤ x + 1/h := by
  have hq' := hq.1
  have hp : 0 < ⌈x*h/q⌉₊ := Nat.ceil_pos.mpr (by positivity)
  rw [rounded,max_eq_right hp,le_div_iff₀ hh,← div_le_iff₀ hq',div_le_iff₀ hh,
    add_mul,div_mul_cancel₀ _ hh.ne']
  refine ⟨Nat.le_ceil _,?_⟩
  have he := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0 ≤ x*h/q by positivity)) hq'
  rw [add_mul,div_mul_cancel₀ _ hq'.ne'] at he
  linarith [hq.2]

theorem length_scales (p : Path) (hs : 0 < s) :
    Tendsto (sizeRatio p (tick p s)) atTop (𝓝 s) ∧
    Tendsto (root p) atTop (𝓝 0) ∧
    (∀ᶠ j in atTop, 0 < root p j) ∧
    Tendsto (fun j => root p j * sizeRatio p (span p) j) atTop (𝓝 1) := by
  obtain ⟨_,hm,ht,_⟩ := meshes p zero_lt_one
  have hr : Tendsto (root p) atTop (𝓝 0) := by
    have h := ht.sqrt.sqrt
    rw [sqrt_zero,sqrt_zero] at h
    exact h
  have hp : ∀ᶠ j in atTop, 0 < root p j := by
    filter_upwards [p.bias.eventually self_mem_nhdsWithin,p.survival] with j hj hq
    have hρ : 0 < p.ρ j := hj
    have hd := sub_pos.mpr hq.2
    unfold root tScale scale
    positivity
  have hh := hm.eventually (eventually_gt_atTop 0)
  have hv := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hm
  refine ⟨?_,hr,hp,?_⟩
  · have hu := hv.const_add s
    rw [add_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [hh,p.survival] with j hj hq
      exact (rounding hj hq hs).1
    · filter_upwards [hh,p.survival] with j hj hq
      exact (rounding hj hq hs).2
  have hu := (hr.mul hv).const_add 1
  rw [zero_mul,add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [hh,p.survival,hp] with j hj hq hr'
    have hh' := mul_le_mul_of_nonneg_left (rounding hj hq (inv_pos.mpr hr')).1 hr'.le
    rw [mul_inv_cancel₀ hr'.ne',inv_mul_eq_div] at hh'
    exact hh'
  filter_upwards [hh,p.survival,hp] with j hj hq hr'
  have hh' := mul_le_mul_of_nonneg_left (rounding hj hq (inv_pos.mpr hr')).2 hr'.le
  rw [mul_add,mul_inv_cancel₀ hr'.ne',inv_mul_eq_div] at hh'
  exact hh'

theorem root_pow (p : Path) {j : ℕ} (hr : 0 < root p j) :
    root p j ^4 = tScale p j := by
  have ht : 0 < tScale p j := sqrt_pos.mp (sqrt_pos.mp hr)
  rw [root,show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt ht.le]

end

run_cmd do
  for result in #[``rounding, ``length_scales, ``root_pow] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
