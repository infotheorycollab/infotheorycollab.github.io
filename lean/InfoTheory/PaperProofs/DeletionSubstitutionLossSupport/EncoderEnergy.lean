import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.CubicRemainder
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.SingleFrame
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

theorem normalized_charge (P : Space b m) {h M : ℝ} (hh : 0 < h) (hM : 0 < M)
    (he : ρ^4*M*h=1) :
    energyCharge ρ q n R L P =
      (n*q/M/b+q/M)/2 * (∑ i, (R*q/h*area (P i)+2*(m+1:ℝ)*(q/h))) + residueRate ρ q L*n := by
  have hr : ρ^4 = 1/(M*h) := by
    rw [eq_div_iff (by positivity),← mul_assoc,he]
  have hb : 0 < (b:ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  unfold energyCharge
  rw [hr,Finset.mul_sum,Finset.mul_sum]
  apply congrArg (· + residueRate ρ q L*n)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp <;> ring

theorem charge_limit (p : Path) (hT : 0 < T) (hd : 0 < δ) (hs : 0 < s)
    (ht : (b:ℝ)*δ = T) (P : Space b m) :
    Tendsto (fun j => energyCharge (p.ρ j) (p.q j) (sites p T j) (tick p s j) (span p j) P)
      atTop (𝓝 (‖Profile.signal δ s P‖^2/2)) := by
  have hh := (meshes p hT).2.1
  have hM := (physical_scales p).2
  have hb : 0 < (b:ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  have hi := tendsto_finsetSum (s := Finset.univ) fun i _ =>
    (((length_scales p hs).1.mul_const (area (P i))).add
      ((survival_div p hh).const_mul (2*(m+1:ℝ))))
  have hu := (((((expected_length p hT).div_const b).add
    (survival_div p hM)).div_const 2).mul hi).add (residue_limit p hT)
  rw [show T/(b:ℝ) = δ by rw [← ht,mul_div_cancel_left₀ _ hb.ne']] at hu
  simp only [mul_zero,add_zero] at hu
  rw [area_signal P hd.le hs.le,← Finset.mul_sum,mul_assoc δ s,← div_mul_eq_mul_div]
  simp only [← Finset.mul_sum] at hu
  apply hu.congr'
  filter_upwards [hh.eventually (eventually_gt_atTop 0),hM.eventually (eventually_gt_atTop 0),
    p.survival,p.bias.eventually self_mem_nhdsWithin] with j hj hm hq hr
  have he : p.ρ j ^4*M p j*lagMesh p j = 1 :=
    (scales_exact (sub_pos.mpr hq.2) hr).2.2.2.1
  exact (normalized_charge (n := sites p T j) (R := tick p s j) (L := span p j) (q := p.q j)
    P hj hm he).symm

def family (p : Path) (T s : ℝ) (P : Space b m) : Translation.Input p T :=
  fun j => inputLaw (sites p T j) (tick p s j) (span p j) P

theorem family_energy (p : Path) (hT : 0 < T) (hd : 0 < δ) (hs : 0 < s)
    (ht : (b:ℝ)*δ = T) (P : Space b m) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (hr : p.ρ j ∈ Interior) (hq : p.q j ∈ Interior),
      avgEnergy hr hq (family p T s P j) id ≤ ‖Profile.signal δ s P‖^2/2 + ε := by
  filter_upwards [(charge_limit p hT hd hs ht P).eventually (gt_mem_nhds (lt_add_of_pos_right _ he)),
    (p.bias.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with j hj hρ hr hq
  exact (encoder_cost hr hq P hρ.le).trans hj.le

end

run_cmd do
  for result in #[``normalized_charge, ``charge_limit, ``family_energy] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
