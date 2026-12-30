import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.EncoderLengths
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

theorem residue_exact {h M v : ℝ} (hh : 0 < h) (hM : 0 < M)
    (he : ρ^4*M*h=1) (hv : ρ^2*h = v^4) :
    residueRate ρ q L*n =
      (Walsh.K+2)*(n*q/M)*
        ((v*(v*(L*q/h)))^2+3*v^3*(v*(L*q/h))*(1/h)+v^4*(1/h)^2) := by
  have ht : (ρ^2)^3*M*h^2 = v^4 := by
    calc
      _ = ρ^4*M*h*(ρ^2*h) := by ring
      _ = _ := by rw [he,hv,one_mul]
  have hu : (ρ^2)^3 = v^4/(M*h^2) := by
    rw [eq_div_iff (by positivity),← mul_assoc,ht]
  rw [residueRate,hu]
  field_simp

theorem residue_limit (p : Path) (hT : 0 < T) :
    Tendsto (fun j => residueRate (p.ρ j) (p.q j) (span p j)*sites p T j)
      atTop (𝓝 0) := by
  obtain ⟨_,hr,hp,hl⟩ := length_scales p zero_lt_one
  have hh := (meshes p hT).2.1
  have hv := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hh
  have hh' := ((expected_length p hT).const_mul (Walsh.K+2)).mul
    ((((hr.mul hl).pow 2).add ((((hr.pow 3).const_mul 3).mul hl).mul hv)).add
      ((hr.pow 4).mul (hv.pow 2)))
  simp only [zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_pow (by decide : (3:ℕ) ≠ 0),
    zero_pow (by decide : (4:ℕ) ≠ 0),mul_zero,add_zero] at hh'
  apply hh'.congr'
  filter_upwards [hp,hh.eventually (eventually_gt_atTop 0),
    (physical_scales p).2.eventually (eventually_gt_atTop 0),
    p.bias.eventually self_mem_nhdsWithin,p.survival] with j hj h₁ h₂ h₃ hq
  have he : p.ρ j ^4*M p j*lagMesh p j = 1 :=
    (scales_exact (sub_pos.mpr hq.2) h₃).2.2.2.1
  have ht : p.ρ j ^2*lagMesh p j = root p j ^4 := by
    rw [root_pow p hj,lagMesh,runLength,mul_div_cancel₀ _ (pow_ne_zero _ (ne_of_gt h₃))]
    rfl
  exact (residue_exact h₁ h₂ he ht).symm

theorem survival_div (p : Path) {f : ℕ → ℝ} (h : Tendsto f atTop atTop) :
    Tendsto (fun j => p.q j/f j) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop h)
  · filter_upwards [p.survival,h.eventually (eventually_gt_atTop 0)] with j hj hf
    exact div_nonneg hj.1.le hf.le
  filter_upwards [p.survival,h.eventually (eventually_gt_atTop 0)] with j hj hf
  exact div_le_div_of_nonneg_right hj.2.le hf.le

end

run_cmd do
  for result in #[``residue_exact, ``residue_limit, ``survival_div] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
