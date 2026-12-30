import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Physical
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GridIntegral

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Filter Topology
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge

noncomputable def timeMesh (p : Path) (T : ℝ) (n : ℕ) := (sites p T n:ℝ) * p.q n / T
noncomputable def lagMesh (p : Path) (n : ℕ) := runLength (1-p.q n) (p.ρ n)
noncomputable def tScale (p : Path) (n : ℕ) := scale (1-p.q n) (p.ρ n)

theorem meshes (p : Path) {T : ℝ} (hT : 0 < T) :
    Tendsto (timeMesh p T) atTop atTop ∧ Tendsto (lagMesh p) atTop atTop ∧
    Tendsto (tScale p) atTop (𝓝 0) ∧
    Tendsto (fun n => timeMesh p T n/M p n) atTop (𝓝 1) ∧
    Tendsto (fun n => lagMesh p n/timeMesh p T n) atTop (𝓝 0) ∧
    Tendsto (fun n => p.ρ n ^ 4 * timeMesh p T n * lagMesh p n) atTop (𝓝 1) := by
  have h := scales_tendsto (d := fun j => 1-p.q j) (ρ := p.ρ)
    (by
      filter_upwards [p.survival,p.bias.eventually self_mem_nhdsWithin] with j hj hr
      exact ⟨sub_pos.mpr hj.2,sub_lt_self _ hj.1,hr⟩)
    (p.bias.mono_right nhdsWithin_le_nhds) p.regime
  have h1 : Tendsto (fun n => timeMesh p T n/M p n) atTop (𝓝 1) := by
    have hh := (expected_length p hT).div_const T
    rw [div_self hT.ne'] at hh
    exact hh.congr (fun n => div_right_comm _ _ _)
  have ht : Tendsto (timeMesh p T) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [h1.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
      (physical_scales p).2.eventually (eventually_gt_atTop (max 0 (2*b)))] with n hn hm
    rw [lt_div_iff₀ (max_lt_iff.mp hm).1] at hn
    linarith [(max_lt_iff.mp hm).2]
  refine ⟨ht,h.2.2.1,h.1,h1,?_,?_⟩
  · have hh := (h.1.pow 2).div h1 one_ne_zero
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] at hh
    apply hh.congr'
    filter_upwards [p.survival,p.bias.eventually self_mem_nhdsWithin,
      ht.eventually (eventually_gt_atTop 0)] with j hq hr hp
    have ha : 0 < p.ρ j := hr
    have hd := sub_pos.mpr hq.2
    have hs : 0 < scale (1-p.q j) (p.ρ j) := by unfold scale; positivity
    simp only [Pi.div_apply,Pi.pow_apply]
    unfold M block lagMesh runLength
    field_simp
  · apply h1.congr'
    filter_upwards [p.survival,p.bias.eventually self_mem_nhdsWithin] with j hq hr
    have ha : 0 < p.ρ j := hr
    have hd := sub_pos.mpr hq.2
    have hs : 0 < scale (1-p.q j) (p.ρ j) := by unfold scale; positivity
    unfold M block lagMesh runLength
    field_simp

theorem count_scales (p : Path) {T : ℝ} (hT : 0 < T) (K : ℕ → ℕ)
    (hK : Tendsto (fun n => (K n:ℝ) / ((sites p T n:ℝ)*p.q n)) atTop (𝓝 1)) :
    Tendsto (fun n => (K n:ℝ)/timeMesh p T n) atTop (𝓝 T) ∧
    Tendsto (fun n => (K n:ℝ)/M p n) atTop (𝓝 T) := by
  constructor
  · have h := hK.mul_const T
    rw [one_mul] at h
    apply h.congr
    intro n
    unfold timeMesh
    rw [div_div_eq_mul_div]
    ring
  · have h := hK.mul (expected_length p hT)
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [p.survival,(sites_top p hT).eventually (eventually_gt_atTop 0)] with n hq hn
    have h := hq.1
    have hp : 0 < (sites p T n:ℝ) := by exact_mod_cast hn
    field_simp

theorem form_limits (p : Path) {T B : ℝ} (hT : 0 < T) (hB : 0 < B) (K : ℕ → ℕ)
    (hK : Tendsto (fun n => (K n:ℝ) / ((sites p T n:ℝ)*p.q n)) atTop (𝓝 1))
    {b : Test} (hb : Regular b T B) :
    let A := fun n => pairForm (K n) b (timeMesh p T n) (lagMesh p n) (p.ρ n)
    ∃ R : ℕ → ℝ, Tendsto R atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 ≤ R n ∧ ∀ i, ∑ j, |(A n).c i j| ≤ R n) ∧
      Tendsto (fun n => (K n:ℝ) * (R n*p.ρ n)^2) atTop (𝓝 0) ∧
      Tendsto (fun n => energy (A n)/2) atTop (𝓝 (∫ z, b z^2)) := by
  obtain ⟨hh,hm,ht,_,hr,hf⟩ := meshes p hT
  obtain ⟨hk,hK'⟩ := count_scales p hT K hK
  obtain ⟨C,hC,hc⟩ := hb.bounded
  refine ⟨fun n => (2*B*C)*tScale p n,by simpa using ht.const_mul (2*B*C),?_,?_,
    energy_limit hh hm hr hk hf hb⟩
  · filter_upwards [hm.eventually (eventually_gt_atTop 0),
      p.bias.eventually self_mem_nhdsWithin] with n hn hp
    have ha : 0 < p.ρ n := hp
    have he : (2*B*C)*tScale p n = 2*(B*lagMesh p n)*(p.ρ n^2*C) := by
      unfold lagMesh runLength tScale
      field_simp
    rw [he]
    exact ⟨by positivity,row_sum hb hB hn _ _ hC hc⟩
  · have hu := (hK'.mul ht).mul_const ((2*B*C)^2)
    rw [mul_zero,zero_mul] at hu
    apply hu.congr'
    filter_upwards [p.survival,p.bias.eventually self_mem_nhdsWithin] with n hq hp
    have ha : 0 < p.ρ n := hp
    have hd := sub_pos.mpr hq.2
    have hs : 0 < scale (1-p.q n) (p.ρ n) := by unfold scale; positivity
    unfold tScale M block
    field_simp
    <;> ring

run_cmd do
  for result in #[``meshes, ``count_scales, ``form_limits] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
