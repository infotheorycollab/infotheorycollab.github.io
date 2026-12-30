import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.CutShift
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FamilyChanges
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Typical
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Translation (rank frameWord disp disp_crop segment)
variable {b m n k h : ℕ} [NeZero h]
noncomputable section

open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Translation (prefixNoise prefix_ones rank_as_sum prefix_abs)
variable {q w T t δ : ℝ} [NeZero b]


def knotTime (δ : ℝ) (i : Fin b) := (i.val:ℝ)*δ

theorem knot_fraction (hT : 0 < T) (ht : (b:ℝ)*δ = T) (i : Fin b) :
    knotTime δ i / T = i.val / (b:ℝ) := by
  have hb := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos b)
  rw [knotTime,div_eq_div_iff hT.ne' hb.ne',← ht]
  ring

theorem knot_floor (hT : 0 < T) (ht : (b:ℝ)*δ = T) (i : Fin b) (n : ℕ) :
    ⌊knotTime δ i / T * n⌋₊ ≤ n := by
  have hb := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos b)
  rw [knot_fraction hT ht]
  apply Nat.floor_le_of_le
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) ((div_le_one hb).mpr (Nat.cast_le.mpr i.isLt.le))

theorem knot_gap (hT : 0 < T) (ht : (b:ℝ)*δ = T) (x : Fin n) :
    |((x.val+1:ℕ):ℝ)-⌊knotTime δ (cellAt b x) / T * n⌋₊| ≤ (n:ℝ)/b+2 := by
  let i := cellAt b x
  obtain ⟨hl,hu⟩ := (cell_iff x i).mp rfl
  have hb := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos b)
  have ha : i.val/(b:ℝ)*n ≤ x.val := by
    rw [div_mul_eq_mul_div,(div_le_iff₀ hb)]
    exact_mod_cast hl
  have hc : (x.val:ℝ) < i.val/(b:ℝ)*n+(n:ℝ)/b := by
    rw [div_mul_eq_mul_div,← add_div,lt_div_iff₀ hb,← add_one_mul]
    exact_mod_cast hu
  rw [knot_fraction hT ht,Nat.cast_add,Nat.cast_one]
  have hs := Nat.floor_le (by positivity : 0 ≤ i.val/(b:ℝ)*n)
  have hd := Nat.lt_floor_add_one (i.val/(b:ℝ)*n)
  rw [abs_of_nonneg (sub_nonneg.mpr ((hs.trans ha).trans (le_add_of_nonneg_right zero_le_one)))]
  linarith

theorem local_residual (hq : q ∈ Interior) (hw : 0 < w) (hT : 0 < T)
    (ht : (b:ℝ)*δ = T) (x : Fin n) :
    (∑ u, (masks hq n).pmf u * |residual q (knotTime δ (cellAt b x)/T) u x|) / w ≤
      √(((n:ℝ)/b+2)*(q*(1-q))/w^2) := by
  let D := ((n:ℝ)/b+2)*(q*(1-q))
  have hqD := mul_pos hq.1 (sub_pos.mpr hq.2)
  have hD : 0 < D := mul_pos (by positivity) hqD
  have hb := knot_gap hT ht x
  have h := prefix_abs hq (a := fun _ => 1) (by simp)
    x.isLt (knot_floor hT ht (cellAt b x) n) (Real.sqrt_pos.2 hD)
    ((mul_le_mul_of_nonneg_right hb hqD.le).trans_eq (Real.sq_sqrt hD.le).symm)
  rw [Real.sqrt_div hD.le,Real.sqrt_sq hw.le]
  exact div_le_div_of_nonneg_right h hw.le

theorem local_residual_eventually (p : Path) (hT : 0 < T) (ht : (b:ℝ)*δ = T)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (hq : p.q j ∈ Interior) (x : Fin (sites p T j)),
    (∑ u, (masks hq _).pmf u *
      |residual (p.q j) (knotTime δ (cellAt b x)/T) u x|) / Bridge.w p j ≤ √δ + ε := by
  have hlim : Tendsto (fun j => ((sites p T j:ℝ)/b+2)*(p.q j*(1-p.q j))/(Bridge.w p j)^2)
      atTop (𝓝 δ) := by
    have hb : (b:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
    have h₁ : Tendsto (fun j => (sites p T j:ℝ)*p.q j*(1-p.q j)/(Bridge.w p j)^2 / b)
        atTop (𝓝 δ) := by
      rw [← mul_div_cancel_right₀ δ hb, mul_comm δ (b:ℝ), ht]
      exact (variance_scale p hT).div_const _
    have h₂ : Tendsto (fun j => 2*(p.q j*(1-p.q j))/(Bridge.w p j)^2) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := (2:ℝ))).div_atTop
        ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (physical_scales p).1))
      · filter_upwards [p.survival] with j hq
        exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg hq.1.le (sub_nonneg.mpr hq.2.le))) (sq_nonneg _)
      filter_upwards [p.survival] with j hq
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have hh := mul_le_mul hq.2.le (show 1-p.q j ≤ 1 by linarith [hq.1])
        (sub_nonneg.mpr hq.2.le) zero_le_one
      linarith
    have hu := h₁.add h₂
    rw [add_zero] at hu
    apply hu.congr'
    filter_upwards [p.survival] with j _
    ring
  filter_upwards [hlim.sqrt.eventually (gt_mem_nhds (lt_add_of_pos_right _ he)),
    (physical_scales p).1.eventually (eventually_gt_atTop 0)] with j hj hw hq x
  exact (local_residual hq hw hT ht x).trans hj.le

end

run_cmd do
  for result in #[``knot_fraction, ``knot_floor, ``knot_gap, ``local_residual, ``local_residual_eventually] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
