import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Band
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open MeasureTheory Filter Topology
variable {H m : ℝ} {k : ℕ}

noncomputable def tile (H : ℝ) (i : ℕ) := Set.Ico (i/H) (((i:ℝ)+1)/H)

noncomputable def box (H m : ℝ) (i d : ℕ) := tile H i ×ˢ tile m d

theorem box_meas (H m : ℝ) (i d : ℕ) : MeasurableSet (box H m i d) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem tile_iff {x : ℝ} {i : ℕ} (h : 0 < H) :
    x ∈ tile H i ↔ 0 ≤ x ∧ ⌊x*H⌋₊ = i := by
  unfold tile
  rw [Set.mem_Ico,div_le_iff₀ h,lt_div_iff₀ h]
  constructor
  · intro hh
    have hn := (Nat.cast_nonneg i).trans hh.1
    exact ⟨nonneg_of_mul_nonneg_left hn h,Nat.floor_eq_iff hn |>.mpr hh⟩
  · rintro ⟨hx,he⟩
    exact (Nat.floor_eq_iff (mul_nonneg hx h.le)).mp he

theorem tile_mass (h : 0 < H) (i : ℕ) : volume.real (tile H i) = 1/H := by
  rw [tile,Real.volume_real_Ico_of_le (by gcongr; linarith)]
  ring

theorem box_mass (h : 0 < H) (hm : 0 < m) (i d : ℕ) :
    volume.real (box H m i d) = 1/H*(1/m) := by
  change (volume.prod volume (tile H i ×ˢ tile m d)).toReal = _
  rw [Measure.prod_prod,ENNReal.toReal_mul]
  exact congrArg₂ (· * ·) (tile_mass h i) (tile_mass hm d)

theorem box_finite (H m : ℝ) (i d : ℕ) : volume (box H m i d) < ⊤ := by
  change volume.prod volume (tile H i ×ˢ tile m d) < ⊤
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ico_lt_top measure_Ico_lt_top

noncomputable def step (k : ℕ) (H m : ℝ) (g : Fin k → Fin k → ℝ) (z : ℝ × ℝ) :=
  ∑ i : Fin k, ∑ d : Fin k, (box H m i.val d.val).indicator (fun _ => g i d) z

theorem step_integral (h : 0 < H) (hm : 0 < m) (g : Fin k → Fin k → ℝ) :
    Integrable (step k H m g) ∧
    ∫ z, step k H m g z = (1/H*(1/m)) * ∑ i, ∑ d, g i d := by
  have hi (i d : Fin k) : Integrable ((box H m i.val d.val).indicator (fun _ => g i d)) :=
    (integrable_indicator_iff (box_meas _ _ _ _)).mpr
      (integrableOn_const (box_finite H m i.val d.val).ne)
  have hi' (i : Fin k) : Integrable (fun z => ∑ d : Fin k,
      (box H m i.val d.val).indicator (fun _ => g i d) z) :=
    integrable_finsetSum _ (fun d _ => hi i d)
  refine ⟨integrable_finsetSum _ (fun i _ => hi' i),?_⟩
  unfold step
  rw [integral_finsetSum _ (fun i _ => hi' i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun d _ => hi i d), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [integral_indicator_const _ (box_meas _ _ _ _),box_mass h hm,smul_eq_mul]

theorem step_value (h : 0 < H) (hm : 0 < m) (g : Fin k → Fin k → ℝ)
    (z : ℝ × ℝ) (hz : 0 ≤ z.1 ∧ 0 ≤ z.2)
    (hi : ⌊z.1*H⌋₊ < k) (hd : ⌊z.2*m⌋₊ < k) :
    step k H m g z = g ⟨_,hi⟩ ⟨_,hd⟩ := by
  have he (i d : Fin k) : z ∈ box H m i.val d.val ↔
      i = ⟨_,hi⟩ ∧ d = ⟨_,hd⟩ := by
    rw [box, Set.mem_prod, tile_iff h,tile_iff hm]
    simp [hz.1,hz.2,Fin.ext_iff,eq_comm]
  simp [step,Set.indicator,he,ite_and]

theorem step_zero (h : 0 < H) (hm : 0 < m) (g : Fin k → Fin k → ℝ)
    (z : ℝ × ℝ) (hz : ¬(0 ≤ z.1 ∧ 0 ≤ z.2 ∧ ⌊z.1*H⌋₊ < k ∧ ⌊z.2*m⌋₊ < k)) :
    step k H m g z = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro d _
  apply Set.indicator_of_notMem
  rw [box,Set.mem_prod,tile_iff h,tile_iff hm]
  rintro ⟨⟨ha,he⟩,hb,hf⟩
  exact hz ⟨ha,hb,he.trans_lt i.isLt,hf.trans_lt d.isLt⟩

run_cmd do
  for result in #[``box_meas, ``tile_iff, ``tile_mass, ``box_mass, ``box_finite, ``step_integral, ``step_value, ``step_zero] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
