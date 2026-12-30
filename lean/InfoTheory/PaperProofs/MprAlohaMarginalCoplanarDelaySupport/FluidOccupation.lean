import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.Defs
import Lean.Util.CollectAxioms

/-! Work conservation of the fluid-scale occupation counters for slots with
persistent access. -/

noncomputable section

open MeasureTheory Set Filter Finset
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- Cumulative transmitting-set time, linearly interpolated at scale `r`. -/
def mprGridOccupation {N : ℕ} (r : ℝ) (Srun : ℕ → Finset (Fin N))
    (S : Finset (Fin N)) (t : ℝ) : ℝ :=
  let n := ⌊r * t⌋₊
  let hit (k : ℕ) : ℝ := if Srun k = S then 1 else 0
  ((∑ k ∈ Finset.range n, hit k) + (r * t - (n : ℝ)) * hit n) / r

/-- No occupancy accumulates on a segment whose grid cells all exclude the target set. -/
theorem mpr_gridOccupation_constant {N : ℕ} (r : ℝ) (hr : 0 ≤ r)
    (Srun : ℕ → Finset (Fin N)) (S : Finset (Fin N)) (s t : ℝ) (hst : s ≤ t)
    (hmiss : ∀ k, ⌊r * s⌋₊ ≤ k → k ≤ ⌊r * t⌋₊ → Srun k ≠ S) :
    mprGridOccupation r Srun S s = mprGridOccupation r Srun S t := by
  have hle : ⌊r * s⌋₊ ≤ ⌊r * t⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left hst hr)
  have hsum :
      (∑ k ∈ range ⌊r * s⌋₊, if Srun k = S then (1 : ℝ) else 0) =
        ∑ k ∈ range ⌊r * t⌋₊, if Srun k = S then (1 : ℝ) else 0 := by
    apply Finset.sum_subset (Finset.range_mono hle)
    intro k hkt hks
    have hk : ⌊r * s⌋₊ ≤ k := Nat.le_of_not_lt (fun h => hks (Finset.mem_range.mpr h))
    simp [hmiss k hk (Finset.mem_range.mp hkt).le]
  simp [mprGridOccupation, hsum, hmiss _ le_rfl hle, hmiss _ hle le_rfl]

/-- Along a fluid subsequence, a queue that stays bounded away from zero on an
interval prevents any transmitting set missing that user from accumulating time
on its interior. Positivity is checked only at the actual slot grid points. -/
theorem mpr_fluidOccupation_constant_of_positive {N : ℕ}
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrAtTop : Tendsto r atTop atTop)
    (Srun : ℕ → ℕ → Finset (Fin N)) (Q : ℕ → ℝ → ℝ) (q u : ℝ → ℝ)
    (j : Fin N) (S : Finset (Fin N)) (hj : j ∉ S)
    {a b s t c : ℝ} (ha : 0 ≤ a) (has : a < s) (hst : s ≤ t) (htb : t < b)
    (hc : 0 < c) (hpos : ∀ v ∈ Set.Icc a b, c ≤ q v)
    (hq : TendstoUniformlyOn Q q atTop (Set.Icc a b))
    (hwork : ∀ n (k : ℕ), 0 < Q n ((k : ℝ) / r n) → j ∈ Srun n k)
    (hu : ∀ v ∈ Set.Icc a b,
      Tendsto (fun n => mprGridOccupation (r n) (Srun n) S v) atTop (𝓝 (u v))) :
    u s = u t := by
  have hsm : s ∈ Set.Icc a b := ⟨has.le, hst.trans htb.le⟩
  have htm : t ∈ Set.Icc a b := ⟨has.le.trans hst, htb.le⟩
  have hrlarge : ∀ᶠ n : ℕ in atTop, 1 / r n < s - a := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / r n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hrAtTop
    exact hinv.eventually (Iio_mem_nhds (sub_pos.mpr has))
  have hqu := Metric.tendstoUniformlyOn_iff.mp hq c hc
  have heq : (fun n => mprGridOccupation (r n) (Srun n) S s) =ᶠ[atTop]
      (fun n => mprGridOccupation (r n) (Srun n) S t) := by
    filter_upwards [hrlarge, hqu] with n hn hqn
    apply mpr_gridOccupation_constant (r n) (hr n).le (Srun n) S s t hst
    intro k hks hkt hkS
    have hl : r n * s < (k : ℝ) + 1 := by
      have hcast : (⌊r n * s⌋₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hks
      linarith only [Nat.lt_floor_add_one (r n * s), hcast]
    have hu' : (k : ℝ) ≤ r n * t := by
      have hcast : (k : ℝ) ≤ (⌊r n * t⌋₊ : ℝ) := by exact_mod_cast hkt
      exact hcast.trans (Nat.floor_le (mul_nonneg (hr n).le (ha.trans htm.1)))
    have hlow : a ≤ (k : ℝ) / r n := by
      have h1 : (1 : ℝ) < (s - a) * r n := (div_lt_iff₀ (hr n)).mp hn
      exact (le_div_iff₀ (hr n)).2 (by nlinarith only [hl, h1])
    have hhigh : (k : ℝ) / r n ≤ b :=
      ((div_le_iff₀ (hr n)).2 (by simpa [mul_comm] using hu')).trans htb.le
    have hnear := hqn ((k : ℝ) / r n) ⟨hlow, hhigh⟩
    have hQpos : 0 < Q n ((k : ℝ) / r n) := by
      rw [Real.dist_eq] at hnear
      have hbound := hpos ((k : ℝ) / r n) ⟨hlow, hhigh⟩
      have habs := (abs_lt.mp hnear)
      linarith
    exact hj (hkS ▸ hwork n k hQpos)
  exact tendsto_nhds_unique ((hu s hsm).congr' heq) (hu t htm)

/-- Piecewise-linear interpolation of a scaled partial-sum path. -/
def mprGridInterpolate (r : ℝ) (X : ℕ → ℝ) (t : ℝ) : ℝ :=
  let n := ⌊r * t⌋₊
  let a := r * t - (n : ℝ)
  ((1 - a) * X n + a * X (n + 1)) / r

/-- A bound at grid points controls the entire interpolated path. -/
theorem mpr_gridInterpolate_abs_le (r : ℝ) (hr : 0 < r) (X : ℕ → ℝ)
    {T t E : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hbound : ∀ k ≤ ⌈r * T⌉₊ + 1, |X k| ≤ r * E) :
    |mprGridInterpolate r X t| ≤ E := by
  let n := ⌊r * t⌋₊
  let a := r * t - (n : ℝ)
  have ha : 0 ≤ a := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hr.le ht.1))
  have ha' : a ≤ 1 := by
    dsimp [a, n]
    linarith only [Nat.lt_floor_add_one (r * t)]
  have hn : n ≤ ⌈r * T⌉₊ :=
    (Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 hr.le)).trans (Nat.floor_le_ceil _)
  change |((1 - a) * X n + a * X (n + 1)) / r| ≤ E
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  calc
    |(1 - a) * X n + a * X (n + 1)| ≤ |(1 - a) * X n| + |a * X (n + 1)| :=
      abs_add_le _ _
    _ ≤ (1 - a) * (r * E) + a * (r * E) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ha'), abs_of_nonneg ha]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hbound n (hn.trans (Nat.le_succ _))) (sub_nonneg.mpr ha'))
        (mul_le_mul_of_nonneg_left (hbound (n + 1) (Nat.succ_le_succ hn)) ha)
    _ = E * r := by ring

/-- Vanishing grid-point tails yield vanishing tails for the whole interpolant. -/
theorem mpr_gridInterpolate_tail_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (T ε : ℝ)
    (X : ℕ → Ω → ℕ → ℝ)
    (hGrid : Tendsto (fun n => μ.real {z |
      ∃ k ≤ ⌈r n * T⌉₊ + 1, r n * ε < |X n z k|}) atTop (𝓝 0)) :
    Tendsto (fun n => μ.real {z |
      ∃ t ∈ Set.Icc 0 T, ε < |mprGridInterpolate (r n) (X n z) t|})
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n => measureReal_mono ?_) hGrid
  rintro z ⟨t, ht, hgt⟩
  by_contra hgrid
  have hbound (k : ℕ) (hk : k ≤ ⌈r n * T⌉₊ + 1) : |X n z k| ≤ r n * ε :=
    le_of_not_gt fun h => hgrid ⟨k, hk, h⟩
  exact (not_lt_of_ge (mpr_gridInterpolate_abs_le (r n) (hr n) (X n z) ht hbound)) hgt

/-- Maximum normalized magnitude over the grid endpoints used for interpolation. -/
def mprGridError (r T : ℝ) (M : ℕ → ℝ) : ℝ :=
  (Finset.range (⌈r * T⌉₊ + 1 + 1)).sup' Finset.nonempty_range_add_one
    (fun k => |M k|) / r

theorem mpr_gridError_tail_iff (r T ε : ℝ) (hr : 0 < r) (M : ℕ → ℝ) :
    ε < mprGridError r T M ↔ ∃ k ≤ ⌈r * T⌉₊ + 1, r * ε < |M k| := by
  unfold mprGridError
  rw [lt_div_iff₀ hr, mul_comm ε r]
  constructor
  · intro h
    obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
      (fun k => |M k|)
    exact ⟨k, Nat.le_of_lt_succ (Finset.mem_range.mp hk), heq ▸ h⟩
  · rintro ⟨k, hk, h⟩
    have hmem : k ∈ Finset.range (⌈r * T⌉₊ + 1 + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    exact h.trans_le (Finset.le_sup' (fun j : ℕ => |M j|) hmem)

/-- The finite maximum controls every time in the interpolation interval. -/
theorem mpr_gridInterpolate_abs_le_gridError (r T : ℝ) (hr : 0 < r) (M : ℕ → ℝ)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    |mprGridInterpolate r M t| ≤ mprGridError r T M := by
  apply mpr_gridInterpolate_abs_le r hr M ht
  intro k hk
  unfold mprGridError
  rw [show r * ((Finset.range (⌈r * T⌉₊ + 1 + 1)).sup' Finset.nonempty_range_add_one
      (fun j => |M j|) / r) =
      (Finset.range (⌈r * T⌉₊ + 1 + 1)).sup' Finset.nonempty_range_add_one
        (fun j => |M j|) by field_simp [hr.ne']]
  have hmem : k ∈ Finset.range (⌈r * T⌉₊ + 1 + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  exact Finset.le_sup' (fun j : ℕ => |M j|) hmem

open Lean Elab Command in
run_cmd do
  for declaration in #[``mpr_gridOccupation_constant, ``mpr_fluidOccupation_constant_of_positive,
      ``mpr_gridInterpolate_abs_le, ``mpr_gridInterpolate_tail_tendsto, ``mpr_gridError_tail_iff,
      ``mpr_gridInterpolate_abs_le_gridError] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
