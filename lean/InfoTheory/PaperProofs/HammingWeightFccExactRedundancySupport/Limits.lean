import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Interpolation
import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Cuts
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Uniform additive LP approximation and limiting curves -/
noncomputable section
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
open Filter Finset
open scoped Topology

variable {a α β : ℝ} {H t k : ℕ}

def scaledRate (d : Mode) (α : ℝ) (t : ℕ) := (rate d ⌊α*t⌋₊ t : ℝ)/t
def curve (d : Mode) (α : ℝ) := Cost d (⌈2/α⌉₊+1) α

theorem horizon_eventually (ha : 0 < a) (hH : 2/a < H) :
    ∀ᶠ t : ℕ in atTop, 2 ≤ ⌊a*t⌋₊ ∧ 2*t ≤ H*⌊a*t⌋₊ := by
  have hx := (div_lt_iff₀ ha).mp hH
  have hp : 0 < (H:ℝ)*a-2 := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((H:ℝ)/((H:ℝ)*a-2))
  obtain ⟨m,hm⟩ := exists_nat_gt (2/a)
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop m] with t ht ht'
  have hz := (div_lt_iff₀ hp).mp (hn.trans_le (Nat.cast_le.mpr ht))
  have hy := (div_lt_iff₀ ha).mp (hm.trans_le (Nat.cast_le.mpr ht'))
  constructor
  · apply Nat.le_floor
    push_cast
    linarith
  have hh := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (a*t)).le (Nat.cast_nonneg H)
  have he : 2*(t:ℝ) ≤ H*(⌊a*t⌋₊:ℝ) := by linarith
  exact_mod_cast he

theorem uniform_sandwich (ha : 0 < a) (hH : 2/a < H) :
    ∃ K : ℝ, ∀ᶠ t : ℕ in atTop, ∀ α : ℝ, a ≤ α → ∀ d : Mode,
      0 ≤ (rate d ⌊α*t⌋₊ t:ℝ)-t*Cost d H α ∧
      (rate d ⌊α*t⌋₊ t:ℝ)-t*Cost d H α ≤ K := by
  have hp : 0 < H := Nat.cast_pos.mp ((show 0 < 2/a by positivity).trans hH)
  obtain ⟨K,hK⟩ := code_upper hp
  refine ⟨K,?_⟩
  filter_upwards [horizon_eventually ha hH,eventually_ge_atTop 1] with t ht hp'
  intro α hα d
  have hx := Nat.floor_mono (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg t))
  have hT := ht.1.trans hx
  have hα' := ha.trans_le hα
  exact ⟨sub_nonneg.mpr (code_lower d H hp' (by omega) (Nat.floor_le (by positivity))),
    sub_le_iff_le_add'.mpr (hK d t _ hT (ht.2.trans (Nat.mul_le_mul_left H hx)) α hα' rfl)⟩

theorem fixed_limit (d : Mode) (ha : 0 < α) (hH : 2/α < H) :
    Tendsto (scaledRate d α) atTop (𝓝 (Cost d H α)) := by
  obtain ⟨K,hK⟩ := uniform_sandwich ha hH
  have hu : Tendsto (fun t : ℕ => Cost d H α + K/t) atTop (𝓝 (Cost d H α)) := by
    simpa using (tendsto_const_nhds (x := Cost d H α)).add (tendsto_const_div_atTop_nhds_zero_nat K)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := Cost d H α)) hu
  · filter_upwards [hK,eventually_ge_atTop 1] with t ht hp
    have ht' : (0:ℝ) < t := by exact_mod_cast hp
    exact (le_div_iff₀ ht').mpr (by rw [mul_comm]; exact sub_nonneg.mp (ht α le_rfl d).1)
  · filter_upwards [hK,eventually_ge_atTop 1] with t ht hp
    have ht' : (0:ℝ) < t := by exact_mod_cast hp
    have := (ht α le_rfl d).2
    unfold scaledRate
    field_simp
    linarith

theorem curve_limit (d : Mode) (ha : 0 < α) :
    Tendsto (scaledRate d α) atTop (𝓝 (curve d α)) := by
  exact fixed_limit d ha (by push_cast; linarith [Nat.le_ceil (2/α)])

theorem curve_eq (d : Mode) (ha : 0 < α) (hH : 2/α < H) :
    curve d α = Cost d H α :=
  tendsto_nhds_unique (curve_limit d ha) (fixed_limit d ha hH)

theorem horizon_mono (ha : 0 < α) (h : α ≤ β) (hH : 2/α < H) :
    2/β < H := lt_of_le_of_lt (div_le_div_of_nonneg_left (by norm_num) ha h) hH

theorem curve_convex (d : Mode) : ConvexOn ℝ (Set.Ioi 0) (curve d) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy u v hu hv huv
  change 0 < x at hx
  change 0 < y at hy
  simp only [smul_eq_mul]
  have h0 := lt_min hx hy
  have hz : min x y ≤ u*x+v*y := by
    linarith [mul_le_mul_of_nonneg_left (min_le_left x y) hu,
      mul_le_mul_of_nonneg_left (min_le_right x y) hv,
      congrArg (fun z => z * min x y) huv]
  obtain ⟨H,hH⟩ := exists_nat_gt (2/min x y)
  rw [curve_eq d hx (horizon_mono h0 (min_le_left _ _) hH),
      curve_eq d hy (horizon_mono h0 (min_le_right _ _) hH),
      curve_eq d (h0.trans_le hz) (horizon_mono h0 hz hH),show v=1-u by linarith]
  exact cost_convex d H hx.le hy.le hu (by linarith)

theorem curve_continuous (d : Mode) : ContinuousOn (curve d) (Set.Ioi 0) :=
  (curve_convex d).continuousOn isOpen_Ioi

theorem curve_piecewise (d : Mode) (ha : 0 < α) :
    ∃ L : Finset (ℚ × ℚ), L.Nonempty ∧ ∀ x ≥ α, ∀ C,
      curve d x ≤ C ↔ ∀ l ∈ L, (l.1:ℝ)+l.2*x ≤ C := by
  obtain ⟨H,hH⟩ := exists_nat_gt (2/α)
  obtain ⟨L,hl,h⟩ := envelope d H
  refine ⟨L,hl,?_⟩
  intro x hx C
  have hp := ha.trans_le hx
  rw [curve_eq d hp (horizon_mono ha hx hH),← h x hp.le]
  refine ⟨?_,cost_le⟩
  intro h0
  obtain ⟨m,hm,he⟩ := cost_attained d H hp.le
  exact ⟨m,hm,he.le.trans h0⟩

theorem width_pos (ha : 0 < α) : ∀ᶠ t : ℕ in atTop, 0 < ⌊α*t⌋₊ := by
  obtain ⟨H,hH⟩ := exists_nat_gt (2/α)
  filter_upwards [horizon_eventually ha hH] with t ht
  omega

theorem transfer (ha : 0 < α) :
    curve .full α ≤ curve .sep α ∧ curve .sep α ≤ curve .bin α ∧
    curve .bin α ≤ (Limit 1 ⌈1/α⌉₊ : ℝ)/⌈1/α⌉₊ := by
  refine ⟨le_of_tendsto_of_tendsto (curve_limit .full ha) (curve_limit .sep ha) ?_,
    le_of_tendsto_of_tendsto (curve_limit .sep ha) (curve_limit .bin ha) ?_,?_⟩
  · filter_upwards [width_pos ha] with t ht
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (ordered ht t).1) (Nat.cast_nonneg _)
  · filter_upwards [width_pos ha] with t ht
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (ordered ht t).2.1) (Nat.cast_nonneg _)
  · have hp := Nat.le_ceil (1/α)
    exact lp_transfer _ (Nat.ceil_pos.mpr (by positivity)) (by rw [mul_comm]; exact (div_le_iff₀ ha).mp hp)

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
end
