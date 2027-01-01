import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint Closures for Lemma 3(a) and Theorem 5

Provides:
- `EndpointClosure.shift_mono`: monotonicity of `∫ log(v + b)` in `b ≥ 0`.
- `EndpointClosure.log_shift`: `log(s + u) - log(s + a) → 0` as `s → ∞`.
- `EndpointClosure.endpoint`: exact `lim_{s → ∞} (f s - log(s + a)) = 0` and
  `⨆ s : {s : ℝ // 0 ≤ s}, (f s - log(s + a)) = max (f 0 - log a) 0` (Lemma 3(a)).
- `EndpointClosure.block`: exact `C = ⨅ m : {m : ℕ // 1 ≤ m}, G m / (m ln 2)` and
  `C = ⨆ m : {m : ℕ // 1 ≤ m}, (G m - D m) / (m ln 2)` (Theorem 5).
-/

noncomputable section

namespace InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap.EndpointClosure
open MeasureTheory Filter
open scoped Topology

theorem shift_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (v : Ω → ℝ) (hv : ∀ᵐ ω ∂μ, 0 < v ω) {b : ℝ} (hb : 0 ≤ b)
    (h0 : Integrable (fun ω => Real.log (v ω)) μ)
    (h1 : Integrable (fun ω => Real.log (v ω + b)) μ) :
    (∫ ω, Real.log (v ω) ∂μ) ≤ ∫ ω, Real.log (v ω + b) ∂μ := by
  apply integral_mono_ae h0 h1
  filter_upwards [hv] with ω hω
  exact Real.log_le_log hω (le_add_of_nonneg_right hb)

theorem log_shift {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    Tendsto (fun s : ℝ => Real.log (s + u) - Real.log (s + a)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun s : ℝ => (u - a) / (s + a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have h1 : Tendsto (fun s : ℝ => 1 + (u - a) / (s + a)) atTop (𝓝 1) := by
    simpa using h0.const_add 1
  have h2 : Tendsto (fun s : ℝ => Real.log (1 + (u - a) / (s + a))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hsa := add_pos hs ha
  rw [← Real.log_div (add_pos_of_pos_of_nonneg hs hu).ne' hsa.ne']
  congr 1
  field_simp
  ring

theorem endpoint {f : ℝ → ℝ} {a b : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (lo : ∀ s : ℝ, 0 < s → Real.log s ≤ f s)
    (hi : ∀ s : ℝ, 0 ≤ s → f s ≤ Real.log (1 + b + s))
    (bound : ∀ s : ℝ, 0 ≤ s → f s - Real.log (s + a) ≤ max (f 0 - Real.log a) 0) :
    Tendsto (fun s => f s - Real.log (s + a)) atTop (𝓝 0) ∧
    (⨆ s : {s : ℝ // 0 ≤ s}, f s - Real.log (s.val + a)) = max (f 0 - Real.log a) 0 := by
  have ha := hb.trans_lt hba
  have ht : Tendsto (fun s => f s - Real.log (s + a)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (log_shift ha (le_refl (0 : ℝ))) (log_shift ha (show 0 ≤ 1 + b by linarith)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      simpa only [add_zero] using sub_le_sub (lo s hs) (le_refl (Real.log (s + a)))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      exact sub_le_sub (by rw [add_comm s]; exact hi s hs.le) le_rfl
  let g (s : {s : ℝ // 0 ≤ s}) := f s - Real.log (s.val + a)
  let _ : Nonempty {s : ℝ // 0 ≤ s} := ⟨⟨0, le_rfl⟩⟩
  have hu : ∀ s, g s ≤ max (f 0 - Real.log a) 0 := fun s => bound _ s.property
  have hbdd : BddAbove (Set.range g) := by
    refine ⟨max (f 0 - Real.log a) 0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact hu s
  refine ⟨ht, le_antisymm (ciSup_le hu) (max_le ?_ ?_)⟩
  · simpa only [g, zero_add] using le_ciSup hbdd ⟨0, le_rfl⟩
  · apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact le_ciSup hbdd ⟨s, hs⟩

theorem block {C : ℝ} {G D : ℕ → ℝ}
    (hs : ∀ m : ℕ, 1 ≤ m →
      max 0 ((G m - D m) / (m * Real.log 2)) ≤ C ∧ C ≤ G m / (m * Real.log 2))
    (hd : Tendsto (fun m : ℕ => D m / (m * Real.log 2)) atTop (𝓝 0)) :
    C = (⨅ m : {m : ℕ // 1 ≤ m}, G m / (m.val * Real.log 2)) ∧
    C = (⨆ m : {m : ℕ // 1 ≤ m}, (G m - D m) / (m.val * Real.log 2)) := by
  let I := {m : ℕ // 1 ≤ m}
  let _ : Nonempty I := ⟨⟨1, le_rfl⟩⟩
  let U (m : I) := G m / (m.val * Real.log 2)
  let L (m : I) := (G m - D m) / (m.val * Real.log 2)
  have hu : ∀ m, C ≤ U m := fun m => (hs m m.property).2
  have hl : ∀ m, L m ≤ C := fun m => (le_max_right _ _).trans (hs m m.property).1
  have bu : BddBelow (Set.range U) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact hu m
  have bl : BddAbove (Set.range L) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact hl m
  have gap : iInf U - iSup L ≤ 0 := by
    apply ge_of_tendsto hd
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    calc
      _ ≤ U ⟨m, hm⟩ - L ⟨m, hm⟩ := sub_le_sub (ciInf_le bu _) (le_ciSup bl _)
      _ = _ := by simp only [U, L, sub_div, sub_sub_cancel]
  have lo := ciSup_le hl
  have hi := le_ciInf hu
  change C = iInf U ∧ C = iSup L
  constructor <;> linarith only [gap, lo, hi]

end InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap.EndpointClosure
