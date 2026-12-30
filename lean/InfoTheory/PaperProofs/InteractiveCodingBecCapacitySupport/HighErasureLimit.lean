import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

noncomputable def repeats (a ε : ℝ) : ℕ := ⌈Real.log a / Real.log ε⌉₊

private theorem near_one (a : ℝ) (ha : a < 1) :
    ∀ᶠ ε : ℝ in 𝓝[<] 1, a < ε ∧ ε < 1 :=
  ((eventually_gt_nhds ha).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin

theorem repeats_bounds {a ε : ℝ} (ha : 0 < a) (ha' : a < 1)
    (he : 0 < ε) (he' : ε < 1) :
    -Real.log a ≤ repeats a ε * (-Real.log ε) ∧
      repeats a ε * (-Real.log ε) < -Real.log a + (-Real.log ε) := by
  have hla := Real.log_neg ha ha'
  have hle := Real.log_neg he he'
  have hp : 0 < -Real.log ε := neg_pos.mpr hle
  have hratio : Real.log a / Real.log ε = -Real.log a / (-Real.log ε) := by
    rw [neg_div_neg_eq]
  have hn : 0 ≤ Real.log a / Real.log ε := by
    rw [hratio]
    exact div_nonneg (neg_nonneg.mpr hla.le) hp.le
  constructor
  · have hh : Real.log a / Real.log ε ≤ (repeats a ε : ℝ) := Nat.le_ceil _
    rw [hratio] at hh
    exact (div_le_iff₀ hp).mp hh
  · have hh := (Nat.ceil_lt_add_one hn : (repeats a ε : ℝ) < Real.log a / Real.log ε + 1)
    calc
      _ < (Real.log a / Real.log ε + 1) * (-Real.log ε) := mul_lt_mul_of_pos_right hh hp
      _ = _ := by rw [hratio, add_mul, div_mul_cancel₀ _ hp.ne', one_mul]

theorem repeats_tendsto {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    Tendsto (fun ε : ℝ => (repeats a ε : ℝ) * (-Real.log ε)) (𝓝[<] 1) (𝓝 (-Real.log a)) := by
  have hlog : Tendsto (fun ε : ℝ => -Real.log ε) (𝓝[<] 1) (𝓝 0) := by
    have h : Tendsto Real.log (𝓝 1) (𝓝 (Real.log 1)) := Real.continuousAt_log one_ne_zero
    simpa using (h.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)).neg
  have hb := (near_one 0 zero_lt_one).mono fun ε h => repeats_bounds ha ha' h.1 h.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using tendsto_const_nhds.add hlog)
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2.le)

private theorem log_ratio_one :
    Tendsto (fun ε : ℝ => -Real.log ε / (1 - ε)) (𝓝[<] 1) (𝓝 1) := by
  have h := (Real.hasDerivAt_log (x := 1) one_ne_zero).tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)
  simp only [inv_one, slope_fun_def_field, Real.log_one, sub_zero] at h
  convert h using 1
  ext ε
  rw [← neg_sub, neg_div_neg_eq]

noncomputable def logCapacitySup (C : ℝ → ℝ) : ℝ :=
  sSup ((fun a => C a / (-Real.log a)) '' Ioo 0 1)

/-- The analytic step of the high-erasure limit, assuming the operational
repetition inequality and the one-way upper bound. -/
theorem high_erasure_limit_analytic (C : ℝ → ℝ)
    (hupper : ∀ a ∈ Ioo (0 : ℝ) 1, C a ≤ 1 - a)
    (hrep : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioo a 1, C a / repeats a ε ≤ C ε) :
    Tendsto (fun ε => C ε / (1 - ε)) (𝓝[<] 1) (𝓝 (logCapacitySup C)) := by
  let rates := (fun a => C a / (-Real.log a)) '' Ioo (0 : ℝ) 1
  have hne : rates.Nonempty := ⟨_, ⟨1 / 2, by constructor <;> norm_num, rfl⟩⟩
  have hb : BddAbove rates := by
    refine ⟨1, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    apply (div_le_iff₀ (neg_pos.mpr (Real.log_neg ha.1 ha.2))).mpr
    have h := Real.log_le_sub_one_of_pos ha.1
    linarith [hupper a ha]
  have hl : Tendsto (fun ε => C ε / (-Real.log ε)) (𝓝[<] 1) (𝓝 (logCapacitySup C)) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro r hr
      obtain ⟨_, ⟨a, ha, rfl⟩, hra⟩ := exists_lt_of_lt_csSup hne hr
      have hlim : Tendsto (fun ε => C a / ((repeats a ε : ℝ) * (-Real.log ε)))
          (𝓝[<] 1) (𝓝 (C a / (-Real.log a))) :=
        tendsto_const_nhds.div (repeats_tendsto ha.1 ha.2)
          (neg_ne_zero.mpr (Real.log_neg ha.1 ha.2).ne)
      filter_upwards [(tendsto_order.1 hlim).1 r hra, near_one a ha.2] with ε he hε
      have hpos := neg_pos.mpr (Real.log_neg (ha.1.trans hε.1) hε.2)
      rw [← div_div] at he
      exact he.trans_le (div_le_div_of_nonneg_right (hrep a ha ε hε) hpos.le)
    · intro r hr
      filter_upwards [near_one 0 zero_lt_one] with ε he
      exact (le_csSup hb ⟨ε, he, rfl⟩).trans_lt hr
  have hl' := hl.mul log_ratio_one
  rw [mul_one] at hl'
  apply hl'.congr'
  filter_upwards [near_one 0 zero_lt_one] with ε he
  field_simp [(Real.log_neg he.1 he.2).ne, (sub_pos.mpr he.2).ne']

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
