import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.HighErasureLimit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

noncomputable def genieBeta : ℝ :=
  (Real.pi ^ 2 - 12 * Real.log 2) / (Real.pi ^ 2 + 12 * Real.log 2)

theorem genieBeta_pos : 0 < genieBeta := by
  unfold genieBeta
  apply div_pos _ (by positivity)
  nlinarith [sq_nonneg (Real.pi - 3.14), Real.pi_gt_d2, Real.log_two_lt_d9]

theorem genieBeta_decimal :
    (0.957337475 : ℝ) < 1 - genieBeta / 2 ∧ 1 - genieBeta / 2 < 0.957337478 := by
  have hd : 0 < Real.pi ^ 2 + 12 * Real.log 2 := by positivity
  rw [show 1 - genieBeta / 2 =
      (Real.pi ^ 2 + 36 * Real.log 2) / (2 * (Real.pi ^ 2 + 12 * Real.log 2)) by
    unfold genieBeta
    field_simp [hd.ne'] <;> ring]
  have hmin : (3.14159265358979323846 : ℝ) ^ 2 < Real.pi ^ 2 := by
    gcongr
    exact Real.pi_gt_d20
  have hmax : Real.pi ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 := by
    gcongr
    exact Real.pi_lt_d20
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  constructor
  · apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith only [hmin, hmax, hl, hu]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [hmin, hmax, hl, hu]

/-- Closing the stated interval for the high-erasure limit from the two
finite-erasure capacity estimates. -/
theorem high_erasure_interval (C : ℝ → ℝ) (L : ℝ)
    (hlim : Tendsto (fun ε => C ε / (1 - ε)) (𝓝[<] 1) (𝓝 L))
    (hlower : ∀ ε ∈ Ioo (0 : ℝ) 1, (1 - ε) / (2 * (1 + ε)) ≤ C ε)
    (hupper : ∀ ε ∈ Ioo (0 : ℝ) 1, C ε ≤
      (1 - ε) * (1 - genieBeta * ε / (1 + ε))) :
    L ∈ Icc (1 / 4) (1 - genieBeta / 2) ∧ L ∈ Icc (0.25 : ℝ) 0.95734 := by
  have h ε : ε ∈ Ioo (0 : ℝ) 1 → (1 / (2 * (1 + ε))) ≤ C ε / (1 - ε) ∧
      C ε / (1 - ε) ≤ 1 - genieBeta * ε / (1 + ε) := by
    intro he
    have hpos := sub_pos.mpr he.2
    constructor
    · apply (le_div_iff₀ hpos).mpr
      convert hlower ε he using 1
      ring
    · apply (div_le_iff₀ hpos).mpr
      simpa only [mul_comm (1 - ε)] using hupper ε he
  have hev : ∀ᶠ ε : ℝ in 𝓝[<] 1, ε ∈ Ioo (0 : ℝ) 1 :=
    ((eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hlo : Tendsto (fun ε : ℝ => 1 / (2 * (1 + ε))) (𝓝[<] 1) (𝓝 (1 / 4)) := by
    have hc : ContinuousAt (fun ε : ℝ => 1 / (2 * (1 + ε))) 1 := by fun_prop (disch := norm_num)
    simpa only [show (2 : ℝ) * (1 + 1) = 4 by norm_num] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  have hhi : Tendsto (fun ε : ℝ => 1 - genieBeta * ε / (1 + ε)) (𝓝[<] 1)
      (𝓝 (1 - genieBeta / 2)) := by
    have hc : ContinuousAt (fun ε : ℝ => 1 - genieBeta * ε / (1 + ε)) 1 := by
      fun_prop (disch := norm_num)
    simpa only [mul_one, one_add_one_eq_two] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  have hl := le_of_tendsto_of_tendsto hlo hlim (hev.mono fun ε he => (h ε he).1)
  have hu := le_of_tendsto_of_tendsto hlim hhi (hev.mono fun ε he => (h ε he).2)
  exact ⟨⟨hl, hu⟩, by constructor <;> linarith only [hl, hu, genieBeta_decimal.2]⟩

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
