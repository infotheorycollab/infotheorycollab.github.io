import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.CapacityRepeat
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.ExchangeMean

open Set Filter
open scoped Topology

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

theorem achievable_le_delivery {ε R : ℝ} {hε : 0 ≤ ε} {hε' : ε ≤ 1}
    (h : PrivateAchievable ε hε hε' R) : R ≤ 1 - ε := by
  rcases h with ⟨hR, hSim⟩
  by_contra! hlt
  let δ := (R - (1 - ε)) / (4 * R)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (mul_pos (by norm_num) hR.1)
  obtain ⟨T₀, hT₀⟩ := hSim δ hδ
  let m := T₀ + 1
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨N, hN, hs⟩ := hT₀ (2 * m) (by omega)
  obtain ⟨s, hS⟩ := tree_simulation (exchange m) hs
  have hf := exchange_finite_bound s hε hε' hS
  have hN' : (N : ℝ) * R ≤ 2 * (m : ℝ) := by
    simpa using (le_div_iff₀ hR.1).mp hN
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have hup := mul_le_mul_of_nonneg_right hN' (sub_nonneg.mpr hε')
  have hfu := mul_le_mul_of_nonneg_right hf hR.1.le
  have hcon : 4 * (m : ℝ) * δ * R = m * (R - (1 - ε)) := by
    unfold δ
    field_simp [hR.1.ne'] <;> ring
  have hbad := mul_pos hM (sub_pos.mpr hlt)
  nlinarith only [hup, hfu, hcon, hbad]

theorem capacity_le_delivery (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    privateCapacity ε hε hε' ≤ 1 - ε := by
  apply csSup_le (insert_nonempty _ _)
  rintro R (rfl | hR)
  · exact sub_nonneg.mpr hε'
  · exact achievable_le_delivery hR

/-- Existence and the exact supremum formula for the high-erasure limit. -/
theorem high_erasure_limit :
    Tendsto (fun ε => capacityAt ε / (1 - ε)) (𝓝[<] 1) (𝓝 (logCapacitySup capacityAt)) := by
  apply high_erasure_limit_of_oneWay_bound
  intro ε he
  simpa only [capacityAt, dif_pos he] using capacity_le_delivery ε he.1.le he.2.le

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
