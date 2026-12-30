import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.PrivateRepeat
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.HighErasureLimit

open Set Filter
open scoped Topology

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

theorem achievable_repetition {ε a R : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1)
    (ha : a ≤ 1) {k : ℕ} (hk : 0 < k) (hle : ε ^ k ≤ a)
    (hR : PrivateAchievable a ((pow_nonneg hε k).trans hle) ha R) :
    PrivateAchievable ε hε hε'.le (R / k) := by
  rcases hR with ⟨hR, hcode⟩
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨⟨div_pos hR.1 hp, (div_le_one₀ hp).mpr (hR.2.trans h1)⟩, fun δ hδ => ?_⟩
  obtain ⟨T₀, hT₀⟩ := hcode δ hδ
  refine ⟨T₀, fun T hT => ?_⟩
  obtain ⟨N, hN, s, hs⟩ := hT₀ T hT
  let hd := discardRate_valid hε hε' ha hk hle
  let Q := Bridge.iidDist (ProbDist.bernoulli (discardRate ε a k) hd.1 hd.2) N
  refine ⟨N * k, ?_, s.repeatWith k Q, ?_⟩
  · rw [Nat.cast_mul, div_div_eq_mul_div, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hN hp.le
  · intro x y
    rw [repeat_error s hε hε' ha hk hle]
    exact hs x y

private theorem capacitySet_bdd (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    BddAbove (insert 0 {R | PrivateAchievable ε hε hε' R}) := by
  refine ⟨1, ?_⟩
  rintro r (rfl | hr)
  · norm_num
  · exact hr.1.2

theorem privateCapacity_repetition {ε a : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1)
    (ha : a ≤ 1) {k : ℕ} (hk : 0 < k) (hle : ε ^ k ≤ a) :
    privateCapacity a ((pow_nonneg hε k).trans hle) ha / k ≤ privateCapacity ε hε hε'.le := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have hb := capacitySet_bdd ε hε hε'.le
  apply (div_le_iff₀ hp).mpr
  apply csSup_le (insert_nonempty _ _)
  intro r hr
  apply (div_le_iff₀ hp).mp
  rcases hr with rfl | hr
  · rw [zero_div]
    exact le_csSup hb (mem_insert _ _)
  · exact le_csSup hb (mem_insert_of_mem _ (achievable_repetition hε hε' ha hk hle hr))

theorem repeats_pos_erasure {a ε : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (he : ε ∈ Ioo (0 : ℝ) 1) :
    0 < repeats a ε ∧ ε ^ repeats a ε ≤ a := by
  have hb := (repeats_bounds ha.1 ha.2 he.1 he.2).1
  have hlog := Real.log_neg ha.1 ha.2
  constructor
  · by_contra! h
    have hz : repeats a ε = 0 := Nat.eq_zero_of_le_zero h
    simp [hz] at hb
    linarith
  · apply (Real.log_le_log_iff (pow_pos he.1 _) ha.1).mp
    rw [Real.log_pow]
    linarith

noncomputable def capacityAt (ε : ℝ) : ℝ :=
  if h : ε ∈ Ioo 0 1 then privateCapacity ε h.1.le h.2.le else 0

theorem high_erasure_limit_of_oneWay_bound
    (hupper : ∀ ε ∈ Ioo (0 : ℝ) 1, capacityAt ε ≤ 1 - ε) :
    Tendsto (fun ε => capacityAt ε / (1 - ε)) (𝓝[<] 1) (𝓝 (logCapacitySup capacityAt)) := by
  apply high_erasure_limit_analytic capacityAt hupper
  intro a ha ε he
  have he' : ε ∈ Ioo 0 1 := ⟨ha.1.trans he.1, he.2⟩
  obtain ⟨hk, hle⟩ := repeats_pos_erasure ha he'
  simpa only [capacityAt, dif_pos ha, dif_pos he'] using
    privateCapacity_repetition he'.1.le he'.2 ha.2.le hk hle

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
