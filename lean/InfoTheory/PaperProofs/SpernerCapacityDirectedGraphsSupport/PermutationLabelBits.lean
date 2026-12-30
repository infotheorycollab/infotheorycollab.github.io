import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationInitialSampling
import Mathlib.Data.Nat.Size
import Mathlib.Analysis.SpecificLimits.Normed

/-! Simulate a bounded uniform label using fair bits and rejection. -/

noncomputable section

open scoped Classical ENNReal

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

def labelBitWidth (n : ℕ) : ℕ := (n - 1).size

theorem labelBitWidth_bounds {n : ℕ} (hn : 0 < n) :
    n ≤ 2 ^ labelBitWidth n ∧ 2 ^ labelBitWidth n ≤ 2 * n ∧ labelBitWidth n ≤ n := by
  have h₁ := Nat.lt_size_self (n - 1)
  have h₂ : 2 ^ labelBitWidth n ≤ 2 * n := by
    cases hw : labelBitWidth n with
    | zero => simp; omega
    | succ k =>
      have hk : k < (n - 1).size := by unfold labelBitWidth at hw; omega
      have hPow : 2 ^ k ≤ n - 1 := Nat.lt_size.mp hk
      calc
        2 ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
        _ ≤ (n - 1) * 2 := Nat.mul_le_mul_right 2 hPow
        _ ≤ 2 * n := by omega
  have h₃ : (n - 1).size ≤ n := Nat.size_le.mpr (by
    have h := n.lt_two_pow_self
    omega)
  have hFirst : n ≤ 2 ^ labelBitWidth n := by
    change n - 1 < 2 ^ labelBitWidth n at h₁
    omega
  exact ⟨hFirst, h₂, h₃⟩

/-- Independent draws of the next bit block accept with probability at
least one half. The sum of continuation probabilities is at most two. -/
theorem labelExpectedBitBlocks_le {n : ℕ} (hn : 0 < n) :
    ∑' k : ℕ, (1 - (n : ℝ) / (2 : ℝ) ^ labelBitWidth n) ^ k ≤ 2 := by
  obtain ⟨h₁, h₂, _⟩ := labelBitWidth_bounds hn
  have hPow : 0 < (2 : ℝ) ^ labelBitWidth n := by positivity
  have hLow : (1 / 2 : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ labelBitWidth n := by
    have h₂' : (2 : ℝ) ^ labelBitWidth n ≤ 2 * (n : ℝ) := by exact_mod_cast h₂
    apply (le_div_iff₀ hPow).mpr
    linarith only [h₂']
  have hHi : (n : ℝ) / (2 : ℝ) ^ labelBitWidth n ≤ 1 := by
    have h₁' : (n : ℝ) ≤ (2 : ℝ) ^ labelBitWidth n := by exact_mod_cast h₁
    exact (div_le_iff₀ hPow).mpr (by simpa using h₁')
  let f := 1 - (n : ℝ) / (2 : ℝ) ^ labelBitWidth n
  have hf₀ : 0 ≤ f := sub_nonneg.mpr hHi
  have hf₁ : f < 1 := by dsimp [f]; linarith only [hLow]
  change ∑' k : ℕ, f ^ k ≤ 2
  rw [tsum_geometric_of_lt_one hf₀ hf₁, ← one_div]
  apply (div_le_iff₀ (sub_pos.mpr hf₁)).mpr
  dsimp [f]
  linarith only [hLow]

/-- Each acceptable label has identical unconditional mass in one bit
block and hence identical conditional mass on acceptance. -/
theorem label_with_rejection_normalized {n : ℕ} (hn : 0 < n) :
    (1 / (2 : ℝ) ^ labelBitWidth n) / ((n : ℝ) / (2 : ℝ) ^ labelBitWidth n) = 1 / (n : ℝ) := by
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hPow : (2 : ℝ) ^ labelBitWidth n ≠ 0 := by positivity
  field_simp

/-- Exactly one bit block represents each acceptable label. -/
theorem label_accepted_blocks_card {n : ℕ} (hn : 0 < n) :
    ((Finset.univ : Finset (Fin (2 ^ labelBitWidth n))).filter fun j => j.val < n).card = n := by
  let e : Fin n ↪ Fin (2 ^ labelBitWidth n) :=
    ⟨fun j => ⟨j.val, j.isLt.trans_le (labelBitWidth_bounds hn).1⟩,
      fun j k h => Fin.ext (congrArg (fun z : Fin (2 ^ labelBitWidth n) => z.val) h)⟩
  have hEqual : (Finset.univ : Finset (Fin n)).map e =
      (Finset.univ : Finset (Fin (2 ^ labelBitWidth n))).filter (fun j => j.val < n) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact x.isLt
    · intro hj
      exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
  rw [← hEqual, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The bounded label draw can index the ordered list of eligible vertices
in each swap. The pushforward is exactly the swap's uniform law. -/
theorem uniformFiniteSample_from_label_index {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    let e := S.orderEmbOfFin (k := S.card) rfl
    (uniformFiniteSample (Finset.univ : Finset (Fin S.card)) (by
      exact ⟨⟨0, Finset.card_pos.mpr hS⟩, Finset.mem_univ _⟩)).map e = uniformFiniteSample S hS := by
  intro e
  let eS := S.orderIsoOfFin (k := S.card) rfl
  apply PMF.ext
  intro y
  rw [PMF.map_apply]
  by_cases hy : y ∈ S
  · let z := eS.symm ⟨y, hy⟩
    have hz : e z = y := congrArg Subtype.val (eS.apply_symm_apply ⟨y, hy⟩)
    rw [tsum_eq_single z]
    · simp [hz, hy, uniformFiniteSample]
    · intro x hne
      have hx : e x ≠ y := fun h => hne (e.injective (h.trans hz.symm))
      simp [Ne.symm hx]
  · have hz (x : Fin S.card) : e x ≠ y := fun h => hy (h ▸ Finset.orderEmbOfFin_mem S rfl x)
    have hz' (x : Fin S.card) : y ≠ e x := (hz x).symm
    simp [hy, uniformFiniteSample, hz']

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
