import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanMargin
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CitedInputs

/-! Convexity of the shifted Bellman potential on the finite grid with a zero sink. -/

noncomputable section

open scoped BigOperators

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- A Bellman branch on the censored grid. -/
def censoredBranch (q : ℝ) (n : ℕ) (V z : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  V j + (x - censoredGrid q n j) * (Real.log (x - censoredGrid q n j) + z j)

/-- The Bellman slack on a finite edge. -/
def censoredBellmanSlack (q : ℝ) (n : ℕ) (V z : ℕ → ℝ) (i j : ℕ) : ℝ :=
  V i - censoredBranch q n V z j (censoredGrid q n i)

/-- The shifted Bellman potential on the finite grid. -/
def censoredPotential (q : ℝ) (n : ℕ) (V : ℕ → ℝ) (i : ℕ) : ℝ :=
  V i - censoredGrid q n i * Real.log (censoredGrid q n i)

theorem censoredGrid_strictAnti {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n i j : ℕ}
    (hij : i < j) (hj : j ≤ n + 1) : censoredGrid q n j < censoredGrid q n i := by
  have hi : i ≤ n := by omega
  by_cases hjn : j ≤ n
  · simpa [censoredGrid, hi, hjn] using xGrid_strictAnti hq0 hq1 hij
  · simpa [censoredGrid, hi, hjn] using xGrid_pos hq1 i

private def shifted (q : ℝ) (n : ℕ) (V z : ℕ → ℝ) (l : ℕ) (x : ℝ) : ℝ :=
  censoredBranch q n V z l x - x * Real.log x

private theorem shifted_secant_le {q : ℝ} (hq1 : q < 1) {n l : ℕ} (V z : ℕ → ℝ)
    {a b c : ℝ} (ha : censoredGrid q n l ≤ a) (hab : a < b) (hbc : b < c) :
    (shifted q n V z l b - shifted q n V z l a) / (b - a) ≤
      (shifted q n V z l c - shifted q n V z l b) / (c - b) := by
  by_cases hl : l ≤ n
  · have ha' : xGrid q l ≤ a := by simpa [censoredGrid, hl] using ha
    simpa [shifted, censoredBranch, censoredGrid, hl, shiftedBranch, branchF] using
      (shiftedBranch_secant_lt hq1 V z l ha' hab hbc).le
  · have heq (x : ℝ) : shifted q n V z l x = V l + x * z l := by
      unfold shifted censoredBranch
      simp [censoredGrid, hl]
      ring
    simp_rw [heq]
    rw [div_le_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hbc)]
    ring_nf
    rfl

private theorem censored_adjacent_secant {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ}
    (V z : ℕ → ℝ) (hs : ∀ i j, i < j → j ≤ n + 1 → 0 ≤ censoredBellmanSlack q n V z i j)
    (ht : ∀ i, 1 ≤ i → i ≤ n → ∃ l, i < l ∧ l ≤ n + 1 ∧ censoredBellmanSlack q n V z i l = 0)
    {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    (censoredPotential q n V i - censoredPotential q n V (i + 1)) /
        (censoredGrid q n i - censoredGrid q n (i + 1)) ≤
      (censoredPotential q n V (i - 1) - censoredPotential q n V i) /
        (censoredGrid q n (i - 1) - censoredGrid q n i) := by
  obtain ⟨l, hil, hln, htl⟩ := ht i hi hin
  have hcenter : shifted q n V z l (censoredGrid q n i) = censoredPotential q n V i := by
    unfold shifted censoredPotential censoredBellmanSlack at *
    linarith
  have hleft : shifted q n V z l (censoredGrid q n (i - 1)) ≤ censoredPotential q n V (i - 1) := by
    have h := hs (i - 1) l (by omega) hln
    unfold shifted censoredPotential censoredBellmanSlack at *
    linarith
  have hright : shifted q n V z l (censoredGrid q n (i + 1)) ≤ censoredPotential q n V (i + 1) := by
    rcases (show i + 1 ≤ l by omega).eq_or_lt with he | he
    · rw [he]
      simp [shifted, censoredBranch, censoredPotential]
    · have h := hs (i + 1) l he hln
      unfold shifted censoredPotential censoredBellmanSlack at *
      linarith
  have hx₁ : censoredGrid q n l ≤ censoredGrid q n (i + 1) := by
    rcases (show i + 1 ≤ l by omega).eq_or_lt with he | he
    · rw [he]
    · exact (censoredGrid_strictAnti hq0 hq1 he hln).le
  have hx₂ := censoredGrid_strictAnti hq0 hq1 (n := n) (show i < i + 1 by omega) (by omega)
  have hx₃ := censoredGrid_strictAnti hq0 hq1 (n := n) (show i - 1 < i by omega) (by omega)
  have hsec := shifted_secant_le hq1 V z hx₁ hx₂ hx₃
  rw [hcenter] at hsec
  exact (div_le_div_of_nonneg_right (by linarith [hright]) (sub_nonneg.mpr hx₂.le)).trans
    (hsec.trans (div_le_div_of_nonneg_right (by linarith [hleft]) (sub_nonneg.mpr hx₃.le)))

/-- The shifted censored Bellman potential has ordered secant slopes. -/
theorem censoredPotential_secant_mono {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ}
    (V z : ℕ → ℝ) (hs : ∀ i j, i < j → j ≤ n + 1 → 0 ≤ censoredBellmanSlack q n V z i j)
    (ht : ∀ i, 1 ≤ i → i ≤ n → ∃ l, i < l ∧ l ≤ n + 1 ∧ censoredBellmanSlack q n V z i l = 0)
    {h j k : ℕ} (hhj : h < j) (hjk : j < k) (hk : k ≤ n + 1) :
    (censoredPotential q n V j - censoredPotential q n V k) / (censoredGrid q n j - censoredGrid q n k) ≤
      (censoredPotential q n V h - censoredPotential q n V j) / (censoredGrid q n h - censoredGrid q n j) := by
  let φ := censoredPotential q n V
  let x := censoredGrid q n
  let s (m : ℕ) := (φ m - φ (m + 1)) / (x m - x (m + 1))
  have hs' : Antitone (fun m => s (min m n)) := by
    apply antitone_nat_of_succ_le
    intro m
    by_cases hm : m < n
    · simp only [min_eq_left hm.le, min_eq_left (show m + 1 ≤ n by omega), s, φ, x]
      simpa only [Nat.add_sub_cancel] using censored_adjacent_secant hq0 hq1 V z hs ht
        (i := m + 1) (by omega) (by omega)
    · simp [min_eq_right (Nat.le_of_not_gt hm), min_eq_right (show n ≤ m + 1 by omega)]
  have htele (f : ℕ → ℝ) (a b : ℕ) (hab : a < b) :
      f a - f b = ∑ m ∈ Finset.Ico a b, (f m - f (m + 1)) := by
    induction b with
    | zero => omega
    | succ b ih =>
      have hset : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
        ext m
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hset, Finset.sum_insert (by simp)]
      rcases (show a ≤ b by omega).eq_or_lt with rfl | hab'
      · simp
      · rw [← ih hab']
        ring
  let M := s (j - 1)
  have hid (m : ℕ) (hm : m < k) : 0 < x m - x (m + 1) :=
    sub_pos.mpr (censoredGrid_strictAnti hq0 hq1 (by omega) (by omega))
  have hprior : M * (x h - x j) ≤ φ h - φ j := by
    rw [htele x h j hhj, htele φ h j hhj, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    have hmj : m ≤ j - 1 := by have := (Finset.mem_Ico.mp hm).2; omega
    have hmono := hs' hmj
    dsimp only at hmono
    rw [min_eq_left (show m ≤ n by omega), min_eq_left (show j - 1 ≤ n by omega)] at hmono
    exact (le_div_iff₀ (hid m (by omega))).mp hmono
  have hnext : φ j - φ k ≤ M * (x j - x k) := by
    rw [htele φ j k hjk, htele x j k hjk, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    have hm' := Finset.mem_Ico.mp hm
    have hmono := hs' (show j - 1 ≤ m by omega)
    dsimp only at hmono
    rw [min_eq_left (show m ≤ n by omega), min_eq_left (show j - 1 ≤ n by omega)] at hmono
    exact (div_le_iff₀ (hid m hm'.2)).mp hmono
  exact ((div_le_iff₀ (sub_pos.mpr (censoredGrid_strictAnti hq0 hq1 hjk hk))).mpr hnext).trans
    ((le_div_iff₀ (sub_pos.mpr (censoredGrid_strictAnti hq0 hq1 hhj (by omega)))).mpr hprior)

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``censoredPotential_secant_mono
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "censoredPotential_secant_mono depends on disallowed axioms: {extra}"
