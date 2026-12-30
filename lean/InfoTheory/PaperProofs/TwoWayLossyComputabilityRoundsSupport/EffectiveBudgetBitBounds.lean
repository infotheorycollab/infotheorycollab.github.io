import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinRatEncoding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBudgets

/-! # Bit lengths of the computed interior distortion data -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

private theorem leastPositiveOrOne_height {entries : List ℚ} {B : ℕ}
    (h : ∀ a ∈ entries, BernsteinRatHeight a B) :
    BernsteinRatHeight (leastPositiveOrOne entries) B := by
  unfold leastPositiveOrOne
  cases hmin : (entries.filter fun a => decide (0 < a)).min? with
  | none => exact BernsteinRatHeight.one.mono (Nat.zero_le _)
  | some a => exact h a (List.mem_filter.mp (List.min?_mem hmin)).1

private theorem rationalTableEntries_height {k l B : ℕ} {f : Fin k → Fin l → ℚ}
    (h : ∀ x y, BernsteinRatHeight (f x y) B) :
    ∀ a ∈ rationalTableEntries f, BernsteinRatHeight a B := by
  intro a ha
  obtain ⟨row, hr, hv⟩ := List.mem_flatten.mp ha
  obtain ⟨x, rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hv
  exact h x y

theorem zeroFaceRelaxation_height {K pmin dminPos Dplus γ : ℚ} {J B : ℕ}
    (hK : BernsteinRatHeight K B) (hp : BernsteinRatHeight pmin B) (hd : BernsteinRatHeight dminPos B)
    (hD : BernsteinRatHeight Dplus B) (hγ : BernsteinRatHeight γ B) (hJ : J ≤ 2) :
    BernsteinRatHeight (zeroFaceRelaxation K pmin dminPos Dplus γ J) (12 * B + 41) := by
  have hFactor : BernsteinRatHeight (zeroFaceRepairFactor K) (B + 8) := by
    have h2 : BernsteinRatHeight (2 : ℚ) 1 := BernsteinRatHeight.natCast (n := 2) (by decide)
    have h3 : BernsteinRatHeight (3 : ℚ) 2 := BernsteinRatHeight.natCast (n := 3) (by decide)
    have h6 : BernsteinRatHeight (6 : ℚ) 3 := BernsteinRatHeight.natCast (n := 6) (by decide)
    unfold zeroFaceRepairFactor
    exact (h6.add (h2.mul (h3.add hK))).mono (by omega)
  have h4 : BernsteinRatHeight (4 : ℚ) 2 := BernsteinRatHeight.natCast (n := 4) (by decide)
  have hKJ : BernsteinRatHeight (J : ℚ) 1 := BernsteinRatHeight.natCast hJ
  have hlarge : BernsteinRatHeight
      (pmin * dminPos / ((J : ℚ) * K ^ 2) * (γ / (4 * zeroFaceRepairFactor K)) ^ 4) (12 * B + 41) := by
    refine (((hp.mul hd).div (hKJ.mul (hK.pow 2))).mul ((hγ.div (h4.mul hFactor)).pow 4)).mono ?_
    omega
  unfold zeroFaceRelaxation
  rcases le_total Dplus (pmin * dminPos / ((J : ℚ) * K ^ 2) *
      (γ / (4 * zeroFaceRepairFactor K)) ^ 4) with hle | hle
  · rw [min_eq_left hle]
    exact hD.mono (by omega)
  · rwa [min_eq_right hle]

namespace RationalTwoWayInput

theorem pmin_height (I : RationalTwoWayInput) {B : ℕ} (h : ∀ a, BernsteinRatHeight (I.p a) B) :
    BernsteinRatHeight I.pmin B :=
  leastPositiveOrOne_height (rationalTableEntries_height (fun x y => h (x, y)))

private theorem activeDistortions_height (I : RationalTwoWayInput) {B : ℕ}
    (hd₁ : ∀ x x', BernsteinRatHeight (I.d₁ x x') B)
    (hd₂ : ∀ y y', BernsteinRatHeight (I.d₂ y y') B) :
    ∀ a ∈ I.activeDistortions, BernsteinRatHeight a B := by
  intro a ha
  unfold activeDistortions at ha
  rcases List.mem_append.mp ha with h | h
  · by_cases hz : I.D.1 = 0
    · exact rationalTableEntries_height hd₁ a (by simpa only [if_pos hz] using h)
    · simp [hz] at h
  · by_cases hz : I.D.2 = 0
    · exact rationalTableEntries_height hd₂ a (by simpa only [if_pos hz] using h)
    · simp [hz] at h

theorem dmin_height (I : RationalTwoWayInput) {B : ℕ}
    (hd₁ : ∀ x x', BernsteinRatHeight (I.d₁ x x') B)
    (hd₂ : ∀ y y', BernsteinRatHeight (I.d₂ y y') B) : BernsteinRatHeight I.dmin B :=
  leastPositiveOrOne_height (I.activeDistortions_height hd₁ hd₂)

theorem Dmax_height (I : RationalTwoWayInput) {B : ℕ}
    (hd₁ : ∀ x x', BernsteinRatHeight (I.d₁ x x') B)
    (hd₂ : ∀ y y', BernsteinRatHeight (I.d₂ y y') B) : BernsteinRatHeight I.Dmax B := by
  unfold Dmax
  cases hm : (0 :: rationalTableEntries I.d₁ ++ rationalTableEntries I.d₂).max? with
  | none => exact BernsteinRatHeight.zero.mono (Nat.zero_le _)
  | some a =>
    have ha := List.max?_mem hm
    rcases List.mem_cons.mp ha with rfl | ha
    · exact BernsteinRatHeight.zero.mono (Nat.zero_le _)
    · rcases List.mem_append.mp ha with ha | ha
      · exact rationalTableEntries_height hd₁ _ ha
      · exact rationalTableEntries_height hd₂ _ ha

theorem interiorBudget_height (I : RationalTwoWayInput) {B : ℕ}
    (hK : BernsteinRatHeight ((I.k * I.l : ℕ) : ℚ) B)
    (hp : ∀ a, BernsteinRatHeight (I.p a) B)
    (hd₁ : ∀ x x', BernsteinRatHeight (I.d₁ x x') B)
    (hd₂ : ∀ y y', BernsteinRatHeight (I.d₂ y y') B)
    (hD₁ : BernsteinRatHeight I.D.1 B) (hD₂ : BernsteinRatHeight I.D.2 B)
    (hγ : BernsteinRatHeight I.tolerance B) :
    BernsteinRatHeight I.interiorBudget.1 (12 * B + 41) ∧
      BernsteinRatHeight I.interiorBudget.2 (12 * B + 41) := by
  have hcap : BernsteinRatHeight I.relaxationCap B := by
    unfold relaxationCap
    split_ifs
    · exact I.dmin_height hd₁ hd₂
    · exact hD₂
    · exact hD₁
  have hstep : BernsteinRatHeight I.relaxationStep (12 * B + 41) := by
    unfold relaxationStep
    split_ifs
    · exact BernsteinRatHeight.one.mono (Nat.zero_le _)
    · refine zeroFaceRelaxation_height hK (I.pmin_height hp) (I.dmin_height hd₁ hd₂) hcap hγ ?_
      unfold rationalHardZeroCount
      split_ifs <;> norm_num
  unfold interiorBudget rationalRelaxDistortion
  constructor <;> dsimp only <;> split_ifs
  · exact hstep
  · exact hD₁.mono (by omega)
  · exact hstep
  · exact hD₂.mono (by omega)

end RationalTwoWayInput

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
