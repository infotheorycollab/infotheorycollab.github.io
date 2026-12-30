import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedProfileStages

/-! Correctness of the two primitive-recursive profile stages. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.MacMaxErrorSwitching.FiniteErrorTables (encodeWeights)
open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
  (addRationalCode decodeBudgetRational decode_addRationalCode decode_negateRationalCode)

private lemma codedProfileSubsetMin_error (f : ℕ → ℕ) (g : SubsetId → ℝ) {e : ℝ}
    (h : ∀ S, |(decodeBudgetRational (f (profileSubsetCode S)) : ℝ) - g S| ≤ e) :
    |(decodeBudgetRational (codedProfileSubsetMin f) : ℝ) -
      Finset.univ.inf' Finset.univ_nonempty g| ≤ e := by
  unfold codedProfileSubsetMin
  refine codedProfileMin_error _ _ _ ?_ ?_
  · intro c hc
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨.s1, Finset.mem_univ _, h .s1⟩
    · exact ⟨.s2, Finset.mem_univ _, h .s2⟩
    · exact ⟨.s12, Finset.mem_univ _, h .s12⟩
  · intro S _
    refine ⟨f (profileSubsetCode S), List.mem_map.mpr ⟨profileSubsetCode S, ?_, rfl⟩, h S⟩
    cases S <;> simp [profileSubsetCode]

private lemma codedProfilePairsMax_error {m k₁ k₂ k : ℕ}
    [Nonempty (Fin k₁)] [Nonempty (Fin k₂)]
    (f : ℕ × ℕ → ℕ)
    (g : (Fin m → SimplexCounts (Fin k₁) k) × (Fin m → SimplexCounts (Fin k₂) k) → ℝ) {e : ℝ}
    (h : ∀ pq, |(decodeBudgetRational (f ((encodeCodedPhaseProfile pq.1).val,
      (encodeCodedPhaseProfile pq.2).val)) : ℝ) - g pq| ≤ e) :
    |(decodeBudgetRational (codedProfileMax ((codedProfilePairs m k₁ k₂ k).map f)) : ℝ) -
      Finset.univ.sup' Finset.univ_nonempty g| ≤ e := by
  refine codedProfileMax_error _ _ _ ?_ ?_
  · intro c hc
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := List.mem_map.mp hc
    obtain ⟨p', hp', hmem⟩ := List.mem_flatMap.mp hpq
    obtain ⟨q', hq', heq⟩ := List.mem_map.mp hmem
    have heq' : p' = p ∧ q' = q := Prod.mk.inj heq
    obtain ⟨P, hP⟩ := codedPhaseProfiles_surj hp'
    obtain ⟨Q, hQ⟩ := codedPhaseProfiles_surj hq'
    exact ⟨(P, Q), Finset.mem_univ _, by simpa [hP, hQ, heq'.1, heq'.2] using h (P, Q)⟩
  · intro pq _
    refine ⟨f ((encodeCodedPhaseProfile pq.1).val, (encodeCodedPhaseProfile pq.2).val),
      List.mem_map.mpr ⟨_, ?_, rfl⟩, h pq⟩
    exact List.mem_flatMap.mpr ⟨_, codedPhaseProfiles_mem_encode pq.1,
      List.mem_map.mpr ⟨_, codedPhaseProfiles_mem_encode pq.2, rfl⟩⟩

private lemma codedProfileWeight_error {w₁ w₂ c : ℕ} {g e : ℝ} (S : SubsetId)
    (h₁ : 0 < decodeBudgetRational w₁) (h₂ : 0 < decodeBudgetRational w₂)
    (h : |(decodeBudgetRational c : ℝ) - g| ≤ e) :
    |(decodeBudgetRational (codedProfileDivide c (codedProfileSubsetWeight w₁ w₂ (profileSubsetCode S))) : ℝ) -
      (1 / weightSum S (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ)) * g| ≤
      e / min (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ) := by
  let u := (decodeBudgetRational w₁ : ℝ)
  let v := (decodeBudgetRational w₂ : ℝ)
  have hu : 0 < u := by dsimp [u]; exact_mod_cast h₁
  have hv : 0 < v := by dsimp [v]; exact_mod_cast h₂
  have hmin : 0 < min u v := lt_min hu hv
  have hw : min u v ≤ weightSum S u v := by
    cases S
    · exact min_le_left _ _
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (by change u ≤ u + v; linarith)
  have hw' := hmin.trans_le hw
  rw [decode_codedProfileDivide, decode_codedProfileSubsetWeight, Rat.cast_div,
    rationalProfileWeight_cast, one_div_mul_eq_div, ← sub_div, abs_div, abs_of_pos hw']
  exact (div_le_div_of_nonneg_right h hw'.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans h) hmin hw)

theorem codedProfileLowerMaximum_error {k₁ k₂ kY n a b t w₁ w₂ : ℕ}
    [Nonempty (Fin k₁)] [Nonempty (Fin k₂)] [Nonempty (Fin kY)]
    (W : MACChannel (Fin k₁) (Fin k₂) (Fin kY)) (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hw : ∀ x₁ x₂ y, W.trans (x₁, x₂) y = (v x₁ x₂ y : ℝ) / ∑ z, (v x₁ x₂ z : ℝ))
    (h₁ : 0 < decodeBudgetRational w₁) (h₂ : 0 < decodeBudgetRational w₂)
    (hb : 0 < b) (ht : 0 < t) (hn : 0 < n) :
    |(decodeBudgetRational (codedProfileLowerMaximum n (encodeWeights v) (k₁, k₂, kY) w₁ w₂ a b t) : ℝ) -
      profileLowerGrid W (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ) a b t hb ht| ≤
      (4 * (1 / (n : ℝ))) / min (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ) := by
  let m := profileLowerCells b t
  let d := profileLowerRadius a b t
  let hm := profileLowerCells_pos hb ht
  have hd : d ≤ m := by
    dsimp [d, m, profileLowerCells, profileLowerRadius]
    calc
      _ ≤ t * b := min_le_right _ _
      _ ≤ _ := by rw [mul_assoc]; omega
  unfold codedProfileLowerMaximum profileLowerGrid
  refine codedProfilePairsMax_error _ _ ?_
  intro pq
  unfold profileLowerGridScore
  refine codedProfileSubsetMin_error _ _ ?_
  intro S
  unfold codedProfileLowerSubset
  refine codedProfileMin_error (profileGridDelays_nonempty d) _ _ ?_ ?_
  · intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    refine ⟨(r : ℤ) - (d : ℤ), codedLowerProfileDelays_mem_iff.mp hr, ?_⟩
    exact codedProfileWeight_error S h₁ h₂ (codedProfileLowerDelay_error W v hv hw hm ht hn hd pq.1 pq.2 S r)
  · intro s hs
    obtain ⟨r, hr, heq⟩ := codedLowerProfileDelays_surj hs
    refine ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
    rw [← heq]
    exact codedProfileWeight_error S h₁ h₂ (codedProfileLowerDelay_error W v hv hw hm ht hn hd pq.1 pq.2 S r)

private theorem codedProfileUpperBinCorrected_error {k₁ k₂ kY t k n : ℕ} [Nonempty (Fin kY)]
    (W : MACChannel (Fin k₁) (Fin k₂) (Fin kY)) (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hw : ∀ x₁ x₂ y, W.trans (x₁, x₂) y = (v x₁ x₂ y : ℝ) / ∑ z, (v x₁ x₂ z : ℝ))
    (ht : 0 < t) (hk : 0 < k) (hn : 0 < n)
    (p : Fin (t * t) → SimplexCounts (Fin k₁) k) (q : Fin (t * t) → SimplexCounts (Fin k₂) k)
    (S : SubsetId) (z : ℕ) :
    |(decodeBudgetRational (addRationalCode
      (codedProfileUpperBin n (encodeWeights v) (k₁, k₂, kY) t k
          (encodeCodedPhaseProfile p).val (encodeCodedPhaseProfile q).val (profileSubsetCode S) z,
        codedProfileUpperCorrection n t kY)) : ℝ) -
      (profileGridBin ht W S (fun i => (p i).toProbDist hk) (fun i => (q i).toProbDist hk)
        ((z : ℤ) - (t : ℤ)) + 4 * log2 (Fintype.card (Fin kY) : ℝ) / (t : ℝ))| ≤
      8 * (1 / (n : ℝ)) := by
  let A := (decodeBudgetRational (codedProfileUpperBin n (encodeWeights v) (k₁, k₂, kY) t k
      (encodeCodedPhaseProfile p).val (encodeCodedPhaseProfile q).val (profileSubsetCode S) z) : ℝ)
  let B := profileGridBin ht W S (fun i => (p i).toProbDist hk) (fun i => (q i).toProbDist hk)
    ((z : ℤ) - (t : ℤ))
  let L := log2 (kY : ℝ)
  let l := Dmbc.approxLog n (kY : ℚ)
  have hY : 0 < kY := by simpa using Fintype.card_pos (α := Fin kY)
  have hlog : |(l : ℝ) - L| ≤ 1 / (n : ℝ) :=
    Dmbc.approxLog_error (by exact_mod_cast hY) hn
  have hpoint : |A - B| ≤ 4 * (1 / (n : ℝ)) := codedProfileUpperBin_error W v hv hw ht hk hn p q S z
  have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hcoeff : 4 / (t : ℝ) ≤ 4 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < t)).mpr
    linarith
  rw [decode_addRationalCode, codedProfileUpperCorrection, decode_codedProfileScale 4 t _ ht,
    decode_codedProfileAlphabetLog hn hY]
  simp only [Fintype.card_fin, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
  change |A + (4 / (t : ℝ)) * (l : ℝ) - (B + 4 * L / (t : ℝ))| ≤ _
  rw [show A + (4 / (t : ℝ)) * (l : ℝ) - (B + 4 * L / (t : ℝ)) =
    (A - B) + (4 / (t : ℝ)) * ((l : ℝ) - L) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 / (t : ℝ))]
  have hcorr : 4 / (t : ℝ) * |(l : ℝ) - L| ≤ 4 * (1 / (n : ℝ)) :=
    mul_le_mul hcoeff hlog (abs_nonneg _) (by norm_num)
  linarith

set_option maxHeartbeats 2000000 in
theorem codedProfileUpperMaximum_error {k₁ k₂ kY n a b t w₁ w₂ : ℕ}
    [Nonempty (Fin k₁)] [Nonempty (Fin k₂)] [Nonempty (Fin kY)]
    (W : MACChannel (Fin k₁) (Fin k₂) (Fin kY)) (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hw : ∀ x₁ x₂ y, W.trans (x₁, x₂) y = (v x₁ x₂ y : ℝ) / ∑ z, (v x₁ x₂ z : ℝ))
    (h₁ : 0 < decodeBudgetRational w₁) (h₂ : 0 < decodeBudgetRational w₂)
    (hb : 0 < b) (ht : 0 < t) (hn : 0 < n) (hne : (profileUpperBins a b t).Nonempty) :
    |(decodeBudgetRational (codedProfileUpperMaximum n (encodeWeights v) (k₁, k₂, kY) w₁ w₂ a b t) : ℝ) -
      profileUpperGridAt W (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ) ht hne hn| ≤
      (8 * (1 / (n : ℝ))) / min (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ) := by
  let k := profileUpperMeshDenom k₁ k₂ kY n
  have hk : 0 < k := profileUpperMeshDenom_pos (c₁ := k₁) (c₂ := k₂) (cY := kY)
    (by simpa using Fintype.card_pos (α := Fin k₁)) hn
  let P := (Fin (t * t) → SimplexCounts (Fin k₁) k) × (Fin (t * t) → SimplexCounts (Fin k₂) k)
  let e : ℝ := (8 * (1 / (n : ℝ))) / min (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ)
  let f : ℕ × ℕ → ℕ := fun pq => codedProfileSubsetMin
    (codedProfileUpperSubset n (encodeWeights v) (k₁, k₂, kY) t k pq.1 pq.2 w₁ w₂ a b)
  let g : P → ℝ := fun pq => profileUpperGridScore W (decodeBudgetRational w₁ : ℝ)
    (decodeBudgetRational w₂ : ℝ) ht hne (fun i => (pq.1 i).toProbDist hk) (fun i => (pq.2 i).toProbDist hk)
  let G (r : ℕ) : ℝ :=
    if hr : 0 < r then
      Finset.univ.sup' Finset.univ_nonempty
        (fun pq : (Fin (t * t) → SimplexCounts (Fin k₁) r) × (Fin (t * t) → SimplexCounts (Fin k₂) r) =>
          profileUpperGridScore W (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ) ht hne
            (fun i => (pq.1 i).toProbDist hr) (fun i => (pq.2 i).toProbDist hr))
    else 0
  have hg : profileUpperGridAt W (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ) ht hne hn =
      G (profileUpperMeshDenom (Fintype.card (Fin k₁)) (Fintype.card (Fin k₂)) (Fintype.card (Fin kY)) n) := by
    unfold profileUpperGridAt
    dsimp only [G]
    rw [dite_eq_left (profileUpperMeshDenom_pos (c₂ := Fintype.card (Fin k₂))
      (cY := Fintype.card (Fin kY)) (Fintype.card_pos (α := Fin k₁)) hn)]
  have hg' : G k = Finset.univ.sup' Finset.univ_nonempty g := by
    dsimp only [G, g]
    rw [dite_eq_left hk]
  have hmesh_eq :
      profileUpperMeshDenom (Fintype.card (Fin k₁)) (Fintype.card (Fin k₂)) (Fintype.card (Fin kY)) n = k := by
    simp [k]
  rw [hg, hmesh_eq, hg']
  change |(decodeBudgetRational (codedProfileMax ((codedProfilePairs (t * t) k₁ k₂ k).map f)) : ℝ) -
    Finset.univ.sup' Finset.univ_nonempty g| ≤ e
  refine codedProfilePairsMax_error f g ?_
  intro pq
  dsimp only [f, g]
  unfold profileUpperGridScore
  refine codedProfileSubsetMin_error _ _ ?_
  intro S
  let F : ℤ → ℝ := fun j =>
    (1 / weightSum S (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ)) *
      (profileGridBin ht W S (fun i => (pq.1 i).toProbDist hk) (fun i => (pq.2 i).toProbDist hk) j +
        4 * log2 (Fintype.card (Fin kY) : ℝ) / (t : ℝ))
  let C : ℕ → ℕ := fun z => codedProfileDivide
    (addRationalCode (codedProfileUpperBin n (encodeWeights v) (k₁, k₂, kY) t k
      (encodeCodedPhaseProfile pq.1).val (encodeCodedPhaseProfile pq.2).val (profileSubsetCode S) z,
      codedProfileUpperCorrection n t kY)) (codedProfileSubsetWeight w₁ w₂ (profileSubsetCode S))
  change |(decodeBudgetRational (codedProfileMin ((codedProfileBins a b t).map C)) : ℝ) -
    (profileUpperBins a b t).inf' hne F| ≤ e
  have hentry (z : ℕ) : |(decodeBudgetRational (C z) : ℝ) - F ((z : ℤ) - (t : ℤ))| ≤ e :=
    codedProfileWeight_error S h₁ h₂
      (codedProfileUpperBinCorrected_error W v hv hw ht hk hn pq.1 pq.2 S z)
  refine codedProfileMin_error hne F _ ?_ ?_
  · intro c hc
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
    exact ⟨(z : ℤ) - (t : ℤ), (codedProfileBins_mem_iff hb ht).mp hz, hentry z⟩
  · intro j hj
    obtain ⟨z, hz, heq⟩ := codedProfileBins_surj hb ht hj
    exact ⟨C z, List.mem_map.mpr ⟨z, hz, rfl⟩, by simpa only [heq] using hentry z⟩

theorem codedProfileStageLower_bounds {k₁ k₂ kY a b t w₁ w₂ : ℕ}
    [Nonempty (Fin k₁)] [Nonempty (Fin k₂)] [Nonempty (Fin kY)]
    (W : MACChannel (Fin k₁) (Fin k₂) (Fin kY)) (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hw : ∀ x₁ x₂ y, W.trans (x₁, x₂) y = (v x₁ x₂ y : ℝ) / ∑ z, (v x₁ x₂ z : ℝ))
    (h₁ : 0 < decodeBudgetRational w₁) (h₂ : 0 < decodeBudgetRational w₂)
    (hb : 0 < b) (ht : 0 < t) :
    let L := profileLowerGrid W (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ) a b t hb ht
    let l := (decodeBudgetRational (codedProfileStageLower (encodeWeights v) (k₁, k₂, kY) w₁ w₂ a b t) : ℝ)
    L - 1 / (t : ℝ) ≤ l ∧ l ≤ L := by
  let n := codedProfilePrecision w₁ w₂ t
  have hn : 0 < n := codedProfilePrecision_pos w₁ w₂ ht
  have hmin : 0 < min (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ) :=
    lt_min (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  have hraw := codedProfileLowerMaximum_error W v hv hw h₁ h₂ hb ht hn (a := a)
  have hbudget := (codedProfilePrecision_budget ht h₁ h₂).1
  have hle : (4 * (1 / (n : ℝ))) / min (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ) ≤
      (8 * (1 / (n : ℝ))) / min (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hmin.le
  have he := abs_le.mp (hraw.trans (hle.trans hbudget))
  have hcast := decode_encodeEntropyFraction (1, 4 * t) (by positivity : 0 < 4 * t)
  have hwidth : 2 * (1 / (4 * (t : ℝ))) ≤ 1 / (t : ℝ) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity : 0 < 4 * (t : ℝ)) (by positivity : (0 : ℝ) < t)]
    linarith
  dsimp only [n] at he
  dsimp only
  rw [codedProfileStageLower, decode_addRationalCode, decode_negateRationalCode, hcast]
  push_cast
  constructor <;> linarith [he.1, he.2]

theorem codedProfileStageUpper_bounds {k₁ k₂ kY a b t w₁ w₂ : ℕ}
    [Nonempty (Fin k₁)] [Nonempty (Fin k₂)] [Nonempty (Fin kY)]
    (W : MACChannel (Fin k₁) (Fin k₂) (Fin kY)) (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hw : ∀ x₁ x₂ y, W.trans (x₁, x₂) y = (v x₁ x₂ y : ℝ) / ∑ z, (v x₁ x₂ z : ℝ))
    (h₁ : 0 < decodeBudgetRational w₁) (h₂ : 0 < decodeBudgetRational w₂)
    (hb : 0 < b) (ht : 0 < t) (hne : (profileUpperBins a b t).Nonempty) :
    let U := profileUpperApprox W ((a : ℝ) / b) (decodeBudgetRational w₁ : ℝ) (decodeBudgetRational w₂ : ℝ) t ht
    let u := (decodeBudgetRational (codedProfileStageUpper (encodeWeights v) (k₁, k₂, kY) w₁ w₂ a b t) : ℝ)
    U ≤ u ∧ u ≤ U + 1 / (t : ℝ) := by
  let n := codedProfilePrecision w₁ w₂ t
  have hn : 0 < n := codedProfilePrecision_pos w₁ w₂ ht
  have hw₁ : (0 : ℝ) < decodeBudgetRational w₁ := by exact_mod_cast h₁
  have hw₂ : (0 : ℝ) < decodeBudgetRational w₂ := by exact_mod_cast h₂
  have hraw := codedProfileUpperMaximum_error W v hv hw h₁ h₂ hb ht hn hne
  have hbudget := codedProfilePrecision_budget ht h₁ h₂
  have he := abs_le.mp (hraw.trans hbudget.1)
  have hmesh := profileUpperGridAt_sandwich W hw₁ hw₂ ht hne hn
  have hcast := decode_encodeEntropyFraction (3, 4 * t) (by positivity : 0 < 4 * t)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hsum₁ : 1 / (2 * (t : ℝ)) + 1 / (4 * (t : ℝ)) = 3 / (4 * (t : ℝ)) := by
    field_simp
    ring
  have hsum₂ : 3 / (4 * (t : ℝ)) + 1 / (4 * (t : ℝ)) = 1 / (t : ℝ) := by
    field_simp
    ring
  dsimp only [n] at he
  dsimp only
  rw [codedProfileStageUpper, decode_addRationalCode, hcast]
  push_cast
  constructor <;> linarith [he.1, he.2, hmesh.1, hmesh.2, hbudget.2]

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileLowerMaximum_error,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileUpperMaximum_error,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileStageLower_bounds,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileStageUpper_bounds] do
    for ax in ← Lean.collectAxioms name do
      if ax ∉ allowed then
        throwError "Non-standard axiom {ax} in {name}"
