import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileComputability2
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileGridBins
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileUpperMeshSize

/-! Finite rational-mesh approximation of the upper optimization in Theorem 2(2). -/

open MeasureTheory

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- The bins entirely inside the clipped delay band, computed by rational comparisons. -/
def profileUpperBins (a b t : ℕ) : Finset ℤ :=
  let α₀ : ℚ := min ((a : ℚ) / b) (1 / 2)
  (Finset.Icc (-(t : ℤ)) (t : ℤ)).filter fun j : ℤ =>
    -α₀ ≤ (j : ℚ) / t ∧ ((j + 1 : ℤ) : ℚ) / t ≤ α₀

theorem profileUpperBins_eq (a b t : ℕ) :
    profileUpperBins a b t =
      (Finset.Icc (-(t : ℤ)) (t : ℤ)).filter fun j : ℤ =>
        -min ((a : ℝ) / b) (1 / 2) ≤ (j : ℝ) / t ∧
          ((j + 1 : ℤ) : ℝ) / t ≤ min ((a : ℝ) / b) (1 / 2) := by
  ext j
  simp only [profileUpperBins, Finset.mem_filter]
  constructor
  · rintro ⟨hj, h₁, h₂⟩
    refine ⟨hj, ?_, ?_⟩
    · simpa only [Rat.cast_min, Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_natCast,
        Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr h₁
    · simpa only [Rat.cast_min, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
        Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr h₂
  · rintro ⟨hj, h₁, h₂⟩
    refine ⟨hj, ?_, ?_⟩
    · apply (Rat.cast_le (K := ℝ)).mp
      simpa only [Rat.cast_min, Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_natCast,
        Rat.cast_ofNat, Rat.cast_one] using h₁
    · apply (Rat.cast_le (K := ℝ)).mp
      simpa only [Rat.cast_min, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
        Rat.cast_ofNat, Rat.cast_one] using h₂

theorem profileUpperBins_nonempty {a b t : ℕ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (ht_ge : 2 / min ((a : ℝ) / b) (1 / 2) ≤ (t : ℝ)) :
    (profileUpperBins a b t).Nonempty := by
  rw [profileUpperBins_eq]
  have hα : 0 < min ((a : ℝ) / b) (1 / 2) := lt_min (by positivity) (by norm_num)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩⟩
  · rw [Int.cast_zero, zero_div]
    exact neg_nonpos.mpr hα.le
  · simp only [zero_add, Int.cast_one]
    rw [div_le_iff₀ ht']
    linarith [(div_le_iff₀ hα).mp ht_ge]

/-- Objective for one pair of profiles, written as a minimum of finite weighted sums. -/
noncomputable def profileUpperGridScore (W : MACChannel X₁ X₂ Y) (w₁ w₂ : ℝ)
    {a b t : ℕ} (ht : 0 < t) (hne : (profileUpperBins a b t).Nonempty)
    (p : Fin (t * t) → ProbDist X₁) (q : Fin (t * t) → ProbDist X₂) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun S : SubsetId =>
    (profileUpperBins a b t).inf' hne fun j =>
      (1 / weightSum S w₁ w₂) *
        (profileGridBin ht W S p q j + 4 * log2 (Fintype.card Y : ℝ) / (t : ℝ))

theorem profileUpperApprox_eq_sSup_gridScore (W : MACChannel X₁ X₂ Y) (w₁ w₂ : ℝ)
    {a b t : ℕ} (ht : 0 < t) (hne : (profileUpperBins a b t).Nonempty) :
    profileUpperApprox W ((a : ℝ) / b) w₁ w₂ t ht =
      sSup { v : ℝ | ∃ (p : Fin (t * t) → ProbDist X₁) (q : Fin (t * t) → ProbDist X₂),
        v = profileUpperGridScore W w₁ w₂ ht hne p q } := by
  have he := profileUpperBins_eq a b t
  have hne' : ((Finset.Icc (-(t : ℤ)) (t : ℤ)).filter (fun j : ℤ =>
      -min ((a : ℝ) / b) (1 / 2) ≤ (j : ℝ) / t ∧
        ((j + 1 : ℤ) : ℝ) / t ≤ min ((a : ℝ) / b) (1 / 2))).Nonempty := by
    rwa [← he]
  unfold profileUpperApprox
  rw [dite_eq_left hne']
  apply congrArg sSup
  ext v
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun p => exists_congr fun q => Iff.of_eq (congrArg (v = ·) ?_)
  unfold profileUpperGridScore
  simp_rw [profileGridBin_eq]
  exact Finset.inf'_congr Finset.univ_nonempty rfl fun _ _ => Finset.inf'_congr hne' he.symm fun _ _ => rfl

private lemma upperScore_bddAbove (W : MACChannel X₁ X₂ Y) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁)
    {a b t : ℕ} (ht : 0 < t) (hne : (profileUpperBins a b t).Nonempty) :
    BddAbove { v : ℝ | ∃ (p : Fin (t * t) → ProbDist X₁) (q : Fin (t * t) → ProbDist X₂),
      v = profileUpperGridScore W w₁ w₂ ht hne p q } := by
  let L := log2 (Fintype.card Y : ℝ)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  refine ⟨(1 / w₁) * (L + 4 * L / t), ?_⟩
  rintro v ⟨p, q, rfl⟩
  obtain ⟨j, hj⟩ := hne
  unfold profileUpperGridScore
  refine (Finset.inf'_le _ (Finset.mem_univ SubsetId.s1)).trans ((Finset.inf'_le _ hj).trans ?_)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity : 0 ≤ 1 / w₁)
  rw [profileGridBin_eq]
  let P := stepPhaseProfile (Nat.mul_pos ht ht) p
  let Q := stepPhaseProfile (Nat.mul_pos ht ht) q
  let l := (j : ℝ) / t
  let u := ((j + 1 : ℤ) : ℝ) / t
  have hlu : l ≤ u := div_le_div_of_nonneg_right (by push_cast; linarith) ht'.le
  have hb : u - l = 1 / (t : ℝ) := by dsimp [l, u]; push_cast; ring
  have hbound : binAvg W SubsetId.s1 P Q l u ≤ (1 / (t : ℝ)) * L := by
    unfold binAvg
    calc
      _ ≤ ∫ _δ in l..u, L := intervalIntegral.integral_mono_on hlu
        ((continuous_profileIntegral W .s1 P Q).intervalIntegrable _ _) intervalIntegrable_const
        fun δ _ => by
          unfold profileIntegral
          calc
            _ ≤ ∫ _x in (0 : ℝ)..1, L := intervalIntegral.integral_mono_on (by norm_num)
              (profileRateIntegrable W .s1 P Q δ) intervalIntegrable_const (fun _ _ => macF_S_le_log2_card W .s1 _ _)
            _ = _ := by simp
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, hb]
  calc
    _ ≤ (t : ℝ) * (1 / (t : ℝ) * L) := mul_le_mul_of_nonneg_left hbound ht'.le
    _ = _ := by field_simp

variable [DecidableEq X₁] [DecidableEq X₂]

/-- Finite upper mesh maximum with bin count `t` and simplex precision `n`. -/
noncomputable def profileUpperGridAt (W : MACChannel X₁ X₂ Y) (w₁ w₂ : ℝ)
    {a b t n : ℕ} (ht : 0 < t) (hne : (profileUpperBins a b t).Nonempty) (hn : 0 < n) : ℝ :=
  let k := profileUpperMeshDenom (Fintype.card X₁) (Fintype.card X₂) (Fintype.card Y) n
  let hk : 0 < k := profileUpperMeshDenom_pos Fintype.card_pos hn
  Finset.univ.sup' Finset.univ_nonempty
    (fun pq : (Fin (t * t) → SimplexCounts X₁ k) × (Fin (t * t) → SimplexCounts X₂ k) =>
      profileUpperGridScore W w₁ w₂ ht hne (fun j => (pq.1 j).toProbDist hk) (fun j => (pq.2 j).toProbDist hk))

/-- The explicit mesh loss is at most `1/(2*n)` divided by the smaller weight. -/
theorem profileUpperGridAt_sandwich (W : MACChannel X₁ X₂ Y) {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {a b t n : ℕ} (ht : 0 < t)
    (hne : (profileUpperBins a b t).Nonempty) (hn : 0 < n) :
    profileUpperGridAt W w₁ w₂ ht hne hn ≤ profileUpperApprox W ((a : ℝ) / b) w₁ w₂ t ht ∧
    profileUpperApprox W ((a : ℝ) / b) w₁ w₂ t ht ≤
      profileUpperGridAt W w₁ w₂ ht hne hn + (1 / (2 * (n : ℝ))) / min w₁ w₂ := by
  rw [profileUpperApprox_eq_sSup_gridScore W w₁ w₂ ht hne]
  constructor
  · unfold profileUpperGridAt
    exact Finset.sup'_le _ _ fun _ _ => le_csSup (upperScore_bddAbove W (by linarith) ht hne) ⟨_, _, rfl⟩
  · refine csSup_le ⟨_, (fun _ => ProbDist.uniform), (fun _ => ProbDist.uniform), rfl⟩ ?_
    rintro _ ⟨p, q, rfl⟩
    let k := profileUpperMeshDenom (Fintype.card X₁) (Fintype.card X₂) (Fintype.card Y) n
    have hk : 0 < k := profileUpperMeshDenom_pos Fintype.card_pos hn
    let x₁ := Classical.arbitrary X₁
    let x₂ := Classical.arbitrary X₂
    let pᵣ := fun j => simplexRound x₁ (p j) k
    let qᵣ := fun j => simplexRound x₂ (q j) k
    let P := fun j => (pᵣ j).toProbDist hk
    let Q := fun j => (qᵣ j).toProbDist hk
    obtain ⟨r, hp, hq, hr, hmod⟩ := profileUpperMesh_resolution X₁ X₂ Y hn
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    have htvp := fun x => (stepPhaseProfile_rounding_tvDistance (Nat.mul_pos ht ht) hk x₁ p x).trans hp
    have htvq := fun x => (stepPhaseProfile_rounding_tvDistance (Nat.mul_pos ht ht) hk x₂ q x).trans hq
    have hbin (S : SubsetId) (j : ℤ) :
        profileGridBin ht W S p q j - profileGridBin ht W S P Q j ≤ 1 / (2 * (n : ℝ)) := by
      simp only [profileGridBin_eq, ← mul_sub]
      have hab : (j : ℝ) / t ≤ ((j + 1 : ℤ) : ℝ) / t :=
        div_le_div_of_nonneg_right (by push_cast; linarith) ht'.le
      have hwidth : ((j + 1 : ℤ) : ℝ) / t - (j : ℝ) / t = 1 / (t : ℝ) := by push_cast; ring
      have he := binAvg_abs_sub_le_of_tvDistance W S _ _ _ _ htvp htvq hr hab
      rw [hwidth] at he
      calc
        _ ≤ (t : ℝ) * |binAvg W S (stepPhaseProfile (Nat.mul_pos ht ht) p)
            (stepPhaseProfile (Nat.mul_pos ht ht) q) ((j : ℝ) / t) (((j + 1 : ℤ) : ℝ) / t) -
          binAvg W S (stepPhaseProfile (Nat.mul_pos ht ht) P)
            (stepPhaseProfile (Nat.mul_pos ht ht) Q) ((j : ℝ) / t) (((j + 1 : ℤ) : ℝ) / t)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) ht'.le
        _ ≤ (t : ℝ) * (1 / (t : ℝ) * profileGridModulus X₁ X₂ Y r) :=
          mul_le_mul_of_nonneg_left he ht'.le
        _ = profileGridModulus X₁ X₂ Y r := by field_simp
        _ ≤ _ := hmod
    have hGrid : profileUpperGridScore W w₁ w₂ ht hne P Q ≤ profileUpperGridAt W w₁ w₂ ht hne hn := by
      unfold profileUpperGridAt
      exact Finset.le_sup'
        (fun pq : (Fin (t * t) → SimplexCounts X₁ k) × (Fin (t * t) → SimplexCounts X₂ k) =>
          profileUpperGridScore W w₁ w₂ ht hne (fun j => (pq.1 j).toProbDist hk) (fun j => (pq.2 j).toProbDist hk))
        (Finset.mem_univ (pᵣ, qᵣ))
    refine le_trans ?_ (add_le_add hGrid le_rfl)
    unfold profileUpperGridScore
    obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
      (fun S : SubsetId => (profileUpperBins a b t).inf' hne fun j =>
        (1 / weightSum S w₁ w₂) *
          (profileGridBin ht W S P Q j + 4 * log2 (Fintype.card Y : ℝ) / (t : ℝ)))
    obtain ⟨j, hj, hjmin⟩ := Finset.exists_mem_eq_inf' hne (fun j =>
      (1 / weightSum S w₁ w₂) *
        (profileGridBin ht W S P Q j + 4 * log2 (Fintype.card Y : ℝ) / (t : ℝ)))
    rw [hS, hjmin]
    refine (Finset.inf'_le _ (Finset.mem_univ S)).trans ((Finset.inf'_le _ hj).trans ?_)
    have hwmin : 0 < min w₁ w₂ := lt_min hw₁ hw₂
    have hw : min w₁ w₂ ≤ weightSum S w₁ w₂ := by
      cases S
      · exact min_le_left _ _
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (by change w₁ ≤ w₁ + w₂; linarith)
    have hw' := hwmin.trans_le hw
    have hδ : (1 / (2 * (n : ℝ))) / weightSum S w₁ w₂ ≤ (1 / (2 * (n : ℝ))) / min w₁ w₂ :=
      div_le_div_of_nonneg_left (by positivity) hwmin hw
    have hd : (profileGridBin ht W S p q j + 4 * log2 (Fintype.card Y : ℝ) / (t : ℝ) -
        (profileGridBin ht W S P Q j + 4 * log2 (Fintype.card Y : ℝ) / (t : ℝ))) /
        weightSum S w₁ w₂ ≤ (1 / (2 * (n : ℝ))) / min w₁ w₂ :=
      (div_le_div_of_nonneg_right (by linarith [hbin S j]) hw'.le).trans hδ
    rw [sub_div] at hd
    simp only [one_div_mul_eq_div]
    linarith

/-- Choose enough precision for the simplex mesh using only rational arithmetic. -/
def profileUpperMeshPrecision (w₁ w₂ : ℚ) (t : ℕ) : ℕ :=
  max 1 ⌈(t : ℚ) / min w₁ w₂⌉₊

lemma profileUpperMeshPrecision_pos (w₁ w₂ : ℚ) (t : ℕ) :
    0 < profileUpperMeshPrecision w₁ w₂ t :=
  (show 0 < (1 : ℕ) by decide).trans_le (le_max_left _ _)

/-- The finite upper mesh for positive rational weights. -/
noncomputable def profileUpperGrid (W : MACChannel X₁ X₂ Y) (w₁ w₂ : ℚ)
    {a b t : ℕ} (ht : 0 < t) (hne : (profileUpperBins a b t).Nonempty) : ℝ :=
  profileUpperGridAt W (w₁ : ℝ) (w₂ : ℝ) ht hne (profileUpperMeshPrecision_pos w₁ w₂ t)

/-- With positive rational weights the finite upper grid has loss at most `1/(2*t)`. -/
theorem theorem2_upper_grid_sandwich (W : MACChannel X₁ X₂ Y) {w₁ w₂ : ℚ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {a b t : ℕ} (ht : 0 < t) (hne : (profileUpperBins a b t).Nonempty) :
    profileUpperGrid W w₁ w₂ ht hne ≤ profileUpperApprox W ((a : ℝ) / b) (w₁ : ℝ) (w₂ : ℝ) t ht ∧
    profileUpperApprox W ((a : ℝ) / b) (w₁ : ℝ) (w₂ : ℝ) t ht ≤
      profileUpperGrid W w₁ w₂ ht hne + 1 / (2 * (t : ℝ)) := by
  have hw₁' : (0 : ℝ) < w₁ := by exact_mod_cast hw₁
  have hw₂' : (0 : ℝ) < w₂ := by exact_mod_cast hw₂
  let w : ℝ := min (w₁ : ℝ) (w₂ : ℝ)
  have hw : 0 < w := lt_min hw₁' hw₂'
  let n := profileUpperMeshPrecision w₁ w₂ t
  have hn : 0 < n := profileUpperMeshPrecision_pos w₁ w₂ t
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hceil : (t : ℚ) / min w₁ w₂ ≤ (n : ℚ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈(t : ℚ) / min w₁ w₂⌉₊)
  have hnw : (t : ℝ) / w ≤ n := by
    have h := (Rat.cast_le (K := ℝ)).mpr hceil
    simpa only [w, Rat.cast_div, Rat.cast_natCast, Rat.cast_min] using h
  have hmesh : (1 / (2 * (n : ℝ))) / w ≤ 1 / (2 * (t : ℝ)) := by
    rw [div_div, one_div_le_one_div (by positivity : 0 < 2 * (n : ℝ) * w)
      (by positivity : 0 < 2 * (t : ℝ))]
    have h := (div_le_iff₀ hw).mp hnw
    linarith
  obtain ⟨hlo, hhi⟩ := profileUpperGridAt_sandwich W hw₁' hw₂' ht hne hn
  exact ⟨hlo, hhi.trans (add_le_add le_rfl hmesh)⟩

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``InfoTheory.PaperProofs.PartiallyAsynchronousMac.profileUpperBins_eq,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.profileUpperBins_nonempty,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.profileUpperApprox_eq_sSup_gridScore,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.profileUpperGridAt_sandwich,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.theorem2_upper_grid_sandwich] do
    for ax in ← Lean.collectAxioms name do
      if ax ∉ allowed then
        throwError "Non-standard axiom {ax} in {name}"
