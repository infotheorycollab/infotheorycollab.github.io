import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollisionBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Equal-Cell Step Profiles and Affine Shift Interpolation

Shared periodic step-profile machinery used by Theorem 2, Theorem 3(3), and Proposition 1(1, 2, 4):
1. `stepIdx n hn t : Fin n`: maps `t : ℝ` to `⌊t * n⌋ mod n ∈ Fin n`, 1-periodic and measurable.
2. `stepActivityProfile hn a ha : ActivityProfile` with exact mean `(1 / n) ∑ j, a j` and
   exact affine shift-overlap identity at `δ = (s + θ) / n` (`θ ∈ [0, 1]`).
3. `discV_le_cStar`: for `0 < n`, `d < n`, `a, b : Fin n → [0, 1]`,
   `discV n d a b ≤ cStar ((d : ℝ) / (n : ℝ))`.
4. `cStar_ge_tdma`: two-slot TDMA lower bound `1 / 2 - α ≤ cStar α` for `0 < α < 1 / 2`.
5. `stepPhaseProfile hn p : PhaseProfile X` with exact affine shift-integral identity for
   `profileIntegral W S (step p) (step q) ((s + θ) / n)`.
-/

open scoped BigOperators
open MeasureTheory
open InfoTheory

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-! ### Periodic Equal-Cell Index `stepIdx` -/

/-- Equal-cell index `⌊t * n⌋ mod n ∈ Fin n` (1-periodic in `t : ℝ`). -/
noncomputable def stepIdx (n : ℕ) (hn : 0 < n) (t : ℝ) : Fin n :=
  ⟨Int.toNat (Int.floor (t * (n : ℝ)) % (n : ℤ)), by
    have hmod := Int.emod_lt_of_pos (Int.floor (t * (n : ℝ))) (by exact_mod_cast hn : (0 : ℤ) < n)
    have hnn := Int.emod_nonneg (Int.floor (t * (n : ℝ))) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
    omega⟩

lemma stepIdx_periodic (n : ℕ) (hn : 0 < n) (t : ℝ) :
    stepIdx n hn (t + 1) = stepIdx n hn t := by
  apply Fin.ext; dsimp only [stepIdx]
  have hfl : Int.floor ((t + 1) * (n : ℝ)) = Int.floor (t * (n : ℝ)) + (n : ℤ) := by
    rw [add_mul, one_mul]
    have : ((n : ℤ) : ℝ) = (n : ℝ) := Int.cast_natCast n
    rw [← this, Int.floor_add_intCast]
  rw [hfl, Int.add_emod_right]

lemma stepIdx_measurable (n : ℕ) (hn : 0 < n) : Measurable (stepIdx n hn) := by
  unfold stepIdx
  have h1 : Measurable (fun t : ℝ => Int.floor (t * (n : ℝ))) :=
    (Int.floor_mono.measurable).comp (measurable_id.mul_const (n : ℝ))
  have h2 : Measurable (fun z : ℤ => (⟨Int.toNat (z % (n : ℤ)), by
      have hmod := Int.emod_lt_of_pos z (by exact_mod_cast hn : (0 : ℤ) < n)
      have hnn := Int.emod_nonneg z (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
      omega⟩ : Fin n)) := measurable_of_countable _
  exact h2.comp h1

/-- On `[j / n, (j + 1) / n)`, `stepIdx n hn t = j` (for `j : Fin n`). -/
lemma stepIdx_of_Ico {n : ℕ} (hn : 0 < n) {k : ℤ} {t : ℝ}
    (ht1 : (k : ℝ) / (n : ℝ) ≤ t) (ht2 : t < ((k + 1 : ℤ) : ℝ) / (n : ℝ)) :
    stepIdx n hn t = ⟨Int.toNat (k % (n : ℤ)), by
      have hmod := Int.emod_lt_of_pos k (by exact_mod_cast hn : (0 : ℤ) < n)
      have hnn := Int.emod_nonneg k (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
      omega⟩ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlo : (k : ℝ) ≤ t * (n : ℝ) := (div_le_iff₀ hn_pos).mp ht1
  have hhi : t * (n : ℝ) < ((k + 1 : ℤ) : ℝ) := (lt_div_iff₀ hn_pos).mp ht2
  have hfl : Int.floor (t * (n : ℝ)) = k :=
    Int.floor_eq_iff.mpr ⟨hlo, by push_cast at hhi; exact hhi⟩
  apply Fin.ext; dsimp only [stepIdx]; rw [hfl]

/-- Helper: splitting `∫ t in 0..1, f t` into `n` equal cells `∑ j : Fin n, ∫ t in (j/n)..((j+1)/n), f t`. -/
lemma intervalIntegral_split_cells {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ)
    (hint : ∀ j : Fin n, IntervalIntegrable f volume ((j.val : ℝ) / (n : ℝ)) (((j.val + 1 : ℕ) : ℝ) / (n : ℝ))) :
    ∫ t in (0 : ℝ)..1, f t =
      ∑ j : Fin n, ∫ t in ((j.val : ℝ) / (n : ℝ))..(((j.val + 1 : ℕ) : ℝ) / (n : ℝ)), f t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrec : ∀ k : ℕ, (hk : k ≤ n) →
      ∫ t in (0 : ℝ)..((k : ℝ) / (n : ℝ)), f t =
        ∑ j : Fin k, ∫ t in ((j.val : ℝ) / (n : ℝ))..(((j.val + 1 : ℕ) : ℝ) / (n : ℝ)), f t := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (by omega)]
      have hInt_left : IntervalIntegrable f volume 0 ((k : ℝ) / (n : ℝ)) := by
        -- Prove by induction on `k`
        clear ih
        induction k with
        | zero => simp
        | succ m ihm =>
          exact (ihm (by omega)).trans (hint ⟨m, by omega⟩)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hInt_left (hint ⟨k, by omega⟩)
      simpa using hadd.symm
  have h := hrec n le_rfl
  rw [div_self hn_pos.ne'] at h
  exact h

/-- Master cell-overlap integral identity for any function `F : Fin n → Fin n → ℝ`:
    at `δ = (s + θ) / n` with `s : ℤ` and `θ ∈ [0, 1]`,
    `∫ t in 0..1, F (stepIdx n hn t) (stepIdx n hn (t + (s + θ) / n)) =`
    `(1 - θ) * ((1 / n) ∑ j, F j ((j + s) mod n)) + θ * ((1 / n) ∑ j, F j ((j + s + 1) mod n))`. -/
theorem stepIdx_integral_affine {n : ℕ} (hn : 0 < n) (F : Fin n → Fin n → ℝ)
    (s : ℤ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∫ t in (0 : ℝ)..1, F (stepIdx n hn t) (stepIdx n hn (t + ((s : ℝ) + θ) / (n : ℝ))) =
      (1 - θ) * ((1 / (n : ℝ)) * ∑ j : Fin n, F j ⟨Int.toNat (((j.val : ℤ) + s) % (n : ℤ)), by
        have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + s) (by exact_mod_cast hn : (0 : ℤ) < n)
        have hnn := Int.emod_nonneg ((j.val : ℤ) + s) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
        omega⟩) +
      θ * ((1 / (n : ℝ)) * ∑ j : Fin n, F j ⟨Int.toNat (((j.val : ℤ) + s + 1) % (n : ℤ)), by
        have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + s + 1) (by exact_mod_cast hn : (0 : ℤ) < n)
        have hnn := Int.emod_nonneg ((j.val : ℤ) + s + 1) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
        omega⟩) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let g : ℝ → ℝ := fun t => F (stepIdx n hn t) (stepIdx n hn (t + ((s : ℝ) + θ) / (n : ℝ)))
  -- For each cell `j : Fin n`, split `[j/n, (j+1)/n]` at `mid = (j + 1 - θ) / n`:
  have hcell : ∀ j : Fin n,
      IntervalIntegrable g volume ((j.val : ℝ) / (n : ℝ)) (((j.val + 1 : ℕ) : ℝ) / (n : ℝ)) ∧
      ∫ t in ((j.val : ℝ) / (n : ℝ))..(((j.val + 1 : ℕ) : ℝ) / (n : ℝ)), g t =
        ((1 - θ) / (n : ℝ)) * F j ⟨Int.toNat (((j.val : ℤ) + s) % (n : ℤ)), by
          have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + s) (by exact_mod_cast hn : (0 : ℤ) < n)
          have hnn := Int.emod_nonneg ((j.val : ℤ) + s) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
          omega⟩ +
        (θ / (n : ℝ)) * F j ⟨Int.toNat (((j.val : ℤ) + s + 1) % (n : ℤ)), by
          have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + s + 1) (by exact_mod_cast hn : (0 : ℤ) < n)
          have hnn := Int.emod_nonneg ((j.val : ℤ) + s + 1) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
          omega⟩ := by
    intro j
    let a := (j.val : ℝ) / (n : ℝ)
    let mid := ((j.val : ℝ) + 1 - θ) / (n : ℝ)
    let b := ((j.val + 1 : ℕ) : ℝ) / (n : ℝ)
    have ham : a ≤ mid := div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have hmb : mid ≤ b := div_le_div_of_nonneg_right (by push_cast; linarith) hn_pos.le
    let idx1 : Fin n := ⟨Int.toNat (((j.val : ℤ) + s) % (n : ℤ)), by
      have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + s) (by exact_mod_cast hn : (0 : ℤ) < n)
      have hnn := Int.emod_nonneg ((j.val : ℤ) + s) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
      omega⟩
    let idx2 : Fin n := ⟨Int.toNat (((j.val : ℤ) + s + 1) % (n : ℤ)), by
      have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + s + 1) (by exact_mod_cast hn : (0 : ℤ) < n)
      have hnn := Int.emod_nonneg ((j.val : ℤ) + s + 1) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
      omega⟩
    let c1 : ℝ := F j idx1
    let c2 : ℝ := F j idx2
    have hEq1 : ∀ t ∈ Set.Ioo a mid, g t = c1 := fun t ht => by
      have h1 : stepIdx n hn t = j := by
        have := stepIdx_of_Ico hn (k := (j.val : ℤ))
          (by dsimp only [a] at ht; push_cast; exact ht.1.le)
          (by have : (((j.val : ℤ) + 1 : ℤ) : ℝ) / (n : ℝ) = b := by dsimp [b]; push_cast; rfl
              rw [this]; exact lt_of_lt_of_le ht.2 hmb)
        rw [this]; apply Fin.ext; dsimp only
        rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt)]; simp
      have h2 : stepIdx n hn (t + ((s : ℝ) + θ) / (n : ℝ)) = idx1 := by
        apply stepIdx_of_Ico hn (k := (j.val : ℤ) + s)
        · have : (((j.val : ℤ) + s : ℤ) : ℝ) / (n : ℝ) = a + (s : ℝ) / (n : ℝ) := by
            dsimp [a]; push_cast; rw [add_div]
          rw [this]
          have : (s : ℝ) / (n : ℝ) ≤ ((s : ℝ) + θ) / (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hn_pos.le
          linarith [ht.1]
        · have : (((j.val : ℤ) + s + 1 : ℤ) : ℝ) / (n : ℝ) = mid + ((s : ℝ) + θ) / (n : ℝ) := by
            dsimp [mid]; push_cast; rw [← add_div]; congr 1; ring
          rw [this]; linarith [ht.2]
      dsimp only [g, c1]; rw [h1, h2]
    have hEq2 : ∀ t ∈ Set.Ioo mid b, g t = c2 := fun t ht => by
      have h1 : stepIdx n hn t = j := by
        have := stepIdx_of_Ico hn (k := (j.val : ℤ))
          (by dsimp only [a] at ham; push_cast; exact le_trans ham ht.1.le)
          (by have : (((j.val : ℤ) + 1 : ℤ) : ℝ) / (n : ℝ) = b := by dsimp [b]; push_cast; rfl
              rw [this]; exact ht.2)
        rw [this]; apply Fin.ext; dsimp only
        rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt)]; simp
      have h2 : stepIdx n hn (t + ((s : ℝ) + θ) / (n : ℝ)) = idx2 := by
        apply stepIdx_of_Ico hn (k := (j.val : ℤ) + s + 1)
        · have : (((j.val : ℤ) + s + 1 : ℤ) : ℝ) / (n : ℝ) = mid + ((s : ℝ) + θ) / (n : ℝ) := by
            dsimp [mid]; push_cast; rw [← add_div]; congr 1; ring
          rw [this]; linarith [ht.1]
        · have : (((j.val : ℤ) + s + 1 + 1 : ℤ) : ℝ) / (n : ℝ) = b + ((s : ℝ) + 1) / (n : ℝ) := by
            dsimp [b]; push_cast; rw [← add_div]; congr 1; ring
          rw [this]
          have : ((s : ℝ) + θ) / (n : ℝ) ≤ ((s : ℝ) + 1) / (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hn_pos.le
          linarith [ht.2]
      dsimp only [g, c2]; rw [h1, h2]
    have hae1 : ∀ᵐ t ∂volume, t ∈ Set.uIoc a mid → g t = c1 := by
      have hne : ∀ᵐ t ∂volume, t ≠ mid := by
        rw [ae_iff]; simp
      filter_upwards [hne] with t htm ht
      rw [Set.uIoc_of_le ham] at ht
      exact hEq1 t ⟨ht.1, lt_of_le_of_ne ht.2 htm⟩
    have hae2 : ∀ᵐ t ∂volume, t ∈ Set.uIoc mid b → g t = c2 := by
      have hne : ∀ᵐ t ∂volume, t ≠ b := by
        rw [ae_iff]; simp
      filter_upwards [hne] with t htb ht
      rw [Set.uIoc_of_le hmb] at ht
      exact hEq2 t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
    have hint1' : IntervalIntegrable g volume a mid :=
      (intervalIntegrable_const (μ := volume) (c := c1)).congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae1] with t hmem ht
        exact (ht hmem).symm)
    have hint2' : IntervalIntegrable g volume mid b :=
      (intervalIntegrable_const (μ := volume) (c := c2)).congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae2] with t hmem ht
        exact (ht hmem).symm)
    refine ⟨hint1'.trans hint2', ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1' hint2',
      intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2,
      intervalIntegral.integral_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    have hl1 : mid - a = (1 - θ) / (n : ℝ) := by dsimp [mid, a]; rw [← sub_div]; congr 1; ring
    have hl2 : b - mid = θ / (n : ℝ) := by dsimp [b, mid]; push_cast; rw [← sub_div]; congr 1; ring
    rw [hl1, hl2]
  rw [intervalIntegral_split_cells hn g (fun j => (hcell j).1)]
  simp_rw [(hcell _).2, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-! ### Step `ActivityProfile`, `discV_le_cStar`, and `cStar_ge_tdma` -/

/-- Lift a discrete profile `a : Fin n → [0, 1]` to a 1-periodic `ActivityProfile`. -/
noncomputable def stepActivityProfile {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) : ActivityProfile where
  val t := a (stepIdx n hn t)
  measurable := (measurable_of_countable a).comp (stepIdx_measurable n hn)
  periodic t := by rw [stepIdx_periodic]
  mem_Icc t := ha (stepIdx n hn t)

lemma stepActivityProfile_mean {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) :
    (stepActivityProfile hn a ha).mean = (1 / (n : ℝ)) * ∑ j : Fin n, a j := by
  unfold ActivityProfile.mean stepActivityProfile; dsimp only
  have h := stepIdx_integral_affine hn (fun j _ => a j) 0 (θ := 0) le_rfl zero_le_one
  simp only [Int.cast_zero, add_zero, zero_div, sub_zero, one_mul, zero_mul] at h
  exact h

/-- Proposition 1(4) discrete-to-continuum lifting:
    for `0 < n`, `d < n`, and `a, b : Fin n → [0, 1]`,
    `discV n d a b ≤ cStar ((d : ℝ) / (n : ℝ))`. -/
theorem discV_le_cStar {n d : ℕ} (hn : 0 < n) (hd : d < n)
    (a b : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) :
    discV n d a b ≤ cStar ((d : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let pa := stepActivityProfile hn a ha
  let pb := stepActivityProfile hn b hb
  have hmem : bandOverlapV ((d : ℝ) / (n : ℝ)) pa pb ∈
      { v : ℝ | ∃ p q : ActivityProfile, v = bandOverlapV ((d : ℝ) / (n : ℝ)) p q } := ⟨pa, pb, rfl⟩
  have hle_sup : bandOverlapV ((d : ℝ) / (n : ℝ)) pa pb ≤ cStar ((d : ℝ) / (n : ℝ)) :=
    le_csSup (by refine ⟨1, ?_⟩; rintro _ ⟨p, q, rfl⟩; exact bandOverlapV_le_one ((d : ℝ) / (n : ℝ)) (div_nonneg (Nat.cast_nonneg d) hn_pos.le) p q) hmem
  refine le_trans ?_ hle_sup
  unfold discV bandOverlapV
  rw [dif_neg hn.ne', stepActivityProfile_mean, stepActivityProfile_mean]
  suffices hsup : sSup { x : ℝ | ∃ δ : ℝ, |δ| ≤ (d : ℝ) / (n : ℝ) ∧ x = activityOverlap pa pb δ } ≤
      Finset.univ.sup' Finset.univ_nonempty (fun s : Fin (2 * d + 1) =>
        (1 / (n : ℝ)) * ∑ j : Fin n, a j * b ⟨(j.val + (n - d % n) + s.val) % n, Nat.mod_lt _ hn⟩) by
    linarith
  apply csSup_le
  · exact ⟨_, 0, by simp [div_nonneg (Nat.cast_nonneg d) hn_pos.le], rfl⟩
  · rintro _ ⟨δ, hδ, rfl⟩
    -- Write `δ = (s + θ) / n` with `s ∈ [-d, d]` and `θ ∈ [0, 1]`!
    -- If `δ = d / n`, take `s = d, θ = 0`; otherwise take `s = ⌊δ * n⌋`, `θ = δ * n - s ∈ [0, 1)` (so `s + 1 ≤ d`)!
    have hdisc_le : ∀ s : ℤ, -(d : ℤ) ≤ s → s ≤ (d : ℤ) →
        (1 / (n : ℝ)) * ∑ j : Fin n, a j * b ⟨Int.toNat (((j.val : ℤ) + s) % (n : ℤ)), by
          have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + s) (by exact_mod_cast hn : (0 : ℤ) < n)
          have hnn := Int.emod_nonneg ((j.val : ℤ) + s) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
          omega⟩ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun s : Fin (2 * d + 1) =>
          (1 / (n : ℝ)) * ∑ j : Fin n, a j * b ⟨(j.val + (n - d % n) + s.val) % n, Nat.mod_lt _ hn⟩) := by
      intro s hs1 hs2
      let sFin : Fin (2 * d + 1) := ⟨Int.toNat (s + (d : ℤ)), by omega⟩
      refine le_trans (le_of_eq ?_) (Finset.le_sup' (f := fun s : Fin (2 * d + 1) =>
          (1 / (n : ℝ)) * ∑ j : Fin n, a j * b ⟨(j.val + (n - d % n) + s.val) % n, Nat.mod_lt _ hn⟩)
        (Finset.mem_univ sFin))
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      congr 2; apply Fin.ext; dsimp only [sFin]
      rw [Nat.mod_eq_of_lt hd]
      have hmod_eq : (((j.val : ℤ) + s) % (n : ℤ)) = (((j.val + (n - d) + Int.toNat (s + d)) % n : ℕ) : ℤ) := by
        rw [Int.natCast_emod]
        have heq : ((j.val + (n - d) + Int.toNat (s + d) : ℕ) : ℤ) = (j.val : ℤ) + s + (n : ℤ) := by omega
        rw [heq, Int.add_emod_right]
      omega
    by_cases htop : δ = (d : ℝ) / (n : ℝ)
    · rw [htop]
      have haff := stepIdx_integral_affine hn (fun j k => a j * b k) (d : ℤ) (θ := 0) le_rfl zero_le_one
      simp only [Int.cast_natCast, add_zero, sub_zero, one_mul, zero_mul] at haff
      unfold activityOverlap pa pb stepActivityProfile; dsimp only
      rw [haff]
      exact hdisc_le (d : ℤ) (by omega) le_rfl
    · have hδ_lo : -((d : ℝ)) ≤ δ * (n : ℝ) := by
        have := (abs_le.mp hδ).1; rw [← neg_div, div_le_iff₀ hn_pos] at this; linarith
      have hδ_hi : δ * (n : ℝ) < (d : ℝ) := by
        have h1 : δ ≤ (d : ℝ) / (n : ℝ) := (abs_le.mp hδ).2
        have h2 : δ < (d : ℝ) / (n : ℝ) := lt_of_le_of_ne h1 htop
        exact (lt_div_iff₀ hn_pos).mp h2
      let s : ℤ := Int.floor (δ * (n : ℝ))
      let θ : ℝ := δ * (n : ℝ) - (s : ℝ)
      have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le _)
      have hθ1 : θ ≤ 1 := by
        have hlt := Int.lt_floor_add_one (δ * (n : ℝ))
        change δ * (n : ℝ) - (Int.floor (δ * (n : ℝ)) : ℝ) ≤ 1
        linarith
      have hs1 : -(d : ℤ) ≤ s := Int.le_floor.mpr (by exact_mod_cast hδ_lo)
      have hs2 : s + 1 ≤ (d : ℤ) := by
        have : s < (d : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hδ_hi)
        omega
      have hδ_eq : δ = ((s : ℝ) + θ) / (n : ℝ) := by dsimp [θ]; field_simp [hn_pos.ne']; ring
      have haff := stepIdx_integral_affine hn (fun j k => a j * b k) s hθ0 hθ1
      unfold activityOverlap pa pb stepActivityProfile; dsimp only
      rw [hδ_eq, haff]
      have hb1 := hdisc_le s hs1 (by omega)
      have hb2_raw := hdisc_le (s + 1) (by omega) hs2
      have hb2 : (1 / (n : ℝ)) * ∑ j : Fin n, a j * b ⟨Int.toNat (((j.val : ℤ) + s + 1) % (n : ℤ)), by
          have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + s + 1) (by exact_mod_cast hn : (0 : ℤ) < n)
          have hnn := Int.emod_nonneg ((j.val : ℤ) + s + 1) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
          omega⟩ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun s : Fin (2 * d + 1) =>
          (1 / (n : ℝ)) * ∑ j : Fin n, a j * b ⟨(j.val + (n - d % n) + s.val) % n, Nat.mod_lt _ hn⟩) := by
        refine le_trans (le_of_eq ?_) hb2_raw
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        congr 2; apply Fin.ext; dsimp only
        rw [add_assoc]
      nlinarith

/-- Two-slot TDMA lower bound: `1 / 2 - α ≤ cStar α` for `0 < α < 1 / 2`. -/
theorem cStar_ge_tdma {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    1 / 2 - α ≤ cStar α := by
  -- Use `a = 1_{[0, 1/2)}` and `b = 1_{[1/2, 1)}` via `stepActivityProfile` at `n = 2`!
  let a : Fin 2 → ℝ := fun j => if j.val = 0 then 1 else 0
  let b : Fin 2 → ℝ := fun j => if j.val = 1 then 1 else 0
  have ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1 := fun j => by dsimp [a]; split_ifs <;> norm_num
  have hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1 := fun j => by dsimp [b]; split_ifs <;> norm_num
  let pa := stepActivityProfile (by norm_num : 0 < 2) a ha
  let pb := stepActivityProfile (by norm_num : 0 < 2) b hb
  have hle_sup : bandOverlapV α pa pb ≤ cStar α :=
    le_csSup (by refine ⟨1, ?_⟩; rintro _ ⟨p, q, rfl⟩; exact bandOverlapV_le_one α hα0.le p q) ⟨pa, pb, rfl⟩
  refine le_trans ?_ hle_sup
  unfold bandOverlapV
  rw [stepActivityProfile_mean, stepActivityProfile_mean]
  have hma : (1 / ((2 : ℕ) : ℝ)) * ∑ j : Fin 2, a j = 1 / 2 := by
    rw [Fin.sum_univ_two]; norm_num [a]
  have hmb : (1 / ((2 : ℕ) : ℝ)) * ∑ j : Fin 2, b j = 1 / 2 := by
    rw [Fin.sum_univ_two]; norm_num [b]
  rw [hma, hmb, min_self]
  suffices hsup : sSup { x : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ x = activityOverlap pa pb δ } ≤ α by linarith
  apply csSup_le
  · exact ⟨_, 0, by simp [hα0.le], rfl⟩
  · rintro _ ⟨δ, hδ, rfl⟩
    -- Either `0 ≤ δ ≤ α < 1/2` (so `δ = (0 + 2δ) / 2`) or `-1/2 < -α ≤ δ < 0` (so `δ = (-1 + (2δ + 1)) / 2`)!
    unfold activityOverlap pa pb stepActivityProfile; dsimp only
    rcases le_or_gt 0 δ with hδ0 | hδneg
    · have hθ0 : 0 ≤ 2 * δ := by linarith
      have hθ1 : 2 * δ ≤ 1 := by linarith [(abs_le.mp hδ).2]
      have haff := stepIdx_integral_affine (by norm_num : 0 < 2) (fun j k => a j * b k) 0 hθ0 hθ1
      have hδeq : δ = (((0 : ℤ) : ℝ) + 2 * δ) / ((2 : ℕ) : ℝ) := by push_cast; ring
      rw [hδeq, haff]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [a, b]
      linarith [(abs_le.mp hδ).2]
    · have hθ0 : 0 ≤ 2 * δ + 1 := by linarith [(abs_le.mp hδ).1]
      have hθ1 : 2 * δ + 1 ≤ 1 := by linarith
      have haff := stepIdx_integral_affine (by norm_num : 0 < 2) (fun j k => a j * b k) (-1) hθ0 hθ1
      have hδeq : δ = (((-1 : ℤ) : ℝ) + (2 * δ + 1)) / ((2 : ℕ) : ℝ) := by push_cast; ring
      rw [hδeq, haff]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [a, b]
      linarith [(abs_le.mp hδ).1]

/-! ### Step `PhaseProfile` and Affine Shift Integral -/

/-- Lift a discrete phase profile `p : Fin n → ProbDist X` to a 1-periodic `PhaseProfile X`. -/
noncomputable def stepPhaseProfile {X : Type*} [Fintype X] {n : ℕ} (hn : 0 < n)
    (p : Fin n → ProbDist X) : PhaseProfile X where
  val t := p (stepIdx n hn t)
  measurable x := (measurable_of_countable (fun j : Fin n => (p j).pmf x)).comp (stepIdx_measurable n hn)
  periodic t := by rw [stepIdx_periodic]

/-- Exact affine interpolation of `profileIntegral` for equal-cell step `PhaseProfile`s. -/
theorem stepPhaseProfile_integral_affine {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (S : SubsetId) {n : ℕ} (hn : 0 < n)
    (p : Fin n → ProbDist X₁) (q : Fin n → ProbDist X₂)
    (s : ℤ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    profileIntegral W S (stepPhaseProfile hn p) (stepPhaseProfile hn q) (((s : ℝ) + θ) / (n : ℝ)) =
      (1 - θ) * ((1 / (n : ℝ)) * ∑ j : Fin n,
        macF_S W S (p j) (q ⟨Int.toNat (((j.val : ℤ) + s) % (n : ℤ)), by
          have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + s) (by exact_mod_cast hn : (0 : ℤ) < n)
          have hnn := Int.emod_nonneg ((j.val : ℤ) + s) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
          omega⟩)) +
      θ * ((1 / (n : ℝ)) * ∑ j : Fin n,
        macF_S W S (p j) (q ⟨Int.toNat (((j.val : ℤ) + s + 1) % (n : ℤ)), by
          have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + s + 1) (by exact_mod_cast hn : (0 : ℤ) < n)
          have hnn := Int.emod_nonneg ((j.val : ℤ) + s + 1) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
          omega⟩)) := by
  unfold profileIntegral stepPhaseProfile; dsimp only
  exact stepIdx_integral_affine hn (fun j k => macF_S W S (p j) (q k)) s hθ0 hθ1

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
