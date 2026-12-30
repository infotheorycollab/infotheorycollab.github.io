import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollisionMI
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.StepProfiles
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Theorem 3(3): Sharpness of the `α = 1/2` Collapse Threshold via `W_K`

Proves:
1. `binaryEntropy_half_add_ge`: for all `|x| ≤ 1 / 4`,
   `1 - (2 / Real.log 2) * (x ^ 2 + x ^ 4) ≤ binaryEntropy (1 / 2 + x)`.
2. `theorem3_sharpness_profile`: for every `α ∈ (0, 1 / 2)` and `K ≥ 2` with
   `log2 (K : ℝ) > 2 * (1 / 2 + α) / ((1 / 2 - α) * Real.log 2)`,
   `profileUpperBound (collisionMac K) α 1 1 > 1 + log2 (K : ℝ) / 4`.
   (Combined with Theorem 2(3) rank-≤ 1 exactness for `collisionMac K` and `collisionMac_rAsync`,
   this yields `Cray(W_K, α, 1, 1) > r_async(W_K)`.)
-/

open scoped BigOperators
open MeasureTheory
open InfoTheory InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-! ### Elementary Taylor Lower Bound for `binaryEntropy (1/2 + x)` -/

/-- For all `|x| ≤ 1 / 4`, `1 - (2 / ln 2) (x² + x⁴) ≤ h_2(1/2 + x)`. -/
lemma binaryEntropy_half_add_ge {x : ℝ} (hx : |x| ≤ 1 / 4) :
    1 - (2 / Real.log 2) * (x ^ 2 + x ^ 4) ≤ binaryEntropy (1 / 2 + x) := by
  have hx1 : -1 / 4 ≤ x := by linarith [(abs_le.mp hx).1]
  have hx2 : x ≤ 1 / 4 := (abs_le.mp hx).2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Express `1 - binaryEntropy (1/2 + x) = (1/2) * h(2x) / ln 2` where
  -- `h(u) = (1 + u) * log (1 + u) + (1 - u) * log (1 - u)`.
  let h : ℝ → ℝ := fun u => (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)
  have hrel : 1 - binaryEntropy (1 / 2 + x) = h (2 * x) / (2 * Real.log 2) := by
    have hp_pos : 0 < 1 / 2 + x := by linarith
    have hq_pos : 0 < 1 / 2 - x := by linarith
    have h1 : ¬ (1 / 2 + x ≤ 0) := not_le.mpr hp_pos
    have h2 : ¬ (1 - (1 / 2 + x) ≤ 0) := by linarith
    unfold binaryEntropy negPLogP log2
    rw [if_neg h1, if_neg h2]
    have hsub : 1 - (1 / 2 + x) = 1 / 2 - x := by ring
    rw [hsub]
    have hl1 : Real.log (1 / 2 + x) = Real.log (1 + 2 * x) - Real.log 2 := by
      have : 1 / 2 + x = (1 + 2 * x) / 2 := by ring
      rw [this, Real.log_div (by linarith) (by norm_num)]
    have hl2 : Real.log (1 / 2 - x) = Real.log (1 - 2 * x) - Real.log 2 := by
      have : 1 / 2 - x = (1 - 2 * x) / 2 := by ring
      rw [this, Real.log_div (by linarith) (by norm_num)]
    rw [hl1, hl2]
    dsimp only [h]
    field_simp [hlog2.ne']; ring
  -- Show `h u ≤ u^2 + u^4 / 4` for all `u ∈ [0, 1/2]` (and by evenness for all `|u| ≤ 1/2`)!
  have hh_even : ∀ u : ℝ, h (-u) = h u := fun u => by
    dsimp [h]
    rw [show 1 + -u = 1 - u by ring, show 1 - -u = 1 + u by ring]; ring
  have hh_bound : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → h u ≤ u ^ 2 + u ^ 4 / 4 := by
    intro u hu0 hu1
    let g : ℝ → ℝ := fun t => t ^ 2 + t ^ 4 / 4 - h t
    let g' : ℝ → ℝ := fun t => 2 * t + t ^ 3 - (Real.log (1 + t) - Real.log (1 - t))
    have hdg' : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
        HasDerivAt g' (2 + 3 * t ^ 2 - (1 / (1 + t) + 1 / (1 - t))) t := by
      intro t ht
      have hd1 : HasDerivAt (fun s => 2 * s + s ^ 3) (2 + 3 * t ^ 2) t := by
        have ha := (hasDerivAt_id' t).const_mul (2 : ℝ)
        have hb := hasDerivAt_pow 3 t
        have hsum := ha.add hb
        convert hsum using 1; ring
      have hd2 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        have := ((hasDerivAt_id' t).const_add 1).log (by linarith [ht.1] : (1 : ℝ) + t ≠ 0)
        simpa [one_div] using this
      have hd3 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
        have := ((hasDerivAt_id' t).const_sub 1).log (by linarith [ht.2] : (1 : ℝ) - t ≠ 0)
        convert this using 1
      have hsub := hd1.sub (hd2.sub hd3)
      convert hsub using 1; ring
    have hg'_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ g' t := by
      have hmono : MonotoneOn g' (Set.Icc 0 (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · refine ((continuous_const.mul continuous_id).add (continuous_id.pow 3)).continuousOn.sub ?_
          refine (ContinuousOn.log (continuous_const.add continuous_id).continuousOn
              (fun t ht => (by linarith [ht.1] : (1 : ℝ) + t ≠ 0))).sub
            (ContinuousOn.log (continuous_const.sub continuous_id).continuousOn
              (fun t ht => (by linarith [ht.2] : (1 : ℝ) - t ≠ 0)))
        · intro t ht
          rw [interior_Icc] at ht
          exact (hdg' t ht).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hdg' t ht).deriv]
          have h1p : 0 < 1 + t := by linarith [ht.1]
          have h1m : 0 < 1 - t := by linarith [ht.2]
          have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
          have heq : 2 + 3 * t ^ 2 - (1 / (1 + t) + 1 / (1 - t)) = t ^ 2 * (1 - 3 * t ^ 2) / (1 - t ^ 2) := by
            field_simp [h1p.ne', h1m.ne', h1t2.ne']; ring
          rw [heq]
          refine div_nonneg (mul_nonneg (sq_nonneg t) ?_) h1t2.le
          nlinarith [ht.1, ht.2]
      intro t ht
      have h0 : g' 0 = 0 := by simp [g']
      rw [← h0]
      exact hmono ⟨le_rfl, by norm_num⟩ ht ht.1
    have hdg : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt g (g' t) t := by
      intro t ht
      have hd1 : HasDerivAt (fun s => s ^ 2 + s ^ 4 / 4) (2 * t + t ^ 3) t := by
        have ha := hasDerivAt_pow 2 t
        have hb := (hasDerivAt_pow 4 t).div_const 4
        have hsum := ha.add hb
        convert hsum using 1; ring
      have hd2 : HasDerivAt (fun s => (1 + s) * Real.log (1 + s)) (Real.log (1 + t) + 1) t := by
        have h1 := (hasDerivAt_id' t).const_add 1
        have h2 := h1.log (by linarith [ht.1] : (1 : ℝ) + t ≠ 0)
        have hm := h1.mul h2
        convert hm using 1; field_simp [(by linarith [ht.1] : 1 + t ≠ 0)]
      have hd3 : HasDerivAt (fun s => (1 - s) * Real.log (1 - s)) (-(Real.log (1 - t) + 1)) t := by
        have h1 := (hasDerivAt_id' t).const_sub 1
        have h2 := h1.log (by linarith [ht.2] : (1 : ℝ) - t ≠ 0)
        have hm := h1.mul h2
        convert hm using 1; field_simp [(by linarith [ht.2] : 1 - t ≠ 0)]; ring
      have hsub := hd1.sub (hd2.add hd3)
      convert hsub using 1; dsimp [g']; ring
    have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · refine ((continuous_id.pow 2).add ((continuous_id.pow 4).div_const 4)).continuousOn.sub ?_
        refine ((continuous_const.add continuous_id).continuousOn.mul
          (ContinuousOn.log (continuous_const.add continuous_id).continuousOn
            (fun t ht => (by linarith [ht.1] : (1 : ℝ) + t ≠ 0)))).add
          ((continuous_const.sub continuous_id).continuousOn.mul
          (ContinuousOn.log (continuous_const.sub continuous_id).continuousOn
            (fun t ht => (by linarith [ht.2] : (1 : ℝ) - t ≠ 0))))
      · intro t ht
        rw [interior_Icc] at ht
        exact (hdg t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hdg t ht).deriv]
        exact hg'_nonneg t ⟨ht.1.le, ht.2.le⟩
    have h0 : g 0 = 0 := by simp [g, h]
    have hge := hg_mono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    rw [h0] at hge
    dsimp only [g] at hge; linarith
  have h2x : h (2 * x) ≤ (2 * x) ^ 2 + (2 * x) ^ 4 / 4 := by
    rcases le_or_gt 0 x with hx0 | hxneg
    · exact hh_bound (2 * x) (by linarith) (by linarith)
    · have := hh_bound (-2 * x) (by linarith) (by linarith)
      rw [show -2 * x = -(2 * x) by ring, hh_even] at this
      linarith [show (-(2 * x)) ^ 2 + (-(2 * x)) ^ 4 / 4 = (2 * x) ^ 2 + (2 * x) ^ 4 / 4 by ring]
  have hdiv : h (2 * x) / (2 * Real.log 2) ≤ (2 / Real.log 2) * (x ^ 2 + x ^ 4) := by
    rw [div_le_iff₀ (by positivity)]
    have : (2 / Real.log 2) * (x ^ 2 + x ^ 4) * (2 * Real.log 2) = 4 * x ^ 2 + 4 * x ^ 4 := by
      field_simp [hlog2.ne']; ring
    linarith [show (2 * x) ^ 2 + (2 * x) ^ 4 / 4 = 4 * x ^ 2 + 4 * x ^ 4 by ring]
  linarith

/-! ### Theorem 3(3): Antipodal-Arc Perturbation on `W_K` -/

private lemma antipodal_arc_disjoint {m r : ℕ} (hm : 0 < m) (hr : r < m)
    (t : ℤ) (ht1 : -((m : ℤ) - (r : ℤ)) ≤ t) (ht2 : t ≤ (m : ℤ) - (r : ℤ))
    (j : Fin (2 * m)) :
    ¬ (j.val < r ∧ m ≤ Int.toNat (((j.val : ℤ) + t) % ((2 * m : ℕ) : ℤ)) ∧
      Int.toNat (((j.val : ℤ) + t) % ((2 * m : ℕ) : ℤ)) < m + r) := by
  intro ⟨hj, hm1, hm2⟩
  have h2m_pos : (0 : ℤ) < ((2 * m : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have hmod_nn := Int.emod_nonneg ((j.val : ℤ) + t) h2m_pos.ne'
  have hval : ((Int.toNat (((j.val : ℤ) + t) % ((2 * m : ℕ) : ℤ)) : ℕ) : ℤ) =
      ((j.val : ℤ) + t) % ((2 * m : ℕ) : ℤ) := Int.toNat_of_nonneg hmod_nn
  by_cases hjt : 0 ≤ (j.val : ℤ) + t
  · have hlt : (j.val : ℤ) + t < ((2 * m : ℕ) : ℤ) := by omega
    have heq : ((j.val : ℤ) + t) % ((2 * m : ℕ) : ℤ) = (j.val : ℤ) + t :=
      Int.emod_eq_of_lt hjt hlt
    omega
  · have hpos2 : 0 ≤ (j.val : ℤ) + t + ((2 * m : ℕ) : ℤ) := by omega
    have hlt2 : (j.val : ℤ) + t + ((2 * m : ℕ) : ℤ) < ((2 * m : ℕ) : ℤ) := by omega
    have heq : ((j.val : ℤ) + t) % ((2 * m : ℕ) : ℤ) = (j.val : ℤ) + t + ((2 * m : ℕ) : ℤ) := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt hpos2 hlt2]
    omega

private def cyclicShiftEquiv {n : ℕ} (hn : 0 < n) (t : ℤ) : Fin n ≃ Fin n where
  toFun j := ⟨Int.toNat (((j.val : ℤ) + t) % (n : ℤ)), by
    have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + t) (by exact_mod_cast hn : (0 : ℤ) < n)
    have hnn := Int.emod_nonneg ((j.val : ℤ) + t) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
    omega⟩
  invFun k := ⟨Int.toNat (((k.val : ℤ) - t) % (n : ℤ)), by
    have hmod := Int.emod_lt_of_pos ((k.val : ℤ) - t) (by exact_mod_cast hn : (0 : ℤ) < n)
    have hnn := Int.emod_nonneg ((k.val : ℤ) - t) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
    omega⟩
  left_inv j := by
    apply Fin.ext; dsimp only
    have hnn1 := Int.emod_nonneg ((j.val : ℤ) + t) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
    rw [Int.toNat_of_nonneg hnn1, Int.sub_eq_add_neg, Int.emod_add_emod, add_neg_cancel_right,
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt)]; simp
  right_inv k := by
    apply Fin.ext; dsimp only
    have hnn1 := Int.emod_nonneg ((k.val : ℤ) - t) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
    rw [Int.toNat_of_nonneg hnn1, Int.emod_add_emod, sub_add_cancel,
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast k.isLt)]; simp

private lemma card_filter_lt_r {m r : ℕ} (hr : r < m) :
    (Finset.univ.filter (fun j : Fin (2 * m) => j.val < r)).card = r := by
  let fA : Fin r → Fin (2 * m) := fun i => ⟨i.val, by omega⟩
  have himg : Finset.univ.filter (fun j : Fin (2 * m) => j.val < r) = Finset.univ.image fA := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj; exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩; exact i.isLt
  rw [himg, Finset.card_image_of_injective _ (fun x y h => Fin.ext (by simpa [fA] using congrArg Fin.val h)),
    Finset.card_fin]

private lemma card_filter_Ico_m_r {m r : ℕ} (hr : r < m) :
    (Finset.univ.filter (fun j : Fin (2 * m) => m ≤ j.val ∧ j.val < m + r)).card = r := by
  let fB : Fin r → Fin (2 * m) := fun i => ⟨m + i.val, by omega⟩
  have himg : Finset.univ.filter (fun j : Fin (2 * m) => m ≤ j.val ∧ j.val < m + r) = Finset.univ.image fB := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨⟨j.val - m, by omega⟩, Fin.ext (by dsimp [fB]; omega)⟩
    · rintro ⟨i, rfl⟩; dsimp [fB]; omega
  rw [himg, Finset.card_image_of_injective _ (fun x y h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [fB] at this; omega)), Finset.card_fin]

set_option maxHeartbeats 800000 in
/-- Theorem 3(3) (profile-bound form): for every `α ∈ (0, 1 / 2)` and `K ≥ 2` with
    `log2 K > 2 * (1/2 + α) / ((1/2 - α) * ln 2)`,
    `profileUpperBound (collisionMac K) α 1 1 > 1 + log2 K / 4`. -/
theorem theorem3_sharpness_profile {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {K : ℕ} (hK : 2 ≤ K)
    (hL : 2 * (1 / 2 + α) / ((1 / 2 - α) * Real.log 2) < log2 (K : ℝ)) :
    1 + log2 (K : ℝ) / 4 < profileUpperBound (collisionMac K) α 1 1 := by
  have hKpos : 0 < K := by omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set L : ℝ := log2 (K : ℝ)
  -- Pick a rational arc length `s = r / (2 * m) < 1 / 2 - α` close enough to `1 / 2 - α` so that
  -- `L * s > 2 * (1 - s) / ln 2`!
  -- Specifically, `L * (1/2 - α) > 2 * (1/2 + α) / ln 2 = 2 * (1 - (1/2 - α)) / ln 2`.
  have hstrict : 2 * (1 - (1 / 2 - α)) / Real.log 2 < L * (1 / 2 - α) := by
    have := (div_lt_iff₀ (by positivity : 0 < (1 / 2 - α) * Real.log 2)).mp hL
    rw [div_lt_iff₀ hlog2]
    linarith
  -- Choose `s ∈ (0, 1/2 - α)` of the form `r / (2 * m)` (with `2 * m` even so `[0, s)` and `[1/2, 1/2 + s)`
  -- are exact cell intervals on `Fin (2 * m)`!)
  let gap0 : ℝ := L * (1 / 2 - α) - 2 * (1 - (1 / 2 - α)) / Real.log 2
  have hgap0 : 0 < gap0 := by dsimp [gap0]; linarith
  have hL_pos : 0 < L := by
    have h2 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
    unfold L log2; exact div_pos (Real.log_pos h2) hlog2
  -- Choose `m` large enough that `1 / (2 * m) < min ((1/2 - α) / 2) (gap0 / (2 * (L + 2 / ln 2)))`!
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (max (2 / (1 / 2 - α)) ((L + 2 / Real.log 2) / gap0))
  have hm_pos : 0 < m := by
    have : 0 < (m : ℝ) := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (le_max_left _ _)) hm_gt.le
    exact_mod_cast this
  -- Take `r = Nat.floor ((1/2 - α) * (2 * m)) - 1`? Simpler: `r = Nat.ceil ((1/2 - α) * (2 * m)) - 1` so `r / (2m) < 1/2 - α`
  -- and `(1/2 - α) - 1/(2m) ≤ r/(2m)`!
  let n := 2 * m
  have hn_pos : 0 < n := by omega
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  -- Let `r = Nat.floor ((1/2 - α) * n)` if `< (1/2 - α) * n`, else `r - 1`!
  -- Actually `Nat.ceil ((1/2 - α) * n) - 1` ALWAYS satisfies `r < (1/2 - α) * n` AND `(1/2 - α) * n - 1 ≤ r`!
  let r : ℕ := Nat.ceil ((1 / 2 - α) * (n : ℝ)) - 1
  have hr_pos : 1 ≤ r := by
    have h1 : 2 / (1 / 2 - α) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm_gt
    have h2 : 2 < (m : ℝ) * (1 / 2 - α) := (div_lt_iff₀ (by linarith)).mp h1
    have h3 : 4 < (1 / 2 - α) * (n : ℝ) := by dsimp [n]; push_cast; linarith
    have h4 : 4 ≤ Nat.ceil ((1 / 2 - α) * (n : ℝ)) := by
      have : (4 : ℝ) ≤ (Nat.ceil ((1 / 2 - α) * (n : ℝ)) : ℝ) := le_trans h3.le (Nat.le_ceil _)
      exact_mod_cast this
    omega
  have hr_lt_real : (r : ℝ) < (1 / 2 - α) * (n : ℝ) := by
    have hceil_pos : 1 ≤ Nat.ceil ((1 / 2 - α) * (n : ℝ)) := by omega
    dsimp [r]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    have hceil_lt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (1 / 2 - α) * (n : ℝ))
    linarith
  have hr_ge_real : (1 / 2 - α) * (n : ℝ) - 1 ≤ (r : ℝ) := by
    have hceil_pos : 1 ≤ Nat.ceil ((1 / 2 - α) * (n : ℝ)) := by omega
    dsimp [r]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    linarith [Nat.le_ceil ((1 / 2 - α) * (n : ℝ))]
  let s : ℝ := (r : ℝ) / (n : ℝ)
  have hs_pos : 0 < s := div_pos (by exact_mod_cast (by omega : 0 < r)) hn_posR
  have hs_lt : s < 1 / 2 - α := (div_lt_iff₀ hn_posR).mpr hr_lt_real
  have hs_ge : (1 / 2 - α) - 1 / (n : ℝ) ≤ s := by
    dsimp [s]; rw [le_div_iff₀ hn_posR]; field_simp [hn_posR.ne']; linarith
  have hr_lt_m : r < m := by
    have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have : (r : ℝ) < (m : ℝ) := by
      have h1 : (1 / 2 - α) * (n : ℝ) < (m : ℝ) := by dsimp [n]; push_cast; nlinarith
      linarith
    exact_mod_cast this
  -- Check `L * s > 2 * (1 - s) / ln 2`!
  have hLs_gt : 2 * (1 - s) / Real.log 2 < L * s := by
    have hm_gap : (L + 2 / Real.log 2) / gap0 < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm_gt
    have h1 : (L + 2 / Real.log 2) < (m : ℝ) * gap0 := (div_lt_iff₀ hgap0).mp hm_gap
    have h2 : (L + 2 / Real.log 2) / (n : ℝ) < gap0 / 2 := by
      rw [div_lt_div_iff₀ hn_posR (by norm_num)]
      have hn_eq : (n : ℝ) = 2 * (m : ℝ) := by dsimp [n]; push_cast; rfl
      rw [hn_eq]; linarith
    have hdiff : (1 / 2 - α) - s ≤ 1 / (n : ℝ) := by linarith
    have h3 : (L + 2 / Real.log 2) * ((1 / 2 - α) - s) ≤ (L + 2 / Real.log 2) / (n : ℝ) := by
      have hdiv_eq : (L + 2 / Real.log 2) / (n : ℝ) = (L + 2 / Real.log 2) * (1 / (n : ℝ)) :=
        div_eq_mul_one_div _ _
      rw [hdiv_eq]; exact mul_le_mul_of_nonneg_left hdiff (by positivity)
    dsimp [gap0] at h2
    linarith [show (L + 2 / Real.log 2) * ((1 / 2 - α) - s) =
      (L * (1 / 2 - α) - 2 * (1 - (1 / 2 - α)) / Real.log 2) - (L * s - 2 * (1 - s) / Real.log 2) by ring]
  -- Choose `η > 0` small enough that `η ≤ 1 / 4` and the `η⁴` error term is smaller than half the `η²` gain!
  let coeff : ℝ := L * s - 2 * (1 - s) / Real.log 2
  have hcoeff_pos : 0 < coeff := by dsimp [coeff]; linarith
  let η : ℝ := min (1 / 4) (Real.sqrt (coeff * Real.log 2 / 4))
  have hη_pos : 0 < η := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hη_le14 : η ≤ 1 / 4 := min_le_left _ _
  have hη_sq : η ^ 2 ≤ coeff * Real.log 2 / 4 := by
    have h1 : η ≤ Real.sqrt (coeff * Real.log 2 / 4) := min_le_right _ _
    calc η ^ 2 ≤ (Real.sqrt (coeff * Real.log 2 / 4)) ^ 2 := pow_le_pow_left₀ hη_pos.le h1 2
      _ = coeff * Real.log 2 / 4 := Real.sq_sqrt (by positivity)
  -- Compute the target value before introducing the profile `let`-bindings so `nlinarith` stays fast.
  let target : ℝ := (1 - s) * binaryEntropy (1 / 2 - η * s) + s * binaryEntropy (1 / 2 + η * (1 - s)) +
    L * (1 / 4 + η ^ 2 * s ^ 2)
  have htarget_gt : 1 + L / 4 < target := by
    have hb1 := binaryEntropy_half_add_ge (x := -η * s) (by
      rw [abs_mul, abs_neg, abs_of_pos hη_pos, abs_of_pos hs_pos]
      calc η * s ≤ (1 / 4) * 1 := mul_le_mul hη_le14 (by linarith) hs_pos.le (by norm_num)
        _ = 1 / 4 := by ring)
    have hb2 := binaryEntropy_half_add_ge (x := η * (1 - s)) (by
      rw [abs_mul, abs_of_pos hη_pos, abs_of_pos (by linarith : 0 < 1 - s)]
      calc η * (1 - s) ≤ (1 / 4) * 1 := mul_le_mul hη_le14 (by linarith) (by linarith) (by norm_num)
        _ = 1 / 4 := by ring)
    have h1 : 1 / 2 + -η * s = 1 / 2 - η * s := by ring
    rw [h1] at hb1
    have hcomb : (1 - s) * binaryEntropy (1 / 2 - η * s) + s * binaryEntropy (1 / 2 + η * (1 - s)) ≥
        1 - (2 / Real.log 2) * (η ^ 2 * s * (1 - s) + η ^ 4 * ((1 - s) * s ^ 4 + s * (1 - s) ^ 4)) := by
      have hring1 : (1 - s) * (1 - (2 / Real.log 2) * ((-η * s) ^ 2 + (-η * s) ^ 4)) +
          s * (1 - (2 / Real.log 2) * ((η * (1 - s)) ^ 2 + (η * (1 - s)) ^ 4)) =
          1 - (2 / Real.log 2) * (η ^ 2 * s * (1 - s) + η ^ 4 * ((1 - s) * s ^ 4 + s * (1 - s) ^ 4)) := by ring
      nlinarith [show 0 ≤ 1 - s by linarith, hs_pos]
    have h4le : (1 - s) * s ^ 4 + s * (1 - s) ^ 4 ≤ s := by
      have hs1 : 0 ≤ 1 - s := by linarith
      have h4 : s ^ 3 + (1 - s) ^ 3 ≤ 1 := by
        have : 1 - (s ^ 3 + (1 - s) ^ 3) = 3 * s * (1 - s) := by ring
        nlinarith
      have h5 : (1 - s) * s ^ 4 + s * (1 - s) ^ 4 = s * (1 - s) * (s ^ 3 + (1 - s) ^ 3) := by ring
      rw [h5]
      calc s * (1 - s) * (s ^ 3 + (1 - s) ^ 3) ≤ s * 1 * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hs_pos.le) h4 (by positivity) (by positivity)
        _ = s := by ring
    have hη4 : (2 / Real.log 2) * (η ^ 4 * s) ≤ (1 / 2) * η ^ 2 * s * coeff := by
      have h1 : (2 / Real.log 2) * η ^ 2 ≤ coeff / 2 := by
        have := mul_le_mul_of_nonneg_left hη_sq (by positivity : 0 ≤ 2 / Real.log 2)
        have hring : (2 / Real.log 2) * (coeff * Real.log 2 / 4) = coeff / 2 := by
          field_simp [hlog2.ne']; ring
        linarith
      have h2 : (2 / Real.log 2) * (η ^ 4 * s) = ((2 / Real.log 2) * η ^ 2) * (η ^ 2 * s) := by ring
      rw [h2]
      calc ((2 / Real.log 2) * η ^ 2) * (η ^ 2 * s) ≤ (coeff / 2) * (η ^ 2 * s) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (1 / 2) * η ^ 2 * s * coeff := by ring
    have hgain : target - (1 + L / 4) ≥ (1 / 2) * η ^ 2 * s * coeff := by
      dsimp only [target, coeff]
      have h4_le : (2 / Real.log 2) * (η ^ 4 * ((1 - s) * s ^ 4 + s * (1 - s) ^ 4)) ≤
          (2 / Real.log 2) * (η ^ 4 * s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4le (by positivity)) (by positivity)
      have hring1 : 2 / Real.log 2 * (η ^ 2 * s * (1 - s) + η ^ 4 * ((1 - s) * s ^ 4 + s * (1 - s) ^ 4)) =
          η ^ 2 * s * (2 * (1 - s) / Real.log 2) +
            2 / Real.log 2 * (η ^ 4 * ((1 - s) * s ^ 4 + s * (1 - s) ^ 4)) := by ring
      have hring2 : L * (1 / 4 + η ^ 2 * s ^ 2) - (1 + L / 4) = η ^ 2 * s * (L * s) - 1 := by ring
      have hring3 : 1 / 2 * η ^ 2 * s * (L * s - 2 * (1 - s) / Real.log 2) =
          1 / 2 * (η ^ 2 * s * (L * s) - η ^ 2 * s * (2 * (1 - s) / Real.log 2)) := by ring
      dsimp only [coeff] at hη4
      linarith
    have hpos_gain : 0 < (1 / 2) * η ^ 2 * s * coeff := by positivity
    linarith
  -- Define discrete antipodal-arc profiles `a, b : Fin n → ℝ`:
  -- `A = {j < r}`, `B = {m ≤ j < m + r}` (both of size `r`, mean `s = r / n`)!
  let a : Fin n → ℝ := fun j => 1 / 2 + η * ((if j.val < r then (1 : ℝ) else 0) - s)
  let b : Fin n → ℝ := fun j => 1 / 2 + η * ((if m ≤ j.val ∧ j.val < m + r then (1 : ℝ) else 0) - s)
  have ha01 : ∀ j, 0 ≤ a j ∧ a j ≤ 1 := fun j => by
    dsimp only [a]; split_ifs <;> constructor <;> nlinarith
  have hb01 : ∀ j, 0 ≤ b j ∧ b j ≤ 1 := fun j => by
    dsimp only [b]; split_ifs <;> constructor <;> nlinarith
  let p_disc : Fin n → ProbDist (Fin (K + 1)) := fun j => uniformActiveDist K hKpos (a j) (ha01 j).1 (ha01 j).2
  let q_disc : Fin n → ProbDist (Fin (K + 1)) := fun j => uniformActiveDist K hKpos (b j) (hb01 j).1 (hb01 j).2
  have hceil_le : Int.ceil (α * (n : ℝ)) ≤ (m : ℤ) - (r : ℤ) := by
    rw [Int.ceil_le]
    have h1 : (r : ℝ) < (1 / 2 - α) * (n : ℝ) := hr_lt_real
    have h2 : (n : ℝ) = 2 * (m : ℝ) := by dsimp [n]; push_cast; rfl
    push_cast; linarith
  have hdisj : ∀ (t : ℤ), -((m : ℤ) - (r : ℤ)) ≤ t → t ≤ (m : ℤ) - (r : ℤ) →
      ∀ j : Fin n, ¬ (j.val < r ∧ m ≤ Int.toNat (((j.val : ℤ) + t) % (n : ℤ)) ∧
        Int.toNat (((j.val : ℤ) + t) % (n : ℤ)) < m + r) :=
    fun t ht1 ht2 j => antipodal_arc_disjoint hm_pos hr_lt_m t ht1 ht2 j
  -- Show for EVERY `t` with `|t| ≤ m - r` and EVERY `S : SubsetId`,
  -- `target ≤ (1 / (w(S))) * (1 / n) ∑ j, f_S(p_j, q_{(j + t) mod n})`!
  have hdisc_ge : ∀ (S : SubsetId) (t : ℤ), -((m : ℤ) - (r : ℤ)) ≤ t → t ≤ (m : ℤ) - (r : ℤ) →
      target ≤ (1 / weightSum S 1 1) * ((1 / (n : ℝ)) * ∑ j : Fin n,
        macF_S (collisionMac K) S (p_disc j) (q_disc (cyclicShiftEquiv hn_pos t j))) := by
    intro S t ht1 ht2
    let shift : Fin n ≃ Fin n := cyclicShiftEquiv hn_pos t
    -- Compute sums of `a_j`, `b_j`, `a_j * b_{shift j}`, `h_2(a_j)`, `h_2(b_j)`!
    have hcardA : (Finset.univ.filter (fun j : Fin n => j.val < r)).card = r :=
      card_filter_lt_r hr_lt_m
    have hcardB : (Finset.univ.filter (fun j : Fin n => m ≤ j.val ∧ j.val < m + r)).card = r :=
      card_filter_Ico_m_r hr_lt_m
    have hsum_indA : ∑ j : Fin n, (if j.val < r then (1 : ℝ) else 0) = (r : ℝ) := by
      rw [Finset.sum_boole, hcardA]
    have hsum_indB : ∑ j : Fin n, (if m ≤ (shift j).val ∧ (shift j).val < m + r then (1 : ℝ) else 0) = (r : ℝ) := by
      rw [Fintype.sum_equiv shift _ (fun k => if m ≤ k.val ∧ k.val < m + r then (1 : ℝ) else 0) (fun _ => rfl),
        Finset.sum_boole, hcardB]
    have hsum_prod_ind : ∑ j : Fin n,
        (if j.val < r then (1 : ℝ) else 0) * (if m ≤ (shift j).val ∧ (shift j).val < m + r then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : j.val < r
      · by_cases h2 : m ≤ (shift j).val ∧ (shift j).val < m + r
        · exact absurd ⟨h1, h2.1, h2.2⟩ (hdisj t ht1 ht2 j)
        · simp [h1, h2]
      · simp [h1]
    have hsum_a : (1 / (n : ℝ)) * ∑ j : Fin n, a j = 1 / 2 := by
      dsimp only [a]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_indA,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [s]; field_simp [hn_posR.ne']; ring
    have hsum_b : (1 / (n : ℝ)) * ∑ j : Fin n, b (shift j) = 1 / 2 := by
      dsimp only [b]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_indB,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [s]; field_simp [hn_posR.ne']; ring
    have hsum_ab : (1 / (n : ℝ)) * ∑ j : Fin n, a j * b (shift j) = 1 / 4 - η ^ 2 * s ^ 2 := by
      let indA : Fin n → ℝ := fun j => if j.val < r then (1 : ℝ) else 0
      let indB : Fin n → ℝ := fun j => if m ≤ (shift j).val ∧ (shift j).val < m + r then (1 : ℝ) else 0
      have hexp : ∀ j : Fin n, a j * b (shift j) =
          (1 / 4 - η * s + η ^ 2 * s ^ 2) +
          (η / 2 - η ^ 2 * s) * indA j +
          (η / 2 - η ^ 2 * s) * indB j +
          η ^ 2 * (indA j * indB j) := by
        have hring : ∀ x y : ℝ, (1 / 2 + η * (x - s)) * (1 / 2 + η * (y - s)) =
            (1 / 4 - η * s + η ^ 2 * s ^ 2) +
            (η / 2 - η ^ 2 * s) * x +
            (η / 2 - η ^ 2 * s) * y +
            η ^ 2 * (x * y) := fun x y => by ring
        intro j; exact hring (indA j) (indB j)
      have htot : ∑ j : Fin n, a j * b (shift j) =
          (n : ℝ) * (1 / 4 - η * s + η ^ 2 * s ^ 2) +
          (η / 2 - η ^ 2 * s) * (r : ℝ) +
          (η / 2 - η ^ 2 * s) * (r : ℝ) +
          η ^ 2 * 0 := by
        rw [Finset.sum_congr rfl fun j _ => hexp j,
          Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          hsum_indA, hsum_indB, hsum_prod_ind]
      rw [htot]; dsimp only [s]; field_simp [hn_posR.ne']; ring
    have hsum_h2a : (1 / (n : ℝ)) * ∑ j : Fin n, binaryEntropy (a j) =
        (1 - s) * binaryEntropy (1 / 2 - η * s) + s * binaryEntropy (1 / 2 + η * (1 - s)) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.val < r)
        (fun j => binaryEntropy (a j))).symm
      rw [hpart]
      have hA : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < r), binaryEntropy (a j) =
          (r : ℝ) * binaryEntropy (1 / 2 + η * (1 - s)) := by
        calc _ = ∑ _j ∈ Finset.univ.filter (fun j : Fin n => j.val < r), binaryEntropy (1 / 2 + η * (1 - s)) :=
              Finset.sum_congr rfl fun j hj => by dsimp [a]; rw [if_pos (Finset.mem_filter.mp hj).2]
          _ = (r : ℝ) * binaryEntropy (1 / 2 + η * (1 - s)) := by simp [hcardA]
      have hr_le_n : r ≤ n := le_trans hr_lt_m.le (Nat.le_mul_of_pos_left m (by norm_num))
      have hAc_card : (Finset.univ.filter (fun j : Fin n => ¬ j.val < r)).card = n - r := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun j => j.val < r)
        rw [hcardA, Finset.card_univ, Fintype.card_fin] at this
        exact Nat.eq_sub_of_add_eq' this
      have hAc : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < r), binaryEntropy (a j) =
          ((n - r : ℕ) : ℝ) * binaryEntropy (1 / 2 - η * s) := by
        calc _ = ∑ _j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < r), binaryEntropy (1 / 2 - η * s) :=
              Finset.sum_congr rfl fun j hj => by
                dsimp [a]; rw [if_neg (Finset.mem_filter.mp hj).2]; congr 1; ring
          _ = ((n - r : ℕ) : ℝ) * binaryEntropy (1 / 2 - η * s) := by
              rw [Finset.sum_const, nsmul_eq_mul, hAc_card]
      rw [hA, hAc, Nat.cast_sub hr_le_n]
      dsimp only [s]; field_simp [hn_posR.ne']; ring
    have hsum_h2b : (1 / (n : ℝ)) * ∑ j : Fin n, binaryEntropy (b (shift j)) =
        (1 - s) * binaryEntropy (1 / 2 - η * s) + s * binaryEntropy (1 / 2 + η * (1 - s)) := by
      have hr_le_n : r ≤ n := le_trans hr_lt_m.le (Nat.le_mul_of_pos_left m (by norm_num))
      rw [Fintype.sum_equiv shift _ (fun k => binaryEntropy (b k)) (fun _ => rfl)]
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => m ≤ k.val ∧ k.val < m + r)
        (fun k => binaryEntropy (b k))).symm
      rw [hpart]
      have hB : ∑ k ∈ Finset.univ.filter (fun k : Fin n => m ≤ k.val ∧ k.val < m + r), binaryEntropy (b k) =
          (r : ℝ) * binaryEntropy (1 / 2 + η * (1 - s)) := by
        calc _ = ∑ _k ∈ Finset.univ.filter (fun k : Fin n => m ≤ k.val ∧ k.val < m + r), binaryEntropy (1 / 2 + η * (1 - s)) :=
              Finset.sum_congr rfl fun k hk => by dsimp [b]; rw [if_pos (Finset.mem_filter.mp hk).2]
          _ = (r : ℝ) * binaryEntropy (1 / 2 + η * (1 - s)) := by simp [hcardB]
      have hBc_card : (Finset.univ.filter (fun k : Fin n => ¬ (m ≤ k.val ∧ k.val < m + r))).card = n - r := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun k => m ≤ k.val ∧ k.val < m + r)
        rw [hcardB, Finset.card_univ, Fintype.card_fin] at this
        exact Nat.eq_sub_of_add_eq' this
      have hBc : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ (m ≤ k.val ∧ k.val < m + r)), binaryEntropy (b k) =
          ((n - r : ℕ) : ℝ) * binaryEntropy (1 / 2 - η * s) := by
        calc _ = ∑ _k ∈ Finset.univ.filter (fun k : Fin n => ¬ (m ≤ k.val ∧ k.val < m + r)), binaryEntropy (1 / 2 - η * s) :=
              Finset.sum_congr rfl fun k hk => by
                dsimp [b]; rw [if_neg (Finset.mem_filter.mp hk).2]; congr 1; ring
          _ = ((n - r : ℕ) : ℝ) * binaryEntropy (1 / 2 - η * s) := by
              rw [Finset.sum_const, nsmul_eq_mul, hBc_card]
      rw [hB, hBc, Nat.cast_sub hr_le_n]
      dsimp only [s]; field_simp [hn_posR.ne']; ring
    cases S with
    | s1 =>
      have hw : weightSum .s1 1 1 = 1 := by norm_num [weightSum, rateSum]
      rw [hw, div_one, one_mul]
      have h1 : ∀ j : Fin n, macF_S (collisionMac K) .s1 (p_disc j) (q_disc (shift j)) =
          binaryEntropy (a j) + L * (a j - a j * b (shift j)) := fun j => by
        have h := (collisionMac_MI_unifActive hKpos (ha01 j).1 (ha01 j).2
          (hb01 (shift j)).1 (hb01 (shift j)).2).1
        dsimp only [p_disc, q_disc, L]; rw [h]; ring
      rw [Finset.sum_congr rfl fun j _ => h1 j]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      apply le_of_eq
      rw [show (1 / (n : ℝ)) *
        ((∑ j : Fin n, binaryEntropy (a j)) + L * ((∑ j : Fin n, a j) - ∑ j : Fin n, a j * b (shift j))) =
        (1 / (n : ℝ)) * (∑ j : Fin n, binaryEntropy (a j)) +
        L * ((1 / (n : ℝ)) * (∑ j : Fin n, a j) - (1 / (n : ℝ)) * (∑ j : Fin n, a j * b (shift j))) by ring,
        hsum_h2a, hsum_a, hsum_ab]
      dsimp only [target]; ring
    | s2 =>
      have hw : weightSum .s2 1 1 = 1 := by norm_num [weightSum, rateSum]
      rw [hw, div_one, one_mul]
      have h2 : ∀ j : Fin n, macF_S (collisionMac K) .s2 (p_disc j) (q_disc (shift j)) =
          binaryEntropy (b (shift j)) + L * (b (shift j) - a j * b (shift j)) := fun j => by
        have h := (collisionMac_MI_unifActive hKpos (ha01 j).1 (ha01 j).2
          (hb01 (shift j)).1 (hb01 (shift j)).2).2.1
        dsimp only [p_disc, q_disc, L]; rw [h]; ring
      rw [Finset.sum_congr rfl fun j _ => h2 j]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      apply le_of_eq
      rw [show (1 / (n : ℝ)) *
        ((∑ j : Fin n, binaryEntropy (b (shift j))) + L * ((∑ j : Fin n, b (shift j)) - ∑ j : Fin n, a j * b (shift j))) =
        (1 / (n : ℝ)) * (∑ j : Fin n, binaryEntropy (b (shift j))) +
        L * ((1 / (n : ℝ)) * (∑ j : Fin n, b (shift j)) - (1 / (n : ℝ)) * (∑ j : Fin n, a j * b (shift j))) by ring,
        hsum_h2b, hsum_b, hsum_ab]
      dsimp only [target]; ring
    | s12 =>
      have hw : weightSum .s12 1 1 = 2 := by norm_num [weightSum, rateSum]
      rw [hw]
      have h12 : ∀ j : Fin n, macF_S (collisionMac K) .s12 (p_disc j) (q_disc (shift j)) =
          (binaryEntropy (a j) + L * (a j - a j * b (shift j))) +
          (binaryEntropy (b (shift j)) + L * (b (shift j) - a j * b (shift j))) := fun j => by
        have h := collisionMac_MI_unifActive hKpos (ha01 j).1 (ha01 j).2
          (hb01 (shift j)).1 (hb01 (shift j)).2
        dsimp only [p_disc, q_disc, L]; rw [h.2.2, h.1, h.2.1]; ring
      rw [Finset.sum_congr rfl fun j _ => h12 j]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      apply le_of_eq
      rw [show (1 / 2) * ((1 / (n : ℝ)) *
        (((∑ j : Fin n, binaryEntropy (a j)) + L * ((∑ j : Fin n, a j) - ∑ j : Fin n, a j * b (shift j))) +
         ((∑ j : Fin n, binaryEntropy (b (shift j))) + L * ((∑ j : Fin n, b (shift j)) - ∑ j : Fin n, a j * b (shift j))))) =
        (1 / 2) * (((1 / (n : ℝ)) * (∑ j : Fin n, binaryEntropy (a j)) +
          L * ((1 / (n : ℝ)) * (∑ j : Fin n, a j) - (1 / (n : ℝ)) * (∑ j : Fin n, a j * b (shift j)))) +
         ((1 / (n : ℝ)) * (∑ j : Fin n, binaryEntropy (b (shift j))) +
          L * ((1 / (n : ℝ)) * (∑ j : Fin n, b (shift j)) - (1 / (n : ℝ)) * (∑ j : Fin n, a j * b (shift j))))) by ring,
        hsum_h2a, hsum_h2b, hsum_a, hsum_b, hsum_ab]
      dsimp only [target]; ring
  -- By `stepPhaseProfile_integral_affine`, for EVERY `|δ| ≤ α` and EVERY `S`,
  -- `target ≤ (1 / w(S)) * profileIntegral (collisionMac K) S p q δ`!
  let p := stepPhaseProfile hn_pos p_disc
  let q := stepPhaseProfile hn_pos q_disc
  have hprof_ge : target ≤ Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
      sInf { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = (1 / weightSum S 1 1) * profileIntegral (collisionMac K) S p q δ }) := by
    apply Finset.le_inf'; intro S _
    apply le_csInf
    · exact ⟨_, 0, by simp [hα0.le], rfl⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      let t : ℤ := Int.floor (δ * (n : ℝ))
      let θ : ℝ := δ * (n : ℝ) - (t : ℝ)
      have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le _)
      have hθ1 : θ ≤ 1 := (Int.fract_lt_one (δ * (n : ℝ))).le
      have hδ_eq : δ = ((t : ℝ) + θ) / (n : ℝ) := by dsimp [θ]; field_simp [hn_posR.ne']; ring
      have ht_lo : -((m : ℤ) - (r : ℤ)) ≤ t := by
        have h1 : -(α * (n : ℝ)) ≤ δ * (n : ℝ) := by nlinarith [(abs_le.mp hδ).1]
        have h2 : -((Int.ceil (α * (n : ℝ)) : ℤ) : ℝ) ≤ -(α * (n : ℝ)) := by linarith [Int.le_ceil (α * (n : ℝ))]
        have h3 : -((Int.ceil (α * (n : ℝ)) : ℤ) : ℝ) ≤ δ * (n : ℝ) := le_trans h2 h1
        have h4 : -Int.ceil (α * (n : ℝ)) ≤ t := Int.le_floor.mpr (by exact_mod_cast h3)
        omega
      have ht1_hi : t + 1 ≤ (m : ℤ) - (r : ℤ) := by
        have h1 : δ * (n : ℝ) ≤ α * (n : ℝ) := by nlinarith [(abs_le.mp hδ).2]
        have h2 : (t : ℝ) ≤ α * (n : ℝ) := le_trans (Int.floor_le _) h1
        -- If `θ = 0`, we only need `t ≤ m - r` (which holds by `hceil_le`); if `θ > 0`, `t < δ * n ≤ α * n < m - r`!
        by_cases hθz : θ = 0
        · -- Actually `t < (m - r : ℝ)` ALWAYS holds because `α * n < m - r`!
          have h3 : α * (n : ℝ) < ((m : ℤ) - (r : ℤ) : ℝ) := by
            have h1' := hr_lt_real; have h2' : (n : ℝ) = 2 * (m : ℝ) := by dsimp [n]; push_cast; rfl
            push_cast; linarith
          have h4 : (t : ℝ) < ((m : ℤ) - (r : ℤ) : ℝ) := lt_of_le_of_lt h2 h3
          have h5 : t < (m : ℤ) - (r : ℤ) := by exact_mod_cast h4
          omega
        · have h3 : α * (n : ℝ) < ((m : ℤ) - (r : ℤ) : ℝ) := by
            have h1' := hr_lt_real; have h2' : (n : ℝ) = 2 * (m : ℝ) := by dsimp [n]; push_cast; rfl
            push_cast; linarith
          have h4 : (t : ℝ) < ((m : ℤ) - (r : ℤ) : ℝ) := lt_of_le_of_lt h2 h3
          have h5 : t < (m : ℤ) - (r : ℤ) := by exact_mod_cast h4
          omega
      rw [hδ_eq, stepPhaseProfile_integral_affine (collisionMac K) S hn_pos p_disc q_disc t hθ0 hθ1]
      have hb1' := hdisc_ge S t ht_lo (by linarith)
      have hb1 : target ≤ (1 / weightSum S 1 1) * ((1 / (n : ℝ)) *
          ∑ j : Fin n, macF_S (collisionMac K) S (p_disc j) (q_disc ⟨Int.toNat (((j.val : ℤ) + t) % (n : ℤ)), by
            have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + t) (by exact_mod_cast hn_pos : (0 : ℤ) < n)
            have hnn := Int.emod_nonneg ((j.val : ℤ) + t) (by exact_mod_cast hn_pos.ne' : (n : ℤ) ≠ 0)
            exact Int.toNat_lt hnn |>.mpr hmod⟩)) := hb1'
      have hb2' := hdisc_ge S (t + 1) (by linarith) ht1_hi
      have hsum2 : (∑ j : Fin n, macF_S (collisionMac K) S (p_disc j) (q_disc (cyclicShiftEquiv hn_pos (t + 1) j))) =
          ∑ j : Fin n, macF_S (collisionMac K) S (p_disc j) (q_disc ⟨Int.toNat (((j.val : ℤ) + t + 1) % (n : ℤ)), by
            have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + t + 1) (by exact_mod_cast hn_pos : (0 : ℤ) < n)
            have hnn := Int.emod_nonneg ((j.val : ℤ) + t + 1) (by exact_mod_cast hn_pos.ne' : (n : ℤ) ≠ 0)
            exact Int.toNat_lt hnn |>.mpr hmod⟩) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 2; apply Fin.ext; dsimp [cyclicShiftEquiv]; rw [add_assoc]
      have hb2 : target ≤ (1 / weightSum S 1 1) * ((1 / (n : ℝ)) *
          ∑ j : Fin n, macF_S (collisionMac K) S (p_disc j) (q_disc ⟨Int.toNat (((j.val : ℤ) + t + 1) % (n : ℤ)), by
            have hmod := Int.emod_lt_of_pos ((j.val : ℤ) + t + 1) (by exact_mod_cast hn_pos : (0 : ℤ) < n)
            have hnn := Int.emod_nonneg ((j.val : ℤ) + t + 1) (by exact_mod_cast hn_pos.ne' : (n : ℤ) ≠ 0)
            exact Int.toNat_lt hnn |>.mpr hmod⟩)) := hsum2 ▸ hb2'
      have hrearr : ∀ (w A B : ℝ), w * ((1 - θ) * A + θ * B) = (1 - θ) * (w * A) + θ * (w * B) :=
        fun w A B => by ring
      rw [hrearr]
      nlinarith
  -- Show `profileUpperBound` is bounded above (by `log2 (2*K + 2)`) and conclude!
  have hbdd : BddAbove { R : ℝ | ∃ (p' : PhaseProfile (Fin (K + 1))) (q' : PhaseProfile (Fin (K + 1))),
      R = Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
        sInf { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = (1 / weightSum S 1 1) * profileIntegral (collisionMac K) S p' q' δ }) } := by
    refine ⟨log2 (Fintype.card (Fin (2 * K + 2)) : ℝ), ?_⟩
    rintro _ ⟨p', q', rfl⟩
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ .s1)) ?_
    have hmem0 : (1 / weightSum .s1 1 1) * profileIntegral (collisionMac K) .s1 p' q' 0 ∈
        { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = (1 / weightSum .s1 1 1) * profileIntegral (collisionMac K) .s1 p' q' δ } :=
      ⟨0, by simp [hα0.le], rfl⟩
    have hbdd_below : BddBelow { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = (1 / weightSum .s1 1 1) * profileIntegral (collisionMac K) .s1 p' q' δ } := by
      refine ⟨0, ?_⟩
      rintro _ ⟨δ, _, rfl⟩
      have hw : weightSum .s1 1 1 = 1 := by norm_num [weightSum, rateSum]
      rw [hw, div_one, one_mul]
      exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => condMutualInfo_nonneg _
    refine le_trans (csInf_le hbdd_below hmem0) ?_
    have hw : weightSum .s1 1 1 = 1 := by norm_num [weightSum, rateSum]
    rw [hw, div_one, one_mul]
    unfold profileIntegral
    have hle_pt : ∀ t : ℝ, macF_S (collisionMac K) .s1 (p'.val t) (q'.val (t + 0)) ≤
        1 + log2 (K : ℝ) := fun t => by
      have h := (collisionMac_MI_bounds hKpos (p'.val t) (q'.val (t + 0))).1
      set a' := 1 - (p'.val t).pmf 0
      set b' := 1 - (q'.val (t + 0)).pmf 0
      have ha'0 : 0 ≤ a' := by
        have := Finset.single_le_sum (fun x _ => (p'.val t).nonneg x) (Finset.mem_univ (0 : Fin (K + 1)))
        dsimp [a']; linarith [(p'.val t).sum_one]
      have ha'1 : a' ≤ 1 := by dsimp [a']; linarith [(p'.val t).nonneg 0]
      have hb'0 : 0 ≤ b' := by
        have := Finset.single_le_sum (fun x _ => (q'.val (t + 0)).nonneg x) (Finset.mem_univ (0 : Fin (K + 1)))
        dsimp [b']; linarith [(q'.val (t + 0)).sum_one]
      have hb'1 : b' ≤ 1 := by dsimp [b']; linarith [(q'.val (t + 0)).nonneg 0]
      have hh2 : binaryEntropy a' ≤ 1 := binaryEntropy_le_one ha'0 ha'1
      have hprod : a' * (1 - b') ≤ 1 := by nlinarith
      have hL_nn : 0 ≤ log2 (K : ℝ) := hL_pos.le
      nlinarith
    calc ∫ t in (0 : ℝ)..1, macF_S (collisionMac K) .s1 (p'.val t) (q'.val (t + 0))
        ≤ ∫ _t in (0 : ℝ)..1, (1 + log2 (K : ℝ)) := by
          by_cases hint : IntervalIntegrable (fun t => macF_S (collisionMac K) .s1 (p'.val t) (q'.val (t + 0))) volume 0 1
          · exact intervalIntegral.integral_mono_on (by norm_num) hint intervalIntegrable_const fun t _ => hle_pt t
          · rw [intervalIntegral.integral_undef hint, intervalIntegral.integral_const]
            simp only [sub_zero, one_smul]; linarith [hL_pos]
      _ = 1 + log2 (K : ℝ) := by simp
      _ ≤ log2 (Fintype.card (Fin (2 * K + 2)) : ℝ) := by
          rw [Fintype.card_fin]
          have h1 : (2 * K : ℝ) ≤ ((2 * K + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * K ≤ 2 * K + 2)
          have h2 : log2 (2 * (K : ℝ)) = 1 + log2 (K : ℝ) := by
            unfold log2
            rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr hKpos).ne', add_div, div_self hlog2.ne']
          rw [← h2]; unfold log2
          exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by push_cast at h1 ⊢; linarith)) hlog2.le
  have hle_sup : Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
      sInf { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = (1 / weightSum S 1 1) * profileIntegral (collisionMac K) S p q δ }) ≤
      profileUpperBound (collisionMac K) α 1 1 :=
    le_csSup hbdd ⟨p, q, rfl⟩
  linarith

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
