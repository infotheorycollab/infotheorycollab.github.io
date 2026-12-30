import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.Defs
import Mathlib.Algebra.Order.Floor.Semiring

/-! A logarithmic bound on the range of the critical potential over a
finite slot prefix, and a prefix length where the visit bound is small. -/

noncomputable section

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- Under the critical output bounds the potential range over slots `1,…,N`
is bounded by an additive constant plus `2 ln(N+1)`. -/
theorem exists_critical_potential_span {q c : ℝ} (hq1 : q < 1) (hc : c = aParam q)
    (p : ℕ → ℝ) (hFull : ∀ t, 1 ≤ t → 0 < p t) {b B : ℝ} (hb : 0 < b) (hB : 0 < B)
    (hOut : ∀ t : ℕ, 2 ≤ t → b * xGrid q t ≤ p t ∧
      p t ≤ B * (t : ℝ) * Real.log ((t : ℝ) + 1) * xGrid q t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N i j : ℕ), 1 ≤ i → i ≤ N → 1 ≤ j → j ≤ N →
      zPotential c p i - zPotential c p j ≤ C + 2 * Real.log ((N : ℝ) + 1) := by
  let z := zPotential c p
  have hZ (t : ℕ) (ht : 1 ≤ t) : z t = -Real.log (p t / xGrid q t) := by
    have hx : Real.log (xGrid q t) = -aParam q * (t : ℝ) := by
      unfold xGrid aParam
      rw [Real.log_pow]
      ring
    unfold z zPotential
    rw [Real.log_div (hFull t ht).ne' (xGrid_pos hq1 t).ne', hx, hc]
    ring
  let C := 2 * |z 1| + |Real.log b| + |Real.log B|
  refine ⟨C, by positivity, fun N i j hi _ hj hjN => ?_⟩
  have hN : 0 < (N : ℝ) + 1 := by positivity
  have hLog0 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
  have hTop : z i ≤ |z 1| + |Real.log b| := by
    rcases hi.eq_or_lt with rfl | hi₂
    · linarith only [le_abs_self (z 1), abs_nonneg (Real.log b)]
    · have hRatio : b ≤ p i / xGrid q i := (le_div_iff₀ (xGrid_pos hq1 i)).mpr (hOut i hi₂).1
      rw [hZ i hi]
      have hLog := Real.log_le_log hb hRatio
      linarith only [hLog, neg_le_abs (Real.log b), abs_nonneg (z 1)]
  have hLow : -z j ≤ |z 1| + |Real.log B| + 2 * Real.log ((N : ℝ) + 1) := by
    rcases hj.eq_or_lt with rfl | hj₂
    · linarith only [neg_le_abs (z 1), abs_nonneg (Real.log B), hLog0]
    · have hRatio : p j / xGrid q j ≤ B * ((N : ℝ) + 1) ^ 2 := by
        apply (div_le_iff₀ (xGrid_pos hq1 j)).mpr
        refine (hOut j hj₂).2.trans (mul_le_mul_of_nonneg_right ?_ (xGrid_pos hq1 j).le)
        have ht : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hjN
        have hLog : Real.log ((j : ℝ) + 1) ≤ (j : ℝ) := by
          simpa only [add_sub_cancel_right] using Real.log_le_sub_one_of_pos (show 0 < (j : ℝ) + 1 by positivity)
        have hProd := mul_le_mul (show (j : ℝ) ≤ (N : ℝ) + 1 by linarith only [ht])
          (show Real.log ((j : ℝ) + 1) ≤ (N : ℝ) + 1 by linarith only [hLog, ht])
          (Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ j from Nat.cast_nonneg j])) hN.le
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by rw [pow_two]; exact hProd) hB.le
      have hLog := Real.log_le_log (div_pos (hFull j hj) (xGrid_pos hq1 j)) hRatio
      rw [Real.log_mul hB.ne' (pow_pos hN _).ne', Real.log_pow, Nat.cast_ofNat] at hLog
      rw [hZ j hj, neg_neg]
      linarith only [hLog, le_abs_self (Real.log B), abs_nonneg (z 1)]
  unfold C
  change z i - z j ≤ _
  linarith only [hTop, hLow]

/-- The logarithmic potential range and the bound on long waits fit into
strictly fewer than `N/m` visits for a sufficiently long prefix. -/
theorem exists_critical_cover_cutoff {δ : ℝ} (hδ : 0 < δ) (C : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ N : ℕ, 1 ≤ N ∧ (C + 2 * Real.log ((N : ℝ) + 1)) / δ + (N : ℝ) / (4 * (m : ℝ)) + 2 <
      (N : ℝ) / (m : ℝ) := by
  let d := 4 * (m : ℝ)
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : 0 < d := mul_pos (by norm_num) hm'
  have hSmall : 0 < δ / (2 * d) := div_pos hδ (mul_pos (by norm_num) hd)
  have hLog := Real.isLittleO_log_id_atTop.def hSmall
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hLog)
  let E := (C + 2 * Real.log 2) / δ + 2
  let N := max 1 (max J (Nat.ceil (2 * (m : ℝ) * E + 1)))
  have hN : 1 ≤ N := le_max_left _ _
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNJ : J ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hLarge : 2 * (m : ℝ) * E < (N : ℝ) := by
    have h := (Nat.le_ceil (2 * (m : ℝ) * E + 1)).trans (Nat.cast_le.mpr
      ((le_max_right _ _).trans (le_max_right _ _) : Nat.ceil (2 * (m : ℝ) * E + 1) ≤ N))
    linarith only [h]
  have hLogN : Real.log (N : ℝ) ≤ δ / (2 * d) * (N : ℝ) := by
    have h : ‖Real.log (N : ℝ)‖ ≤ δ / (2 * d) * ‖(N : ℝ)‖ := hJ N hNJ
    have hAbs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, hAbs] using h)
  have hLogNext : Real.log ((N : ℝ) + 1) ≤ Real.log 2 + Real.log (N : ℝ) := by
    have h := Real.log_le_log (show 0 < (N : ℝ) + 1 by positivity)
      (show (N : ℝ) + 1 ≤ 2 * (N : ℝ) by linarith only [hN1])
    rwa [Real.log_mul (by norm_num) (zero_lt_one.trans_le hN1).ne'] at h
  have hB : (C + 2 * Real.log ((N : ℝ) + 1)) / δ ≤ (C + 2 * Real.log 2) / δ + (N : ℝ) / d := by
    have hScaled := mul_le_mul_of_nonneg_right hLogN (show (0 : ℝ) ≤ 2 by norm_num)
    have hEq : δ / (2 * d) * (N : ℝ) * 2 = ((N : ℝ) / d) * δ := by
      field_simp [hd.ne'] <;> ring
    rw [hEq] at hScaled
    have hBound := (div_le_iff₀ hδ).mpr (show
      C + 2 * Real.log ((N : ℝ) + 1) ≤ ((C + 2 * Real.log 2) / δ + (N : ℝ) / d) * δ from
      by rw [add_mul, div_mul_cancel₀ _ hδ.ne']; linarith only [hScaled, hLogNext])
    exact hBound
  have hE : E < (N : ℝ) / (2 * (m : ℝ)) :=
    (lt_div_iff₀ (mul_pos (by norm_num) hm')).mpr (by linarith only [hLarge])
  have hEq : (N : ℝ) / (2 * (m : ℝ)) + (N : ℝ) / d + (N : ℝ) / d = (N : ℝ) / (m : ℝ) := by
    unfold d
    field_simp [hm'.ne'] <;> ring
  refine ⟨N, hN, ?_⟩
  change (C + 2 * Real.log ((N : ℝ) + 1)) / δ + (N : ℝ) / d + 2 < _
  rw [← hEq]
  unfold E at hE
  linarith only [hB, hE]

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``exists_critical_potential_span, ``exists_critical_cover_cutoff] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
