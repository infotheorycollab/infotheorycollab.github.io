module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Small
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Smooth
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Large
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Plancherel

/-! Normalized conclusions of the level-set argument for both Doppler
domains and the extended-support threshold obstruction. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real Filter Set

theorem normalized_limit {f : ℕ → ℝ} {c : ℝ}
    (hf : ∀ n, 0 < n → 0 ≤ f n)
    (hh : liminfGe (fun n => f n ^ 2 / (n:ℝ)) c) :
    liminfGe (fun n => f n / √(n:ℝ)) (√c) := by
  intro t ht
  by_cases h : t < 0
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact h.trans_le (div_nonneg (hf n hn) (sqrt_nonneg _))
  have hs := (lt_sqrt (le_of_not_gt h)).mp ht
  filter_upwards [hh _ hs,eventually_gt_atTop 0] with n hn hn'
  apply lt_of_pow_lt_pow_left₀ 2 (div_nonneg (hf n hn') (sqrt_nonneg _))
  rw [div_pow,sq_sqrt (Nat.cast_nonneg _)]
  exact hn

theorem full_normalized {K : ℕ} [NeZero K] :
    liminfGe (fun n => discrete K n n / √(n:ℝ)) (√(variational 2 K 1)) := by
  refine normalized_limit (fun n hn => ?_) ?_
  · let _ : NeZero n := ⟨hn.ne'⟩
    exact discrete_nonneg _
  simpa using fixed_K (K := K) (by norm_num : (0:ℝ) < 1) le_rfl

theorem dense_normalized {α : ℝ} (ha : 0 < α) (ha' : α ≤ 1)
    {Dop : ℕ → Set Circle}
    (hD : ∀ n : ℕ, 2 ≤ n → ∃ q : ℕ, ∃ _ : NeZero q, 2*n ≤ q ∧ domain q ⊆ Dop n) :
    liminfGe (fun n => dopplerTheta 2 n ⌊α*n⌋₊ (Dop n) / √(n:ℝ)) (√(variational 2 3 α)) := by
  refine normalized_limit (fun n hn => ?_) ?_
  · let _ : NeZero n := ⟨hn.ne'⟩
    let _ : Nonempty (Family 2 n) := ⟨flat 2 n⟩
    exact le_ciInf (fun F => doppler_nonneg F _ _)
  simpa using transfer_oversampled (K := 2) ha ha' hD

theorem separation {α β y x : ℝ} (ha : 0 < β) (ha' : α ≤ 1) (h : β ≤ α)
    (hb : 2*β < 4-y^2) (hx : x ∈ Ioo 0 π) (he : 0 < evenEq (4-y^2) β x)
    (ho : 0 < oddEq (4-y^2) β x) (hm : (3:ℝ)⁻¹ ≤ value (4-y^2) β x) :
    y < √(variational 2 3 α) := by
  have hh := positive_test ha ha' h hb hx he ho (by norm_num : (0:ℝ) < 3) hm
  rw [sub_sub_cancel] at hh
  apply lt_of_pow_lt_pow_left₀ 2 (sqrt_nonneg _)
  rw [sq_sqrt ((sq_nonneg _).trans hh.le)]
  exact hh

theorem extended_floor {k : ℝ} (hk : 0 < k) {w : Signals}
    (h : ‖w‖^2 < k*(pairing w).re) : π^2/4 < k ∧ 2 < π^2/4 := by
  have hh := h.trans_le (mul_le_mul_of_nonneg_left (convolution_bound w) hk.le)
  rw [← mul_assoc] at hh
  have hp : 1 < k*(4/π^2) := by
    by_contra! he
    exact hh.not_ge ((mul_le_mul_of_nonneg_right he (sq_nonneg ‖w‖)).trans_eq (one_mul _))
  constructor
  · field_simp at hp ⊢
    linarith
  nlinarith [pi_gt_three]

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
