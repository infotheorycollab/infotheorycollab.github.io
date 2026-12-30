import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RankMean
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory
variable {n k N D L R b i r : ℕ} {q t w β γ κ : ℝ}
noncomputable section

theorem floor_rank_error (hq : q ∈ Interior) {a : ℝ} (ha : 0 ≤ a) :
    |(⌊a/q⌋₊:ℝ)*q-a| ≤ 1 := by
  have h₁ := (le_div_iff₀ hq.1).mp (Nat.floor_le (div_nonneg ha hq.1.le))
  have h₂ := (div_lt_iff₀ hq.1).mp (Nat.lt_floor_add_one (a/q))
  apply abs_le.mpr
  constructor <;> linarith [hq.2]

theorem two_floor_variance (hq : q ∈ Interior) {a c d : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : |a-c| ≤ d) :
    |(⌊a/q⌋₊:ℝ)-⌊c/q⌋₊| * (q*(1-q)) ≤ (d+2)*(1-q) := by
  rw [← mul_assoc,show |(⌊a/q⌋₊:ℝ)-⌊c/q⌋₊| * q = |((⌊a/q⌋₊:ℝ)-⌊c/q⌋₊)*q| by rw [abs_mul,abs_of_pos hq.1],sub_mul]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hq.2.le)
  have h₁ := abs_le.mp (floor_rank_error hq ha)
  have h₂ := abs_le.mp (floor_rank_error hq hc)
  have h₃ := abs_le.mp hd
  apply abs_le.mpr
  constructor <;> linarith

theorem cell_position (hq : q ∈ Interior) (ht : t ∈ Set.Icc 0 1)
    (hi : |t*n*q-i*R| ≤ b) (hr : r < R) :
    |(⌊t*n⌋₊:ℝ)-⌊((i*R+r:ℕ):ℝ)/q⌋₊| * (q*(1-q)) ≤ ((R:ℝ)+b+2)*(1-q) := by
  have ht' := ht.1
  have he : t*n = t*n*q/q := by rw [mul_div_cancel_right₀ _ hq.1.ne']
  rw [he]
  apply two_floor_variance hq (mul_nonneg (by positivity) hq.1.le) (by positivity)
  push_cast
  have hh := abs_le.mp hi
  have hl : (r:ℝ) < R := by exact_mod_cast hr
  apply abs_le.mpr
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) r]

theorem grid_position (hq : q ∈ Interior) (hi : i < b)
    (hR : (b:ℝ)*R ≤ n*q) (hF : (n:ℝ)*q ≤ b*(R+1:ℝ)) :
    (i:ℝ)/b ∈ Set.Icc (0:ℝ) 1 ∧ |(i:ℝ)/b*n*q-i*R| ≤ b := by
  have hb : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have he : (i:ℝ) ≤ b := by exact_mod_cast hi.le
  refine ⟨⟨by positivity,(div_le_one hb).mpr he⟩,?_⟩
  have ha := mul_le_mul_of_nonneg_left hR (show 0 ≤ (i:ℝ)/b by positivity)
  have hc := mul_le_mul_of_nonneg_left hF (show 0 ≤ (i:ℝ)/b by positivity)
  rw [← mul_assoc,div_mul_cancel₀ _ hb.ne'] at ha
  rw [← mul_assoc _ (b:ℝ),div_mul_cancel₀ _ hb.ne'] at hc
  apply abs_le.mpr
  constructor <;> linarith

end

run_cmd do
  for result in #[``floor_rank_error, ``two_floor_variance, ``cell_position, ``grid_position] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
