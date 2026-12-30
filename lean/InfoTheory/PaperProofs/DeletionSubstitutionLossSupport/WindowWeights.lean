import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.IndependentDecay
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal
open scoped ProbabilityTheory
open Bridge
variable {b : ℕ} {T : ℝ} {u : Fin b → ℝ}
open ScalarIntegral
variable {m h k : ℕ} [NeZero b] {δ s : ℝ}

def ix (b : ℕ) [NeZero b] (j : ℕ) : Fin b := ⟨min j (b-1),by have := NeZero.ne b; omega⟩
theorem ix_val {j : ℕ} (hj : j < b) : (ix b j).val = j :=
  min_eq_left (show j ≤ b-1 by omega)

noncomputable def clocks (b : ℕ) (δ : ℝ) (i : Fin b) := (i.val:ℝ)*δ

theorem clocks_range (hδ : 0 < δ) (i : Fin b) :
    clocks b δ i ∈ Set.Icc 0 ((b:ℝ)*δ) :=
  ⟨mul_nonneg (by positivity) hδ.le,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) hδ.le⟩

noncomputable def weight (δ s : ℝ) (P : Space b m) (j : ℕ) (z : Fin b → ℝ) :=
  -(δ*intensity s (P (ix b j))/2) * |z (ix b j)|

noncomputable def initialWeight (δ s : ℝ) (P : Space b m) (k : ℕ) (z : Fin b → ℝ) :=
  exp (∑ j ∈ Finset.range k, weight δ s P j z)

theorem initialWeight_measurable (P : Space b m) (k : ℕ) : Measurable (initialWeight δ s P k) := by
  unfold initialWeight weight
  fun_prop

theorem weight_nonpos (hδ : 0 < δ) (hs : 0 < s) (P : Space b m) (j : ℕ) (z : Fin b → ℝ) :
    weight δ s P j z ≤ 0 := by
  have h := (intensity_range hs (P (ix b j))).1
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (abs_nonneg _)

theorem initialWeight_range (hδ : 0 < δ) (hs : 0 < s) (P : Space b m) (k : ℕ) (z : Fin b → ℝ) :
    initialWeight δ s P k z ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨exp_pos _,exp_le_one_iff.mpr (Finset.sum_nonpos fun j _ => weight_nonpos hδ hs P j z)⟩

noncomputable def differences (p : Twins b) (i : Fin b) := delta i p
noncomputable def affinity (δ s : ℝ) (P : Space b m) (k : ℕ) :=
  ∫ p, initialWeight δ s P k (differences p) ∂twins (b*δ) (clocks b δ)

theorem differences_measurable : Measurable (differences (b := b)) :=
  measurable_pi_lambda fun i => (delta i).measurable

theorem initialWeight_history (hδ : 0 < δ) (P : Space b m) (k : ℕ) (p : Twins b) :
    initialWeight δ s P k (history (clocks b δ) (ix b k) p) = initialWeight δ s P k (differences p) := by
  unfold initialWeight
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hu : clocks b δ (ix b j) ≤ clocks b δ (ix b k) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (min_le_min_right _ (Finset.mem_range.mp hj).le)) hδ.le
  rw [weight,weight,history_eval hu]
  rfl

theorem affinity_pos (hδ : 0 < δ) (hs : 0 < s) (P : Space b m) (k : ℕ) :
    0 < affinity δ s P k := by
  apply (integral_pos_iff_support_of_nonneg (fun p => (initialWeight_range hδ hs P k _).1.le)
    (bounded_integrable ((initialWeight_measurable P k).comp differences_measurable) (fun p =>
      ⟨(initialWeight_range hδ hs P k _).1.le,(initialWeight_range hδ hs P k _).2⟩))).mpr
  simp [Function.support,initialWeight,exp_ne_zero]

theorem affinity_decreasing (hδ : 0 < δ) (hs : 0 < s) (P : Space b m) :
    Antitone (affinity δ s P) := by
  have hi (j) : Integrable (fun p => initialWeight δ s P j (differences p))
      (twins (b*δ) (clocks b δ)) :=
    bounded_integrable ((initialWeight_measurable P j).comp differences_measurable) (fun p =>
      ⟨(initialWeight_range hδ hs P j _).1.le,(initialWeight_range hδ hs P j _).2⟩)
  apply antitone_nat_of_succ_le
  intro j
  apply integral_mono (hi _) (hi _)
  intro p
  simp only [initialWeight,exp_le_exp,Finset.sum_range_succ]
  exact add_le_of_nonpos_right (weight_nonpos hδ hs P j _)

theorem affinity_zero (δ s : ℝ) (P : Space b m) : affinity δ s P 0 = 1 := by
  simp [affinity,initialWeight]

run_cmd do
  for result in #[``ix_val, ``clocks_range, ``initialWeight_measurable, ``weight_nonpos, ``initialWeight_range, ``differences_measurable, ``initialWeight_history, ``affinity_pos, ``affinity_decreasing, ``affinity_zero] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
