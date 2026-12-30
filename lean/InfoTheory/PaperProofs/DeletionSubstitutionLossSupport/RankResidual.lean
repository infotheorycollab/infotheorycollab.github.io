import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Tally
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory
variable {m n : ℕ}
noncomputable section

def residual (y : Word n) (a j : ℕ) (b : Bool) :=
  tally y a - tally y j - ((a:ℝ)-j)*(if b then 1 else 0)

theorem residual_comm (y : Word n) (a j : ℕ) (b : Bool) :
    residual y a j b = -residual y j a b := by
  unfold residual
  ring

theorem residual_forward (y : Word n) (j L : ℕ) (b : Bool) :
    |residual y (j+L) j b| ≤ ∑ i ∈ Finset.range L, gap (bit y (j+i)) b := by
  rw [residual,tally_add,Nat.cast_add,add_sub_cancel_left]
  rw [show (L:ℝ)*(if b then 1 else 0) =
    (∑ _ ∈ Finset.range L, if b then (1:ℝ) else 0) by simp,← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  cases hy : bit y (j+i) <;> cases b <;> norm_num [gap]

theorem residual_le (y : Word n) (a j : ℕ) (b : Bool) :
    |residual y a j b| ≤ |(a:ℝ)-j| := by
  have h (r d : ℕ) : |residual y (r+d) r b| ≤ (d:ℝ) := by
    apply (residual_forward y r d b).trans
    simpa using Finset.sum_le_sum (s := Finset.range d)
      (fun i _ => (gap_bound (bit y (r+i)) b).2)
  rcases le_total j a with ha|ha
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ha
    simpa using h j d
  rw [residual_comm,abs_neg,abs_sub_comm]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ha
  simpa using h a d

def twoSided (y : Word n) (D j : ℕ) (b : Bool) :=
  (∑ i ∈ Finset.range D, gap (bit y (j+i)) b) +
    ∑ i ∈ Finset.range D, gap (bit y (j-(i+1))) b

theorem residual_short (y : Word n) {a j D : ℕ} (ha : a ≤ j+D) (hj : j ≤ a+D) (b : Bool) :
    |residual y a j b| ≤ twoSided y D j b := by
  unfold twoSided
  rcases le_total j a with hl|hl
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
    exact le_add_of_le_of_nonneg ((residual_forward y j d b).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ => (gap_bound _ _).1))) (Finset.sum_nonneg fun _ _ => (gap_bound _ _).1)
  rw [residual_comm,abs_neg]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
  apply le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => (gap_bound _ _).1)
  refine (residual_forward y a d b).trans ?_
  rw [← Finset.sum_range_reflect (fun i => gap (bit y (a+i)) b) d]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by omega : d ≤ D)) (fun _ _ _ => (gap_bound _ _).1))
  apply Finset.sum_le_sum
  intro i hi
  have := Finset.mem_range.mp hi
  exact le_of_eq (by congr 2; omega)

theorem residual_estimate (y : Word n) (a j D : ℕ) (b : Bool) (hD : 0 < D) :
    |residual y a j b| ≤ twoSided y D j b + ((a:ℝ)-j)^2/D := by
  rcases le_or_gt |(a:ℝ)-j| D with h|h
  · obtain ⟨h₁,h₂⟩ := abs_le.mp h
    have ha : (a:ℝ) ≤ j+D := by linarith
    have hj : (j:ℝ) ≤ a+D := by linarith
    exact le_add_of_le_of_nonneg (residual_short y (by exact_mod_cast ha) (by exact_mod_cast hj) b)
      (by positivity)
  apply le_add_of_nonneg_of_le
  · exact add_nonneg (Finset.sum_nonneg fun _ _ => (gap_bound _ _).1)
      (Finset.sum_nonneg fun _ _ => (gap_bound _ _).1)
  refine (residual_le y a j b).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  exact (mul_le_mul_of_nonneg_left h.le (abs_nonneg _)).trans_eq (by rw [← sq,sq_abs])

end

run_cmd do
  for result in #[``residual_comm, ``residual_forward, ``residual_le, ``residual_short, ``residual_estimate] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
