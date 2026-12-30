import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LagSignal
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.BoxCovariance
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Contraction
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open Real InfoTheory
open Quadratic (Bins)
variable {ι : Type} [Fintype ι] {m b : ℕ} {δ s : ℝ}
noncomputable section

abbrev Flat (b m : ℕ) := EuclideanSpace ℝ (Bins b m)

def taper (j : Fin (m+2)) := 1 - (j.val:ℝ)/(m+1)

theorem taper_range (j : Fin (m+2)) : taper j ∈ Set.Icc (0:ℝ) 1 := by
  have hu : (j.val:ℝ) ≤ m+1 := by exact_mod_cast (show j.val ≤ m+1 by omega)
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr hu), sub_le_self _ (by positivity)⟩

def taperMap : Flat b m →ₗ[ℝ] Plane b m where
  toFun z := WithLp.toLp 2 fun a => z (a.1,a.2.1) *
    coeff (taper a.2.1.castSucc) (taper a.2.1.succ) a.2.2
  map_add' u v := by ext; simp [add_mul]
  map_smul' a v := by ext; simp [mul_assoc]

theorem taper_norm (x : Flat b m) : ‖taperMap x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro j _
  change ∑ k, (x (i,j)*coeff (taper j.castSucc) (taper j.succ) k)^2 ≤ (x (i,j))^2
  simp only [mul_pow,← Finset.mul_sum,coeff_sq,linear_integral]
  apply mul_le_of_le_one_right (sq_nonneg _)
  obtain ⟨hl,hl'⟩ := taper_range j.castSucc
  obtain ⟨hr,hr'⟩ := taper_range j.succ
  nlinarith [mul_le_one₀ hl' hr hr']

theorem taper_divergence (p : ProbDist ι) (x : ι → Flat b m) :
    Shift.divergence p (taperMap ∘ x) ≤ Shift.divergence p x := by
  apply Observation.contracted_divergence
  intro q
  have h := taper_norm (Shift.mean q x)
  simpa only [Shift.mean,map_sum,map_smul,Function.comp_apply] using h

def plainSignal (δ s : ℝ) (P : Space b m) : Flat b m :=
  WithLp.toLp 2 fun u => √(δ*s)*pair (P u.1) 0 u.2

theorem plain_continuous (δ s : ℝ) : Continuous (plainSignal (b := b) (m := m) δ s) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro u
  exact continuous_const.mul ((pair_continuous 0 u.2).comp
    (continuous_apply (A := fun _ : Fin b => Cell m) u.1))

theorem plain_bound (hd : 0 ≤ δ) (hs : 0 ≤ s) (P : Space b m) :
    ‖plainSignal δ s P‖ ≤ √((b*δ)*((m+1)*s)) := by
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq]
  refine le_trans (b := ∑ _ : Bins b m, δ*s) (Finset.sum_le_sum ?_) ?_
  · intro u _
    change (√(δ*s)*pair (P u.1) 0 u.2)^2 ≤ _
    rw [mul_pow,sq_sqrt (mul_nonneg hd hs)]
    apply mul_le_of_le_one_right (mul_nonneg hd hs)
    simpa using pow_le_pow_left₀ (abs_nonneg _) (pair_bound (P u.1) 0 u.2) 2
  · simp only [Finset.sum_const,Finset.card_univ,Bins,Fintype.card_prod,Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)

end

run_cmd do
  for result in #[``taper_range, ``taper_norm, ``taper_divergence, ``plain_continuous, ``plain_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
