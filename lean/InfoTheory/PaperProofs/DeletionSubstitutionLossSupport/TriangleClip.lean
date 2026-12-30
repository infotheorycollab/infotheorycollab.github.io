import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TriangleAverage
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Scalar
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open Real InfoTheory
open Quadratic (sign)
variable {m b : ℕ}

theorem triangular_linear (k : ℕ) (a c : ℝ) :
    triangular k (fun j => c-a*j) = 2*c*k^2 - a*(2*(k:ℝ)^3+k)/3 := by
  have he (n : ℕ) : ∑ j ∈ Finset.range n, (c-a*(j:ℝ)) = n*c-a*n*(n-1)/2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring
  induction k with
  | zero => simp [triangular]
  | succ k ih =>
    rw [triangular_step,ih,he]
    push_cast
    ring

theorem triangular_compare {k : ℕ} {r t : ℕ → ℝ} {c : ℝ}
    (h : ∀ j, j ≤ k → r j - c ≤ t j) :
    triangular k r - 2*c*k^2 ≤ triangular k t := by
  have he : 2*c*k^2 = triangular k (fun _ => c) := by
    simpa using (triangular_linear k 0 c).symm
  rw [he,triangular,triangular,triangular,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j hj
  rw [← mul_sub]
  have h' : (j:ℝ)+1 ≤ k := by exact_mod_cast (Finset.mem_range.mp hj)
  exact mul_le_mul_of_nonneg_left
    (by linarith [h j (Finset.mem_range.mp hj).le,h (j+1) (Finset.mem_range.mp hj)]) (by linarith)

noncomputable def a₀ : ℝ := 207/250
noncomputable def scale : ℝ := √((7/5)^3)
noncomputable def clip (s : ℝ) (P : Cell m) := min 1 (intensity s P * scale / 3)

theorem clip_bound {s : ℝ} (hs : 0 < s) (P : Cell m) : clip s P ∈ Set.Icc (0:ℝ) 1 := by
  have hi := (intensity_range hs P).1
  exact ⟨le_min (by norm_num) (by unfold scale; positivity),min_le_left _ _⟩

theorem clip_continuous (s : ℝ) : Continuous (clip (m := m) s) :=
  continuous_const.min (((intensity_continuous s).mul continuous_const).div_const _)

theorem triangular_clip (P : Cell m) {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : k ≤ m)
    (ha : (k:ℝ)*s = a₀) :
    2*(k:ℝ)^2*(1-clip s P) - 2*k ≤ triangular k (corr P) := by
  have hk' : 1 ≤ (k:ℝ) := by
    have h : k ≠ 0 := by intro e; norm_num [e,a₀] at ha
    exact_mod_cast (show 1 ≤ k by omega)
  unfold clip
  rcases le_total 1 (intensity s P * scale / 3) with h|h
  · rw [min_eq_left h]
    linarith [triangular_floor P (show k ≤ m+1 by omega)]
  rw [min_eq_right h]
  have he := triangular_compare (k := k) (r := fun j => 1-(2*intensity s P*s)*j)
    (t := corr P) (c := 0) (fun j hj => by linarith [corr_linear P hs (hj.trans hk)])
  rw [triangular_linear] at he
  obtain ⟨h₁,h₂⟩ := intensity_range hs P
  have hb : intensity s P * s ≤ 1 := (mul_le_mul_of_nonneg_right h₂ hs.le).trans_eq (inv_mul_cancel₀ hs.ne')
  have hc : 2*(k:ℝ)*s ≤ scale := by rw [mul_assoc,ha]; exact (by
    unfold a₀ scale; linarith [triangle_width])
  linarith only [he,mul_le_mul_of_nonneg_right hb (show 0 ≤ (k:ℝ) by positivity),
    mul_le_mul_of_nonneg_right hc (show 0 ≤ (k:ℝ)^2 * intensity s P by positivity),hk']

noncomputable def knotSeq (P : Cell m) (j : ℕ) := knot P ⟨min j (m+1),by omega⟩

theorem knotSeq_apply (P : Cell m) (j : Fin (m+2)) : knotSeq P j.val = knot P j := by
  unfold knotSeq
  congr 1
  exact Fin.ext (min_eq_left (show j.val ≤ m+1 by omega))

theorem triangular_projection (P : Cell m) {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : k ≤ m)
    (ha : (k:ℝ)*s = a₀) :
    a₀/2 * (1-clip s P) - (s/2 + a₀/2*(k/(m+1:ℝ))) ≤
      s/(4*k)*triangular k (knotSeq P) := by
  have h := triangular_compare (k := k) (r := corr P) (t := knotSeq P)
    (c := (k:ℝ)/(m+1)) (fun j hj => by
      let i : Fin (m+2) := ⟨j,by omega⟩
      have hi := taper_bound P i
      rw [← knotSeq_apply] at hi
      exact (sub_le_sub_left (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr hj) (by positivity : 0 ≤ (m:ℝ)+1)) _).trans hi)
  have hp : 0 < (k:ℝ) := by
    have h' : k ≠ 0 := by intro e; norm_num [e,a₀] at ha
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    h (show 0 ≤ s/(4*k) by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_right (triangular_clip P hs hk ha) _)
    (show 0 ≤ s/(4*k) by positivity))
  rw [← ha]
  exact le_of_eq (by field_simp; ring)
run_cmd do
  for result in #[``triangular_linear, ``triangular_compare, ``clip_bound, ``clip_continuous, ``triangular_clip, ``knotSeq_apply, ``triangular_projection] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
