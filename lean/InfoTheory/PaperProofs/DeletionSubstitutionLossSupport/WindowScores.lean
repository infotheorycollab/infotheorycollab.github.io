import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.WindowTelescoping
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TriangleCost
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal
open scoped ProbabilityTheory
open Bridge
variable {b : ℕ} {T : ℝ} {u : Fin b → ℝ}
open ScalarIntegral
variable {m h k : ℕ} [NeZero b] {δ s : ℝ}

theorem psi_range (x : ℝ) : psi x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun y => ?_),?_⟩
  · have h : 0 ≤ exponent x y := by unfold exponent normalized; positivity
    exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr h))
  exact (integral_mono (integrand_int x) (integrable_const 1) fun y =>
    sub_le_self 1 (exp_pos (-exponent x y)).le).trans_eq (by simp)

theorem segment_sum (N h j : ℕ) (hj : j < h) (hh : h ≤ N) (f : ℕ → ℝ)
    (hf : ∀ i, f i ≤ 1) :
    (∑ i ∈ Finset.range N, f i) - h ≤ ∑ k ∈ Finset.range (N-h+1), f (k+j) := by
  let d := N-h+1
  have hd : j+d ≤ N := by unfold d; omega
  have he : (∑ i ∈ Finset.range N, f i) =
      (∑ i ∈ Finset.range j, f i) + (∑ k ∈ Finset.range d, f (k+j)) +
      (∑ k ∈ Finset.range (N-(j+d)), f (j+d+k)) := by
    conv_lhs => rw [← Nat.add_sub_of_le hd,Finset.sum_range_add,Finset.sum_range_add]
    simp_rw [Nat.add_comm j]
  have h₁ : (∑ i ∈ Finset.range j, f i) ≤ j :=
    (Finset.sum_le_sum fun i _ => hf i).trans_eq (by simp)
  have h₂ : (∑ k ∈ Finset.range (N-(j+d)), f (j+d+k)) ≤ (N-(j+d):ℕ) :=
    (Finset.sum_le_sum fun i _ => hf _).trans_eq (by simp)
  have h₃ : (j:ℝ) + (N-(j+d):ℕ) ≤ h := by exact_mod_cast (show j+(N-(j+d)) ≤ h by unfold d; omega)
  change _ ≤ ∑ k ∈ Finset.range d, f (k+j)
  linarith only [he,h₁,h₂,h₃]

noncomputable def psiMean (h : ℕ) := (∑ j ∈ Finset.range h, psi (j/(h:ℝ)))/(h:ℝ)

theorem score_lower (hs : 0 < s) (P : Space b m) (hh : 0 < h) (hb : h ≤ b) :
    (clipped s P - h/(b:ℝ))*psiMean h ≤
      (∑ k ∈ Finset.range (b-h+1), windowScore h s P k)/(b:ℝ) := by
  let f (n : ℕ) := clip s (P (ix b n))
  have he : (∑ i ∈ Finset.range b, f i) = ∑ i, clip s (P i) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [show f i.val = clip s (P i) by unfold f; rw [show ix b i.val = i from Fin.ext (ix_val i.isLt)]]
  unfold windowScore
  rw [← Finset.sum_div,Finset.sum_comm]
  have hu (j : ℕ) (hj : j ∈ Finset.range h) :
      ((∑ i, clip s (P i)) - h)*psi (j/(h:ℝ)) ≤
      ∑ k ∈ Finset.range (b-h+1), score h s P k j := by
    have e := segment_sum b h j (Finset.mem_range.mp hj) hb f
      (fun n => (clip_bound hs _).2)
    rw [he] at e
    unfold score
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right e (psi_range _).1
  refine le_trans ?_ (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (Finset.sum_le_sum hu) (by positivity : 0 ≤ (h:ℝ))) (by positivity : 0 ≤ (b:ℝ)))
  rw [← Finset.mul_sum,clipped,psiMean]
  exact le_of_eq (by ring)

run_cmd do
  for result in #[``psi_range, ``segment_sum, ``score_lower] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
