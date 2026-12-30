import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MaskCoupling
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open MeasureTheory ProbabilityTheory Real Filter Topology InfoTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Empirical
variable {b n k m : ℕ} {δ s T q ρ : ℝ} {u : Fin b → ℝ}
noncomputable section
variable {Z : Word n → Positions b} {M : Measure (Joined n b)}
open Observation (bitInfo)

def drift (δ s : ℝ) (P : Profile.Space b m) (a d : Positions b) :=
  ∑ i, 4*δ*Profile.intensity s (P i)*|a i-d i|

theorem drift_lip (hδ : 0 ≤ δ) (hs : 0 < s) (P : Profile.Space b m)
    (a d a' d' : Positions b) :
    drift δ s P a d ≤ drift δ s P a' d' +
      (4*δ*s⁻¹*b)*(maxError (a',a)+maxError (d',d)) := by
  have he (y z : Positions b) (i : Fin b) : |y i-z i| ≤ maxError (y,z) := by
    have hp := (pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.ofLp (y-z)))).mp le_rfl i
    simpa [maxError,Real.norm_eq_abs] using hp
  have hx : (4*δ*s⁻¹*b)*(maxError (a',a)+maxError (d',d)) =
      ∑ _ : Fin b, (4*δ*s⁻¹)*(maxError (a',a)+maxError (d',d)) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [drift,drift,hx,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hl,hu⟩ := Profile.intensity_range hs (P i)
  have ht : |a i-d i| ≤ |a' i-d' i|+(maxError (a',a)+maxError (d',d)) := by
    linarith [abs_sub_le (a i) (a' i) (d i),abs_sub_le (a' i) (d' i) (d i),he a' a i,
      he d' d i,abs_sub_comm (a i) (a' i)]
  refine (mul_le_mul_of_nonneg_left ht (mul_nonneg (by positivity) hl)).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by positivity)) (add_nonneg (norm_nonneg _) (norm_nonneg _)))

theorem lower_slice (hr : ρ ∈ Interior) (hr' : ρ ≤ 1/2) (hq : q ∈ Interior)
    (hδ : 0 ≤ δ) (hs : 0 < s) (P : Profile.Space b m) (x : Word n)
    (hk : k ≤ n) (hc : CountBridge k T u Z M) (e : Word n → ℝ)
    (h : ∀ a d : Word n, count a = k → count d = k →
      drift δ s P (Z a) (Z d) ≤
        4*ρ^2*hammingDistVec (sliced x k a) (sliced x k d) + e a + e d) :
    Profile.alignment (Profile.bridge T u) id δ s P ≤
      bitInfo hr (sampleMasks hq n k) (sliced x k) + k*(22*ρ^4) +
      (∑ a, (sampleMasks hq n k).pmf a * e a)/2 +
      (2*δ*s⁻¹*b)*(∫ z, maxError (Z z.1,z.2) ∂M) := by
  haveI := hc.prob
  let g (z : Joined n b) := repair k z.1
  let d (z : Joined n b) := maxError (Z (g z),z.2)
  have hg : FiniteImage M (sampleMasks hq n k) g := hc.image hq hk
  have hz : MeasurePreserving Prod.snd M (Profile.bridge T u) := ⟨measurable_snd,hc.snd⟩
  have hd : d =ᵐ[M] (fun z => maxError (Z z.1,z.2)) := by
    filter_upwards [hc.repaired hk] with z h
    simp [d,g,h]
  have hi : Integrable d M := hc.int.congr hd.symm
  have he : Integrable (fun z => e (g z)) M :=
    (show Integrable e (M.map g) from Integrable.of_finite).comp_measurable hg.meas
  have ht := Profile.assess_lower hr hr' hδ hs P (sliced x k) hg hz (r := 0)
    (e := fun z => e (g z) + (4*δ*s⁻¹*b)*d z) (he.add (hi.const_mul _)) (fun a c => by
      refine (drift_lip hδ hs P a.2 c.2 (Z (g a)) (Z (g c))).trans ?_
      have he' := h (g a) (g c) (repair_count hk _) (repair_count hk _)
      unfold d
      linarith)
  rw [integral_add he (hi.const_mul _),integral_const_mul,integral_congr_ae hd,hg.test e] at ht
  linarith

theorem lower_compare (hr : ρ ∈ Interior) (hr' : ρ ≤ 1/2) (hq : q ∈ Interior)
    (hδ : 0 ≤ δ) (hs : 0 < s) (P : Profile.Space b m) (x : Word n)
    (C : ℕ → Measure (Joined n b)) (hc : ∀ k ≤ n, CountBridge k T u Z (C k)) (e : Word n → ℝ)
    (h : ∀ k ≤ n, ∀ a d : Word n, count a = k → count d = k →
      drift δ s P (Z a) (Z d) ≤
        4*ρ^2*hammingDistVec (sliced x k a) (sliced x k d) + e a + e d) :
    Profile.alignment (Profile.bridge T u) id δ s P ≤
      alignment hr hq x + n*q*(22*ρ^4) +
      (∑ a, (masks hq n).pmf a * e a)/2 +
      (2*δ*s⁻¹*b)*(∑ a, (masks hq n).pmf a * ∫ z, maxError (Z z.1,z.2) ∂C (count a)) := by
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    mul_le_mul_of_nonneg_left (lower_slice hr hr' hq hδ hs P x (count_le a)
      (hc _ (count_le a)) e (h _ (count_le a))) ((masks hq n).nonneg a))
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_one,one_mul,
    ← mul_assoc ((masks hq n).pmf _) _ (22*ρ^4),← mul_div_assoc,← Finset.sum_div,mul_left_comm ((masks hq n).pmf _) (2*δ*s⁻¹*b),
    ← Finset.mul_sum] at hi
  rw [alignment_exact,← sample_disintegrate hq (fun _ a => e a)]
  rw [count_mean] at hi
  exact hi

end

run_cmd do
  for result in #[``drift_lip, ``lower_slice, ``lower_compare] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
