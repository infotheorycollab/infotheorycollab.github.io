import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.EffectiveWord
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Sampling
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory InfoTheory.Bridge Real Filter Topology
variable {α β : Type} [Fintype α] [Fintype β]
variable {n m h : ℕ} {ρ q : ℝ}
noncomputable section
open MeasureTheory InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Observation (effective bitInfo effective_replacement gaussianWord)
variable {k : ℕ} (hr : ρ ∈ Interior) (hq : q ∈ Interior)

def sampleMasks (n k : ℕ) : ProbDist (Word n) :=
  if hk : k ≤ n then
    { pmf u := (if count u = k then (masks hq n).pmf u else 0)/sliceMass hq n k
      nonneg u := div_nonneg (by split; exact (masks hq n).nonneg _;exact le_rfl)
        (slice_positive hq hk).le
      sum_one := by
        rw [← Finset.sum_div]
        exact div_self (slice_positive hq hk).ne' }
  else ProbDist.uniform

theorem sampleMasks_integral (hk : k ≤ n) (f : Word n → ℝ) :
    (∫ u, f u ∂maskSlice n k) = ∑ u, (sampleMasks hq n k).pmf u * f u := by
  rw [maskSlice_conditional hq hk,sampleMasks,dif_pos hk]
  simp only [div_mul_eq_mul_div,Finset.sum_div]

theorem sample_disintegrate (f : ℕ → Word n → ℝ) :
    (∑ a, (masks hq n).pmf a *
      ∑ u, (sampleMasks hq n (count a)).pmf u * f (count a) u) =
      ∑ u, (masks hq n).pmf u * f (count u) u := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  have he (a : Word n) :
      (masks hq n).pmf a * ((sampleMasks hq n (count a)).pmf u * f (count a) u) =
      (if count a = count u then (masks hq n).pmf a else 0) *
        ((masks hq n).pmf u / sliceMass hq n (count u) * f (count u) u) := by
    rw [sampleMasks,dif_pos (count_le a)]
    by_cases h : count a = count u
    · simp [h]
    simp [h,Ne.symm h]
  simp_rw [he,← Finset.sum_mul]
  change sliceMass hq n (count u) * _ = _
  field_simp [(slice_positive hq (count_le u)).ne']

def sliced (x : Word n) (k : ℕ) (u : Word n) : Word k :=
  if h : count u = k then h ▸ extract u x else fun _ => false

theorem sliced_count (x u : Word n) : sliced x (count u) u = extract u x := by simp [sliced]

theorem given_effective (x : Word n) (hk : k ≤ n) :
    givenLength hr hq x k = effective hr (sampleMasks hq n k) (sliced x k) := by
  classical
  have hext {P Q : ProbDist (Word k)} (h : ∀ y, P.pmf y = Q.pmf y) : P = Q := by
    cases P
    cases Q
    congr
    funext a
    exact h a
  apply hext
  intro y
  let t := fun z : Output n => if z = emit n y then (1:ℝ) else 0
  have hm := masks_first hr hq x t
  have he : (∑ v, (channel hr hq n).trans x v * t v) = (channel hr hq n).trans x (emit n y) := by
    simp [t]
  rw [he,density hr hq x hk] at hm
  apply mul_left_cancel₀ (slice_positive hq hk).ne'
  rw [hm,effective,sampleMasks,dif_pos hk]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : count u = k
  · subst k
    rw [sliced_count,if_pos rfl,← mul_assoc,mul_div_cancel₀ _ (slice_positive hq hk).ne']
    congr 1
    change ∑ v, (row hr (extract u x)).pmf v * t (emit n v) = _
    simp [t,(emit_inj hk).eq_iff]
  have hn (z : Word (count u)) : emit n z ≠ emit n y :=
    fun h' => h (emit_length (count_le u) hk z y h')
  rw [if_neg h,zero_div,zero_mul,mul_zero]
  change (masks hq n).pmf u * (∑ v, (row hr (extract u x)).pmf v * t (emit n v)) = _
  simp [t,hn]

theorem alignment_exact (x : Word n) :
    alignment hr hq x =
    ∑ u, (masks hq n).pmf u * bitInfo hr (sampleMasks hq n (count u)) (sliced x (count u)) := by
  unfold alignment
  simp_rw [fun u => given_effective hr hq x (count_le u)]
  have hs := sample_disintegrate hq (fun k u =>
    cost (row hr (sliced x k u)) (effective hr (sampleMasks hq n k) (sliced x k)))
  simp only [sliced_count] at hs
  exact hs.symm

end

run_cmd do
  for result in #[``sampleMasks_integral, ``sample_disintegrate, ``sliced_count, ``given_effective, ``alignment_exact] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
