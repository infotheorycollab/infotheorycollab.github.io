import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.SurvivorRows

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {n k m : ℕ} {ρ q : ℝ} (hr : ρ ∈ Interior) (hq : q ∈ Interior)

def emit (n : ℕ) (y : Word k) := padded n (List.ofFn y)

theorem unpack_emit (hk : k ≤ n) (y : Word k) :
    unpack (emit n y) = List.ofFn y := unpack_padded _ (by simpa using hk)

theorem emit_inj (hk : k ≤ n) : Function.Injective (fun y : Word k => emit n y) := by
  intro y z h
  have e := congrArg unpack h
  rw [unpack_emit hk,unpack_emit hk] at e
  exact List.ofFn_injective e

theorem emit_length (hk : k ≤ n) (hm : m ≤ n) (y : Word k) (z : Word m)
    (h : emit n y = emit n z) : k = m := by
  have e := congrArg unpack h
  rw [unpack_emit hk,unpack_emit hm] at e
  simpa using congrArg List.length e

theorem count_le (u : Word n) : count u ≤ n := by
  rw [← count_card,Fintype.card_subtype]
  simpa using Finset.card_filter_le Finset.univ (fun i => u i = true)

theorem output_mass (x : Word n) (hk : k ≤ n) :
    ∑ y : Word k, (channel hr hq n).trans x (emit n y) = sliceMass hq n k := by
  let f (z : Output n) : ℝ := ∑ y : Word k, if emit n y = z then 1 else 0
  have e {m : ℕ} (hm : m ≤ n) (v : Word m) :
      f (emit n v) = if m = k then 1 else 0 := by
    by_cases h : m = k
    · subst m
      simp only [f,(emit_inj hk).eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have hn (y : Word k) : emit n y ≠ emit n v := fun he => h (emit_length hk hm y v he).symm
    simp [f,h,hn]
  have h := masks_first hr hq x f
  have hl : ∑ y, (channel hr hq n).trans x y * f y =
      ∑ y : Word k, (channel hr hq n).trans x (emit n y) := by
    unfold f
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp
  rw [hl] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro u _
  change (masks hq n).pmf u * (∑ v, (row hr (extract u x)).pmf v * f (emit n v)) = _
  simp only [e (count_le u),← Finset.sum_mul,ProbDist.sum_one,one_mul]
  split <;> simp

theorem output_positive (x : Word n) (hk : k ≤ n) (y : Word k) :
    0 < (channel hr hq n).trans x (emit n y) := by
  let f (z : Output n) : ℝ := if z = emit n y then 1 else 0
  have h := masks_first hr hq x f
  have hl : ∑ z, (channel hr hq n).trans x z * f z =
      (channel hr hq n).trans x (emit n y) := by simp [f]
  rw [hl] at h
  rw [h]
  apply Finset.sum_pos'
  · intro u _
    apply mul_nonneg ((masks hq n).nonneg _)
    apply Finset.sum_nonneg
    intro v _
    apply mul_nonneg (row_pos hr _ _).le
    simp only [f]; split <;> norm_num
  refine ⟨canonical n k,Finset.mem_univ _,mul_pos ?_ ?_⟩
  · simp only [masks,InfoTheory.Bridge.iidDist,ProbDist.bernoulli]
    apply Finset.prod_pos
    intro i _
    split
    · exact hq.1
    · exact sub_pos.mpr hq.2
  have hp (v : Word k) : 0 < flipped hr v (fun z => f (padded n z)) := by
    change 0 < ∑ z, (row hr v).pmf z * f (emit n z)
    simpa [f,(emit_inj hk).eq_iff] using row_pos hr v y
  have aux : ∀ m, m = k → ∀ v : Word m, 0 < flipped hr v (fun z => f (padded n z)) := by
    rintro m rfl; exact hp
  exact aux _ (canonical_count hk) _


noncomputable def givenLength (x : Word n) (k : ℕ) : ProbDist (Word k) :=
  if hk : k ≤ n then
    { pmf := fun y => (channel hr hq n).trans x (emit n y) / sliceMass hq n k
      nonneg := fun y => div_nonneg ((channel hr hq n).nonneg _ _) (slice_positive hq hk).le
      sum_one := by
        rw [← Finset.sum_div,output_mass hr hq x hk,div_self (slice_positive hq hk).ne'] }
  else ProbDist.uniform

theorem given_pos (x : Word n) (k : ℕ) (y : Word k) : 0 < (givenLength hr hq x k).pmf y := by
  unfold givenLength
  split
  · rename_i hk
    exact div_pos (output_positive hr hq x hk y) (slice_positive hq hk)
  simp only [ProbDist.uniform]
  positivity

theorem density (x : Word n) (hk : k ≤ n) (y : Word k) :
    (channel hr hq n).trans x (emit n y) =
      sliceMass hq n k * (givenLength hr hq x k).pmf y := by
  rw [givenLength,dif_pos hk]
  simp only
  field_simp [(slice_positive hq hk).ne']


run_cmd do
  for result in #[``unpack_emit, ``emit_inj, ``emit_length, ``count_le, ``output_mass, ``output_positive, ``given_pos, ``density] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
