import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Orientation

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory InfoTheory.Bridge
variable {n : ℕ}

noncomputable def pairWeight {q : ℝ} (hq : q ∈ Interior) (p : Pair n) :=
  (masks hq n).pmf p.1 * (masks hq n).pmf p.2

theorem weight_orient {q : ℝ} (hq : q ∈ Interior) (p : Pair n) (U : Finset (Fin n)) :
    pairWeight hq (orient p U) = pairWeight hq p := by
  simp only [pairWeight,masks,iidDist,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i ∈ U <;> cases h₁ : p.1 i <;> cases h₂ : p.2 i <;>
    simp [orient,h,h₁,h₂,mul_comm]

def fiber (p : Pair n) := (singles p).powerset.image (orient p)

theorem fiber_symm {p z : Pair n} (h : z ∈ fiber p) : p ∈ fiber z := by
  obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp h
  refine Finset.mem_image.mpr ⟨leftOnly p,?_,by rw [orient_twice,orient_left]⟩
  rw [Finset.mem_powerset,orient_singles]
  exact left_subset p

theorem fiber_sum (p : Pair n) (f : Pair n → ℝ) :
    ∑ z ∈ fiber p, f z = ∑ U ∈ (singles p).powerset, f (orient p U) := by
  apply Finset.sum_image
  intro U hu V hv h
  have e := congrArg leftOnly h
  rwa [left_orient _ (Finset.mem_powerset.mp hu),left_orient _ (Finset.mem_powerset.mp hv)] at e

theorem paired_expectation {q : ℝ} (hq : q ∈ Interior) (f : Pair n → ℝ) :
    ∑ p, pairWeight hq p * f p = ∑ p, pairWeight hq p *
      ((∑ U ∈ (singles p).powerset, f (orient p U)) / 2^(singles p).card) := by
  classical
  let k (p z : Pair n) : ℝ :=
    if z ∈ fiber p then pairWeight hq p / 2^(singles p).card else 0
  have sym (p z : Pair n) : k p z = k z p := by
    by_cases h : z ∈ fiber p
    · simp only [k,if_pos h,if_pos (fiber_symm h)]
      obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp h
      rw [weight_orient,orient_singles]
    simp [k,h,show p ∉ fiber z from mt fiber_symm h]
  have he (p : Pair n) (g : Pair n → ℝ) :
      ∑ z, k p z * g z = pairWeight hq p *
        ((∑ U ∈ (singles p).powerset, g (orient p U)) / 2^(singles p).card) := by
    simp only [k,ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,← Finset.mul_sum,fiber_sum]
    ring
  calc
    _ = ∑ p, ∑ z, k p z * f p := by
      apply Finset.sum_congr rfl
      intro p _
      rw [he p (fun _ => f p)]
      simp [Finset.sum_const,Finset.card_powerset,nsmul_eq_mul]
      <;> field_simp
    _ = ∑ z, ∑ p, k z p * f p := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun p _ => by rw [sym p z]
    _ = _ := Finset.sum_congr rfl fun z _ => he z f

run_cmd do
  for result in #[``weight_orient, ``fiber_symm, ``fiber_sum, ``paired_expectation] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
