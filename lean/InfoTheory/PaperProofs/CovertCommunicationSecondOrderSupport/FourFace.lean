import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FourDivergence

/-! The real composition slice of the four-input example and the optimal dispersion interval. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

def fourFace (L : ℝ) : Set (Fin 4 → ℝ) :=
  {b | (∀ i, 0 ≤ b i) ∧ b 0 = b 1 ∧ b 3 = 0 ∧ 2*b 0 + b 2 = L}

theorem fourNorm (b : Fin 4 → ℝ) :
    ∑ z, (∑ i, b i*fourU i z)^2/3 =
      ((∑ i, b i)+b 3)^2/24+(b 0-b 1+b 3)^2/32 := by
  norm_num [Fin.sum_univ_succ,fourU]
  ring

theorem fourSlice (b : Fin 4 → ℝ) (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, b i = 1) :
    1/24 ≤ ∑ z, (∑ i, b i*fourU i z)^2/3 ∧
    ((∑ z, (∑ i, b i*fourU i z)^2/3) = 1/24 ↔ b 3 = 0 ∧ b 0 = b 1) := by
  rw [fourNorm b,hs]
  have hv := sq_nonneg (b 0-b 1+b 3)
  refine ⟨by nlinarith [hb 3,sq_nonneg (b 3)],?_⟩
  constructor
  · intro h
    have he : b 3 = 0 := by nlinarith [hb 3,sq_nonneg (b 3)]
    refine ⟨he,?_⟩
    rw [he] at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : (b 0-b 1)^2 = 0))
  rintro ⟨h₁,h₂⟩
  rw [h₁,h₂]
  ring

theorem fourVarianceRange (L : ℝ) :
    (fun b : Fin 4 → ℝ => b 0 + b 1) '' fourFace L = Set.Icc 0 L := by
  ext x
  constructor
  · rintro ⟨b,⟨hb,he,_,hs⟩,rfl⟩
    exact ⟨add_nonneg (hb _) (hb _),by linarith [hb 2]⟩
  rintro ⟨hx,hx'⟩
  refine ⟨![x/2,x/2,L-x,0],⟨?_,rfl,rfl,?_⟩,?_⟩
  · intro i
    fin_cases i <;> norm_num <;> linarith
  · norm_num; ring
  · norm_num

theorem fourStrict {L : ℝ} (hl : 0 < L) {b : Fin 4 → ℝ} (hb : b ∈ fourFace L) :
    objective (fun i => klNats (fourQ (some i)) (fourQ none)) b < L*log 2 := by
  obtain ⟨hp,h₁,h₂,h₃⟩ := hb
  obtain ⟨he₁,he₂,he₃⟩ := fourWardenBits
  change (∑ i, b i • klNats (fourQ (some i)) (fourQ none)) < _
  simp [Fin.sum_univ_succ,h₂]
  have hs : b 0+b 1+b 2 = L := by linarith
  have hf : 0 < log 2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left
    (show klNats (fourQ (some 0)) (fourQ none) ≤ 0.057*log 2 by linarith) (hp 0),
    mul_le_mul_of_nonneg_left he₂.le (hp 1),mul_le_mul_of_nonneg_left
    (show klNats (fourQ (some 2)) (fourQ none) ≤ 0.057*log 2 by linarith) (hp 2),
    congrArg (fun x => x*log 2) hs,mul_pos hl hf]

end
open Lean in
run_cmd do
  for decl in [``fourFace,
      ``fourNorm,
      ``fourSlice,
      ``fourVarianceRange,
      ``fourStrict] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
