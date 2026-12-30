import Mathlib
import Lean.Util.CollectAxioms

/-! Coordinates for a labeled partition. Each local split has one
weight determined by its block total. -/

open Set Finset Matrix

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

abbrev ChartBlockSubset {N r : ℕ} (blk : Fin N → Fin r) (m : Fin r) :=
  {T : Finset (Fin N) // T.Nonempty ∧ ∀ i ∈ T, blk i = m}

abbrev ChartActiveSet {r : ℕ} (m : Fin r) :=
  {B : Finset (Fin r) // m ∈ B}

abbrev ChartFreeUser {N r : ℕ} {blk : Fin N → Fin r} {m : Fin r}
    (T : ChartBlockSubset blk m) :=
  {i : Fin N // i ∈ T.val.erase (T.val.min' T.property.1)}

abbrev ChartSplitCoordinate {N r : ℕ} (blk : Fin N → Fin r) :=
  Σ m : Fin r, Σ T : ChartBlockSubset blk m, ChartActiveSet m × ChartFreeUser T

abbrev ChartParameterIndex {N r : ℕ} (blk : Fin N → Fin r) :=
  Fin N ⊕ ({p : Fin r × Fin r // p.1 ≠ p.2} ⊕ ChartSplitCoordinate blk)

abbrev ChartParameters {N r : ℕ} (blk : Fin N → Fin r) :=
  ChartParameterIndex blk → ℝ

variable {N r : ℕ} {blk : Fin N → Fin r}

def chartDiagonal (θ : ChartParameters blk) (i : Fin N) : ℝ := θ (.inl i)

def chartCoupling (θ : ChartParameters blk) (m n : Fin r) : ℝ :=
  if h : m = n then 1 else θ (.inr (.inl ⟨(m,n),h⟩))

def chartPrincipal (θ : ChartParameters blk) (B : Finset (Fin r)) :
    Matrix B B ℝ := fun m n => chartCoupling θ m n

/-- Cramer's rule for the normalized block total. -/
def chartBlockTotal (θ : ChartParameters blk) (B : Finset (Fin r)) (m : B) : ℝ :=
  Matrix.cramer (chartPrincipal θ B) (fun _ => 1) m / (chartPrincipal θ B).det

def chartFreeWeight (θ : ChartParameters blk) {m : Fin r} (T : ChartBlockSubset blk m)
    (B : ChartActiveSet m) (i : ChartFreeUser T) : ℝ :=
  θ (.inr (.inr ⟨m,T,B,i⟩))

def chartWeight (θ : ChartParameters blk) {m : Fin r} (T : ChartBlockSubset blk m)
    (B : ChartActiveSet m) (i : Fin N) : ℝ :=
  if hi : i ∈ T.val.erase (T.val.min' T.property.1) then chartFreeWeight θ T B ⟨i,hi⟩
  else chartBlockTotal θ B.val ⟨m,B.property⟩ - ∑ j : ChartFreeUser T, chartFreeWeight θ T B j

def chartBlockSlice (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S) : ChartBlockSubset blk (blk i) :=
  ⟨S.filter (fun j => blk j = blk i), ⟨⟨i, mem_filter.mpr ⟨hi,rfl⟩⟩,
    fun _ hj => (mem_filter.mp hj).2⟩⟩

def chartBlocks (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S) : ChartActiveSet (blk i) :=
  ⟨S.image blk, mem_image_of_mem _ hi⟩

def chartMarginal (θ : ChartParameters blk) (S : Finset (Fin N)) (i : Fin N) : ℝ :=
  if hi : i ∈ S then
    chartWeight θ (chartBlockSlice (blk := blk) S i hi) (chartBlocks (blk := blk) S i hi) i /
      chartDiagonal θ i
  else 0

theorem chartWeight_sum (θ : ChartParameters blk) {m : Fin r} (T : ChartBlockSubset blk m)
    (B : ChartActiveSet m) :
    ∑ i ∈ T.val, chartWeight θ T B i = chartBlockTotal θ B.val ⟨m,B.property⟩ := by
  let j := T.val.min' T.property.1
  let U := T.val.erase j
  have hj : j ∈ T.val := min'_mem T.val T.property.1
  have he : ∑ i ∈ U, chartWeight θ T B i = ∑ i : U, chartFreeWeight θ T B i := by
    rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro i _
    simp only [chartWeight, dif_pos i.property, U, j]
  have hfirst : chartWeight θ T B j =
      chartBlockTotal θ B.val ⟨m,B.property⟩ - ∑ i : U, chartFreeWeight θ T B i := by
    simp [chartWeight, j, U]
  rw [← Finset.sum_erase_add _ _ hj, he, hfirst]
  ring

theorem chartBlockTotal_solves (θ : ChartParameters blk) (B : Finset (Fin r))
    (hdet : (chartPrincipal θ B).det ≠ 0) :
    (chartPrincipal θ B).mulVec (chartBlockTotal θ B) = fun _ => 1 := by
  let M := chartPrincipal θ B
  have heq : chartBlockTotal θ B = M.det⁻¹ • Matrix.cramer M (fun _ => 1) := by
    funext m
    simp [chartBlockTotal, M, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [heq, Matrix.mulVec_smul, Matrix.mulVec_cramer]
  rw [smul_smul, inv_mul_cancel₀ hdet, one_smul]

open Lean Elab Command in
run_cmd do
  for n in [``chartWeight_sum, ``chartBlockTotal_solves, ``chartMarginal] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
