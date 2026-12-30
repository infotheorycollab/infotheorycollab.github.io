import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Aligned

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ.Bases
open Set Matrix Spectral TwoBasis
open scoped Classical Matrix ComplexConjugate
variable {d : ℕ} [NeZero d] (a : Bases (Fin 2) d)

lemma mub_match (hm : a.MUB) : a.Match (Equiv.refl _) (1/d) := by
  intro j
  simpa using hm 0 1 (by decide) j j

lemma qubit_match (u : Bases (Fin 2) 2) {μ : ℝ} (h : u.Peak μ) :
    ∃ π : Equiv.Perm (Fin 2), u.Match π μ := by
  let M := (u.A 0)ᴴ * u.A 1
  have hr : M * Mᴴ = 1 := by
    unfold M
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (u.A 1),u.rows,Matrix.mul_one,u.cols]
  have hc : Mᴴ * M = 1 := by
    unfold M
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (u.A 0),u.rows,Matrix.mul_one,u.cols]
  let b (i j) := conj (M i j) * M i j
  have hrow : b 0 0 + b 0 1 = 1 := by
    simpa [Matrix.mul_apply,Fin.sum_univ_two,b,mul_comm] using congrFun (congrFun hr 0) 0
  have hcol (i : Fin 2) : b 0 i + b 1 i = 1 := by
    simpa [Matrix.mul_apply,Fin.sum_univ_two,b] using congrFun (congrFun hc i) i
  have hx : b 0 0 = b 1 1 := add_right_cancel
    (hrow.trans ((hcol 1).symm.trans (add_comm _ _)))
  have hy : b 0 1 = b 1 0 := add_left_cancel (hrow.trans (hcol 0).symm)
  have hmain (z : b 0 0 = (μ:ℂ)) : u.Match (Equiv.refl _) μ := by
    intro i
    fin_cases i
    · exact z
    · exact hx.symm.trans z
  have hoff (z : b 0 1 = (μ:ℂ)) : u.Match (Equiv.swap 0 1) μ := by
    intro i
    fin_cases i
    · exact z
    · exact hy.symm.trans z
  obtain ⟨i,j,hij⟩ := h.2
  change b i j = (μ:ℂ) at hij
  fin_cases i <;> fin_cases j
  · exact ⟨_,hmain hij⟩
  · exact ⟨_,hoff hij⟩
  · exact ⟨_,hoff (hy.trans hij)⟩
  · exact ⟨_,hmain (hx.trans hij)⟩

theorem marton_optimum (c : CodingLaws a.channel) (b : Bounds)
    (hp : productLaw (X:=Fin 2 × Fin d))
    (hr : ∀ (A : Type) [Fintype A] (p : ProbDist A), RegisterLaws p)
    (k : ∀ (A : Type) [Fintype A] (p : ProbDist A), ProductRegisters p)
    (ht : UniformFlag (Fin 2) (Fin d))
    {μ : ℝ} (hm : μ ∈ Icc (0:ℝ) 1) (ha : a.Peak μ)
    {π : Equiv.Perm (Fin d)} (h : a.Match π μ) :
    IsGreatest (sums (marton a.channel)) (log2 d + (Real.log 2 - g μ) / Real.log 2) := by
  refine ⟨a.aligned_marton h hm ht c (k _ _) (k _ _),?_⟩
  rintro _ ⟨r,hx,rfl⟩
  rw [← a.gamma c hm ha]
  exact marton_upper a.channel ⟨c.entropy,hp,bounded_gaps c b⟩ hr (b.output a.channel) hx

open Lean in
run_cmd do
  for n in #[``mub_match,``qubit_match,``marton_optimum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ.Bases
end
