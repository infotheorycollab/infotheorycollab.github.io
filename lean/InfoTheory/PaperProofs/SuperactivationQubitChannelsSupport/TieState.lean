import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TieBell

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open Filter



def atom (i : Qb) : Single := Matrix.diagonal fun j => if i=j then 1 else 0

lemma atom_state (i : Qb) : IsState (atom i) := by
  refine ⟨Matrix.PosSemidef.diagonal (fun j => ?_),?_⟩
  · split <;> simp
  · simp [atom,Matrix.trace]

def even (a b : ℝ) : Four → ℝ := ![a,b,b,a]
def odd (x y : ℝ) : Four → ℝ := ![x,y,-y,-x]

set_option maxHeartbeats 1000000 in
lemma even_sep {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 2*(a+b)=1) :
    Separable (rho (even a b)) := by
  refine ⟨4,even a b,![atom 0,atom 0,atom 1,atom 1],![atom 0,atom 1,atom 0,atom 1],
    fun i => ?_,?_,fun i => ?_,fun i => ?_,?_⟩
  · fin_cases i <;> simp [even,ha,hb]
  · simp [even,Fin.sum_univ_four]; linarith
  · fin_cases i <;> exact atom_state _
  · fin_cases i <;> exact atom_state _
  · ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [rho,even,atom,Fin.sum_univ_four,bell_apply,σ,pauliI,pauliX,pauliY,pauliZ,
        Matrix.one_apply,Matrix.diagonal_apply] <;> ring

lemma even_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∀ i, 0 < even a b i := by
  intro i
  fin_cases i <;> simp [even,ha,hb]

lemma even_sum {a b : ℝ} (hs : 2*(a+b)=1) : ∑ i, even a b i = 1 := by
  simp [even,Fin.sum_univ_four]
  linarith

lemma odd_sum (x y : ℝ) : ∑ i, odd x y i = 0 := by
  simp [odd,Fin.sum_univ_four]

lemma odd_ne {x y : ℝ} (hy : 0 < y) : rho (odd x y) ≠ 0 := by
  intro hz
  have he := congrArg Matrix.trace (congrArg (fun A : Joint => A * A) hz)
  change (rho (odd x y) * rho (odd x y)).trace = ((0:Joint)*0).trace at he
  rw [rho_mul,rho_trace,Matrix.zero_mul,trace_zero,Complex.ofReal_eq_zero] at he
  simp [odd,Fin.sum_univ_four] at he
  nlinarith [sq_nonneg x]

open Lean in
run_cmd do
  for n in #[``atom_state, ``even_sep, ``even_pos, ``even_sum, ``odd_sum, ``odd_ne] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
end
