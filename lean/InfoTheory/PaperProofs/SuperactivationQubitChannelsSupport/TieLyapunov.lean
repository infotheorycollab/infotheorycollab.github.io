import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TieAlgebra
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockSolve

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open Filter



variable (b c d : ℝ)

lemma rec_solution :
    Block.K (rho (prob (amps b c d) (center b c d))) (1/2) (rho (score b c d)) =
      rho (prob (amps b c d) (direction b c d)) := by
  let z := prob (amps b c d) (center b c d)
  let y := score b c d
  have e : prob (amps b c d) (direction b c d) = (fun i => z i * y i) :=
    funext (receiver_score b c d)
  have h : (fun i => y i * z i) = (fun i => z i * y i) := funext fun i => mul_comm _ _
  change Block.K (rho z) (1/2) (rho y) = _
  rw [Block.K,rho_mul,rho_mul,h,e,← add_smul,← Complex.ofReal_add,sub_add_cancel,
    Complex.ofReal_one,one_smul]

lemma small_solution :
    Block.K (envMat (amps b c d) (center b c d)) (1/2) (smallScore b c d) =
      envMat (amps b c d) (direction b c d) := by
  ext i j
  have he := congrArg Complex.ofReal (env_score b c d i j)
  simp only [Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Finset.sum_add_distrib] at he
  simp only [Block.K,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    smallScore,envMat,Matrix.of_apply,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_div,Complex.ofReal_ofNat]
  linear_combination he / 2

lemma env_solution :
    Block.K (rep (envMat (amps b c d) (center b c d))) (1/2) (rep (smallScore b c d)) =
      rep (envMat (amps b c d) (direction b c d)) := by
  rw [← small_solution b c d]
  simp only [Block.K,rep_scale,rep_mul,rep_add]

def q (b c d : ℝ) : ℝ := ∑ i, prob (amps b c d) (direction b c d) i * score b c d i

lemma rec_value :
    ((rho (prob (amps b c d) (direction b c d)))ᴴ * rho (score b c d)).trace.re =
      q b c d := by
  rw [rho_hermitian,rho_mul,rho_trace,Complex.ofReal_re]
  rfl

lemma env_value :
    ((rep (envMat (amps b c d) (direction b c d)))ᴴ * rep (smallScore b c d)).trace.re =
      q b c d := by
  rw [rep_star,rep_mul,rep_trace,q,← equal_score]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    envMat,smallScore,Matrix.of_apply,Complex.star_def,Complex.conj_ofReal,
    ← Complex.ofReal_mul,← Complex.ofReal_sum]
  rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,← Complex.ofReal_mul,Complex.ofReal_re]

lemma q_pos {b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) : 0 < q b c d := by
  have hp := prob_pos (amp_pos hb hc hd) (data_pos hb hc hd)
  unfold q
  simp_rw [receiver_score b c d,mul_assoc,← sq]
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hp i).le (sq_nonneg _)) ?_
  exact ⟨1,Finset.mem_univ _,mul_pos (hp 1) (pow_pos (score_ne hb hc) 2)⟩

open Lean in
run_cmd do
  for n in #[``rec_solution, ``small_solution, ``env_solution, ``rec_value, ``env_value, ``q_pos] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
end
