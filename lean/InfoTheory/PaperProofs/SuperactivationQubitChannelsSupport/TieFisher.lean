import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TieLyapunov

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open Filter



open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

lemma scaled_solution {I : Type} [Fintype I] [DecidableEq I]
    {W D Y : Op I} (hw : W.PosDef) (hy : Block.K W (1/2) Y = D)
    {u : ℝ} (hu : 0 < u) :
    ((u:ℂ) • W).PosDef ∧
    Block.fisher ((u:ℂ) • W) ((u:ℂ) • D) (1/2) = u*(Dᴴ*Y).trace.re := by
  have hp := hw.smul (Complex.zero_lt_real.mpr hu)
  have hs : IsStrictlyPos ((u:ℂ) • W) := ⟨hp.posSemidef,hp.eigenvalues_pos⟩
  have he : Block.K ((u:ℂ) • W) (1/2) Y = (u:ℂ) • D := by
    rw [← hy,Block.K,Block.K,Matrix.smul_mul,Matrix.mul_smul,smul_add]
    exact congrArg₂ (· + ·) (smul_comm _ _ _) (smul_comm _ _ _)
  refine ⟨hp,?_⟩
  rw [Block.at_solution (Block.invertible hs (by constructor <;> norm_num)) he,
    conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
    trace_smul,smul_eq_mul,real_mul_re]

lemma prob_scale (h z : Four → ℝ) (u : ℝ) :
    prob h (fun i => u * z i) = fun i => u * prob h z i := by
  funext i
  fin_cases i <;> simp [prob] <;> ring

lemma em_scale (h z : Four → ℝ) (u : ℝ) :
    envMat h (fun i => u * z i) = (u:ℂ) • envMat h z := by
  ext i j
  simp [envMat,entry,Fin.sum_univ_four]
  ring

lemma rec_scaled {p : Four → ℝ} (hp : Weights p) (z : Four → ℝ) (u : ℝ) :
    (Pauli p hp).refOut (rho (fun i => u * z i)) = (u:ℂ) • rho (prob (amp p) z) := by
  rw [receiver,prob_scale,rho_scale]

lemma env_scaled {p : Four → ℝ} (hp : Weights p) (z : Four → ℝ) (u : ℝ) :
    (Pauli p hp).refEnv (rho (fun i => u * z i)) = (u:ℂ) • rep (envMat (amp p) z) := by
  rw [environment,em_scale,rep_scale]

theorem paired_scores {p : Four → ℝ} (hp : Weights p)
    {b c d u : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hu : 0 < u)
    (he : amp p = amps b c d) :
    let N := Pauli p hp
    let ω := rho (fun i => u * center b c d i)
    let D := rho (fun i => u * direction b c d i)
    (N.refOut ω).PosDef ∧ (N.refEnv ω).PosDef ∧
    Block.fisher (N.refOut ω) (N.refOut D) (1/2) = u*q b c d ∧
    Block.fisher (N.refEnv ω) (N.refEnv D) (1/2) = u*q b c d := by
  have hh := amp_pos hb hc hd
  have hz := data_pos hb hc hd
  obtain ⟨hr,hv⟩ := scaled_solution (rho_pd (prob_pos hh hz)) (rec_solution b c d) hu
  obtain ⟨hg,hw⟩ := scaled_solution (rep_pd (env_pd hh hz)) (env_solution b c d) hu
  rw [rec_value] at hv
  rw [env_value] at hw
  dsimp only
  rw [rec_scaled,rec_scaled,env_scaled,env_scaled,he]
  exact ⟨hr,hg,hv,hw⟩

open Lean in
run_cmd do
  for n in #[``scaled_solution, ``prob_scale, ``em_scale, ``rec_scaled, ``env_scaled, ``paired_scores] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
end
