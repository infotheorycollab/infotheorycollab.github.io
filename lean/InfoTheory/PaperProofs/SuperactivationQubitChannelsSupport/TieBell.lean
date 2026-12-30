import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TieModel

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open Filter



lemma rho_hermitian (z : Four → ℝ) : (rho z)ᴴ = rho z := by
  simp only [rho,conjTranspose_sum,bell,conjTranspose_smul,conjTranspose_mul,
    conjTranspose_conjTranspose,Complex.star_def,Complex.conj_ofReal,map_inv₀,map_ofNat]

lemma rho_marginals (z : Four → ℝ) :
    trR (rho z) = (((∑ i, z i : ℝ):ℂ)/2) • (1:Single) ∧
    trL (rho z) = (((∑ i, z i : ℝ):ℂ)/2) • (1:Single) := by
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [rho,Fin.sum_univ_four,trR,trL,bell_apply,σ,pauliI,pauliX,pauliY,pauliZ,
      Matrix.one_apply] <;> ring

lemma rho_mul (z w : Four → ℝ) : rho z * rho w = rho (fun i => z i * w i) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [rho,Fin.sum_univ_four,Matrix.mul_apply,Fintype.sum_prod_type,bell_apply,
      σ,pauliI,pauliX,pauliY,pauliZ,Matrix.one_apply] <;> ring

lemma rho_scale (r : ℝ) (z : Four → ℝ) :
    rho (fun i => r*z i) = (r:ℂ) • rho z := by
  simp only [rho,Complex.ofReal_mul,Finset.smul_sum,smul_smul]

lemma rho_add (z w : Four → ℝ) : rho (fun i => z i + w i) = rho z + rho w := by
  simp only [rho,Complex.ofReal_add,add_smul,Finset.sum_add_distrib]

lemma rho_one : rho (fun _ => 1) = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [rho,Fin.sum_univ_four,bell_apply,σ,pauliI,pauliX,pauliY,pauliZ,
      Matrix.one_apply]

lemma rho_psd {z : Four → ℝ} (hz : ∀ i, 0 ≤ z i) : (rho z).PosSemidef := by
  unfold rho
  refine posSemidef_sum _ fun i _ => ?_
  exact ((Matrix.posSemidef_self_mul_conjTranspose (bellColumn i)).smul
    (inv_nonneg.mpr (by norm_num : (0:ℂ) ≤ 2))).smul (Complex.zero_le_real.mpr (hz i))

lemma rho_pd {z : Four → ℝ} (hz : ∀ i, 0 < z i) : (rho z).PosDef := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ z Finset.univ_nonempty
  have he : rho z = (z i:ℂ) • (1:Joint) + rho (fun j => z j - z i) := by
    rw [← rho_one,← rho_scale,← rho_add]
    simp
  rw [he]
  exact (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (hz i))).add_posSemidef
    (rho_psd (fun j => sub_nonneg.mpr (hi j (Finset.mem_univ j))))

open Lean in
run_cmd do
  for n in #[``rho_hermitian, ``rho_marginals, ``rho_mul, ``rho_scale, ``rho_add, ``rho_one, ``rho_psd, ``rho_pd] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
end
