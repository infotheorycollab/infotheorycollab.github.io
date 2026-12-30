import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.AlignShift
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open Filter
variable {p : Noise.Tuple}

lemma strong_root (c : Chen) (d : ChoiAD) (hp : Weights p) (hn : ¬ (Pauli p hp).AD)
    (hmax : 1/2 < p 0) :
    let t := margin (Pauli p hp).choi
    let q := fun i => (1-t)*p i + t/4
    Real.sqrt (q 0) = Real.sqrt (q 1) + Real.sqrt (q 2) + Real.sqrt (q 3) := by
  let t := margin (Pauli p hp).choi
  have ht := at_margin c (Pauli p hp).choi_state (not_K d hn)
  have hh : t ∈ Set.Ioo (0:ℝ) 1 := ht.1
  have hz : f (mix (Pauli p hp).choi t) = 0 := ht.2.2.2.1
  rw [Noise.choi_rho,mix_bell] at hz
  refine root_tie (mix_weights hp (Set.Ioo_subset_Icc_self hh)) ?_ ?_ hz
  · exact fun i => add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hh.2.le) (hp.1 i)) (div_pos hh.1 (by norm_num))
  intro i
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hh.2.le)
  have hs := hp.2
  rw [Fin.sum_univ_four] at hs
  fin_cases i <;> simp <;> linarith [hp.1 1,hp.1 2,hp.1 3]

theorem align_pauli {E : Type} [Fintype E] [DecidableEq E]
    (c : Chen) (a : Axes) (d : ChoiAD) (N : Chan Bit Bit E) (hn : ¬ N.AD) :
    ∃ (p : Fin 4 → ℝ) (hp : Weights p) (L W : Fin 4 → Single),
      (∑ j, (L j)ᴴ * L j) = 1 ∧ (∀ j, (W j)ᴴ * W j = 1) ∧
      (∀ j, IsUnit (L j) ∧ (L j * (L j)ᴴ).trace = (2:ℂ)⁻¹ ∧
        ((L j)ᴴ * L j).trace = (2:ℂ)⁻¹) ∧
      (Pauli p hp).out = (fun ρ => ∑ j, W j * N.out (L j * ρ * (L j)ᴴ) * (W j)ᴴ) ∧
      ¬ (Pauli p hp).AD ∧ margin (Pauli p hp).choi = margin N.choi ∧ 1/2 < p 0 ∧
      (let t := margin N.choi
       let q := fun i => (1-t)*p i + t/4
       Real.sqrt (q 0) = Real.sqrt (q 1) + Real.sqrt (q 2) + Real.sqrt (q 3)) := by
  obtain ⟨q,hq,L,W,hl,hw,hi,he,hna,ht⟩ := reduce_regular c a d N hn
  have hf := (Noise.nonAD_iff c d hq).mp hna
  have hex : ∃ j, 1/2 < q j := by
    by_contra! h; exact hf.not_ge (Noise.small_weights hq h)
  obtain ⟨j,hj⟩ := hex
  have hp := shift_valid j hq
  have hn' : ¬ (Pauli _ hp).AD :=
    (Noise.nonAD_iff c d hp).mpr ((shift_functional j hq).trans_lt hf)
  have ht' : margin (Pauli _ hp).choi = margin N.choi := by
    rw [← ht,Noise.choi_rho,Noise.choi_rho,shift_margin c j hq]
  have hmax : 1/2 < shifted j q 0 := by rwa [shift_zero]
  refine ⟨_,hp,L,fun i => σ j * W i,hl,?_,hi,?_,hn',ht',hmax,?_⟩
  · intro i
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (σ j)ᴴ,sigma_star,sigma_sq,
      Matrix.one_mul,hw]
  · funext ρ
    rw [shift_action j hq,he,Matrix.mul_sum,Matrix.sum_mul]
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  have h := strong_root c d hp hn' hmax
  rwa [ht'] at h


open Lean in
run_cmd do
  for n in #[``strong_root, ``align_pauli] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
