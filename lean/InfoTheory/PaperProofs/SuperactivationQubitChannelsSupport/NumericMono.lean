import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.RationalDepol
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.UniversalRate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
open Set
lemma post_weights {p r : ℝ} (hp : p ∈ Icc 0 (1/4 : ℝ))
    (hr : r ∈ Icc 0 (1/4 : ℝ)) (hpr : p ≤ r) :
    ∃ q, Weights q ∧ BranchRule (depol r hr) (depol p hp) (Noise.rootBranch q) σ := by
  have hd : 0 < 3-4*p := by linarith [hp.2]
  let t := 3*(r-p)/(3-4*p)
  have ht : t ∈ Icc 0 (1/4 : ℝ) := by
    refine ⟨div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hpr)) hd.le,?_⟩
    rw [show t = 3*(r-p)/(3-4*p) by rfl,div_le_iff₀ hd]
    linarith [hp.1,hr.2]
  refine ⟨_,depolWeights_spec t ht,Noise.rule_post (depolWeights_spec p hp)
    (depolWeights_spec t ht) (depolWeights_spec r hr) ?_⟩
  have e : (3-4*p)*t = 3*(r-p) := mul_div_cancel₀ _ hd.ne'
  funext i
  fin_cases i <;> simp [Noise.conv,depolWeights]
  · linear_combination - e/3
  all_goals linear_combination e/9

lemma side_depol_mono {p r : ℝ} (hp : p ∈ Icc 0 (1/4 : ℝ))
    (hr : r ∈ Icc 0 (1/4 : ℝ)) (hpr : p ≤ r) {d : ℕ} [NeZero d]
    (M : Matrix (Bit × Twin d) Bit ℂ) (hm : Pure M) :
    coh (post (depol r hr) (twinSide d) M) ≤ coh (post (depol p hp) (twinSide d) M) := by
  obtain ⟨q,hq,hh⟩ := post_weights hp hr hpr
  let L : Chan (Twin d) (Fin d) (Fin d) := ⟨1,by simp⟩
  have hw : ∀ j, (σ j)ᴴ * σ j = 1 := fun j => by rw [sigma_star,sigma_sq]
  have hi := branch_ic _ _ _ _ (branch_tensor _ _ _ _ hh L) (carry_unit σ hw) M
  have he (j : Fin 4) : carry (Twin d) (Noise.rootBranch q) j * (M*Mᴴ) *
      (carry (Twin d) (Noise.rootBranch q) j)ᴴ = (q j:ℂ) • (M*Mᴴ) := by
    rw [carry,Noise.rootBranch,smul_kronecker,one_kronecker_one,conjTranspose_smul,
      Complex.star_def,Complex.conj_ofReal,conjTranspose_one,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_smul,Matrix.mul_one,smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt (hq.1 j)]
  change coh (((depol r hr).tensor L).V * M) ≤ coh (((depol p hp).tensor L).V * M)
  rw [← Chan.coherent,← Chan.coherent]
  refine hi.trans_eq ?_
  calc
    _ = ∑ j, q j * ((depol p hp).tensor L).ic (M*Mᴴ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [he,Chan.ic_smul _ hm.state (hq.1 j)]
    _ = _ := by rw [← Finset.sum_mul,hq.2,one_mul]

open Lean in
run_cmd do
  for n in #[``post_weights, ``side_depol_mono] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
