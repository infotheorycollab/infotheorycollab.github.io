import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockWhite
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Matrix Set
open scoped Matrix Kronecker ComplexOrder ComplexConjugate
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
namespace Block
variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : ℕ}
variable {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
variable {R X B E : Type} [Fintype R] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq R] [DecidableEq X] [DecidableEq B] [DecidableEq E]

theorem ref_max [Nonempty X] [Nonempty R] (N : Chan X B E) (hn : (N.out 1).PosDef)
    {A D : Op (R × X)} (ha : A.PosDef) (hd : D.IsHermitian) :
    IsGreatest (scores (N.refOut A) (N.refOut D))
      (fisher (N.refOut A) (N.refOut D) (1/2)) := by
  rw [← carry_out,← carry_out]
  exact maximum (out_full _ (carry_pos N hn) ⟨ha.posSemidef,ha.eigenvalues_pos⟩)
    (out_herm _ hd)

theorem env_max [Nonempty X] [Nonempty R] (N : Chan X B E) (hn : (N.compl.out 1).PosDef)
    {A D : Op (R × X)} (ha : A.PosDef) (hd : D.IsHermitian) :
    IsGreatest (scores (N.refEnv A) (N.refEnv D))
      (fisher (N.refEnv A) (N.refEnv D) (1/2)) := by
  rw [← N.refOut_compl]
  exact ref_max _ hn ha hd

theorem score_mix (A D G : Op I) {W : Op I} (hw : W.PosSemidef)
    (hg : G.IsHermitian) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    score (((1-t:ℝ):ℂ) • A + (t:ℂ) • W) (((1-t:ℝ):ℂ) • D) G ≤
      (1-t)*score A D G := by
  rw [← score_scale,score,score,Matrix.mul_add,Matrix.add_mul,trace_add,
    Matrix.mul_smul G (t:ℂ),Matrix.smul_mul (t:ℂ),trace_smul,smul_eq_mul,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  linarith [mul_nonneg ht.1 (quadratic hw hg)]

theorem attenuate [Nonempty R] {p q : Fin 4 → ℝ} (hp : Weights p) (hq : Weights q)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (he : q = fun i => (1-t)*p i + t/4)
    {A D : Op (R × Bit)} (hs : IsState A) (ha : A.PosDef) (hd : D.IsHermitian)
    (hz : trR D = 0) :
    fisher ((Pauli q hq).refOut A) ((Pauli q hq).refOut D) (1/2) ≤
      (1-t)*fisher ((Pauli p hp).refOut A) ((Pauli p hp).refOut D) (1/2) := by
  obtain ⟨G,hg,hg'⟩ := (ref_max (Pauli q hq) (by rw [unital];exact PosDef.one) ha hd).1
  rw [← hg',dilute hp hq he A,dilute hp hq he D,erase_zero hz,smul_zero,add_zero]
  exact (score_mix _ _ _ ((Pauli white white_weights).refOut_state hs).1 hg ht).trans
    (mul_le_mul_of_nonneg_left
      ((ref_max (Pauli p hp) (by rw [unital];exact PosDef.one) ha hd).2 ⟨_,hg,rfl⟩)
      (sub_nonneg.mpr ht.2))
end Block
open Lean in
run_cmd do
  for n in #[``Block.ref_max, ``Block.env_max, ``Block.score_mix, ``Block.attenuate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
