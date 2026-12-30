import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Completion
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BranchExact
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {A B C D X Y E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq X] [DecidableEq Y] [DecidableEq E] [DecidableEq F]
variable (N : Chan X B E)

lemma copies_choi (n : ℕ) : copies N.choi n = (N.power n).choi := by
  ext ⟨x,b⟩ ⟨y,c⟩
  rw [copies_apply]
  simp only [Chan.choi,Chan.power,Matrix.of_apply,map_prod,← Finset.prod_mul_distrib,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Finset.prod_div_distrib,
    Finset.prod_const,Finset.card_univ]
  exact congrArg (· / (Fintype.card X : ℂ)^n) (Fintype.prod_sum (κ:=fun _ : Fin n => E)
    (fun t e => N.V (b t,e) (x t) * conj (N.V (c t,e) (y t))))

lemma alice_entry (K : Op X) (ρ : Op (X × B)) (x y : X) (b c : B) :
    alice K ρ (x,b) (y,c) = ∑ z, ∑ t, K x t * ρ (t,b) (z,c) * conj (K y z) := by
  simp [alice,Matrix.mul_apply,Matrix.one_apply,apply_ite star,Fintype.sum_prod_type,
    ite_mul,mul_ite,← Finset.ite_sum_zero,Finset.sum_mul]

lemma alice_choi (K : Op X) :
    alice K N.choi = (((Fintype.card X:ℝ)⁻¹ : ℝ) : ℂ) • jointR (N.V * Kᵀ) := by
  ext ⟨x,b⟩ ⟨y,c⟩
  rw [alice_entry]
  simp only [Chan.choi,jointR,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    transpose_apply,map_sum,map_mul,div_eq_mul_inv,Complex.ofReal_inv,Complex.ofReal_natCast,
    Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

lemma cond_choi (K : Op X) :
    conditional (alice K N.choi) =
      (Fintype.card X:ℝ)⁻¹ * N.ic (Kᵀ * (Kᵀ)ᴴ) := by
  rw [alice_choi,cond_smul (joint_pos _) (by positivity),Chan.coherent,coh_jointR]
  rfl

lemma post_choi [Nonempty X] :
    (∃ K : Op X, 0 < conditional (alice K N.choi)) ↔ 0 < N.Q1 := by
  have hd : 0 < (Fintype.card X:ℝ)⁻¹ := by positivity
  constructor
  · rintro ⟨K,hk⟩
    rw [cond_choi] at hk
    have hz : Kᵀ * (Kᵀ)ᴴ ≠ 0 := by
      intro e
      have ho : N.out 0 = 0 := by ext; simp [Chan.out,trR]
      have he : N.env 0 = 0 := by ext; simp [Chan.env,trL]
      simp [e,Chan.ic,ho,he,S_zero] at hk
    obtain ⟨ρ,hρ,_,ht,h⟩ := scale_state (posSemidef_self_mul_conjTranspose _) hz
    rw [h,N.ic_smul hρ ht.le] at hk
    exact (pos_of_mul_pos_right (pos_of_mul_pos_right hk hd.le) ht.le).trans_le (N.ic_le_Q1 hρ)
  intro h
  by_contra! ht
  apply h.not_ge
  apply N.Q1_le
  intro ρ hρ
  specialize ht (rootState ρ)ᵀ
  rw [cond_choi,transpose_transpose,rootState_eq hρ] at ht
  exact nonpos_of_mul_nonpos_right ht hd

theorem distills_choi [Nonempty X] : OneWay N.choi ↔ 0 < N.Q := by
  rw [distills_iff N.choi_state]
  constructor
  · rintro ⟨n,hn,h⟩
    rw [copies_choi,post_choi] at h
    exact (div_pos h (by positivity : 0 < (n : ℝ))).trans_le (N.block_le_Q hn)
  intro h
  by_contra! he
  apply h.not_ge
  apply N.Q_le
  intro n hn
  have hb : ¬ ∃ K, 0 < conditional (alice K (copies N.choi n)) := fun hk => he ⟨n,hn,hk⟩
  rw [copies_choi,post_choi] at hb
  exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp hb) (by positivity)


open Lean in
run_cmd do
  for n in #[``copies_choi, ``alice_entry, ``alice_choi, ``cond_choi, ``post_choi, ``distills_choi] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
