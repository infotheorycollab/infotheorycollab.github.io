import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.AsymPositivityFull
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BranchTensor
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Damping
import Lean.Util.CollectAxioms

/-! The concrete depolarizing, symmetric, and erasure maps as Stinespring channels. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.SuperactivationQubitChannels
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix ComplexOrder ComplexConjugate

noncomputable section

def asymCapacityDepol (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Chan (Fin 2) (Fin 2) (Fin 4) :=
  ⟨V_depol p, V_depol_isometry hp0 hp1⟩

def asymCapacitySide : Chan (Fin 3) (Fin 2) (Fin 2) :=
  ⟨V_sym, V_sym_isometry⟩

abbrev ErasureInput := Fin 2 × Fin 4

def asymCapacityErasure : Chan ErasureInput (Option ErasureInput) (Option ErasureInput) :=
  erase ErasureInput

def asymCapacityPartner := asymCapacityErasure.tensor asymCapacitySide

theorem asymCapacityDepol_tensor_V (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (asymCapacitySide.tensor (asymCapacityDepol p hp0 hp1)).V = V_asymDepol p := rfl

variable {D A B E : Type} [Fintype D] [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq D] [DecidableEq A] [DecidableEq B] [DecidableEq E]

omit [Fintype D] in
private lemma erase_swap (r s : Option D) (x : D) :
    eraseEntry r s x = eraseEntry s r x := by
  simp only [eraseEntry, add_comm]

private lemma erase_coefficient (r s : Option D) (x y : D) :
    (∑ z, eraseEntry r z x * conj (eraseEntry s z y)) =
      match r, s with
      | some i, some j => if x = i ∧ y = j then (1 / 2 : ℂ) else 0
      | none, none => if x = y then (1 / 2 : ℂ) else 0
      | _, _ => 0 := by
  classical
  cases r <;> cases s <;>
    simp [eraseEntry, apply_ite (conj : ℂ → ℂ),
      ite_mul, mul_ite, halfAmp_sq, Finset.sum_ite_eq', ite_and, eq_comm]
  split_ifs <;> rfl

private def inputBlock (Ω : Op (D × A)) (x y : D) : Op A :=
  Matrix.of fun i j => Ω (x, i) (y, j)

omit [DecidableEq B] [DecidableEq E] in
private lemma erasure_joint_entry (N : Chan A B E) (Ω : Op (D × A))
    (r s z : Option D) (b b' : B) (e : E) :
    (((erase D).tensor N).V * Ω * ((erase D).tensor N).Vᴴ) ((r, b), (z, e)) ((s, b'), (z, e)) =
      ∑ x, ∑ y, (eraseEntry r z x * conj (eraseEntry s z y)) *
        (N.V * inputBlock Ω x y * N.Vᴴ) (b, e) (b', e) := by
  simp only [Chan.tensor, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, map_mul, Fintype.sum_prod_type, erase, inputBlock]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ y, ∑ x, ∑ j, ∑ i,
        eraseEntry r z x * N.V (b, e) i * Ω (x, i) (y, j) *
          (conj (eraseEntry s z y) * conj (N.V (b', e) j)) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_congr rfl fun i _ => by ring

theorem erasure_tensor_receiver (N : Chan A B E) (Ω : Op (D × A)) :
    ((erase D).tensor N).out Ω = erasureTensorOut N.V Ω := by
  classical
  ext ⟨r, b⟩ ⟨s, b'⟩
  have hCollect :
      ((erase D).tensor N).out Ω (r, b) (s, b') =
        ∑ x : D, ∑ y : D, (∑ z, eraseEntry r z x * conj (eraseEntry s z y)) *
          N.out (inputBlock Ω x y) b b' := by
    simp only [Chan.out, trR, Matrix.of_apply, Fintype.sum_prod_type, erasure_joint_entry]
    conv_lhs =>
      enter [2, z]
      rw [Finset.sum_comm]
      enter [2, x]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hCollect]
  simp_rw [erase_coefficient]
  change _ = erasureTensorOut N.V Ω (r, b) (s, b')
  cases r <;> cases s
  · have hBlock : (Matrix.of fun i j => ∑ d : D, Ω (d, i) (d, j)) =
        ∑ d, inputBlock Ω d d := by
      ext i j
      simp only [inputBlock, Matrix.of_apply, Matrix.sum_apply]
    simp only [erasureTensorOut, Matrix.of_apply, hBlock, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    change _ = ((1 / 2 : ℝ) : ℂ) * N.out (∑ d, inputBlock Ω d d) b b'
    rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num]
    rw [out_sum, Matrix.sum_apply, Finset.mul_sum]
  · simp [erasureTensorOut]
  · simp [erasureTensorOut]
  · simp [erasureTensorOut, inputBlock, ite_and, ite_mul, Finset.sum_ite_eq,
      eq_comm, Chan.out, trR, stinespringOut, partialTraceRight]

private lemma complement_out (N : Chan A B E) (Ω : Op A) :
    N.compl.out Ω = N.env Ω := by
  ext i j
  simp only [Chan.compl, Chan.out, Chan.env, trR, trL, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]

omit [Fintype A] [DecidableEq B] [DecidableEq E] in
private lemma chan_eq_of_V_eq {N L : Chan A B E} (h : N.V = L.V) : N = L := by
  cases N
  cases L
  cases h
  rfl

theorem erasure_tensor_environment (N : Chan A B E) (Ω : Op (D × A)) :
    ((erase D).tensor N).env Ω = erasureTensorEnv N.V Ω := by
  have hTensor : ((erase D).tensor N).compl = (erase D).tensor N.compl := by
    apply chan_eq_of_V_eq
    ext ⟨⟨r, e⟩, ⟨z, b⟩⟩ x
    simp only [Chan.compl, Chan.tensor, Matrix.of_apply, erase, erase_swap z r]
  rw [← complement_out, hTensor, erasure_tensor_receiver]
  ext ⟨r, i⟩ ⟨s, j⟩
  cases r <;> cases s <;>
    simp [erasureTensorOut, erasureTensorEnv, stinespringOut, stinespringEnv,
      Chan.compl, partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply]

end

run_cmd do
  for result in #[``asymCapacityDepol_tensor_V, ``erasure_tensor_receiver,
      ``erasure_tensor_environment] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
