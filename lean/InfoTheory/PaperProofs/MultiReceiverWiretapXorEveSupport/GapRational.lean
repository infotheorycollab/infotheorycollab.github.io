import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapJoint
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapPerturb
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
open InfoTheory.Bridge Filter Topology
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


open Reduction

theorem rational_instance (ε : ℚ) (hp : 0 < ε) (hu : ε < 1) (δ : ℝ) (hd : 0 < δ)
    (hy : (1-(ε:ℝ))/2 + (ε:ℝ)/12 ≤ YAG (reveal Prod.fst) (reveal Prod.snd)
      (eve (q:=2) (by decide) ε (⟨by exact_mod_cast hp.le,by exact_mod_cast hu.le⟩))) :
    ∃ W : DMC (Letter 2) ((Fin 2 → Fin 2) × Alphabet 2), (PositiveRows W ∧ RationalRows W) ∧
      CEG (project W (fun y => y.1 0)) (project W (fun y => y.1 1)) (project W Prod.snd) ≤ 1/4+δ ∧
      (1-(ε:ℝ))/2 + (ε:ℝ)/12 - δ ≤
      YAG (project W (fun y => y.1 0)) (project W (fun y => y.1 1)) (project W Prod.snd) := by
  have hq : 2 ≤ (2:ℕ) := le_rfl
  have hr : (ε:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by exact_mod_cast hp.le,by exact_mod_cast hu.le⟩
  let E := eve hq ε hr
  let V : Fin 2 → DMC (Letter 2) (Fin 2) := fun i =>
    if i = 0 then reveal Prod.fst else reveal Prod.snd
  have hv : ∀ i, RationalRows (V i) := by
    intro i;unfold V;split <;> exact reveal_rat _
  let P := product (D := fun _ : Fin 2 => Fin 2) V E
  have hrp : RationalRows P := product_rat (D := fun _ : Fin 2 => Fin 2) V E hv (eve_rat hq ε hr)
  obtain ⟨t,hs,ht⟩ := select_weight hq ε hr (by exact_mod_cast hp) hd
  obtain ⟨h₁,h₂⟩ := perturb hq ε hr t hs
  obtain ⟨h₃,h₄,_⟩ := positive_receiver P hrp t
  refine ⟨noisy P t,⟨h₄,h₃⟩,?_⟩
  unfold P
  rw [noisy_receiver,noisy_receiver,noisy_eve]
  have he : log2 (↑(2:ℕ)) = 1 := by
    norm_num [log2,Real.log_pos (by norm_num : (1:ℝ)<2) |>.ne']
  rw [he] at h₁
  exact ⟨h₁.trans (add_le_add_right ht.le _),
    (sub_le_sub hy ht.le).trans (sub_le_comm.mp (abs_le.mp h₂).2)⟩

open Lean in
run_cmd do
  for n in #[``rational_instance] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
end
