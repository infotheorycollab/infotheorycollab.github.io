import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockSplit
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

def recF (N : Chan X B E) (A D : Op (R × X)) :=
  fisher (N.refOut A) (N.refOut D) (1/2)
def envF (N : Chan X B E) (A D : Op (R × X)) :=
  fisher (N.refEnv A) (N.refEnv D) (1/2)

theorem strict_gap [Nonempty R] {p q : Fin 4 → ℝ} (hp : Weights p) (hq : Weights q)
    (hp' : ∀ i, 0 < p i) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (he : q = fun i => (1-t)*p i + t/4)
    {A D : Op (R × Bit)} (hs : IsState A) (ha : A.PosDef) (hd : D.IsHermitian)
    (hz : trR D = 0) (hf : 0 < recF (Pauli q hq) A D)
    (htie : recF (Pauli q hq) A D = envF (Pauli q hq) A D)
    {m : ℕ} (hm : (4*m+1:ℝ)*(1-t) < 4*m) :
    envF (Pauli p hp) A D < recF (Pauli p hp) A D ∧
    (4*m+1:ℝ)*envF (Pauli p hp) A D < 4*m*recF (Pauli p hp) A D := by
  have hq' : ∀ i, 0 < q i := by rw [he];exact positive_mix hp ht
  obtain ⟨r,hr,_,h⟩ := Noise.depol_rule hp hq ht he
  have hu := env_order hr h (env_full hq hq') hs D
  have hb : envF (Pauli p hp) A D ≤ envF (Pauli q hq) A D :=
    hu (env_max _ (env_full hq hq') ha hd).2 (env_max _ (env_full hp hp') ha hd).1
  have hc : recF (Pauli q hq) A D ≤ (1-t)*recF (Pauli p hp) A D :=
    attenuate hp hq ⟨ht.1.le,ht.2⟩ he hs ha hd hz
  have hx := (hb.trans_eq htie.symm).trans hc
  have hy : 0 < recF (Pauli p hp) A D :=
    pos_of_mul_pos_right (hf.trans_le hc) (sub_nonneg.mpr ht.2)
  refine ⟨hx.trans_lt (mul_lt_of_lt_one_left hy (by linarith [ht.1])),?_⟩
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right hm hy
end Block
open Lean in
run_cmd do
  for n in #[``Block.recF, ``Block.envF, ``Block.strict_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
