import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockQubitGain
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.PerturbBoundary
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

open scoped Topology
def Admissible (A D : Op (Bit × Bit)) :=
  Tie.Separable A ∧ D.trace = 0 ∧ trL D = 0 ∧
    (∀ᶠ δ : ℝ in 𝓝 0, Tie.Separable (A + (δ:ℂ) • D) ∧ (A + (δ:ℂ) • D).PosDef)

theorem bare (N : Chan X B E) (A D : Op (R × X)) :
    (0 < fisher (N.refOut A) (N.refOut D) (1/2)) →
    fisher (N.refOut A) (N.refOut D) (1/2) = fisher (N.refEnv A) (N.refEnv D) (1/2) →
    0 < recF N A D ∧ recF N A D = envF N A D := fun h e => ⟨h,e⟩

theorem untie (Y Z : Filter.Joint → Filter.Joint → ℝ)
    (P Q M T : Filter.Joint → Filter.Joint → Prop)
    (h : ∃ A D : Filter.Joint, IsState A ∧ A.PosDef ∧ Tie.Separable A ∧
      P A D ∧ Q A D ∧ Dᴴ = D ∧ D.trace = 0 ∧ D ≠ 0 ∧ trR D = 0 ∧ trL D = 0 ∧
      Tie.BellDiag A ∧ Tie.BellDiag D ∧ M A D ∧ T A D ∧
      0 < Y A D ∧ Y A D = Z A D ∧
      (∀ᶠ δ : ℝ in 𝓝 0, Tie.Separable (A + (δ:ℂ) • D) ∧ (A + (δ:ℂ) • D).PosDef)) :
    ∃ A D : Filter.Joint, IsState A ∧ A.PosDef ∧ D.IsHermitian ∧ trR D = 0 ∧
      Admissible A D ∧ 0 < Y A D ∧ Y A D = Z A D := by
  obtain ⟨A,D,ha,hf,hsep,_,_,hd,hd0,_,hz,hl,_,_,_,_,hf',he,hu⟩ := h
  exact ⟨A,D,ha,hf,hd,hz,⟨hsep,hd0,hl,hu⟩,hf',he⟩

set_option maxHeartbeats 300000 in
theorem at_root {q : Tie.Four → ℝ} (hq : Weights q) (hp : ∀ i, 0 < q i) (hr : Rooted q) :
    ∃ A D : Filter.Joint, IsState A ∧ A.PosDef ∧ D.IsHermitian ∧ trR D = 0 ∧
      Admissible A D ∧ 0 < recF (Pauli q hq) A D ∧ recF (Pauli q hq) A D = envF (Pauli q hq) A D := by
  have hs (i : Tie.Four) := Real.sqrt_pos.mpr (hp i)
  exact untie (recF (R:=Filter.Qb) (Pauli q hq)) (envF (R:=Filter.Qb) (Pauli q hq))
    (fun A _ => trR A = (2:ℂ)⁻¹ • (1:Filter.Single))
    (fun A _ => trL A = (2:ℂ)⁻¹ • (1:Filter.Single))
    (fun A _ => ((Pauli q hq).refOut A).PosDef)
    (fun A _ => ((Pauli q hq).refEnv A).PosDef)
    (Perturb.boundary hq (hs 1) (hs 2) (hs 3) hr)

set_option maxHeartbeats 450000 in
theorem perturb {p : Fin 4 → ℝ} (hp : Weights p) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hr : Rooted (fun i => (1-t)*p i + t/4)) :
    let m := ⌈1/(4*t)⌉₊
    0 < m ∧ ∃ (δ : ℝ) (hδ : δ ∈ Ioc (0:ℝ) 1) (A D : Op (Bit × Bit)),
      Witness (Pauli _ (mix_weights hp ⟨hδ.1.le,hδ.2⟩)) m A D ∧ Admissible A D := by
  obtain ⟨A,D,ha,hf,hd,hz,had,htie⟩ :=
    at_root (mix_weights hp (Ioo_subset_Icc_self ht)) (positive_mix hp ⟨ht.1,ht.2.le⟩) hr
  obtain ⟨hm,δ,hδ,hw⟩ := qubit_gain hp ht ha hf hd hz htie
  exact ⟨hm,δ,hδ,A,D,hw,had⟩

theorem Witness.two [Nonempty R] (hr : Fintype.card R = 2) {N : Chan Bit Bit (Fin 4)} (hn : (N.out 1).PosDef)
    (hp : (N.compl.out 1).PosDef) {m : ℕ} (hm : 0 < m) {A D : Op (R × Bit)}
    (h : Witness N m A D) : PositiveTwo N (copyCount m) :=
  helper (R:=R) N hr (by decide) hn hp hm h.1 h.2.1 h.2.2.1 h.2.2.2.2

theorem two_pauli {p : Fin 4 → ℝ} (hp : Weights p) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hr : Rooted (fun i => (1-t)*p i + t/4)) :
    PositiveTwo (Pauli p hp) (copyCount ⌈1/(4*t)⌉₊) := by
  obtain ⟨hm,δ,hδ,A,D,hw,_⟩ := perturb hp ht hr
  have hq := mix_weights hp ⟨hδ.1.le,hδ.2⟩
  exact transfer (Noise.depol_exact hp hq hδ rfl) (Witness.two (R:=Bit) (by decide)
    (by rw [unital];exact PosDef.one) (env_full hq (positive_mix hp hδ))
    hm hw)
end Block
open Lean in
run_cmd do
  for n in #[``Block.Admissible, ``Block.untie, ``Block.bare, ``Block.at_root, ``Block.Witness.two, ``Block.perturb, ``Block.two_pauli] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
