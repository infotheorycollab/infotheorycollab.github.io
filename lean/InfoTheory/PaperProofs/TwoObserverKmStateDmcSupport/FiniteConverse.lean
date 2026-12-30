import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.SurrogateLaw
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.HullConverse

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer InfoTheory.Known.Operational
namespace Frontier
open Coupling
variable {G U V : Type} [Fintype G] [AddCommGroup G] [Fintype U] [Fintype V] {n : ℕ}

def penalty (q : ℕ) (r : ℝ) :=
  continuityCost q (Real.sqrt (Real.log 2 * (log2 q - r) / 2))

theorem finite_converse (X : ProbDist (Fin n → G)) (ν : ProbDist G)
    (u : (Fin n → G) → U) (v : Side G n → V)
    (hn : 0 < n) (hc : 2 ≤ Fintype.card G) :
    let P := joint X (iidDist ν n)
    let e := given P xval (pair (u ∘ sval) (v ∘ Prod.snd))
    let b := penalty (Fintype.card G) (shannonEntropy X / n)
    ∃ z ∈ hull ν, z.1 ≤ (log2 (Fintype.card U) + e)/n + b ∧
      z.2 ≤ (log2 (Fintype.card V) - shannonEntropy X + e)/n + b := by
  intro P e b
  let B := observedPair v
  let x := (u ∘ sval : (Fin n → G) × Side G n → U)
  let y := (v ∘ Prod.snd : (Fin n → G) × Side G n → V)
  let a := B ∘ (Prod.snd : (Fin n → G) × Side G n → Side G n)
  have ht : H P sval ≤ H P tval := by
    rw [H,H,t_law,shannonEntropy_uniform]
    exact shannonEntropy_le_log2_card _
  have h := state_cuts P sval tval xval x y (fun _ _ h => congrArg u h)
    ht (independent_input _ _)
  dsimp only at h
  rw [solve] at h
  letI : Nonempty U := ⟨u 0⟩
  letI : Nonempty V := ⟨v (0,0)⟩
  have hu : H P x ≤ log2 (Fintype.card U) := shannonEntropy_le_log2_card _
  have hv : H P y ≤ log2 (Fintype.card V) := shannonEntropy_le_log2_card _
  have hx : H P xval = shannonEntropy X := by rw [H,x_law]
  have h₁ : given P sval a ≤ log2 (Fintype.card U) + e :=
    h.1.trans (add_le_add hu le_rfl)
  have h₂ : given P sval a - given P tval a ≤ log2 (Fintype.card V) -
      shannonEntropy X + e :=
    h.2.trans (add_le_add (sub_le_sub hv hx.ge) le_rfl)
  have hcst := (sequential X ν v hn hc).2.2
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr : Real.log 2 * (n * log2 (Fintype.card G) - shannonEntropy X) / (2*n) =
      Real.log 2 * (log2 (Fintype.card G) - shannonEntropy X/n) / 2 := by field_simp
  rw [hr] at hcst
  have he : noisyEntropy ν P.snd Prod.fst B / n ≤ given P sval a / n + b := hcst
  obtain ⟨f,hf,hg⟩ := single_letter ν P.snd Prod.fst B hn
  refine ⟨_,hf,?_,?_⟩
  · exact ((div_le_div_of_nonneg_right hg hn'.le).trans he).trans
      (add_le_add (div_le_div_of_nonneg_right h₁ hn'.le) le_rfl)
  have ht' : given P.snd Prod.fst B = given P tval a := by
    rw [← map_snd_eq_snd,given_map]
    rfl
  change (f - given P.snd Prod.fst B) / n ≤ _
  rw [ht',sub_div]
  have hh := div_le_div_of_nonneg_right h₂ hn'.le
  rw [sub_div] at hh
  linarith only [hh,(div_le_div_of_nonneg_right hg hn'.le).trans he]

end Frontier

open Lean in
run_cmd do
  for n in #[``Frontier.finite_converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
