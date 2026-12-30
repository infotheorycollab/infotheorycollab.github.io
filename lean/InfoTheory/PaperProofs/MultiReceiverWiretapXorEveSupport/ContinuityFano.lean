import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityProduct
import InfoTheory.Bridge.RateDistortion
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
open InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


lemma info_diff_le (P : ProbDist (A × Y × Z)) :
    mutualInfo (P.map fun t => (t.1,t.2.1)) - mutualInfo (P.map fun t => (t.1,t.2.2)) ≤
      condEntropy P.snd := by
  have h := condMutualInfo_nonneg (P.map fun t => (t.1,t.2.2,t.2.1))
  have g := shannonEntropy_map_le (fun t : A × Y × Z => (t.1,t.2.2)) P
  have hi : Function.Injective (fun t : A × Y × Z => (t.1,t.2.2,t.2.1)) := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩;simp;tauto
  have hs : Function.Injective (fun t : Y × Z => (t.2,t.1)) := Prod.swap_injective
  have he := shannonEntropy_map_injective (P.map Prod.snd) hs
  rw [map_comp_eq] at he
  unfold condMutualInfo at h
  simp only [map_comp_eq,Function.comp_def,shannonEntropy_map_injective P hi] at h
  simp only [Function.comp_def] at he
  unfold mutualInfo condEntropy
  simp only [← map_left,← map_right,map_comp_eq,Function.comp_def]
  linarith

lemma error_fano [Nonempty Y] (P : ProbDist (Y × Y)) {δ : ℝ} (h : estErrorProb P id ≤ δ) :
    condEntropy P ≤ modulus (Fintype.card Y) δ := by
  unfold modulus
  split
  next hY =>
    exact (fano_inequality P id hY).trans ((fanoFn_le_phi hY (estErrorProb_nonneg P id)
      (estErrorProb_le_one P id)).trans (phi_mono hY (estErrorProb_nonneg P id) h))
  next hY =>
    have hh : Fintype.card Y = 1 := by have := Fintype.card_pos (α := Y);omega
    simpa [hh,log2] using condEntropy_le_log2_card P

lemma product_fano [Nonempty Y] {n : ℕ} (P : ProbDist ((Fin n → Y) × (Fin n → Y)))
    {δ : ℝ} (h : ∀ i, estErrorProb (P.map fun t => (t.1 i,t.2 i)) id ≤ δ) :
    condEntropy P ≤ n * modulus (Fintype.card Y) δ := by
  apply (condEntropy_pi_le_sum n P).trans
  have e : (n:ℝ) * modulus (Fintype.card Y) δ =
      ∑ _i : Fin n, modulus (Fintype.card Y) δ := by simp
  rw [e]
  apply Finset.sum_le_sum
  intro i _
  apply (condEntropy_le_map_right _ (fun y : Fin n → Y => y i)).trans
  rw [map_comp_eq]
  exact error_fano _ (h i)

open Lean in
run_cmd do
  for n in #[``info_diff_le, ``error_fano, ``product_fano] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Continuity
end
