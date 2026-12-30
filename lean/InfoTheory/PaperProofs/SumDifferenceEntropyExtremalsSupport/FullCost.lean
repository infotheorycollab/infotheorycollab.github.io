import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Independent
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Quasi
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

open Filter
open scoped Topology

theorem full_nonneg {P : GroupPMF G} (hp : P.HasFiniteSupport) (s : Bool) :
    0 ≤ fullCost P s := by
  let A := (show P.support.Finite from hp).toFinset
  have hs : P.support ⊆ (A : Set G) := fun x hx => Set.Finite.mem_toFinset _ |>.mpr hx
  have ha : A.Nonempty := by
    by_contra h
    have hz (x) : P.pmf x = 0 := P.pmf_eq_zero_of_not_mem_support (fun hx => h ⟨x,hs hx⟩)
    have hu := P.tsum_one
    simp [hz] at hu
  have hb : BddAbove (fullRates P s) := ⟨_,fun _ hx => full_bound ha hs s _ hx⟩
  have hi : increment (!s) P ∈ fullRates P s := ⟨_,prod_couples P,increment_law _ _⟩
  have hf := P.hasFiniteEntropy_of_finite_support hp
  apply le_trans _ (le_csSup hb hi)
  cases s
  · exact sub_nonneg.mpr (entropy_conv_ge_left _ _ hf hf)
  exact minus_nonneg hf

def fullRatios (s : Bool) : Set ℝ :=
  {r | ∃ P : GroupPMF ℤ, P.HasFiniteSupport ∧ 0 < increment s P ∧
    r = fullCost P s / increment s P}

theorem full_bdd (s : Bool) : BddBelow (fullRatios s) := by
  refine ⟨0,?_⟩
  rintro r ⟨P,hp,hd,rfl⟩
  exact div_nonneg (full_nonneg hp s) hd.le

def fullExponent (s : Bool) := sInf (fullRatios s)

theorem full_lower (s : Bool) {A : Finset ℤ} (ha : A.Nonempty)
    (hd : 0 < increment s (flat A ha)) :
    fullExponent s * increment s (flat A ha) ≤
      log ((A ×ˢ A).image (label (!s))).card - log A.card := by
  have h := csInf_le (full_bdd s) (show fullCost (flat A ha) s /
      increment s (flat A ha) ∈ fullRatios s from ⟨_,flat_finite ha,hd,rfl⟩)
  refine ((le_div_iff₀ hd).mp h).trans ?_
  rw [← flat_entropy ha]
  apply csSup_le (full_nonempty (flat A ha) s)
  intro r hr
  have he (i j : DecidableEq ℤ) :
      @Finset.image _ _ i (label (!s)) (A ×ˢ A) =
      @Finset.image _ _ j (label (!s)) (A ×ˢ A) := by rw [Subsingleton.elim i j]
  have hh := full_bound ha (flat_support ha).subset s r hr
  rw [he _ Int.instDecidableEq] at hh
  exact hh

open Lean in
run_cmd do
  for n in #[``full_nonneg, ``fullRatios, ``full_bdd, ``fullExponent, ``full_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
