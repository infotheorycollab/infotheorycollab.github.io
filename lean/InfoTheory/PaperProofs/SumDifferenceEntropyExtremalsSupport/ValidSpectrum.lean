import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Affine
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.OptimumRatio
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


def definedRatios (G : Type) [AddCommGroup G] (q : Weight) : Set ℝ :=
  {r | ∃ P : GroupPMF G, AtMass q P ∧ 0 < minus P ∧ r = rho P}

theorem quarter_valid (q : Weight) (hp : 0 < q.val) (hq : q.val ≤ 1/4) :
    spectrum G q = definedRatios G q := by
  ext r
  constructor
  · rintro ⟨P,h,rfl⟩
    obtain ⟨a,ha⟩ := h.2.1
    have hz : (shift a P).pmf 0 = 1-q.val := by simp [shift,ha]
    obtain ⟨R,hr,hz,he⟩ := center q hp (shift_finite a h.1) hz
    have hm := (all_orders q hp hq hr hz).1
    rw [← he,minus,reflect_shift,shift_conv,shift_entropy,shift_entropy] at hm
    exact ⟨P,h,hm,rfl⟩
  rintro ⟨P,h,_,rfl⟩
  exact ⟨P,h,rfl⟩

theorem positive_sup (q : Weight) (hp : 0 < sSup (spectrum G q)) :
    sSup (spectrum G q) = sSup (definedRatios G q) := by
  have hn : (spectrum G q).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,Real.sSup_empty] at hp
    exact lt_irrefl _ hp
  have hs : definedRatios G q ⊆ spectrum G q := by
    rintro _ ⟨P,h,_,rfl⟩
    exact ⟨P,h,rfl⟩
  have hb := (spectrum_bdd (G := G) q).mono hs
  have hv : ∀ r ∈ spectrum G q, 0 < r → r ∈ definedRatios G q := by
    rintro _ ⟨P,h,rfl⟩ hr
    refine ⟨P,h,(minus_nonneg h.1).lt_of_ne ?_,rfl⟩
    intro he
    simp [rho,← he] at hr
  obtain ⟨r,hr,hu⟩ := exists_lt_of_lt_csSup hn hp
  have hm := hv r hr hu
  apply le_antisymm _ (csSup_le_csSup (spectrum_bdd q) ⟨r,hm⟩ hs)
  apply csSup_le hn
  intro x hx
  rcases le_or_gt x 0 with h|h
  · exact h.trans (hu.le.trans (le_csSup hb hm))
  exact le_csSup hb (hv x hx h)

theorem defined_lower {f : ℤ →+ G} (hf : Function.Injective f)
    (hc : 1053568631/1000000000 ≤ cmax ℤ) (q : Weight) (hp : 0 < q.val) (hq : q.val < 1) :
    1/(1-q.val*K ℤ) ≤ sSup (definedRatios G q) := by
  have h := (sharp_envelope hc).1 hf q hp hq
  have ht := mul_lt_mul_of_pos_left (K_bounds (G := ℤ)).2 hp
  have hd : 0 < 1-q.val*K ℤ := by linarith
  rwa [← positive_sup q (lt_of_lt_of_le (by positivity) h)]

open Lean in
run_cmd do
  for n in #[``definedRatios, ``quarter_valid, ``positive_sup, ``defined_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
