import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.LogSamples
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.PermutationCount
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.SymmetricDensity

/-! Equivalence with the two concrete cutoff algorithms in Theorem 3(b)(5).
To find an order cutoff it suffices to search symmetric groups. To turn an
order cutoff into a rational net, use the coset laws. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace Cutoff
open Finset InfoTheory.Problems.LinearInformationInequalityDecidability

theorem prim_factorial : Primrec Nat.factorial := by
  refine (prim_range_prod (Primrec.id (α := ℕ)) (Primrec.succ.comp Primrec.snd).to₂).of_eq ?_
  intro n
  exact Finset.prod_range_add_one_eq_factorial _

noncomputable def laws : LogModel where
  value := lawVector
  A p := den p ^ den p
  B := lawCount
  algA := prim_pow.comp prim_den prim_den
  algB := prim_lawCount
  posA p := pow_pos (Nat.succ_pos _) _
  posB p m := by rw [lawCount_eq]; exact massProduct_pos _
  scale p := den p * Real.log 2
  pos p := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Real.log_pos (by norm_num))
  identity p m := by
    rw [lawCount_eq]
    exact entropy_mult _

noncomputable def symmetric : LogModel where
  value := symVector
  A p := Nat.factorial (den p)
  B := permCount
  algA := prim_factorial.comp prim_den
  algB := prim_permCount
  posA p := Nat.factorial_pos _
  posB p m := by rw [permCount_eq]; exact Nat.card_pos
  scale _ := 1
  pos _ := one_pos
  identity p m := by
    rw [one_mul,symVector,permCount_eq,← preserve_index,log_index,Fintype.card_perm,
      Fintype.card_fin]
    rfl

noncomputable def lawPresentation : Presentation lawLevels := laws.presentation law_subset
noncomputable def symPresentation : Presentation symLevels :=
  symmetric.presentation (fun a N v hv => law_subset a _ (group_subset_law a _ (sym_subset_group a N hv)))

theorem has_group_of_inner (h : UniformInnerHausdorff) : HasCutoff groupLevels := by
  obtain ⟨b,hb,hs⟩ := cutoff_of_inner symPresentation symmetric_density h
  refine ⟨fun p => Nat.factorial (b p),prim_factorial.to_comp.comp hb,fun a k x hx => ?_⟩
  obtain ⟨y,hy,hd⟩ := hs a k x hx
  exact ⟨y,sym_subset_group _ _ hy,hd⟩

theorem has_law_of_group (h : HasCutoff groupLevels) : HasCutoff lawLevels := by
  obtain ⟨b,hb,hs⟩ := h
  refine ⟨b,hb,fun a k x hx => ?_⟩
  obtain ⟨y,hy,hd⟩ := hs a k x hx
  exact ⟨y,group_subset_law _ _ hy,hd⟩

theorem cutoff_equivalences :
    (UniformInnerHausdorff ↔ HasCutoff lawLevels) ∧
    (UniformInnerHausdorff ↔ HasCutoff groupLevels) :=
  ⟨⟨fun h => has_law_of_group (has_group_of_inner h),inner_of_cutoff lawPresentation⟩,
   ⟨has_group_of_inner,fun h => inner_of_cutoff lawPresentation (has_law_of_group h)⟩⟩


/-- Positive rational inputs in (0,1), using successor-coded numerator
and denominator. -/
def RationalCutoff (L : Levels) : Prop :=
  ∃ b : Query → ℕ, Computable b ∧ ∀ a p q : ℕ, p < q → ∀ x ∈ slice (a+1),
    ∃ y ∈ L a (b (a,p,q)), dist x y < ((p+1:ℕ):ℝ) / ((q+1:ℕ):ℝ)

theorem rational_iff (L : Levels) : RationalCutoff L ↔ HasCutoff L := by
  constructor
  · rintro ⟨b,hb,h⟩
    refine ⟨fun p => b (p.1,0,p.2+1),hb.comp (Computable.fst.pair
      ((Computable.const 0).pair (Computable.succ.comp Computable.snd))),fun a k x hx => ?_⟩
    obtain ⟨y,hy,he⟩ := h a 0 (k+1) (Nat.succ_pos _) x hx
    refine ⟨y,hy,he.trans_le ?_⟩
    simp only [radius,Nat.zero_add,Nat.cast_one]
    exact one_div_le_one_div_of_le (by positivity) (by norm_cast; omega)
  · rintro ⟨b,hb,h⟩
    refine ⟨fun q => b (q.1,q.2.2),hb.comp (Computable.fst.pair
      (Computable.snd.comp Computable.snd)),fun a p q _ x hx => ?_⟩
    obtain ⟨y,hy,he⟩ := h a q x hx
    exact ⟨y,hy,he.trans_le (div_le_div_of_nonneg_right (by norm_cast; omega) (by positivity))⟩

theorem rational_cutoffs :
    (UniformInnerHausdorff ↔ RationalCutoff lawLevels) ∧
    (UniformInnerHausdorff ↔ RationalCutoff groupLevels) :=
  ⟨cutoff_equivalences.1.trans (rational_iff _).symm,cutoff_equivalences.2.trans (rational_iff _).symm⟩

end Cutoff

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.prim_factorial,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.laws,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.symmetric,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.lawPresentation,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.symPresentation,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.has_group_of_inner,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.has_law_of_group,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.cutoff_equivalences,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.rational_iff,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.rational_cutoffs] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
