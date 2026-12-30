import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.DifferentialIMMSE
import Lean.Util.CollectAxioms

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known

/-- Mutual information is invariant under injective coordinate maps. -/
lemma mutualInfo_map_injective_marker {α β α' β' : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    (P : ProbDist (α × β)) (f : α → α') (g : β → β')
    (hf : Function.Injective f) (hg : Function.Injective g) :
    mutualInfo (P.map (fun ab => (f ab.1, g ab.2))) = mutualInfo P := by
  classical
  have hfg : Function.Injective (fun ab : α × β => (f ab.1, g ab.2)) := fun ⟨a1, b1⟩ ⟨a2, b2⟩ h =>
    Prod.ext (hf (Prod.mk.inj h).1) (hg (Prod.mk.inj h).2)
  have hfst : (P.map (fun ab => (f ab.1, g ab.2))).fst = P.fst.map f := by
    apply probDist_ext; intro a'
    simp only [ProbDist.fst, ProbDist.map]
    trans (∑ b' : β', ∑ a : α, ∑ b : β, if f a = a' ∧ g b = b' then P.pmf (a, b) else 0)
    · refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h : f a = a' ∧ g b = b'
      · rw [if_pos (Prod.ext h.1 h.2), if_pos h]
      · rw [if_neg (fun he => h ⟨(Prod.mk.inj he).1, (Prod.mk.inj he).2⟩), if_neg h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    by_cases ha : f a = a'
    · simp only [ha, true_and]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (g b)]
      · simp
      · intro b' _ hb'; simp [Ne.symm hb']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [ha, false_and, ↓reduceIte, Finset.sum_const_zero]
  have hsnd : (P.map (fun ab => (f ab.1, g ab.2))).snd = P.snd.map g := by
    apply probDist_ext; intro b'
    simp only [ProbDist.snd, ProbDist.map]
    trans (∑ a' : α', ∑ b : β, ∑ a : α, if f a = a' ∧ g b = b' then P.pmf (a, b) else 0)
    · refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      by_cases h : f a = a' ∧ g b = b'
      · rw [if_pos (Prod.ext h.1 h.2), if_pos h]
      · rw [if_neg (fun he => h ⟨(Prod.mk.inj he).1, (Prod.mk.inj he).2⟩), if_neg h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    by_cases hb : g b = b'
    · simp only [hb, and_true]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (f a)]
      · simp
      · intro a' _ ha'; simp [Ne.symm ha']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hb, and_false, ↓reduceIte, Finset.sum_const_zero]
  unfold mutualInfo
  rw [shannonEntropy_map_injective _ _ hfg, hfst, hsnd,
      shannonEntropy_map_injective _ _ hf, shannonEntropy_map_injective _ _ hg]

/-- Bitwise complement on `Word n`. -/
def bitNeg {n : ℕ} (x : Word n) : Word n := fun i => !x i

lemma bitNeg_involutive {n : ℕ} : Function.Involutive (bitNeg (n := n)) := fun x => by
  funext i; simp [bitNeg]

/-- Complement invariance of the capacity-achieving input distribution `P_n^*(p)`. -/
theorem maximizer_complement_invariant {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (Pstar : ProbDist (Word n)) (hPstar : deletionChannelMI (1 - p) n Pstar = J n p) :
    ∀ x : Word n, Pstar.pmf (bitNeg x) = Pstar.pmf x := by
  let Pneg : ProbDist (Word n) := Pstar.map bitNeg
  have hneg_pmf : ∀ x : Word n, Pneg.pmf x = Pstar.pmf (bitNeg x) := fun x => by
    simp only [Pneg, ProbDist.map]
    rw [Finset.sum_eq_single (bitNeg x)]
    · simp [bitNeg_involutive x]
    · intro x' _ hx'; rw [if_neg (fun h => hx' (bitNeg_involutive.injective (h.trans (bitNeg_involutive x).symm)))]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Show deletionChannelMI (1 - p) n Pneg = deletionChannelMI (1 - p) n Pstar
  have hmi_eq : deletionChannelMI (1 - p) n Pneg = deletionChannelMI (1 - p) n Pstar := by
    let W := deletionDMC p hp0.le hp1.le n
    let outNeg : DelOut n → DelOut n := fun y => ⟨y.1, fun i => !y.2 i⟩
    have houtNeg_inj : Function.Injective outNeg := by
      intro ⟨k1, f1⟩ ⟨k2, f2⟩ h
      have hk : k1 = k2 := congr_arg Sigma.fst h
      subst hk; congr 1
      have hf : (fun i => !f1 i) = (fun i => !f2 i) := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      funext i; have := congr_fun hf i; simpa using this
    have htrans_sym : ∀ (x : Word n) (y : DelOut n), W.trans (bitNeg x) (outNeg y) = W.trans x y := fun x y => by
      simp only [W, deletionDMC, deletionProb_eq_sum_maskWeight p]
      refine Finset.sum_congr rfl fun D _ => ?_
      have hmask : applyMask (bitNeg x) D = (applyMask x D).map Bool.not := by
        unfold applyMask; rw [List.map_map]; rfl
      have hof : List.ofFn (outNeg y).2 = (List.ofFn y.2).map Bool.not := by
        dsimp [outNeg]; rw [List.map_ofFn]; rfl
      have hiff : applyMask (bitNeg x) D = List.ofFn (outNeg y).2 ↔ applyMask x D = List.ofFn y.2 := by
        rw [hmask, hof]
        exact ⟨fun h => List.map_injective_iff.mpr (fun a b hab => Bool.not_inj_iff.mp hab) h, fun h => congr_arg _ h⟩
      by_cases h : applyMask x D = List.ofFn y.2
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    have hjoint_eq : (W.joint Pneg) = (W.joint Pstar).map (fun xy => (bitNeg xy.1, outNeg xy.2)) := by
      apply probDist_ext; intro ⟨x, y⟩
      simp only [ProbDist.map, DMC.joint, hneg_pmf]
      rw [Finset.sum_eq_single (bitNeg x, outNeg y)]
      · have h1 : bitNeg (bitNeg x) = x := bitNeg_involutive x
        have h2 : outNeg (outNeg y) = y := by cases y; dsimp [outNeg]; congr 1; funext i; simp
        rw [if_pos (Prod.ext h1 h2)]
        have h3 : W.trans (bitNeg x) (outNeg y) = W.trans x y := htrans_sym x y
        rw [h3]
      · intro ⟨x', y'⟩ _ hne
        have : (bitNeg x', outNeg y') ≠ (x, y) := fun h => hne (by
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext (by rw [← h1, bitNeg_involutive]) (by
            have h2' := congr_arg outNeg h2
            cases y'; simp [outNeg] at h2' ⊢; exact h2'))
        rw [if_neg this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← deletionDMC_mutualInfo_eq p hp0.le hp1.le n Pneg, ← deletionDMC_mutualInfo_eq p hp0.le hp1.le n Pstar]
    change mutualInfo (W.joint Pneg) = mutualInfo (W.joint Pstar)
    rw [hjoint_eq]
    exact mutualInfo_map_injective_marker (W.joint Pstar) bitNeg outNeg bitNeg_involutive.injective houtNeg_inj
  have hPneg_eq : Pneg = Pstar :=
    (existsUnique_maximizer_J (n := n) hp0 hp1).unique (hmi_eq.trans hPstar) hPstar
  intro x
  rw [← hneg_pmf x, hPneg_eq]

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``mutualInfo_map_injective_marker, ``bitNeg_involutive,
      ``maximizer_complement_invariant] do
    for ax in ← Lean.collectAxioms decl do
      unless ax ∈ allowed do
        throwError "{decl} uses non-standard axiom: {ax}"

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
