import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Defs
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BasicHelpers
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.InfoTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.MultiLetterTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.StochRealize
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.HashBinning
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BinningClosure

/-!
# Proposition 1 (`prop:structural`): Source Refinement, Coupling Continuity & Projection Gap

This file proves all three parts of Proposition 1 of the manuscript:
1. **(a) `source_refinement_exact`**: If `X = φ(A)` with `A - X - Y`, then
   `kSourceRegion P' = kSourceRegion P + [0, H(A|X)] e₀` and
   `kSourceSupport P' w = kSourceSupport P w + H(A|X) * max (w 0) 0`.
2. **(b) `coupling_continuity_bound`**: For laws `P, Q` on the same alphabets with `δ = tvDistance P Q`,
   `|kSourceSupport P w - kSourceSupport Q w| ≤ |w₀| b_{k₀}(δ) + ∑_j |w_j| b_{k_j}(3 δ)`.
3. **(c) `threeSource_projection_gap_two_bits`**: Concrete 4-source witness where `s_P(w) = 0`
   while `v = ![1, 0, 0, 1]` lies in all three 3-source projections `π_{0ab} E(P)` and has `dot w v = 2`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

noncomputable section

private lemma continuous_finset_sum' {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    have h1 : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a := by
      funext a; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma probDist_prod_fst' {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (Q : ProbDist β) : (P.prod Q).fst = P := by
  apply ProbDist.ext_pmf; funext a
  change ∑ b : β, P.pmf a * Q.pmf b = P.pmf a
  rw [← Finset.mul_sum, Q.sum_one, mul_one]

private lemma probDist_prod_snd' {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (Q : ProbDist β) : (P.prod Q).snd = Q := by
  apply ProbDist.ext_pmf; funext b
  change ∑ a : α, P.pmf a * Q.pmf b = Q.pmf b
  rw [← Finset.sum_mul, P.sum_one, one_mul]

private lemma condEntropy_map_fst_le' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (f : α → γ) :
    condEntropy (P.map (fun p => (f p.1, p.2))) ≤ condEntropy P := by
  unfold condEntropy
  have hsnd : (P.map (fun p => (f p.1, p.2))).snd = P.snd := by
    rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  rw [hsnd]
  have h1 := InfoTheory.Bridge.shannonEntropy_map_le (fun p : α × β => (f p.1, p.2)) P
  linarith

private def channelPower {α β : Type} [Fintype α] [Fintype β]
    (Q : Channel α β) (n : ℕ) : Channel (Fin n → α) (Fin n → β) := fun xs =>
  { pmf := fun ys => ∏ i : Fin n, (Q (xs i)).pmf (ys i)
    nonneg := fun ys => Finset.prod_nonneg fun i _ => (Q (xs i)).nonneg _
    sum_one := by
      rw [← Fintype.prod_sum (fun i y => (Q (xs i)).pmf y)]
      exact Finset.prod_eq_one fun i _ => (Q (xs i)).sum_one }

private lemma coupleAux_comp_det {m : ℕ} {X U V : Type} {Y : Fin m → Type}
    [Fintype X] [Fintype U] [Fintype V] [DecidableEq V] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (Q : Channel X U) (f : U → V) :
    coupleAux P (compChannel Q (detChannel f)) = (coupleAux P Q).map (fun t => (f t.1, t.2)) := by
  classical
  apply ProbDist.ext_pmf; funext ⟨v, x, y⟩
  dsimp only [coupleAux, compChannel, detChannel, pushforward, jointOfChannel, ProbDist.snd, ProbDist.map, pointMass]
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  symm
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · by_cases h : f u = v <;> simp [h, eq_comm]
    · intro y' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x' _ hne; exact Finset.sum_eq_zero fun y' _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma coupleAux_channelPower_eq_prodDist {m : ℕ} {X U : Type} {Y : Fin m → Type}
    [Fintype X] [Fintype U] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (Q : Channel X U) (n : ℕ) :
    coupleAux ((prodDist P n).map (fun z => (fun i => (z i).1, fun j i => (z i).2 j))) (channelPower Q n) =
      (prodDist (coupleAux P Q) n).map (fun w => (fun i => (w i).1, (fun i => (w i).2.1, fun j i => (w i).2.2 j))) := by
  classical
  apply ProbDist.ext_pmf; funext ⟨us, xs, ys⟩
  dsimp only [coupleAux, channelPower, prodDist, ProbDist.map]
  let e1 : (Fin n → X × (∀ j, Y j)) ≃ ((Fin n → X) × (∀ j : Fin m, Fin n → Y j)) :=
    { toFun := fun z => (fun i => (z i).1, fun j i => (z i).2 j)
      invFun := fun p i => (p.1 i, fun j => p.2 j i)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e2 : (Fin n → U × X × (∀ j, Y j)) ≃ ((Fin n → U) × (Fin n → X) × (∀ j : Fin m, Fin n → Y j)) :=
    { toFun := fun w => (fun i => (w i).1, (fun i => (w i).2.1, fun j i => (w i).2.2 j))
      invFun := fun p i => (p.1 i, (p.2.1 i, fun j => p.2.2 j i))
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [Finset.sum_eq_single (e1.symm (xs, ys))]
  · have h1 : (fun i => (e1.symm (xs, ys) i).1, fun j i => (e1.symm (xs, ys) i).2 j) = (xs, ys) := rfl
    rw [if_pos h1]
    symm
    rw [Finset.sum_eq_single (e2.symm (us, xs, ys))]
    · have h2 : (fun i => (e2.symm (us, xs, ys) i).1,
          (fun i => (e2.symm (us, xs, ys) i).2.1, fun j i => (e2.symm (us, xs, ys) i).2.2 j)) = (us, xs, ys) := rfl
      rw [if_pos h2, ← Finset.prod_mul_distrib]; rfl
    · intro w _ hne; rw [if_neg (fun h => hne (by rw [← h]; exact (e2.symm_apply_apply w).symm))]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hne; rw [if_neg (fun h => hne (by rw [← h]; exact (e1.symm_apply_apply z).symm))]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma exists_channel_of_markov {m : ℕ} {A X : Type} {Y : Fin m → Type}
    [Fintype A] [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    (J : ProbDist (A × X × (∀ j : Fin m, Y j)))
    (hmarg : J.map (fun t => (t.2.1, t.2.2)) = P)
    (hmarkov : IsMarkovChain J) :
    ∃ QA : Channel X A, coupleAux P QA = J := by
  classical
  haveI : Nonempty A := ⟨(Classical.choice (probDist_nonempty J)).1⟩
  let a₀ : A := Classical.arbitrary A
  let QA : Channel X A := fun x =>
    if hx : 0 < P.fst.pmf x then
      { pmf := fun a => (J.map (fun t => (t.1, t.2.1))).pmf (a, x) / P.fst.pmf x
        nonneg := fun a => div_nonneg ((J.map _).nonneg _) hx.le
        sum_one := by
          rw [← Finset.sum_div, div_eq_one_iff_eq hx.ne']
          change (J.map (fun t => (t.1, t.2.1))).snd.pmf x = P.fst.pmf x
          rw [snd_eq_map, fst_eq_map, ← hmarg, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
          rfl }
    else pointMass a₀
  refine ⟨QA, ?_⟩
  let J' := J.map (fun t => (t.1, t.2.2, t.2.1))
  have hci_eq : J' = condIndepDist J' := (condMutualInfo_eq_zero_iff J').mp hmarkov
  apply ProbDist.ext_pmf; funext ⟨a, x, y⟩
  have hJ_pmf : J.pmf (a, x, y) = J'.pmf (a, y, x) := by
    dsimp only [J', ProbDist.map]
    rw [Finset.sum_eq_single (a, x, y)]
    · simp
    · intro t _ hne; rw [if_neg (fun h => hne (by
        rcases t with ⟨a', x', y'⟩; exact Prod.ext (Prod.mk.inj h).1 (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).2 (Prod.mk.inj (Prod.mk.inj h).2).1)))]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcd : (condIndepDist J').pmf (a, y, x) =
      if (J'.map (fun t => t.2.2)).pmf x = 0 then 0
      else (J'.map (fun t => (t.1, t.2.2))).pmf (a, x) * (J'.map (fun t => (t.2.1, t.2.2))).pmf (y, x) /
        (J'.map (fun t => t.2.2)).pmf x := rfl
  have hci_at := congrArg (fun D => D.pmf (a, y, x)) hci_eq
  rw [hJ_pmf, hci_at, hcd]
  have hJ_z : (J'.map (fun t => t.2.2)).pmf x = P.fst.pmf x := by
    dsimp only [J']; rw [fst_eq_map, ← hmarg, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
  have hJ_xz : (J'.map (fun t => (t.1, t.2.2))).pmf (a, x) = (J.map (fun t => (t.1, t.2.1))).pmf (a, x) := by
    dsimp only [J']; rw [InfoTheory.Bridge.map_comp_eq]; rfl
  have hJ_yz : (J'.map (fun t => (t.2.1, t.2.2))).pmf (y, x) = P.pmf (x, y) := by
    dsimp only [J']; rw [← hmarg, InfoTheory.Bridge.map_comp_eq]
    dsimp only [ProbDist.map, Function.comp_def]; refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : (t.2.2, t.2.1) = (y, x)
    · rw [if_pos h, if_pos (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)]
    · rw [if_neg h, if_neg (fun h' => h (Prod.ext (Prod.mk.inj h').2 (Prod.mk.inj h').1))]
  rw [hJ_z, hJ_xz, hJ_yz]
  dsimp only [coupleAux, QA]
  by_cases hx : 0 < P.fst.pmf x
  · rw [dif_pos hx, if_neg hx.ne']; ring
  · have hx0 : P.fst.pmf x = 0 := le_antisymm (not_lt.mp hx) (P.fst.nonneg x)
    have hP0 : P.pmf (x, y) = 0 := le_antisymm
      (le_trans (Finset.single_le_sum (fun y' _ => P.nonneg (x, y')) (Finset.mem_univ y)) (le_of_eq hx0))
      (P.nonneg _)
    rw [dif_neg hx, if_pos hx0, hP0, zero_mul]

/-! ### Part (a): Exact Source Refinement (`prop:structural`(a)) -/

set_option maxHeartbeats 400000 in
/-- **Proposition 1(a) (`prop:structural`)**: Exact source refinement when `X = φ(A)` and `A - X - Y`. -/
theorem source_refinement_exact {m : ℕ} {A X : Type} {Y : Fin m → Type}
    [Fintype A] [Fintype X] [∀ j, Fintype (Y j)]
    (P' : ProbDist (A × (∀ j : Fin m, Y j))) (φ : A → X)
    (hmarkov : IsMarkovChain (P'.map (fun t => (t.1, φ t.1, t.2)))) :
    let P : ProbDist (X × (∀ j : Fin m, Y j)) := P'.map (fun t => (φ t.1, t.2))
    let hAX : ℝ := condEntropy (P'.map (fun t => (t.1, φ t.1)))
    (kSourceRegion P' = { v' | ∃ v ∈ kSourceRegion P, ∃ t ∈ Set.Icc (0 : ℝ) hAX,
      v' = v + t • Pi.single 0 1 }) ∧
    (∀ w : Fin (m + 1) → ℝ, kSourceSupport P' w = kSourceSupport P w + hAX * max (w 0) 0) := by
  classical
  intro P hAX
  -- Step 1: Forward inclusion kSourceRegion P' ⊆ kSourceRegion P + [0, hAX] e₀
  let RHS : Set (Fin (m + 1) → ℝ) :=
    { v' | ∃ v ∈ kSourceRegion P, ∃ t ∈ Set.Icc (0 : ℝ) hAX, v' = v + t • Pi.single 0 1 }
  have hRHS_closed : IsClosed RHS := by
    have hcomp : IsCompact ((fun p : (Fin (m + 1) → ℝ) × ℝ => p.1 + p.2 • Pi.single 0 1) ''
        (kSourceRegion P ×ˢ Set.Icc (0 : ℝ) hAX)) :=
      ((kSourceRegion_compact P).prod isCompact_Icc).image
        (continuous_fst.add (continuous_snd.smul continuous_const))
    have heq : RHS = (fun p : (Fin (m + 1) → ℝ) × ℝ => p.1 + p.2 • Pi.single 0 1) ''
        (kSourceRegion P ×ˢ Set.Icc (0 : ℝ) hAX) := by
      ext v'; constructor
      · rintro ⟨v, hv, t, ht, rfl⟩; exact ⟨(v, t), ⟨hv, ht⟩, rfl⟩
      · rintro ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩; exact ⟨v, hv, t, ht, rfl⟩
    rw [heq]; exact hcomp.isClosed
  -- Extract reverse channel QA : Channel X A from hmarkov so that P' is coupleAux P QA projected to (A, Y)
  have hQA_exists : ∃ QA : Channel X A,
      (coupleAux P QA).map (fun t => (t.1, t.2.2)) = P' ∧
      ∀ a x y, (coupleAux P QA).pmf (a, x, y) = if φ a = x then P'.pmf (a, y) else 0 := by
    let J := P'.map (fun t => (t.1, φ t.1, t.2))
    have hmarg : J.map (fun t => (t.2.1, t.2.2)) = P := by
      dsimp only [J, P]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
    obtain ⟨QA, hQA⟩ := exists_channel_of_markov P J hmarg hmarkov
    refine ⟨QA, ?_, ?_⟩
    · rw [hQA]; dsimp only [J]; rw [InfoTheory.Bridge.map_comp_eq]; exact map_id_eq P'
    · intro a x y
      rw [hQA]; dsimp only [J, ProbDist.map]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single y]
        · by_cases h : φ a = x <;> simp [h]
        · intro y' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a' _ hne; exact Finset.sum_eq_zero fun y' _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨QA, hQA_marg, hQA_pmf⟩ := hQA_exists
  have hfwd : kSourceRegion P' ⊆ RHS := by
    refine closure_minimal ?_ hRHS_closed
    rintro _ ⟨n, K, f, hn, hK, rfl⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    -- Under P'^n, F = f(A^n) satisfies F - X^n - Y^n!
    -- Build reverse channel QFn : Channel (Fin n → X) (Fin K) := compChannel (channelPower QA n) (detChannel f)
    let QFn : Channel (Fin n → X) (Fin K) := compChannel (channelPower QA n) (detChannel f)
    let Pr : ProbDist ((Fin n → X) × (∀ j : Fin m, Fin n → Y j)) :=
      (prodDist P n).map (fun z => (fun i => (z i).1, fun j i => (z i).2 j))
    let v : Fin (m + 1) → ℝ := ((1 : ℝ) / (n : ℝ)) • singleAuxPoint Pr QFn
    have hv_mem : v ∈ kSourceRegion P := stoch_realize P n hn QFn
    -- Relate coupleAux Pr QFn to prodDist P' n
    have hcouple_eq : coupleAux Pr QFn =
        (prodDist P' n).map (fun w => (f (fun i => (w i).1), (fun i => φ (w i).1, fun j i => (w i).2 j))) := by
      dsimp only [QFn]
      rw [coupleAux_comp_det, coupleAux_channelPower_eq_prodDist, InfoTheory.Bridge.map_comp_eq]
      -- prodDist (coupleAux P QA) n = (prodDist P' n).map (fun w i => ((w i).1, φ (w i).1, (w i).2))
      have h1 : coupleAux P QA = P'.map (fun t => (t.1, φ t.1, t.2)) := by
        apply ProbDist.ext_pmf; funext ⟨a, x, y⟩
        rw [hQA_pmf a x y]
        dsimp only [ProbDist.map]; rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single y]
          · by_cases h : φ a = x <;> simp [h]
          · intro y' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a' _ hne; exact Finset.sum_eq_zero fun y' _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, ← prodDist_map P' (fun t => (t.1, φ t.1, t.2)) n, InfoTheory.Bridge.map_comp_eq]
      rfl
    -- Let t := (1 / n) H(A^n | X^n, F) ∈ [0, hAX]!
    let t : ℝ := condEntropy ((prodDist P' n).map (fun w =>
      (fun i => (w i).1, (fun i => φ (w i).1, f (fun i => (w i).1))))) / (n : ℝ)
    have ht_nn : 0 ≤ t := div_nonneg (condEntropy_nonneg _) hn_pos.le
    have ht_le : t ≤ hAX := by
      dsimp only [t]
      rw [div_le_iff₀ hn_pos]
      have h1 : condEntropy ((prodDist P' n).map (fun w =>
            (fun i => (w i).1, (fun i => φ (w i).1, f (fun i => (w i).1))))) ≤
          condEntropy ((prodDist P' n).map (fun w => (fun i => (w i).1, fun i => φ (w i).1))) := by
        have := InfoTheory.Bridge.condEntropy_le_map_right
          ((prodDist P' n).map (fun w => (fun i => (w i).1, (fun i => φ (w i).1, f (fun i => (w i).1))))) Prod.fst
        rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
      have h2 : condEntropy ((prodDist P' n).map (fun w => (fun i => (w i).1, fun i => φ (w i).1))) = (n : ℝ) * hAX := by
        have hpair : (prodDist P' n).map (fun w => (fun i => (w i).1, fun i => φ (w i).1)) =
            (prodDist (P'.map (fun t => (t.1, φ t.1))) n).map (fun w => (fun i => (w i).1, fun i => (w i).2)) := by
          rw [← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hpair, condEntropy_prodDist_pair]
      linarith
    refine ⟨v, hv_mem, t, ⟨ht_nn, ht_le⟩, ?_⟩
    funext i
    refine Fin.cases ?_ ?_ i
    · -- Coordinate 0: (1/n) H(A^n | F) = (1/n) H(X^n | F) + (1/n) H(A^n | X^n, F)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
        kSourceTuple, v, singleAuxPoint, Fin.cases_zero, hcouple_eq, InfoTheory.Bridge.map_comp_eq]
      have hchain : condEntropy ((prodDist P' n).map (fun w => (fun i => (w i).1, f (fun i => (w i).1)))) =
          condEntropy ((prodDist P' n).map (fun w => (fun i => φ (w i).1, f (fun i => (w i).1)))) +
          condEntropy ((prodDist P' n).map (fun w => (fun i => (w i).1, (fun i => φ (w i).1, f (fun i => (w i).1))))) := by
        unfold condEntropy
        have hs1 : shannonEntropy ((prodDist P' n).map (fun w => (fun i => (w i).1, f (fun i => (w i).1)))) =
            shannonEntropy ((prodDist P' n).map (fun w => (fun i => (w i).1, (fun i => φ (w i).1, f (fun i => (w i).1))))) := by
          have := InfoTheory.Bridge.shannonEntropy_map_injective
            ((prodDist P' n).map (fun w => (fun i => (w i).1, f (fun i => (w i).1))))
            (f := fun p => (p.1, (fun i => φ (p.1 i), p.2)))
            (fun a b h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
          rw [InfoTheory.Bridge.map_comp_eq] at this; exact this.symm
        have hs2 : ((prodDist P' n).map (fun w => (fun i => (w i).1, (fun i => φ (w i).1, f (fun i => (w i).1))))).snd =
            (prodDist P' n).map (fun w => (fun i => φ (w i).1, f (fun i => (w i).1))) := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        have hs3 : ((prodDist P' n).map (fun w => (fun i => (w i).1, f (fun i => (w i).1)))).snd =
            ((prodDist P' n).map (fun w => (fun i => φ (w i).1, f (fun i => (w i).1)))).snd := by
          rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hs1, hs2, hs3]; ring
      dsimp only [t, Function.comp_def]
      rw [hchain]; ring
    · -- Coordinate j.succ: identical!
      intro j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Fin.succ_ne_zero j), mul_zero, add_zero,
        kSourceTuple, v, singleAuxPoint, Fin.cases_succ, hcouple_eq, InfoTheory.Bridge.map_comp_eq]
      dsimp only [Function.comp_def]; ring
  -- Step 2: Reverse inclusion RHS ⊆ kSourceRegion P' via d = 1 random hash on A^n given {const, X^n}!
  have hrev : RHS ⊆ kSourceRegion P' := by
    -- Enough to show: for every v ∈ kSourceSet P and t ∈ [0, hAX], v + t e₀ ∈ kSourceRegion P'!
    have hset : ∀ v ∈ kSourceSet P, ∀ t ∈ Set.Icc (0 : ℝ) hAX, v + t • Pi.single 0 1 ∈ kSourceRegion P' := by
      rintro _ ⟨r, K, g, hr, hK, rfl⟩ t ⟨ht0, htH⟩
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      let Rrate : ℝ := hAX - t
      have hR_nn : 0 ≤ Rrate := by linarith
      -- Apply exists_good_parallel_hash with d = 1, s = 2, V 0 = A, Z 0 = Unit, Z 1 = X, rate Rrate!
      let Z : Fin 2 → Type := fun idx => if idx = 0 then Unit else X
      haveI : ∀ idx : Fin 2, Fintype (Z idx) := fun idx => by
        dsimp only [Z]; split_ifs <;> infer_instance
      haveI : ∀ idx : Fin 2, DecidableEq (Z idx) := fun _ => Classical.decEq _
      let mkZ : A → ∀ idx : Fin 2, Z idx := fun a idx =>
        if h : idx = 0 then (by dsimp only [Z]; rw [if_pos h]; exact ())
        else (by dsimp only [Z]; rw [if_neg h]; exact φ a)
      let P_AX : ProbDist ((∀ _ : Fin 1, A) × (∀ idx : Fin 2, Z idx)) :=
        P'.map (fun w => (fun _ => w.1, mkZ w.1))
      obtain ⟨C, hCnn, hhash⟩ := exists_good_parallel_hash P_AX (fun _ => Rrate) (fun _ => hR_nn)
      rw [kSourceRegion, Metric.mem_closure_iff]
      intro ε hε
      -- Choose N ≥ 1 large enough that at n := N * r, the hash deficit is < ε / 2
      let Aconst : ℝ := 2 * (2 : ℝ) * 1
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (8 * Aconst / (ε * (r : ℝ)) + 1) ((8 * C / (ε * Real.sqrt (r : ℝ)) + 1) ^ 2))
      let N : ℕ := max 1 N₀
      have hN1 : 1 ≤ N := le_max_left _ _
      let n : ℕ := N * r
      have hn1 : 1 ≤ n := Nat.mul_pos hN1 hr
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have herr_lt : 2 * (Aconst + C * Real.sqrt (n : ℝ)) / (n : ℝ) < ε := by
        have hN_gt : max (8 * Aconst / (ε * (r : ℝ)) + 1) ((8 * C / (ε * Real.sqrt (r : ℝ)) + 1) ^ 2) < (N : ℝ) :=
          lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_right _ _))
        have h1 : 8 * Aconst / (ε * (r : ℝ)) < (N : ℝ) := by
          linarith [le_max_left (8 * Aconst / (ε * (r : ℝ)) + 1) ((8 * C / (ε * Real.sqrt (r : ℝ)) + 1) ^ 2)]
        have h2 : (8 * C / (ε * Real.sqrt (r : ℝ)) + 1) ^ 2 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
        have h2s : 8 * C / (ε * Real.sqrt (r : ℝ)) < Real.sqrt (N : ℝ) := by
          have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) h2
          rw [Real.sqrt_sq (by positivity)] at hlt; linarith
        have hn_cast : (n : ℝ) = (N : ℝ) * (r : ℝ) := by dsimp [n]; push_cast; rfl
        have hA_t : 2 * Aconst / (n : ℝ) < ε / 2 := by
          rw [div_lt_iff₀ hn_pos, hn_cast]
          have := (div_lt_iff₀ (mul_pos hε hr_pos)).mp h1; nlinarith
        have hC_t : 2 * (C * Real.sqrt (n : ℝ)) / (n : ℝ) < ε / 2 := by
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
          have : 2 * (C * Real.sqrt (n : ℝ)) / (n : ℝ) = 2 * C / Real.sqrt (n : ℝ) := by
            rw [div_eq_div_iff hn_pos.ne' hsq_pos.ne']; nlinarith [hsq]
          rw [this, div_lt_iff₀ hsq_pos, hn_cast, Real.sqrt_mul hN_pos.le]
          have := (div_lt_iff₀ (mul_pos hε (Real.sqrt_pos.mpr hr_pos))).mp h2s; nlinarith
        have hsp : 2 * (Aconst + C * Real.sqrt (n : ℝ)) / (n : ℝ) =
            2 * Aconst / (n : ℝ) + 2 * (C * Real.sqrt (n : ℝ)) / (n : ℝ) := by ring
        linarith
      -- Get good hash B at blocklength n = N * r
      let KB : Fin 1 → ℕ := fun _ => Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * Rrate)))
      have hKB0 : 1 ≤ KB 0 := Nat.le_max_left _ _
      obtain ⟨B, hB⟩ := hhash n hn1
      -- Combine repeated g on X^n = φ(A^n) with B 0 (A^n)!
      let eNr : (Fin N × Fin r) ≃ Fin n := finProdFinEquiv
      let Genc : (Fin n → X) → (Fin N → Fin K) := fun x a => g (fun b => x (eNr (a, b)))
      let eOut : ((Fin N → Fin K) × Fin (KB 0)) ≃ Fin (K ^ N * KB 0) :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])
      let fComb : (Fin n → A) → Fin (K ^ N * KB 0) := fun a =>
        eOut (Genc (fun i => φ (a i)), B 0 a)
      refine ⟨kSourceTuple P' n (K ^ N * KB 0) fComb,
        ⟨n, K ^ N * KB 0, fComb, hn1, Nat.mul_pos (Nat.pow_pos hK) hKB0, rfl⟩, ?_⟩
      -- Extract H(B) and H(B | X^n) bounds from hB 0 and hB 1!
      have hB0 := hB 0; have hB1 := hB 1
      have hphi0 : parallelPhi (P_AX.map (fun t => (t.1, t.2 0))) (fun _ => Rrate) = Rrate := by
        rw [parallelPhi_one]
        have hce : condEntropy ((P_AX.map (fun t => (t.1, t.2 0))).map (fun t => (t.1 0, t.2))) = shannonEntropy P'.fst := by
          dsimp only [P_AX]; rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
          let eZ0 : Z 0 ≃ Unit := Equiv.cast (by dsimp only [Z]; simp)
          have h := condEntropy_map_prodCongr (P'.map (fun w => (w.1, mkZ w.1 0))) (Equiv.refl _) eZ0
          rw [InfoTheory.Bridge.map_comp_eq] at h
          change condEntropy (P'.map (fun w => (w.1, mkZ w.1 0))) = shannonEntropy P'.fst
          rw [← h, condEntropy_unit, fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hce, min_eq_right]
        have hle : hAX ≤ shannonEntropy P'.fst := by
          have := condEntropy_le_shannonEntropy (P'.map (fun t => (t.1, φ t.1)))
          have hfst : (P'.map (fun t => (t.1, φ t.1))).fst = P'.fst := by
            rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
          rwa [hfst] at this
        dsimp only [Rrate]; linarith
      have hphi1 : parallelPhi (P_AX.map (fun t => (t.1, t.2 1))) (fun _ => Rrate) = Rrate := by
        rw [parallelPhi_one]
        have hce : condEntropy ((P_AX.map (fun t => (t.1, t.2 1))).map (fun t => (t.1 0, t.2))) = hAX := by
          dsimp only [P_AX, hAX]; rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
          let eZ1 : Z 1 ≃ X := Equiv.cast (by dsimp only [Z]; simp)
          have h := condEntropy_map_prodCongr (P'.map (fun w => (w.1, mkZ w.1 1))) (Equiv.refl _) eZ1
          rw [InfoTheory.Bridge.map_comp_eq] at h
          change condEntropy (P'.map (fun w => (w.1, mkZ w.1 1))) = condEntropy (P'.map (fun t => (t.1, φ t.1)))
          rw [← h]; apply congrArg condEntropy; apply congrArg (fun f => P'.map f)
          funext w; exact Prod.ext rfl (by dsimp only [eZ1, mkZ, Z]; simp)
        rw [hce, min_eq_right (by dsimp only [Rrate]; linarith)]
      have hPAX_prod : prodDist P_AX n =
          (prodDist P' n).map (fun w i => (fun _ => (w i).1, mkZ (w i).1)) := by
        dsimp only [P_AX]; exact (prodDist_map P' _ n).symm
      have hHB0 : condEntropy ((prodDist P_AX n).map (fun w => ((fun l => B l (fun i => (w i).1 l)), fun i => (w i).2 0))) =
          shannonEntropy ((prodDist P' n).map (fun w => B 0 (fun i => (w i).1))) := by
        rw [hPAX_prod, InfoTheory.Bridge.map_comp_eq]
        let e1 : (∀ l : Fin 1, Fin (KB l)) ≃ Fin (KB 0) :=
          { toFun := fun f => f 0, invFun := fun b l => (show Fin (KB 0) = Fin (KB l) by rw [Subsingleton.elim l 0]) ▸ b
            left_inv := fun f => by funext l; rw [Subsingleton.elim l 0], right_inv := fun _ => rfl }
        let eZ0n : (Fin n → Z 0) ≃ Unit :=
          { toFun := fun _ => ()
            invFun := fun _ _ => (by dsimp only [Z]; simp; exact () : Z 0)
            left_inv := fun g => funext fun i => by
              have hZ0 : Z 0 = Unit := by dsimp only [Z]; simp
              exact (Equiv.cast hZ0).injective (Subsingleton.elim _ _)
            right_inv := fun _ => rfl }
        have h := condEntropy_map_prodCongr
          ((prodDist P' n).map (fun w => ((fun l : Fin 1 => B l (fun i => (w i).1)), fun i => mkZ (w i).1 0)))
          e1 eZ0n
        rw [InfoTheory.Bridge.map_comp_eq] at h
        change condEntropy ((prodDist P' n).map (fun w => ((fun l : Fin 1 => B l (fun i => (w i).1)), fun i => mkZ (w i).1 0))) = _
        rw [← h, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      have hHB1 : condEntropy ((prodDist P_AX n).map (fun w => ((fun l => B l (fun i => (w i).1 l)), fun i => (w i).2 1))) =
          condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), fun i => φ (w i).1))) := by
        rw [hPAX_prod, InfoTheory.Bridge.map_comp_eq]
        let e1 : (∀ l : Fin 1, Fin (KB l)) ≃ Fin (KB 0) :=
          { toFun := fun f => f 0, invFun := fun b l => (show Fin (KB 0) = Fin (KB l) by rw [Subsingleton.elim l 0]) ▸ b
            left_inv := fun f => by funext l; rw [Subsingleton.elim l 0], right_inv := fun _ => rfl }
        let eZ1n : (Fin n → Z 1) ≃ (Fin n → X) := Equiv.arrowCongr (Equiv.refl _) (Equiv.cast (by dsimp only [Z]; simp))
        have h := condEntropy_map_prodCongr
          ((prodDist P' n).map (fun w => ((fun l : Fin 1 => B l (fun i => (w i).1)), fun i => mkZ (w i).1 1)))
          e1 eZ1n
        rw [InfoTheory.Bridge.map_comp_eq] at h
        change condEntropy ((prodDist P' n).map (fun w => ((fun l : Fin 1 => B l (fun i => (w i).1)), fun i => mkZ (w i).1 1))) = _
        rw [← h]; apply congrArg condEntropy; apply congrArg (fun f => (prodDist P' n).map f)
        funext w; exact Prod.ext rfl (funext fun i => by dsimp only [eZ1n, mkZ, Z]; simp)
      have hB0_ub : 0 ≤ (n : ℝ) * Rrate - shannonEntropy ((prodDist P' n).map (fun w => B 0 (fun i => (w i).1))) := by
        have := hB0.1; rw [hHB0, hphi0] at this; exact this
      have hB1_ub : 0 ≤ (n : ℝ) * Rrate - condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), fun i => φ (w i).1))) := by
        have := hB1.1; rw [hHB1, hphi1] at this; exact this
      have hB1_lb : (n : ℝ) * Rrate - condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), fun i => φ (w i).1))) ≤
          Aconst + C * Real.sqrt (n : ℝ) := by
        have := hB1.2; rw [hHB1, hphi1] at this
        simpa only [Aconst, Nat.cast_ofNat, Nat.cast_one] using this
      -- Key bound: I(B; X^n) = H(B) - H(B | X^n) ≤ Aconst + C √n!
      have hIBX : shannonEntropy ((prodDist P' n).map (fun w => B 0 (fun i => (w i).1))) -
            condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), fun i => φ (w i).1))) ≤
          Aconst + C * Real.sqrt (n : ℝ) := by
        linarith [hB0_ub, hB1_lb]
      -- Helper: for any coarse variable Z_n = h(X^n, Y^n) with B - X^n - (G, Z_n):
      -- 0 ≤ H(Z_n | G) - H(Z_n | G, B) ≤ I(B; X^n)!
      have hcoarse_shift : ∀ {Ω : Type} [Fintype Ω] (hZ : (Fin n → X × (∀ j : Fin m, Y j)) → Ω),
          let H_G := condEntropy ((prodDist P' n).map (fun w => (hZ (fun i => (φ (w i).1, (w i).2)), Genc (fun i => φ (w i).1))))
          let H_GB := condEntropy ((prodDist P' n).map (fun w => (hZ (fun i => (φ (w i).1, (w i).2)), fComb (fun i => (w i).1))))
          0 ≤ H_G - H_GB ∧ H_G - H_GB ≤ Aconst + C * Real.sqrt (n : ℝ) := by
        intro Ω _ hZ H_G H_GB
        have hGB_eq : H_GB = condEntropy ((prodDist P' n).map (fun w =>
            (hZ (fun i => (φ (w i).1, (w i).2)), (Genc (fun i => φ (w i).1), B 0 (fun i => (w i).1))))) := by
          dsimp only [H_GB]
          have h := condEntropy_map_prodCongr
            ((prodDist P' n).map (fun w => (hZ (fun i => (φ (w i).1, (w i).2)),
              (Genc (fun i => φ (w i).1), B 0 (fun i => (w i).1)))))
            (Equiv.refl Ω) eOut
          rw [InfoTheory.Bridge.map_comp_eq] at h; exact h
        rw [hGB_eq]
        -- H(Z | G) - H(Z | G, B) = I(Z; B | G) ≥ 0
        -- and I(Z; B | G) = H(B | G) - H(B | G, Z) ≤ H(B) - H(B | X^n, G, Z) = H(B) - H(B | X^n) = I(B; X^n)!
        have hdiff_eq : H_G - condEntropy ((prodDist P' n).map (fun w =>
              (hZ (fun i => (φ (w i).1, (w i).2)), (Genc (fun i => φ (w i).1), B 0 (fun i => (w i).1))))) =
            condMutualInfo ((prodDist P' n).map (fun w =>
              (hZ (fun i => (φ (w i).1, (w i).2)), B 0 (fun i => (w i).1), Genc (fun i => φ (w i).1)))) := by
          rw [condMutualInfo_eq_condEntropy_sub',
            InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
          dsimp only [H_G, Function.comp_def]
          congr 1
          have h := condEntropy_map_prodCongr
            ((prodDist P' n).map (fun w => (hZ (fun i => (φ (w i).1, (w i).2)),
              (Genc (fun i => φ (w i).1), B 0 (fun i => (w i).1)))))
            (Equiv.refl Ω) (Equiv.prodComm _ _)
          rw [InfoTheory.Bridge.map_comp_eq] at h; exact h.symm
        rw [hdiff_eq]
        refine ⟨InfoTheory.Bridge.condMutualInfo_nonneg _, ?_⟩
        -- I(Z; B | G) = H(B | G) - H(B | Z, G) ≤ H(B) - H(B | X^n, Y^n) = H(B) - H(B | X^n)!
        rw [condMutualInfo_comm', condMutualInfo_eq_condEntropy_sub',
          InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq,
          InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        have hle1 : condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), Genc (fun i => φ (w i).1)))) ≤
            shannonEntropy ((prodDist P' n).map (fun w => B 0 (fun i => (w i).1))) := by
          have := condEntropy_le_shannonEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), Genc (fun i => φ (w i).1))))
          have hfst : ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), Genc (fun i => φ (w i).1)))).fst =
              (prodDist P' n).map (fun w => B 0 (fun i => (w i).1)) := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
          rwa [hfst] at this
        -- H(B | X^n) = H(B | X^n, Y^n) ≤ H(B | Z, G) because (Z, G) is a function of (X^n, Y^n) and B - X^n - Y^n!
        have hge2 : condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), fun i => φ (w i).1))) ≤
            condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1),
              (hZ (fun i => (φ (w i).1, (w i).2)), Genc (fun i => φ (w i).1))))) := by
          have hstep1 : condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), fun i => (φ (w i).1, (w i).2)))) ≤
              condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1),
                (hZ (fun i => (φ (w i).1, (w i).2)), Genc (fun i => φ (w i).1))))) := by
            have := InfoTheory.Bridge.condEntropy_le_map_right
              ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), fun i => (φ (w i).1, (w i).2))))
              (fun xy => (hZ xy, Genc (fun i => (xy i).1)))
            rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
          -- Show H(B | X^n) = H(B | X^n, Y^n) using coupleAux P QA!
          have hmk : condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), fun i => (φ (w i).1, (w i).2)))) =
              condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), fun i => φ (w i).1))) := by
            -- Under coupleAux Pr (compChannel (channelPower QA n) (detChannel (B 0))), B - X^n - Y^n!
            let Pr : ProbDist ((Fin n → X) × (∀ j : Fin m, Fin n → Y j)) :=
              (prodDist P n).map (fun z => (fun i => (z i).1, fun j i => (z i).2 j))
            let QB : Channel (Fin n → X) (Fin (KB 0)) := compChannel (channelPower QA n) (detChannel (B 0))
            have hmc := coupleAux_isMarkovChain Pr QB
            unfold IsMarkovChain at hmc
            rw [condMutualInfo_eq_condEntropy_sub',
              InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hmc
            -- coupleAux Pr QB = (prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), (fun i => φ (w i).1, fun j i => (w i).2 j)))
            have hceq : coupleAux Pr QB =
                (prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), (fun i => φ (w i).1, fun j i => (w i).2 j))) := by
              dsimp only [QB]
              rw [coupleAux_comp_det, coupleAux_channelPower_eq_prodDist, InfoTheory.Bridge.map_comp_eq]
              have h1 : coupleAux P QA = P'.map (fun t => (t.1, φ t.1, t.2)) := by
                apply ProbDist.ext_pmf; funext ⟨a, x, y⟩
                rw [hQA_pmf a x y]
                dsimp only [ProbDist.map]; rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
                · rw [Finset.sum_eq_single y]
                  · by_cases h : φ a = x <;> simp [h]
                  · intro y' _ hne; simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro a' _ hne; exact Finset.sum_eq_zero fun y' _ => by simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [h1, ← prodDist_map P' (fun t => (t.1, φ t.1, t.2)) n, InfoTheory.Bridge.map_comp_eq]; rfl
            rw [hceq, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hmc
            let eXY : ((∀ j : Fin m, Fin n → Y j) × (Fin n → X)) ≃ (Fin n → X × (∀ j : Fin m, Y j)) :=
              { toFun := fun p i => (p.2 i, fun j => p.1 j i)
                invFun := fun xy => (fun j i => (xy i).2 j, fun i => (xy i).1)
                left_inv := fun _ => rfl, right_inv := fun _ => rfl }
            have hce_xy := condEntropy_map_prodCongr
              ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), (fun j i => (w i).2 j, fun i => φ (w i).1))))
              (Equiv.refl _) eXY
            rw [InfoTheory.Bridge.map_comp_eq] at hce_xy
            have hce_xy' : condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), fun i => (φ (w i).1, (w i).2)))) =
                condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), (fun j i => (w i).2 j, fun i => φ (w i).1)))) :=
              hce_xy
            have hmc' : condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), fun i => φ (w i).1))) -
                condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), (fun j i => (w i).2 j, fun i => φ (w i).1)))) = 0 :=
              hmc
            linarith
          linarith
        change condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), Genc (fun i => φ (w i).1)))) -
            condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1),
              (hZ (fun i => (φ (w i).1, (w i).2)), Genc (fun i => φ (w i).1))))) ≤
          Aconst + C * Real.sqrt (n : ℝ)
        linarith
      -- Also relate H(X^n | G) and H(Y_j^n | G) to kSourceTuple P r K g via N-fold repetition!
      have hG_rep : ∀ {Ω : Type} [Fintype Ω] (h0 : X × (∀ j : Fin m, Y j) → Ω),
          condEntropy ((prodDist P' n).map (fun w => (fun i => h0 (φ (w i).1, (w i).2), Genc (fun i => φ (w i).1)))) =
          (N : ℝ) * condEntropy ((prodDist P r).map (fun z => (fun i => h0 (z i), g (fun i => (z i).1)))) := by
        intro Ω _ h0
        have hP_proj : (prodDist P' n).map (fun w i => (φ (w i).1, (w i).2)) = prodDist P n := by
          dsimp only [P]; rw [← prodDist_map]
        have h1 : (prodDist P' n).map (fun w => (fun i => h0 (φ (w i).1, (w i).2), Genc (fun i => φ (w i).1))) =
            (prodDist P n).map (fun z => (fun i => h0 (z i), Genc (fun i => (z i).1))) := by
          rw [← hP_proj, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [h1]
        have hP_rep : prodDist P n =
            (prodDist (prodDist P r) N).map (fun z i => z (eNr.symm i).1 (eNr.symm i).2) := by
          let eW : (Fin N → Fin r → X × (∀ j, Y j)) ≃ (Fin n → X × (∀ j, Y j)) :=
            { toFun := fun z i => z (eNr.symm i).1 (eNr.symm i).2
              invFun := fun w a b => w (eNr (a, b))
              left_inv := fun _ => by funext a b; simp
              right_inv := fun _ => by funext i; simp }
          apply ProbDist.ext_pmf; funext w
          dsimp only [ProbDist.map]
          rw [Finset.sum_eq_single (eW.symm w)]
          · have hwe : (fun i => (eW.symm w) (eNr.symm i).1 (eNr.symm i).2) = w := eW.apply_symm_apply w
            rw [if_pos hwe]
            simp only [prodDist, eW, Equiv.coe_fn_symm_mk]
            rw [← Fintype.prod_prod_type']
            exact (Fintype.prod_equiv eNr _ _ (fun _ => rfl)).symm
          · intro z _ hne
            have hne' : (fun i => z (eNr.symm i).1 (eNr.symm i).2) ≠ w :=
              fun h => hne (by rw [← h]; exact (eW.symm_apply_apply z).symm)
            rw [if_neg hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hP_rep, InfoTheory.Bridge.map_comp_eq]
        let eA : (Fin N → Fin r → Ω) ≃ (Fin n → Ω) :=
          { toFun := fun w i => w (eNr.symm i).1 (eNr.symm i).2
            invFun := fun z a b => z (eNr (a, b))
            left_inv := fun _ => by funext a b; simp
            right_inv := fun _ => by funext i; simp }
        have hcomp : (prodDist (prodDist P r) N).map ((fun z => (fun i => h0 (z i), Genc (fun i => (z i).1))) ∘
              (fun z i => z (eNr.symm i).1 (eNr.symm i).2)) =
            ((prodDist (prodDist P r) N).map (fun z => (fun a b => h0 (z a b), fun a => g (fun b => (z a b).1)))).map
              (fun ab => (eA ab.1, ab.2)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; congr 1; funext z
          exact Prod.ext rfl (funext fun a => by simp [Genc])
        have hcg := condEntropy_map_prodCongr
          ((prodDist (prodDist P r) N).map (fun z => (fun a b => h0 (z a b), fun a => g (fun b => (z a b).1))))
          eA (Equiv.refl _)
        have hpair : (prodDist (prodDist P r) N).map (fun z => (fun a b => h0 (z a b), fun a => g (fun b => (z a b).1))) =
            (prodDist ((prodDist P r).map (fun z => (fun b => h0 (z b), g (fun b => (z b).1)))) N).map
              (fun w => (fun a => (w a).1, fun a => (w a).2)) := by
          rw [← prodDist_map (prodDist P r) (fun z => (fun b => h0 (z b), g (fun b => (z b).1))) N,
            InfoTheory.Bridge.map_comp_eq]; rfl
        calc condEntropy ((prodDist (prodDist P r) N).map
                ((fun z => (fun i => h0 (z i), Genc (fun i => (z i).1))) ∘
                  (fun z i => z (eNr.symm i).1 (eNr.symm i).2)))
            = condEntropy (((prodDist (prodDist P r) N).map
                (fun z => (fun a b => h0 (z a b), fun a => g (fun b => (z a b).1)))).map
                (fun ab => (eA ab.1, ab.2))) := congrArg condEntropy hcomp
          _ = condEntropy ((prodDist (prodDist P r) N).map
                (fun z => (fun a b => h0 (z a b), fun a => g (fun b => (z a b).1)))) := hcg
          _ = (N : ℝ) * condEntropy ((prodDist P r).map (fun z => (fun i => h0 (z i), g (fun i => (z i).1)))) := by
                rw [hpair, condEntropy_prodDist_pair]
      -- Now bound coordinate-wise distance < ε!
      rw [dist_pi_lt_iff hε]
      intro idx
      refine Fin.cases ?_ ?_ idx
      · -- Coordinate 0: H(A^n | G, B) = H(X^n | G, B) + H(A^n | X^n, G, B) = H(X^n | G, B) + n hAX - H(B | X^n)
        have hA_split : condEntropy ((prodDist P' n).map (fun w => (fun i => (w i).1, fComb (fun i => (w i).1)))) =
            condEntropy ((prodDist P' n).map (fun w => (fun i => φ (w i).1, fComb (fun i => (w i).1)))) +
            (n : ℝ) * hAX - condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), fun i => φ (w i).1))) := by
          have h1 : condEntropy ((prodDist P' n).map (fun w => (fun i => (w i).1, fComb (fun i => (w i).1)))) =
              condEntropy ((prodDist P' n).map (fun w => (fun i => φ (w i).1, fComb (fun i => (w i).1)))) +
              condEntropy ((prodDist P' n).map (fun w => (fun i => (w i).1, (fun i => φ (w i).1, fComb (fun i => (w i).1))))) := by
            unfold condEntropy
            have hs1 := InfoTheory.Bridge.shannonEntropy_map_injective
              ((prodDist P' n).map (fun w => (fun i => (w i).1, fComb (fun i => (w i).1))))
              (f := fun p => (p.1, (fun i => φ (p.1 i), p.2)))
              (fun a b h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
            rw [InfoTheory.Bridge.map_comp_eq] at hs1
            dsimp only [Function.comp_def] at hs1
            have hs2 : ((prodDist P' n).map (fun w => (fun i => (w i).1, (fun i => φ (w i).1, fComb (fun i => (w i).1))))).snd =
                (prodDist P' n).map (fun w => (fun i => φ (w i).1, fComb (fun i => (w i).1))) := by
              rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
            have hs3 : ((prodDist P' n).map (fun w => (fun i => (w i).1, fComb (fun i => (w i).1)))).snd =
                ((prodDist P' n).map (fun w => (fun i => φ (w i).1, fComb (fun i => (w i).1)))).snd := by
              rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
            rw [hs1, hs2, hs3]; ring
          -- H(A^n | X^n, G, B) = H(A^n | X^n, B) = H(A^n | X^n) - H(B | X^n) = n hAX - H(B | X^n)
          have h2 : condEntropy ((prodDist P' n).map (fun w => (fun i => (w i).1, (fun i => φ (w i).1, fComb (fun i => (w i).1))))) =
              (n : ℝ) * hAX - condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), fun i => φ (w i).1))) := by
            -- (X^n, fComb A^n) is in bijection with (X^n, B 0 A^n) since Genc(X^n) is a function of X^n!
            have hdropG : condEntropy ((prodDist P' n).map (fun w => (fun i => (w i).1, (fun i => φ (w i).1, fComb (fun i => (w i).1))))) =
                condEntropy ((prodDist P' n).map (fun w => (fun i => (w i).1, (fun i => φ (w i).1, B 0 (fun i => (w i).1))))) := by
              unfold condEntropy
              have hs1 := InfoTheory.Bridge.shannonEntropy_map_injective
                ((prodDist P' n).map (fun w => (fun i => (w i).1, (fun i => φ (w i).1, B 0 (fun i => (w i).1)))))
                (f := fun p => (p.1, (p.2.1, eOut (Genc p.2.1, p.2.2))))
                (fun a b h => Prod.ext (Prod.mk.inj h).1 (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1
                  (Prod.mk.inj (eOut.injective (Prod.mk.inj (Prod.mk.inj h).2).2)).2))
              have hs2 := InfoTheory.Bridge.shannonEntropy_map_injective
                ((prodDist P' n).map (fun w => (fun i => φ (w i).1, B 0 (fun i => (w i).1))))
                (f := fun p => (p.1, eOut (Genc p.1, p.2)))
                (fun a b h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (eOut.injective (Prod.mk.inj h).2)).2)
              rw [InfoTheory.Bridge.map_comp_eq] at hs1 hs2
              dsimp only [Function.comp_def] at hs1 hs2
              have hsd1 : ((prodDist P' n).map (fun w => (fun i => (w i).1, (fun i => φ (w i).1, fComb (fun i => (w i).1))))).snd =
                  (prodDist P' n).map (fun w => (fun i => φ (w i).1, fComb (fun i => (w i).1))) := by
                rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
              have hsd2 : ((prodDist P' n).map (fun w => (fun i => (w i).1, (fun i => φ (w i).1, B 0 (fun i => (w i).1))))).snd =
                  (prodDist P' n).map (fun w => (fun i => φ (w i).1, B 0 (fun i => (w i).1))) := by
                rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
              rw [hsd1, hsd2]; exact congrArg₂ (· - ·) hs1 hs2
            rw [hdropG]
            have hchain : condEntropy ((prodDist P' n).map (fun w => (fun i => (w i).1, (fun i => φ (w i).1, B 0 (fun i => (w i).1))))) =
                condEntropy ((prodDist P' n).map (fun w => (fun i => (w i).1, fun i => φ (w i).1))) -
                condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), fun i => φ (w i).1))) := by
              unfold condEntropy
              have hs1 := InfoTheory.Bridge.shannonEntropy_map_injective
                ((prodDist P' n).map (fun w => (fun i => (w i).1, fun i => φ (w i).1)))
                (f := fun p => (p.1, (p.2, B 0 p.1)))
                (fun a b h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
              have hs2 := InfoTheory.Bridge.shannonEntropy_map_injective
                ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), fun i => φ (w i).1)))
                (f := fun p => (p.2, p.1)) (fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
              rw [InfoTheory.Bridge.map_comp_eq] at hs1 hs2
              dsimp only [Function.comp_def] at hs1 hs2
              have hsd1 : ((prodDist P' n).map (fun w => (fun i => (w i).1, (fun i => φ (w i).1, B 0 (fun i => (w i).1))))).snd =
                  (prodDist P' n).map (fun w => (fun i => φ (w i).1, B 0 (fun i => (w i).1))) := by
                rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
              have hsd2 : ((prodDist P' n).map (fun w => (fun i => (w i).1, fun i => φ (w i).1))).snd =
                  ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), fun i => φ (w i).1))).snd := by
                rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
              rw [hsd1, hs1, hs2, hsd2]; ring
            rw [hchain]
            have hAXn : condEntropy ((prodDist P' n).map (fun w => (fun i => (w i).1, fun i => φ (w i).1))) = (n : ℝ) * hAX := by
              have hpair : (prodDist P' n).map (fun w => (fun i => (w i).1, fun i => φ (w i).1)) =
                  (prodDist (P'.map (fun t => (t.1, φ t.1))) n).map (fun w => (fun i => (w i).1, fun i => (w i).2)) := by
                rw [← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
              rw [hpair, condEntropy_prodDist_pair]
            rw [hAXn]
          linarith
        have hsh0 := hcoarse_shift (fun xy => fun i => (xy i).1)
        have hrep0 := hG_rep Prod.fst
        rw [Real.dist_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
        simp only [kSourceTuple, Fin.cases_zero]
        rw [hA_split]
        have hN_cast : (n : ℝ) = (N : ℝ) * (r : ℝ) := by dsimp [n]; push_cast; rfl
        have hdiff : (condEntropy ((prodDist P r).map (fun z => (fun i => (z i).1, g (fun i => (z i).1)))) / (r : ℝ) + t) -
            (condEntropy ((prodDist P' n).map (fun w => (fun i => φ (w i).1, fComb (fun i => (w i).1)))) +
              (n : ℝ) * hAX - condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), fun i => φ (w i).1)))) / (n : ℝ) =
            ((condEntropy ((prodDist P' n).map (fun w => (fun i => φ (w i).1, Genc (fun i => φ (w i).1)))) -
              condEntropy ((prodDist P' n).map (fun w => (fun i => φ (w i).1, fComb (fun i => (w i).1))))) -
             ((n : ℝ) * Rrate - condEntropy ((prodDist P' n).map (fun w => (B 0 (fun i => (w i).1), fun i => φ (w i).1))))) / (n : ℝ) := by
          rw [hrep0]; dsimp only [Rrate]
          have hdiv1 : condEntropy ((prodDist P r).map (fun z => (fun i => (z i).1, g (fun i => (z i).1)))) / (r : ℝ) =
              ((N : ℝ) * condEntropy ((prodDist P r).map (fun z => (fun i => (z i).1, g (fun i => (z i).1))))) / (n : ℝ) := by
            rw [div_eq_div_iff hr_pos.ne' hn_pos.ne']; rw [hN_cast]; ring
          rw [hdiv1]; field_simp [hn_pos.ne']; ring
        rw [hdiff, abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
        have hbd := (div_lt_iff₀ hn_pos).mp herr_lt
        rw [abs_lt]; dsimp only [Aconst] at hbd hsh0 hB1_lb ⊢
        constructor <;> linarith [hsh0.1, hsh0.2, hB1_ub, hB1_lb]
      · -- Coordinate j.succ
        intro j
        have hshj := hcoarse_shift (fun xy => fun i => (xy i).2 j)
        have hrepj := hG_rep (fun t => t.2 j)
        rw [Real.dist_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Fin.succ_ne_zero j), mul_zero, add_zero]
        simp only [kSourceTuple, Fin.cases_succ]
        have hN_cast : (n : ℝ) = (N : ℝ) * (r : ℝ) := by dsimp [n]; push_cast; rfl
        have hdiff : condEntropy ((prodDist P r).map (fun z => (fun i => (z i).2 j, g (fun i => (z i).1)))) / (r : ℝ) -
            condEntropy ((prodDist P' n).map (fun w => (fun i => (w i).2 j, fComb (fun i => (w i).1)))) / (n : ℝ) =
            (condEntropy ((prodDist P' n).map (fun w => (fun i => (w i).2 j, Genc (fun i => φ (w i).1)))) -
             condEntropy ((prodDist P' n).map (fun w => (fun i => (w i).2 j, fComb (fun i => (w i).1))))) / (n : ℝ) := by
          rw [hrepj]
          have hdiv1 : condEntropy ((prodDist P r).map (fun z => (fun i => (z i).2 j, g (fun i => (z i).1)))) / (r : ℝ) =
              ((N : ℝ) * condEntropy ((prodDist P r).map (fun z => (fun i => (z i).2 j, g (fun i => (z i).1))))) / (n : ℝ) := by
            rw [div_eq_div_iff hr_pos.ne' hn_pos.ne']; rw [hN_cast]; ring
          rw [hdiv1]; ring
        rw [hdiff, abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
        have hbd := (div_lt_iff₀ hn_pos).mp herr_lt
        rw [abs_of_nonneg hshj.1]
        have hAnn : 0 ≤ Aconst := by positivity
        linarith [hshj.2, mul_nonneg hCnn (Real.sqrt_nonneg (n : ℝ))]
    -- Pass from kSourceSet P to closure = kSourceRegion P
    rintro _ ⟨v, hv, t, ht, rfl⟩
    have hmem : (v, t) ∈ closure (kSourceSet P ×ˢ Set.Icc (0 : ℝ) hAX) := by
      rw [closure_prod_eq, isClosed_Icc.closure_eq]; exact ⟨hv, ht⟩
    have hcont : Continuous (fun p : (Fin (m + 1) → ℝ) × ℝ => p.1 + p.2 • Pi.single 0 1) :=
      continuous_fst.add (continuous_snd.smul continuous_const)
    have himg := image_closure_subset_closure_image hcont ⟨(v, t), hmem, rfl⟩
    refine closure_minimal (fun _ => ?_) isClosed_closure himg
    rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
    exact hset u hu s hs
  have hreg_eq : kSourceRegion P' = RHS := Set.Subset.antisymm hfwd hrev
  refine ⟨hreg_eq, fun w => ?_⟩
  -- Support function identity: s_{P'}(w) = s_P(w) + hAX * max (w 0) 0
  have hhAX_nn : 0 ≤ hAX := condEntropy_nonneg _
  apply le_antisymm
  · rw [kSourceSupport_le_iff]
    intro v' hv'
    rw [hreg_eq] at hv'
    rcases hv' with ⟨v, hv, t, ⟨ht0, htH⟩, rfl⟩
    have hdot : dot w (v + t • Pi.single 0 1) = dot w v + t * w 0 := by
      unfold dot; rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
        Pi.single_eq_of_ne (Fin.succ_ne_zero _), mul_zero, add_zero]
      ring
    rw [hdot]
    have hle1 := dot_le_kSourceSupport P w hv
    have hle2 : t * w 0 ≤ hAX * max (w 0) 0 := by
      rcases le_total (w 0) 0 with h | h
      · rw [max_eq_right h, mul_zero]; nlinarith
      · rw [max_eq_left h]; nlinarith
    linarith
  · obtain ⟨vStar, hvStar, hsup⟩ := kSourceSupport_attained P w
    let tStar : ℝ := if 0 ≤ w 0 then hAX else 0
    have htStar_mem : tStar ∈ Set.Icc (0 : ℝ) hAX := by
      dsimp only [tStar]; split_ifs
      · exact ⟨hhAX_nn, le_rfl⟩
      · exact ⟨le_rfl, hhAX_nn⟩
    have hv'_mem : vStar + tStar • Pi.single 0 1 ∈ kSourceRegion P' := by
      rw [hreg_eq]; exact ⟨vStar, hvStar, tStar, htStar_mem, rfl⟩
    have hle := dot_le_kSourceSupport P' w hv'_mem
    have hdot : dot w (vStar + tStar • Pi.single 0 1) = dot w vStar + hAX * max (w 0) 0 := by
      unfold dot; rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
        Pi.single_eq_of_ne (Fin.succ_ne_zero _), mul_zero, add_zero, tStar]
      split_ifs with h
      · rw [max_eq_left h]; ring
      · rw [max_eq_right (le_of_not_ge h)]; ring
    linarith

/-! ### Part (b): Total-Variation Coupling Continuity (`prop:structural`(b)) -/

/-- Monotone Fano upper bound `b_k(z) := h₂(a) + a log₂(k - 1)` with `a = min(z, 1 - 1/k)` for `k ≥ 2`,
    and `0` for `k ≤ 1`. -/
noncomputable def fanoBound (k : ℕ) (z : ℝ) : ℝ :=
  if k ≤ 1 then 0
  else
    let a := min z (1 - 1 / (k : ℝ))
    binaryEntropy a + a * log2 ((k : ℝ) - 1)

/-- Monotonicity of `b_k(z)` and Fano bound `H(B | B̃) ≤ b_k(z)` whenever `Pr[B ≠ B̃] ≤ z`. -/
lemma condEntropy_le_fanoBound {α : Type} [Fintype α] [Nonempty α]
    (R : ProbDist (α × α)) {z : ℝ} (hz : InfoTheory.Bridge.estErrorProb R id ≤ z) :
    condEntropy R ≤ fanoBound (Fintype.card α) z := by
  classical
  unfold fanoBound
  split_ifs with hk
  · have h1 : Fintype.card α = 1 := le_antisymm hk Fintype.card_pos
    calc condEntropy R ≤ shannonEntropy R.fst := condEntropy_le_shannonEntropy R
      _ ≤ log2 (Fintype.card α : ℝ) := shannonEntropy_le_log2_card _
      _ = 0 := by rw [h1]; simp [log2]
  · have hk2 : 2 ≤ Fintype.card α := by omega
    have hk_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hk1_pos : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hk2
      linarith
    set pe := InfoTheory.Bridge.estErrorProb R id
    set thr := 1 - 1 / (Fintype.card α : ℝ)
    -- Value at thr equals log2 (Fintype.card α)
    have hval_thr : binaryEntropy thr + thr * log2 ((Fintype.card α : ℝ) - 1) =
        log2 (Fintype.card α : ℝ) := by
      have hthr0 : 0 < thr := by
        dsimp only [thr]; rw [sub_pos, div_lt_one hk_pos]
        have h2 : (2 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hk2
        linarith
      have h1sub : 1 - thr = 1 / (Fintype.card α : ℝ) := by dsimp only [thr]; ring
      have hthr_eq : thr = ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ) := by
        dsimp only [thr]; field_simp [hk_pos.ne']
      unfold binaryEntropy negPLogP log2
      rw [if_neg (not_le.mpr hthr0), if_neg (not_le.mpr (by rw [h1sub]; positivity))]
      rw [h1sub, hthr_eq, Real.log_div hk1_pos.ne' hk_pos.ne', Real.log_div one_ne_zero hk_pos.ne', Real.log_one]
      field_simp [hk_pos.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
      ring
    -- By Fano's inequality, condEntropy R ≤ min (log2 |α|) (h₂(pe) + pe * log2(|α| - 1))
    -- If z ≥ thr, min z thr = thr, so RHS = log2 |α| ≥ H(R.fst) ≥ condEntropy R!
    rcases le_total thr z with htz | hzt
    · rw [min_eq_right htz, hval_thr]
      exact le_trans (condEntropy_le_shannonEntropy R) (shannonEntropy_le_log2_card _)
    · -- z < thr, so pe ≤ z ≤ thr; show g(p) = binaryEntropy p + p * log2 (k - 1) is nondecreasing on [0, thr]!
      rw [min_eq_left hzt]
      have hfano := InfoTheory.Bridge.fano_inequality R id hk2
      refine le_trans hfano ?_
      have hpe0 : 0 ≤ pe := InfoTheory.Bridge.estErrorProb_nonneg R id
      have hz0 : 0 ≤ z := le_trans hpe0 hz
      by_cases hpe_eq : pe = z
      · dsimp only [pe] at hpe_eq; rw [hpe_eq]
      · have hlt : pe < z := lt_of_le_of_ne hz hpe_eq
        -- Show g(p) = binaryEntropy p + p * log2 (k - 1) is monotone on [pe, z] ⊆ [0, thr] via MVT!
        let g : ℝ → ℝ := fun p => binaryEntropy p + p * log2 ((Fintype.card α : ℝ) - 1)
        have hcont : ContinuousOn g (Set.Icc pe z) := by
          have hneg : Continuous negPLogP := by
            have heq : negPLogP = fun t => -(max t 0 * Real.log (max t 0)) / Real.log 2 := by
              funext t; unfold negPLogP log2
              by_cases h : t ≤ 0
              · rw [if_pos h, max_eq_right h]; simp
              · rw [if_neg h, max_eq_left (le_of_not_ge h)]; ring
            rw [heq]; exact ((Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg).div_const _
          have hbe : Continuous binaryEntropy :=
            hneg.add (hneg.comp (continuous_const.sub continuous_id))
          exact (hbe.add (continuous_id.mul continuous_const)).continuousOn
        have hderiv : ∀ x ∈ Set.Ioo pe z,
            HasDerivAt g (log2 (((Fintype.card α : ℝ) - 1) * (1 - x) / x)) x := by
          intro x ⟨hx1, hx2⟩
          have hx0 : 0 < x := lt_of_le_of_lt hpe0 hx1
          have hx1' : x < 1 := by
            have hthr1 : thr < 1 := by dsimp only [thr]; linarith [div_pos one_pos hk_pos]
            linarith
          have h1x : 0 < 1 - x := sub_pos.mpr hx1'
          -- On Ioo 0 1, binaryEntropy x = -(x log x + (1-x) log (1-x)) / log 2
          have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          have hbe_eq : g =ᶠ[nhds x] fun t =>
              (-(t * Real.log t) - (1 - t) * Real.log (1 - t)) / Real.log 2 +
              t * (Real.log ((Fintype.card α : ℝ) - 1) / Real.log 2) := by
            filter_upwards [Ioo_mem_nhds hx0 hx1'] with t ⟨ht0, ht1⟩
            dsimp only [g, binaryEntropy, negPLogP, log2]
            rw [if_neg (not_le.mpr ht0), if_neg (not_le.mpr (sub_pos.mpr ht1))]
            ring
          refine HasDerivAt.congr_of_eventuallyEq ?_ hbe_eq
          have hd1 : HasDerivAt (fun t => t * Real.log t) (Real.log x + 1) x := by
            have h0 := (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx0.ne')
            have hval : 1 * Real.log x + x * x⁻¹ = Real.log x + 1 := by field_simp [hx0.ne']
            rwa [hval] at h0
          have hd2 : HasDerivAt (fun t => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - x) + 1)) x := by
            have hsub : HasDerivAt (fun t => 1 - t) (-1) x := by
              have h0 := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
              rw [zero_sub] at h0; exact h0
            have hlog : HasDerivAt (fun t => Real.log (1 - t)) (-(1 - x)⁻¹) x := by
              have h0 := (Real.hasDerivAt_log h1x.ne').comp x hsub
              have hval : (1 - x)⁻¹ * (-1) = -(1 - x)⁻¹ := by ring
              rwa [hval] at h0
            have h0 := hsub.mul hlog
            have hval : (-1) * Real.log (1 - x) + (1 - x) * -(1 - x)⁻¹ = -(Real.log (1 - x) + 1) := by
              field_simp [h1x.ne']; ring
            rwa [hval] at h0
          have hd3 := (((hd1.neg.sub hd2).div_const (Real.log 2)).add
            ((hasDerivAt_id' x).mul_const (Real.log ((Fintype.card α : ℝ) - 1) / Real.log 2)))
          have hval3 : (-(Real.log x + 1) - -(Real.log (1 - x) + 1)) / Real.log 2 +
              1 * (Real.log ((Fintype.card α : ℝ) - 1) / Real.log 2) =
              log2 (((Fintype.card α : ℝ) - 1) * (1 - x) / x) := by
            unfold log2
            rw [Real.log_div (mul_pos hk1_pos h1x).ne' hx0.ne', Real.log_mul hk1_pos.ne' h1x.ne']
            field_simp [hlog2_ne]; ring
          rwa [hval3] at hd3
        have hderiv_nn : ∀ x ∈ Set.Ioo pe z, 0 ≤ log2 (((Fintype.card α : ℝ) - 1) * (1 - x) / x) := by
          intro x ⟨hx1, hx2⟩
          have hx0 : 0 < x := lt_of_le_of_lt hpe0 hx1
          unfold log2
          refine div_nonneg (Real.log_nonneg ?_) (Real.log_pos (by norm_num)).le
          rw [one_le_div hx0]
          have hxthr : x ≤ thr := le_trans hx2.le hzt
          have hthr_eq : thr = ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ) := by
            dsimp only [thr]; field_simp [hk_pos.ne']
          rw [hthr_eq, le_div_iff₀ hk_pos] at hxthr
          linarith
        exact monotoneOn_of_deriv_nonneg (convex_Icc pe z) hcont
          (fun x hx => (hderiv x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            have hx' : x ∈ Set.Ioo pe z := by simpa [interior_Icc] using hx
            rw [(hderiv x hx').deriv]
            exact hderiv_nn x hx')
          (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt.le

private lemma coupling_diff_le {n K : ℕ} {Ω β : Type}
    [Fintype Ω] [Fintype β]
    (C : ProbDist (Ω × Ω)) (F : (Fin n → Ω) → Fin K) (g₁ g₂ : Ω × Ω → β) :
    condEntropy ((prodDist C n).map (fun w => (fun i => g₁ (w i), F (fun i => (w i).1)))) -
    condEntropy ((prodDist C n).map (fun w => (fun i => g₂ (w i), F (fun i => (w i).1)))) ≤
    (n : ℝ) * condEntropy (C.map (fun pq => (g₁ pq, g₂ pq))) := by
  have h1 : condEntropy ((prodDist C n).map (fun w => (fun i => g₁ (w i), F (fun i => (w i).1)))) ≤
      condEntropy ((prodDist C n).map (fun w => ((fun i => g₁ (w i), fun i => g₂ (w i)), F (fun i => (w i).1)))) := by
    have := condEntropy_map_fst_le'
      ((prodDist C n).map (fun w => ((fun i => g₁ (w i), fun i => g₂ (w i)), F (fun i => (w i).1)))) Prod.fst
    rw [InfoTheory.Bridge.map_comp_eq] at this
    dsimp only [Function.comp_def] at this; exact this
  have h2 : condEntropy ((prodDist C n).map (fun w => ((fun i => g₁ (w i), fun i => g₂ (w i)), F (fun i => (w i).1)))) =
      condEntropy ((prodDist C n).map (fun w => (fun i => g₂ (w i), F (fun i => (w i).1)))) +
      condEntropy ((prodDist C n).map (fun w => (fun i => g₁ (w i), (fun i => g₂ (w i), F (fun i => (w i).1))))) := by
    unfold condEntropy
    have hs1 := InfoTheory.Bridge.shannonEntropy_map_injective
      ((prodDist C n).map (fun w => ((fun i => g₁ (w i), fun i => g₂ (w i)), F (fun i => (w i).1))))
      (f := fun p => (p.1.1, (p.1.2, p.2)))
      (fun a b h => by
        rcases a with ⟨⟨a1, a2⟩, a3⟩; rcases b with ⟨⟨b1, b2⟩, b3⟩
        have h1 := Prod.mk.inj h; have h2 := Prod.mk.inj h1.2
        exact Prod.ext (Prod.ext h1.1 h2.1) h2.2)
    rw [InfoTheory.Bridge.map_comp_eq] at hs1
    dsimp only [Function.comp_def] at hs1
    have hs2 : ((prodDist C n).map (fun w => (fun i => g₁ (w i), (fun i => g₂ (w i), F (fun i => (w i).1))))).snd =
        (prodDist C n).map (fun w => (fun i => g₂ (w i), F (fun i => (w i).1))) := by
      rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
      apply congrArg (fun g => (prodDist C n).map g); rfl
    have hs3 : ((prodDist C n).map (fun w => ((fun i => g₁ (w i), fun i => g₂ (w i)), F (fun i => (w i).1)))).snd =
        ((prodDist C n).map (fun w => (fun i => g₂ (w i), F (fun i => (w i).1)))).snd := by
      rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
      apply congrArg (fun g => (prodDist C n).map g); rfl
    rw [hs1, hs2, hs3]; ring
  have h3 : condEntropy ((prodDist C n).map (fun w => (fun i => g₁ (w i), (fun i => g₂ (w i), F (fun i => (w i).1))))) ≤
      condEntropy ((prodDist C n).map (fun w => (fun i => g₁ (w i), fun i => g₂ (w i)))) := by
    have := InfoTheory.Bridge.condEntropy_le_map_right
      ((prodDist C n).map (fun w => (fun i => g₁ (w i), (fun i => g₂ (w i), F (fun i => (w i).1))))) Prod.fst
    rw [InfoTheory.Bridge.map_comp_eq] at this
    dsimp only [Function.comp_def] at this; exact this
  have h4 : condEntropy ((prodDist C n).map (fun w => (fun i => g₁ (w i), fun i => g₂ (w i)))) =
      (n : ℝ) * condEntropy (C.map (fun pq => (g₁ pq, g₂ pq))) := by
    have hpair : (prodDist C n).map (fun w => (fun i => g₁ (w i), fun i => g₂ (w i))) =
        (prodDist (C.map (fun pq => (g₁ pq, g₂ pq))) n).map (fun w => (fun i => (w i).1, fun i => (w i).2)) := by
      rw [← prodDist_map, InfoTheory.Bridge.map_comp_eq]
      apply congrArg (fun g => (prodDist C n).map g); rfl
    rw [hpair, condEntropy_prodDist_pair]
  linarith

private lemma estErrorProb_swap_id {β : Type} [Fintype β] (R : ProbDist (β × β)) :
    InfoTheory.Bridge.estErrorProb (R.map Prod.swap) id = InfoTheory.Bridge.estErrorProb R id := by
  classical
  have h1 := InfoTheory.Bridge.one_sub_estErrorProb (R.map Prod.swap) id
  have h2 := InfoTheory.Bridge.one_sub_estErrorProb R id
  have hdiag : ∀ b : β, (R.map Prod.swap).pmf (b, b) = R.pmf (b, b) := fun b => by
    dsimp only [ProbDist.map]
    rw [Finset.sum_eq_single (b, b)]
    · simp
    · intro p _ hne
      rcases p with ⟨p1, p2⟩
      simp only [Prod.swap_prod_mk]
      rw [if_neg (fun h => hne (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1))]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum : ∑ b : β, (R.map Prod.swap).pmf (b, b) = ∑ b : β, R.pmf (b, b) :=
    Finset.sum_congr rfl fun b _ => hdiag b
  simp only [id_eq] at h1 h2
  linarith

private lemma coupling_P_eq_C {n K : ℕ} {Ω β : Type}
    [Fintype Ω] [Fintype β]
    (P : ProbDist Ω) (C : ProbDist (Ω × Ω)) (hC_fst : C.fst = P)
    (F : (Fin n → Ω) → Fin K) (hB : Ω → β) :
    (prodDist P n).map (fun w => (fun i => hB (w i), F w)) =
      (prodDist C n).map (fun w => (fun i => hB (w i).1, F (fun i => (w i).1))) := by
  rw [← hC_fst, fst_eq_map, ← prodDist_map C Prod.fst n, InfoTheory.Bridge.map_comp_eq]
  apply congrArg (fun g => (prodDist C n).map g); rfl

private lemma abs_div_sub_div_le {a b m r : ℝ} (hr : 0 < r) (h1 : a - b ≤ r * m) (h2 : b - a ≤ r * m) :
    |a / r - b / r| ≤ m := by
  rw [← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr, abs_le]
  constructor <;> linarith

private lemma coupling_diff_le_pair {n K : ℕ} {Ω β : Type}
    [Fintype Ω] [Fintype β]
    (C : ProbDist (Ω × Ω)) (F : (Fin n → Ω) → Fin K) (hB : Ω → β) :
    (condEntropy ((prodDist C n).map (fun w => (fun i => hB (w i).1, F (fun i => (w i).1)))) -
     condEntropy ((prodDist C n).map (fun w => (fun i => hB (w i).2, F (fun i => (w i).1)))) ≤
     (n : ℝ) * condEntropy (C.map (fun pq => (hB pq.1, hB pq.2)))) ∧
    (condEntropy ((prodDist C n).map (fun w => (fun i => hB (w i).2, F (fun i => (w i).1)))) -
     condEntropy ((prodDist C n).map (fun w => (fun i => hB (w i).1, F (fun i => (w i).1)))) ≤
     (n : ℝ) * condEntropy (C.map (fun pq => (hB pq.2, hB pq.1)))) := by
  have h1 := coupling_diff_le C F (fun pq => hB pq.1) (fun pq => hB pq.2)
  have h2 := coupling_diff_le C F (fun pq => hB pq.2) (fun pq => hB pq.1)
  have e1 : (prodDist C n).map (fun w => (fun i => (fun pq : Ω × Ω => hB pq.1) (w i), F (fun i => (w i).1))) =
      (prodDist C n).map (fun w => (fun i => hB (w i).1, F (fun i => (w i).1))) :=
    congrArg (fun g => (prodDist C n).map g) rfl
  have e2 : (prodDist C n).map (fun w => (fun i => (fun pq : Ω × Ω => hB pq.2) (w i), F (fun i => (w i).1))) =
      (prodDist C n).map (fun w => (fun i => hB (w i).2, F (fun i => (w i).1))) :=
    congrArg (fun g => (prodDist C n).map g) rfl
  have e3 : C.map (fun pq => ((fun pq : Ω × Ω => hB pq.1) pq, (fun pq : Ω × Ω => hB pq.2) pq)) =
      C.map (fun pq => (hB pq.1, hB pq.2)) :=
    congrArg (fun g => C.map g) rfl
  have e4 : C.map (fun pq => ((fun pq : Ω × Ω => hB pq.2) pq, (fun pq : Ω × Ω => hB pq.1) pq)) =
      C.map (fun pq => (hB pq.2, hB pq.1)) :=
    congrArg (fun g => C.map g) rfl
  rw [e1, e2, e3] at h1
  rw [e1, e2, e4] at h2
  exact ⟨h1, h2⟩

private lemma coupling_coord_diff_of_le {n K : ℕ} {Ω β : Type}
    [Fintype Ω] [Fintype β]
    (P : ProbDist Ω) (C : ProbDist (Ω × Ω)) (hC_fst : C.fst = P) (hn : 1 ≤ n)
    (F : (Fin n → Ω) → Fin K) (hB : Ω → β) (m : ℝ)
    (h1 : condEntropy (C.map (fun pq => (hB pq.1, hB pq.2))) ≤ m)
    (h2 : condEntropy (C.map (fun pq => (hB pq.2, hB pq.1))) ≤ m) :
    |condEntropy ((prodDist P n).map (fun w => (fun i => hB (w i), F w))) / (n : ℝ) -
     condEntropy ((prodDist C n).map (fun w => (fun i => hB (w i).2, F (fun i => (w i).1)))) / (n : ℝ)| ≤ m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hP := congrArg condEntropy (coupling_P_eq_C P C hC_fst F hB)
  have hpair := coupling_diff_le_pair C F hB
  rw [hP]
  exact abs_div_sub_div_le hn_pos
    (le_trans hpair.1 (mul_le_mul_of_nonneg_left h1 hn_pos.le))
    (le_trans hpair.2 (mul_le_mul_of_nonneg_left h2 hn_pos.le))

private lemma coupling_coord_diff {n K : ℕ} {Ω β : Type}
    [Fintype Ω] [Fintype β] [Nonempty β]
    (P : ProbDist Ω) (C : ProbDist (Ω × Ω)) (hC_fst : C.fst = P) (hn : 1 ≤ n)
    (F : (Fin n → Ω) → Fin K) (hB : Ω → β) (z : ℝ)
    (hz : InfoTheory.Bridge.estErrorProb (C.map (fun pq => (hB pq.1, hB pq.2))) id ≤ z) :
    |condEntropy ((prodDist P n).map (fun w => (fun i => hB (w i), F w))) / (n : ℝ) -
     condEntropy ((prodDist C n).map (fun w => (fun i => hB (w i).2, F (fun i => (w i).1)))) / (n : ℝ)| ≤
    fanoBound (Fintype.card β) z := by
  have hswap_map : C.map (fun pq => (hB pq.2, hB pq.1)) = (C.map (fun pq => (hB pq.1, hB pq.2))).map Prod.swap := by
    rw [InfoTheory.Bridge.map_comp_eq]; apply congrArg (fun g => C.map g); rfl
  have hswap_err : InfoTheory.Bridge.estErrorProb (C.map (fun pq => (hB pq.2, hB pq.1))) id ≤ z := by
    rw [hswap_map, estErrorProb_swap_id]; exact hz
  exact coupling_coord_diff_of_le P C hC_fst hn F hB (fanoBound (Fintype.card β) z)
    (condEntropy_le_fanoBound _ hz) (condEntropy_le_fanoBound _ hswap_err)

set_option maxHeartbeats 600000 in
/-- **Proposition 1(b) (`prop:structural`)**: Total-variation coupling continuity bound
    `|s_P(w) - s_Q(w)| ≤ |w₀| b_{k₀}(δ) + ∑_j |w_j| b_{k_j}(3 δ)`. -/
theorem coupling_continuity_bound {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P Q : ProbDist (X × (∀ j : Fin m, Y j))) (w : Fin (m + 1) → ℝ) :
    let δ := tvDistance P Q
    |kSourceSupport P w - kSourceSupport Q w| ≤
      |w 0| * fanoBound (Fintype.card X) δ +
      ∑ j : Fin m, |w j.succ| * fanoBound (Fintype.card (Y j)) (3 * δ) := by
  classical
  intro δ
  haveI : Nonempty X := ⟨(Classical.choice (probDist_nonempty P)).1⟩
  haveI : ∀ j : Fin m, Nonempty (Y j) := fun j => ⟨(Classical.choice (probDist_nonempty P)).2 j⟩
  -- Prove one-sided bound s_P(w) - s_Q(w) ≤ RHS, then symmetrize via tvDistance_comm!
  have hone : ∀ (P Q : ProbDist (X × (∀ j : Fin m, Y j))),
      kSourceSupport P w - kSourceSupport Q w ≤
        |w 0| * fanoBound (Fintype.card X) (tvDistance P Q) +
        ∑ j : Fin m, |w j.succ| * fanoBound (Fintype.card (Y j)) (3 * tvDistance P Q) := by
    intro P Q
    set δ := tvDistance P Q
    -- Extract conditional channels WP, WQ from P, Q
    let x₀ : X := Classical.arbitrary X
    let y₀ : ∀ j : Fin m, Y j := fun j => Classical.arbitrary (Y j)
    let WP : Channel X (∀ j : Fin m, Y j) := fun x =>
      if hx : 0 < P.fst.pmf x then
        { pmf := fun y => P.pmf (x, y) / P.fst.pmf x
          nonneg := fun y => div_nonneg (P.nonneg _) hx.le
          sum_one := by rw [← Finset.sum_div, div_eq_one_iff_eq hx.ne']; rfl }
      else pointMass y₀
    let WQ : Channel X (∀ j : Fin m, Y j) := fun x =>
      if hx : 0 < Q.fst.pmf x then
        { pmf := fun y => Q.pmf (x, y) / Q.fst.pmf x
          nonneg := fun y => div_nonneg (Q.nonneg _) hx.le
          sum_one := by rw [← Finset.sum_div, div_eq_one_iff_eq hx.ne']; rfl }
      else pointMass y₀
    -- Maximal coupling of X ~ P.fst and X̃ ~ Q.fst
    let RX : ProbDist (X × X) := InfoTheory.Bridge.maxCoupling P.fst Q.fst
    -- Conditional coupling of (Y, Ỹ) given (x, x̃): maximal when x = x̃, independent otherwise!
    let RYY : X × X → ProbDist ((∀ j : Fin m, Y j) × (∀ j : Fin m, Y j)) := fun xx =>
      if xx.1 = xx.2 then InfoTheory.Bridge.maxCoupling (WP xx.1) (WQ xx.2)
      else (WP xx.1).prod (WQ xx.2)
    -- Full single-letter coupling C : ProbDist ((X × (∀ j, Y j)) × (X × (∀ j, Y j)))
    let C : ProbDist ((X × (∀ j : Fin m, Y j)) × (X × (∀ j : Fin m, Y j))) :=
      { pmf := fun pq => RX.pmf (pq.1.1, pq.2.1) * (RYY (pq.1.1, pq.2.1)).pmf (pq.1.2, pq.2.2)
        nonneg := fun pq => mul_nonneg (RX.nonneg _) ((RYY _).nonneg _)
        sum_one := by
          let e : ((X × (∀ j, Y j)) × (X × (∀ j, Y j))) ≃ ((X × X) × ((∀ j, Y j) × (∀ j, Y j))) :=
            { toFun := fun pq => ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2))
              invFun := fun r => ((r.1.1, r.2.1), (r.1.2, r.2.2))
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          change ∑ pq : (X × (∀ j, Y j)) × (X × (∀ j, Y j)), RX.pmf (pq.1.1, pq.2.1) * (RYY (pq.1.1, pq.2.1)).pmf (pq.1.2, pq.2.2) = 1
          rw [Fintype.sum_equiv e (fun pq => RX.pmf (pq.1.1, pq.2.1) * (RYY (pq.1.1, pq.2.1)).pmf (pq.1.2, pq.2.2))
            (fun r => RX.pmf r.1 * (RYY r.1).pmf r.2) (fun _ => rfl)]
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, (RYY _).sum_one, mul_one]
          exact RX.sum_one }
    -- Verify marginals C.fst = P and C.snd = Q
    have hC_fst : C.fst = P := by
      apply ProbDist.ext_pmf; funext ⟨x, y⟩
      change ∑ q : X × (∀ j, Y j), RX.pmf (x, q.1) * (RYY (x, q.1)).pmf (y, q.2) = P.pmf (x, y)
      rw [Fintype.sum_prod_type]
      have hinner : ∀ x' : X, ∑ y' : ∀ j, Y j, RX.pmf (x, x') * (RYY (x, x')).pmf (y, y') =
          RX.pmf (x, x') * (WP x).pmf y := by
        intro x'
        rw [← Finset.mul_sum]; congr 1
        change (RYY (x, x')).fst.pmf y = (WP x).pmf y
        dsimp only [RYY]; split_ifs with h
        · rw [InfoTheory.Bridge.maxCoupling_fst]
        · rw [probDist_prod_fst']
      simp_rw [hinner, ← Finset.sum_mul]
      have hRXfst : ∑ x' : X, RX.pmf (x, x') = P.fst.pmf x := by
        change RX.fst.pmf x = P.fst.pmf x; rw [InfoTheory.Bridge.maxCoupling_fst]
      rw [hRXfst]
      by_cases hx : 0 < P.fst.pmf x
      · dsimp only [WP]; rw [dif_pos hx, mul_div_cancel₀ _ hx.ne']
      · have hx0 : P.fst.pmf x = 0 := le_antisymm (not_lt.mp hx) (P.fst.nonneg x)
        have hP0 : P.pmf (x, y) = 0 := le_antisymm
          (le_trans (Finset.single_le_sum (fun y' _ => P.nonneg (x, y')) (Finset.mem_univ y)) (le_of_eq hx0))
          (P.nonneg _)
        rw [hx0, zero_mul, hP0]
    have hC_snd : C.snd = Q := by
      apply ProbDist.ext_pmf; funext ⟨x', y'⟩
      change ∑ p : X × (∀ j, Y j), RX.pmf (p.1, x') * (RYY (p.1, x')).pmf (p.2, y') = Q.pmf (x', y')
      rw [Fintype.sum_prod_type]
      have hinner : ∀ x : X, ∑ y : ∀ j, Y j, RX.pmf (x, x') * (RYY (x, x')).pmf (y, y') =
          RX.pmf (x, x') * (WQ x').pmf y' := by
        intro x
        rw [← Finset.mul_sum]; congr 1
        change (RYY (x, x')).snd.pmf y' = (WQ x').pmf y'
        dsimp only [RYY]; split_ifs with h
        · rw [InfoTheory.Bridge.maxCoupling_snd]
        · rw [probDist_prod_snd']
      simp_rw [hinner, ← Finset.sum_mul]
      have hRXsnd : ∑ x : X, RX.pmf (x, x') = Q.fst.pmf x' := by
        change RX.snd.pmf x' = Q.fst.pmf x'; rw [InfoTheory.Bridge.maxCoupling_snd]
      rw [hRXsnd]
      by_cases hx : 0 < Q.fst.pmf x'
      · dsimp only [WQ]; rw [dif_pos hx, mul_div_cancel₀ _ hx.ne']
      · have hx0 : Q.fst.pmf x' = 0 := le_antisymm (not_lt.mp hx) (Q.fst.nonneg x')
        have hQ0 : Q.pmf (x', y') = 0 := le_antisymm
          (le_trans (Finset.single_le_sum (fun y _ => Q.nonneg (x', y)) (Finset.mem_univ y')) (le_of_eq hx0))
          (Q.nonneg _)
        rw [hx0, zero_mul, hQ0]
    -- Mismatch probabilities under C: Pr[X ≠ X̃] ≤ δ and Pr[Y_j ≠ Ỹ_j] ≤ 3 δ
    have hRX_err : InfoTheory.Bridge.estErrorProb (C.map (fun pq => (pq.1.1, pq.2.1))) id ≤ δ := by
      have hmap : C.map (fun pq => (pq.1.1, pq.2.1)) = RX := by
        apply ProbDist.ext_pmf; funext ⟨x, x'⟩
        dsimp only [ProbDist.map, C]
        let e : ((X × (∀ j, Y j)) × (X × (∀ j, Y j))) ≃ ((X × X) × ((∀ j, Y j) × (∀ j, Y j))) :=
          { toFun := fun pq => ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2))
            invFun := fun r => ((r.1.1, r.2.1), (r.1.2, r.2.2))
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [Fintype.sum_equiv e _ (fun r => if r.1 = (x, x') then RX.pmf r.1 * (RYY r.1).pmf r.2 else 0)
          (fun pq => by simp [e])]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (x, x')]
        · simp only [↓reduceIte, ← Finset.mul_sum, (RYY _).sum_one, mul_one]
        · intro xx _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmap, InfoTheory.Bridge.maxCoupling_estErrorProb]
      exact InfoTheory.Bridge.tvDistance_fst_le P Q
    have hRY_err : ∀ j : Fin m, InfoTheory.Bridge.estErrorProb (C.map (fun pq => (pq.1.2 j, pq.2.2 j))) id ≤ 3 * δ := by
      intro j
      -- Pr[Y_j ≠ Ỹ_j] ≤ Pr[Y ≠ Ỹ] ≤ Pr[X ≠ X̃] + ∑_x min(P(x), Q(x)) * TV(WP x, WQ x) ≤ δ + 2 δ = 3 δ!
      have hd0 : tvDistance P.fst Q.fst ≤ δ := InfoTheory.Bridge.tvDistance_fst_le P Q
      -- Bound 1 - Pr[Y_j = Ỹ_j] ≤ 1 - Pr[X = X̃ ∧ Y = Ỹ] = 1 - ∑_x min(P(x), Q(x)) * (1 - TV(WP x, WQ x))
      have h1 : InfoTheory.Bridge.estErrorProb (C.map (fun pq => (pq.1.2 j, pq.2.2 j))) id ≤
          tvDistance P.fst Q.fst +
            ∑ x : X, min (P.fst.pmf x) (Q.fst.pmf x) * tvDistance (WP x) (WQ x) := by
        have hsub := InfoTheory.Bridge.one_sub_estErrorProb (C.map (fun pq => (pq.1.2 j, pq.2.2 j))) id
        -- ∑ y, Pr[Y_j = y ∧ Ỹ_j = y] ≥ ∑ x, ∑ y_all, C((x, y_all), (x, y_all))
        have hdiag_ge : ∑ x : X, min (P.fst.pmf x) (Q.fst.pmf x) * (1 - tvDistance (WP x) (WQ x)) ≤
            ∑ y : Y j, (C.map (fun pq => (pq.1.2 j, pq.2.2 j))).pmf (y, y) := by
          have hsum_C : ∑ y : Y j, (C.map (fun pq => (pq.1.2 j, pq.2.2 j))).pmf (y, y) =
              ∑ pq, if pq.1.2 j = pq.2.2 j then C.pmf pq else 0 := by
            simp only [ProbDist.map]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun pq _ => ?_
            rw [Finset.sum_eq_single (pq.1.2 j)]
            · by_cases h : pq.1.2 j = pq.2.2 j <;> simp [h, eq_comm]
            · intro y _ hne; rw [if_neg (fun heq => hne (Prod.mk.inj heq).1.symm)]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_C]
          have hle_all : ∑ pq : (X × (∀ j, Y j)) × (X × (∀ j, Y j)),
                (if pq.1.1 = pq.2.1 ∧ pq.1.2 = pq.2.2 then C.pmf pq else 0) ≤
              ∑ pq, if pq.1.2 j = pq.2.2 j then C.pmf pq else 0 :=
            Finset.sum_le_sum fun pq _ => by
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd (congrFun h1.2 j) h2
              · exact C.nonneg pq
              · exact le_rfl
          refine le_trans (le_of_eq ?_) hle_all
          -- Evaluate LHS = ∑ x, ∑ y, RX(x, x) * maxCoupling(WP x, WQ x)(y, y)
          let e : ((X × (∀ j, Y j)) × (X × (∀ j, Y j))) ≃ ((X × X) × ((∀ j, Y j) × (∀ j, Y j))) :=
            { toFun := fun pq => ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2))
              invFun := fun r => ((r.1.1, r.2.1), (r.1.2, r.2.2))
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          dsimp only [C]
          rw [Fintype.sum_equiv e (fun pq => if pq.1.1 = pq.2.1 ∧ pq.1.2 = pq.2.2 then RX.pmf (pq.1.1, pq.2.1) * (RYY (pq.1.1, pq.2.1)).pmf (pq.1.2, pq.2.2) else 0)
            (fun r => if r.1.1 = r.1.2 ∧ r.2.1 = r.2.2 then RX.pmf r.1 * (RYY r.1).pmf r.2 else 0) (fun _ => rfl)]
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x]
          · rw [Fintype.sum_prod_type]
            have hinner : ∑ y : ∀ j, Y j, ∑ y' : ∀ j, Y j,
                  (if x = x ∧ y = y' then RX.pmf (x, x) * (RYY (x, x)).pmf (y, y') else 0) =
                RX.pmf (x, x) * ∑ y : ∀ j, Y j, (RYY (x, x)).pmf (y, y) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_eq_single y]
              · simp
              · intro y' _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hinner, InfoTheory.Bridge.maxCoupling_diag]
            congr 1
            have hmc : ∑ y : ∀ j, Y j, (RYY (x, x)).pmf (y, y) = 1 - tvDistance (WP x) (WQ x) := by
              dsimp only [RYY]; rw [if_pos rfl]
              simp_rw [InfoTheory.Bridge.maxCoupling_diag]
              linarith [InfoTheory.Bridge.tvDistance_eq_one_sub_sum_min (WP x) (WQ x)]
            exact hmc.symm
          · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have htv_sum : ∑ x : X, min (P.fst.pmf x) (Q.fst.pmf x) = 1 - tvDistance P.fst Q.fst := by
          linarith [InfoTheory.Bridge.tvDistance_eq_one_sub_sum_min P.fst Q.fst]
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib] at hdiag_ge
        rw [htv_sum] at hdiag_ge
        simp only [id_eq] at hsub
        linarith
      -- Bound ∑_x min(a_x, b_x) * TV(WP x, WQ x) ≤ δ + d₀ ≤ 2 δ!
      have h2 : ∑ x : X, min (P.fst.pmf x) (Q.fst.pmf x) * tvDistance (WP x) (WQ x) ≤
          δ + tvDistance P.fst Q.fst := by
        have hpt : ∀ x : X, min (P.fst.pmf x) (Q.fst.pmf x) * tvDistance (WP x) (WQ x) ≤
            (1 / 2 : ℝ) * (∑ y : ∀ j, Y j, |P.pmf (x, y) - Q.pmf (x, y)|) +
            (1 / 2 : ℝ) * |P.fst.pmf x - Q.fst.pmf x| := by
          intro x
          unfold tvDistance
          have hsum_le : min (P.fst.pmf x) (Q.fst.pmf x) * ∑ y : ∀ j, Y j, |(WP x).pmf y - (WQ x).pmf y| ≤
              (∑ y : ∀ j, Y j, |P.pmf (x, y) - Q.pmf (x, y)|) + |P.fst.pmf x - Q.fst.pmf x| := by
            rw [Finset.mul_sum]
            set a := P.fst.pmf x; set b := Q.fst.pmf x
            by_cases hm0 : min a b = 0
            · rw [hm0]; simp only [zero_mul, Finset.sum_const_zero]
              exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
            · have ha_pos : 0 < a := lt_of_le_of_ne (P.fst.nonneg x) (fun h => hm0 (by rw [← h, min_eq_left (Q.fst.nonneg x)]))
              have hb_pos : 0 < b := lt_of_le_of_ne (Q.fst.nonneg x) (fun h => hm0 (by rw [← h, min_eq_right (P.fst.nonneg x)]))
              have hWP : ∀ y, a * (WP x).pmf y = P.pmf (x, y) := fun y => by
                dsimp only [WP]; rw [dif_pos ha_pos, mul_div_cancel₀ _ ha_pos.ne']
              have hWQ : ∀ y, b * (WQ x).pmf y = Q.pmf (x, y) := fun y => by
                dsimp only [WQ]; rw [dif_pos hb_pos, mul_div_cancel₀ _ hb_pos.ne']
              rcases le_total a b with hab | hba
              · rw [min_eq_left hab]
                calc ∑ y, a * |(WP x).pmf y - (WQ x).pmf y|
                    = ∑ y, |P.pmf (x, y) - a * (WQ x).pmf y| := Finset.sum_congr rfl fun y _ => by
                        calc a * |(WP x).pmf y - (WQ x).pmf y|
                            = |a| * |(WP x).pmf y - (WQ x).pmf y| := by rw [abs_of_pos ha_pos]
                          _ = |a * ((WP x).pmf y - (WQ x).pmf y)| := (abs_mul _ _).symm
                          _ = |P.pmf (x, y) - a * (WQ x).pmf y| := by rw [mul_sub, hWP y]
                  _ ≤ ∑ y, (|P.pmf (x, y) - Q.pmf (x, y)| + |(b - a) * (WQ x).pmf y|) :=
                        Finset.sum_le_sum fun y _ => by
                          have heq : P.pmf (x, y) - a * (WQ x).pmf y =
                              (P.pmf (x, y) - Q.pmf (x, y)) + (b - a) * (WQ x).pmf y := by rw [← hWQ y]; ring
                          rw [heq]; exact abs_add_le _ _
                  _ = (∑ y, |P.pmf (x, y) - Q.pmf (x, y)|) + |a - b| := by
                        rw [Finset.sum_add_distrib]; congr 1
                        have : ∑ y, |(b - a) * (WQ x).pmf y| = (b - a) * ∑ y, (WQ x).pmf y := by
                          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by
                            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg ((WQ x).nonneg y)]
                        rw [this, (WQ x).sum_one, mul_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
              · rw [min_eq_right hba]
                calc ∑ y, b * |(WP x).pmf y - (WQ x).pmf y|
                    = ∑ y, |b * (WP x).pmf y - Q.pmf (x, y)| := Finset.sum_congr rfl fun y _ => by
                        calc b * |(WP x).pmf y - (WQ x).pmf y|
                            = |b| * |(WP x).pmf y - (WQ x).pmf y| := by rw [abs_of_pos hb_pos]
                          _ = |b * ((WP x).pmf y - (WQ x).pmf y)| := (abs_mul _ _).symm
                          _ = |b * (WP x).pmf y - Q.pmf (x, y)| := by rw [mul_sub, hWQ y]
                  _ ≤ ∑ y, (|P.pmf (x, y) - Q.pmf (x, y)| + |(a - b) * (WP x).pmf y|) :=
                        Finset.sum_le_sum fun y _ => by
                          have heq : b * (WP x).pmf y - Q.pmf (x, y) =
                              (P.pmf (x, y) - Q.pmf (x, y)) - (a - b) * (WP x).pmf y := by rw [← hWP y]; ring
                          rw [heq]; exact abs_sub _ _
                  _ = (∑ y, |P.pmf (x, y) - Q.pmf (x, y)|) + |a - b| := by
                        rw [Finset.sum_add_distrib]; congr 1
                        have : ∑ y, |(a - b) * (WP x).pmf y| = (a - b) * ∑ y, (WP x).pmf y := by
                          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by
                            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg ((WP x).nonneg y)]
                        rw [this, (WP x).sum_one, mul_one, abs_of_nonneg (sub_nonneg.mpr hba)]
          linarith
        calc ∑ x : X, min (P.fst.pmf x) (Q.fst.pmf x) * tvDistance (WP x) (WQ x)
            ≤ ∑ x : X, ((1 / 2 : ℝ) * (∑ y : ∀ j, Y j, |P.pmf (x, y) - Q.pmf (x, y)|) +
                (1 / 2 : ℝ) * |P.fst.pmf x - Q.fst.pmf x|) := Finset.sum_le_sum fun x _ => hpt x
          _ = δ + tvDistance P.fst Q.fst := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              dsimp only [δ]; unfold tvDistance
              rw [Fintype.sum_prod_type]
      linarith
    -- Now bound dot w v - kSourceSupport Q w for every v = kSourceTuple P n K f ∈ kSourceSet P!
    have hset : ∀ v ∈ kSourceSet P,
        dot w v - kSourceSupport Q w ≤
          |w 0| * fanoBound (Fintype.card X) δ +
          ∑ j : Fin m, |w j.succ| * fanoBound (Fintype.card (Y j)) (3 * δ) := by
      rintro _ ⟨n, K, f, hn, _, rfl⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      -- Construct reverse channel Q_X : Channel X X from RX (X̃ → X) so that F = f(X^n) is a stochastic auxiliary on X̃^n!
      let QX : Channel X X := fun x' =>
        if hx : 0 < Q.fst.pmf x' then
          { pmf := fun x => RX.pmf (x, x') / Q.fst.pmf x'
            nonneg := fun x => div_nonneg (RX.nonneg _) hx.le
            sum_one := by
              rw [← Finset.sum_div, div_eq_one_iff_eq hx.ne']
              change RX.snd.pmf x' = Q.fst.pmf x'; rw [InfoTheory.Bridge.maxCoupling_snd] }
        else pointMass x₀
      let QFn : Channel (Fin n → X) (Fin K) := compChannel (channelPower QX n) (detChannel f)
      let Qr : ProbDist ((Fin n → X) × (∀ j : Fin m, Fin n → Y j)) :=
        (prodDist Q n).map (fun z => (fun i => (z i).1, fun j i => (z i).2 j))
      let vQ : Fin (m + 1) → ℝ := ((1 : ℝ) / (n : ℝ)) • singleAuxPoint Qr QFn
      have hvQ_mem : vQ ∈ kSourceRegion Q := stoch_realize Q n hn QFn
      -- Key fact: coupleAux Qr QFn has the exact same marginals on (F, X̃^n, Ỹ^n) as prodDist C n!
      -- Specifically, (C.map (fun pq => (pq.1.1, pq.2))) = coupleAux Q QX!
      have hC_as_couple : C.map (fun pq => (pq.1.1, pq.2)) = coupleAux Q QX := by
        apply ProbDist.ext_pmf; funext ⟨x, x', y'⟩
        dsimp only [ProbDist.map, C, coupleAux]
        let e : ((X × (∀ j, Y j)) × (X × (∀ j, Y j))) ≃ ((X × X × (∀ j, Y j)) × (∀ j, Y j)) :=
          { toFun := fun pq => ((pq.1.1, pq.2), pq.1.2)
            invFun := fun r => ((r.1.1, r.2), r.1.2)
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [Fintype.sum_equiv e _ (fun r => if r.1 = (x, x', y') then RX.pmf (r.1.1, r.1.2.1) * (RYY (r.1.1, r.1.2.1)).pmf (r.2, r.1.2.2) else 0)
          (fun pq => by simp [e])]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (x, x', y')]
        · simp only [↓reduceIte, ← Finset.mul_sum]
          have hsum_y : ∑ y : ∀ j, Y j, (RYY (x, x')).pmf (y, y') = (WQ x').pmf y' := by
            change (RYY (x, x')).snd.pmf y' = (WQ x').pmf y'
            dsimp only [RYY]; split_ifs
            · rw [InfoTheory.Bridge.maxCoupling_snd]
            · rw [probDist_prod_snd']
          rw [hsum_y]
          by_cases hx' : 0 < Q.fst.pmf x'
          · dsimp only [WQ, QX]; rw [dif_pos hx', dif_pos hx']; ring
          · have hx0 : Q.fst.pmf x' = 0 := le_antisymm (not_lt.mp hx') (Q.fst.nonneg x')
            have hRX0 : RX.pmf (x, x') = 0 := by
              have hle : RX.pmf (x, x') ≤ Q.fst.pmf x' := by
                rw [← InfoTheory.Bridge.maxCoupling_snd P.fst Q.fst]
                exact Finset.single_le_sum (fun x'' _ => RX.nonneg (x'', x')) (Finset.mem_univ x)
              exact le_antisymm (by linarith) (RX.nonneg _)
            have hQ0 : Q.pmf (x', y') = 0 := le_antisymm
              (le_trans (Finset.single_le_sum (fun y _ => Q.nonneg (x', y)) (Finset.mem_univ y')) (le_of_eq hx0))
              (Q.nonneg _)
            rw [hRX0, hQ0, zero_mul, zero_mul]
        · intro r _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hcouple_C : coupleAux Qr QFn =
          (prodDist C n).map (fun w => (f (fun i => (w i).1.1), (fun i => (w i).2.1, fun j i => (w i).2.2 j))) := by
        dsimp only [QFn]
        rw [coupleAux_comp_det, coupleAux_channelPower_eq_prodDist, InfoTheory.Bridge.map_comp_eq,
          ← hC_as_couple, ← prodDist_map C (fun pq => (pq.1.1, pq.2)) n, InfoTheory.Bridge.map_comp_eq]
        rfl
      -- Coordinate-wise |H(B^n | F) - H(B̃^n | F)| ≤ n * fanoBound |B| err!
      have hcoord_diff : ∀ {β : Type} [Fintype β] [Nonempty β]
          (hB : X × (∀ j : Fin m, Y j) → β) (z : ℝ),
          InfoTheory.Bridge.estErrorProb (C.map (fun pq => (hB pq.1, hB pq.2))) id ≤ z →
          |condEntropy ((prodDist P n).map (fun w => (fun i => hB (w i), f (fun i => (w i).1)))) / (n : ℝ) -
           condEntropy ((prodDist C n).map (fun w => (fun i => hB (w i).2, f (fun i => (w i).1.1)))) / (n : ℝ)| ≤
          fanoBound (Fintype.card β) z := fun hB z hz =>
        coupling_coord_diff P C hC_fst hn (fun w => f (fun i => (w i).1)) hB z hz
      -- Assemble dot w (kSourceTuple P n K f) - dot w vQ
      have hle_Q := dot_le_kSourceSupport Q w hvQ_mem
      have hdot_diff : dot w (kSourceTuple P n K f) - dot w vQ ≤
          |w 0| * fanoBound (Fintype.card X) δ +
          ∑ j : Fin m, |w j.succ| * fanoBound (Fintype.card (Y j)) (3 * δ) := by
        unfold dot; rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        have h0 := hcoord_diff Prod.fst δ hRX_err
        have hj : ∀ j : Fin m,
            |kSourceTuple P n K f j.succ - vQ j.succ| ≤ fanoBound (Fintype.card (Y j)) (3 * δ) := by
          intro j
          have h := hcoord_diff (fun t => t.2 j) (3 * δ) (hRY_err j)
          simpa only [kSourceTuple, vQ, singleAuxPoint, Pi.smul_apply, smul_eq_mul, Fin.cases_succ,
            hcouple_C, InfoTheory.Bridge.map_comp_eq, Function.comp_def, one_div, inv_mul_eq_div] using h
        have h0' : |kSourceTuple P n K f 0 - vQ 0| ≤ fanoBound (Fintype.card X) δ := by
          simpa only [kSourceTuple, vQ, singleAuxPoint, Pi.smul_apply, smul_eq_mul, Fin.cases_zero,
            hcouple_C, InfoTheory.Bridge.map_comp_eq, Function.comp_def, one_div, inv_mul_eq_div] using h0
        have hterm0 : w 0 * kSourceTuple P n K f 0 - w 0 * vQ 0 ≤ |w 0| * fanoBound (Fintype.card X) δ := by
          calc w 0 * kSourceTuple P n K f 0 - w 0 * vQ 0 = w 0 * (kSourceTuple P n K f 0 - vQ 0) := by ring
            _ ≤ |w 0 * (kSourceTuple P n K f 0 - vQ 0)| := le_abs_self _
            _ = |w 0| * |kSourceTuple P n K f 0 - vQ 0| := abs_mul _ _
            _ ≤ |w 0| * fanoBound (Fintype.card X) δ := mul_le_mul_of_nonneg_left h0' (abs_nonneg _)
        have htermj : ∑ j : Fin m, w j.succ * kSourceTuple P n K f j.succ -
              ∑ j : Fin m, w j.succ * vQ j.succ ≤
            ∑ j : Fin m, |w j.succ| * fanoBound (Fintype.card (Y j)) (3 * δ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          calc w j.succ * kSourceTuple P n K f j.succ - w j.succ * vQ j.succ
              = w j.succ * (kSourceTuple P n K f j.succ - vQ j.succ) := by ring
            _ ≤ |w j.succ * (kSourceTuple P n K f j.succ - vQ j.succ)| := le_abs_self _
            _ = |w j.succ| * |kSourceTuple P n K f j.succ - vQ j.succ| := abs_mul _ _
            _ ≤ |w j.succ| * fanoBound (Fintype.card (Y j)) (3 * δ) := mul_le_mul_of_nonneg_left (hj j) (abs_nonneg _)
        linarith
      linarith
    -- Pass from kSourceSet P to closure = kSourceRegion P!
    have hle_sup : kSourceSupport P w ≤ kSourceSupport Q w +
        (|w 0| * fanoBound (Fintype.card X) δ +
         ∑ j : Fin m, |w j.succ| * fanoBound (Fintype.card (Y j)) (3 * δ)) := by
      rw [kSourceSupport_le_iff]
      have hcont : Continuous (fun v : Fin (m + 1) → ℝ => dot w v) :=
        continuous_finset_sum' _ _ fun i _ => continuous_const.mul (continuous_apply i)
      exact closure_minimal (fun v hv => by change dot w v ≤ _; linarith [hset v hv]) (isClosed_le hcont continuous_const)
    linarith
  rw [abs_le]
  have h1 := hone P Q
  have h2 := hone Q P
  rw [InfoTheory.Bridge.tvDistance_comm Q P] at h2
  constructor <;> linarith

/-! ### Part (c): Three-Source Projection Outer Bound Loose by 2 Bits (`prop:structural`(c)) -/

/-- **Proposition 1(c) (`prop:structural`)**: Concrete 4-source witness
    `X = (A₁, A₂, A₃)` i.i.d. fair bits, `Y₁ = A₂`, `Y₂ = A₃`, `Y₃ = (A₂, A₃)`,
    `w = ![0, -2, -3, 2]`:
    1. `s_P(w) = 0`.
    2. `v = ![1, 0, 0, 1]` has `dot w v = 2`, yet `(v 0, v 1, v 2)`, `(v 0, v 1, v 3)`,
       and `(v 0, v 2, v 3)` each lie in the corresponding 3-source projection of `kSourceRegion P`! -/
theorem threeSource_projection_gap_two_bits :
    let X := Bool × Bool × Bool
    let Y : Fin 3 → Type := Fin3Out Bool Bool (Bool × Bool)
    let P : ProbDist (X × (∀ j : Fin 3, Y j)) :=
      (ProbDist.uniform (α := X)).map (fun x =>
        (x, fin3OutEquiv Bool Bool (Bool × Bool) (x.2.1, x.2.2, (x.2.1, x.2.2))))
    let w : Fin 4 → ℝ := ![0, -2, -3, 2]
    let v : Fin 4 → ℝ := ![1, 0, 0, 1]
    kSourceSupport P w = 0 ∧
    dot w v = 2 ∧
    (∃ u ∈ kSourceRegion P, u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2) ∧
    (∃ u ∈ kSourceRegion P, u 0 = v 0 ∧ u 1 = v 1 ∧ u 3 = v 3) ∧
    (∃ u ∈ kSourceRegion P, u 0 = v 0 ∧ u 2 = v 2 ∧ u 3 = v 3) := by
  classical
  intro X Y P w v
  -- Helper: compute H(Bool) = 1 for uniform Bool
  have hH_bool : shannonEntropy (ProbDist.uniform (α := Bool)) = 1 := by
    have hpmf : ∀ b : Bool, (ProbDist.uniform (α := Bool)).pmf b = 1 / 2 := fun _ => by
      simp [ProbDist.uniform]
    unfold shannonEntropy
    rw [Fintype.sum_bool, hpmf true, hpmf false]
    unfold negPLogP log2
    rw [if_neg (by norm_num), one_div, Real.log_inv]
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']; ring
  -- Part 1: s_P(w) = 0
  have hsup0 : kSourceSupport P w = 0 := by
    apply le_antisymm
    · rw [kSourceSupport_le_iff]
      have hset : ∀ u ∈ kSourceSet P, dot w u ≤ 0 := by
        rintro _ ⟨n, K, f, hn, _, rfl⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        -- Subadditivity: H(Y₃^n | F) = H((A₂^n, A₃^n) | F) ≤ H(A₂^n | F) + H(A₃^n | F)
        let Pn := prodDist P n
        let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun i => (z i).1)
        have hY3_le : condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) ≤
            condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) +
            condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) := by
          -- On support of P, y 2 = (y 0, y 1), so (fun i => (z i).2 2) is in bijection with ((fun i => (z i).2 0), (fun i => (z i).2 1))!
          have heq_Y3 : Pn.map (fun z => (fun i => (z i).2 2, F z)) =
              (Pn.map (fun z => ((fun i => (z i).2 0, fun i => (z i).2 1), F z))).map
                (fun p => (fun i => (p.1.1 i, p.1.2 i), p.2)) := by
            rw [InfoTheory.Bridge.map_comp_eq]
            apply ProbDist.ext_pmf; funext ⟨y3, k⟩
            dsimp only [ProbDist.map]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hz : Pn.pmf z = 0
            · simp [hz]
            · -- On support of Pn, for every i, (z i).2 2 = ((z i).2 0, (z i).2 1)
              have hall : ∀ i : Fin n, (z i).2 2 = ((z i).2 0, (z i).2 1) := by
                intro i
                have hPi : P.pmf (z i) ≠ 0 := fun h0 => hz (Finset.prod_eq_zero (Finset.mem_univ i) h0)
                by_contra hne
                apply hPi; dsimp only [P, ProbDist.map]
                refine Finset.sum_eq_zero fun x _ => ?_
                rw [if_neg]; intro heq
                have h2 := congrFun (Prod.mk.inj heq).2 2
                have h0 := congrFun (Prod.mk.inj heq).2 0
                have h1 := congrFun (Prod.mk.inj heq).2 1
                have h2' : (x.2.1, x.2.2) = (z i).2 2 := h2
                have h0' : x.2.1 = (z i).2 0 := h0
                have h1' : x.2.2 = (z i).2 1 := h1
                exact hne (by rw [← h2', ← h0', ← h1']; rfl)
              have hfun : (fun i => (z i).2 2) = (fun i => ((z i).2 0, (z i).2 1)) := funext hall
              dsimp only [Function.comp_def]
              congr 1; exact propext (by rw [hfun]; exact Iff.rfl)
          let ePair : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool) :=
            (Equiv.arrowProdEquivProdArrow _ _ _).symm
          have hcg := condEntropy_map_prodCongr
            (Pn.map (fun z => ((fun i => (z i).2 0, fun i => (z i).2 1), F z))) ePair (Equiv.refl _)
          have hcg' : condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) =
              condEntropy (Pn.map (fun z => ((fun i => (z i).2 0, fun i => (z i).2 1), F z))) := by
            rw [heq_Y3]; exact hcg
          rw [hcg', condEntropy_chain_rule]
          have hle2 : condEntropy (Pn.map (fun z => (fun i => (z i).2 1, (fun i => (z i).2 0, F z)))) ≤
              condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) := by
            have := InfoTheory.Bridge.condEntropy_le_map_right
              (Pn.map (fun z => (fun i => (z i).2 1, (fun i => (z i).2 0, F z)))) Prod.snd
            rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
          linarith
        have hnn2 : 0 ≤ condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) := condEntropy_nonneg _
        unfold dot kSourceTuple w; rw [Fin.sum_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, zero_mul, zero_add, Fin.cases_succ]
        have hdiv : (-2) * (condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) / (n : ℝ)) +
            (-3) * (condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) / (n : ℝ)) +
            2 * (condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) / (n : ℝ)) =
            (2 * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) -
             2 * condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
             3 * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z)))) / (n : ℝ) := by ring
        change (-2) * (condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) / (n : ℝ)) +
            (-3) * (condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) / (n : ℝ)) +
            2 * (condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) / (n : ℝ)) ≤ 0
        rw [hdiv]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hn_pos.le
      have hcont : Continuous (fun u : Fin 4 → ℝ => dot w u) :=
        continuous_finset_sum' Finset.univ (fun i (u : Fin 4 → ℝ) => w i * u i) fun i _ => continuous_const.mul (continuous_apply i)
      exact closure_minimal (fun u hu => hset u hu) (isClosed_le hcont continuous_const)
    · -- Lower bound: at id point, H(Y_j | X) = 0 for all j (Y_j is deterministic in X!), so dot w id = 0!
      have hid := id_point_mem_kSourceRegion P
      have hle := dot_le_kSourceSupport P w hid
      have hH0 : ∀ j : Fin 3, sourceHYGivenX P j = 0 := by
        intro j
        unfold sourceHYGivenX
        apply le_antisymm _ (condEntropy_nonneg _)
        -- Y_j is a deterministic function of X!
        let detY : X → Y j := fun x => fin3OutEquiv Bool Bool (Bool × Bool) (x.2.1, x.2.2, (x.2.1, x.2.2)) j
        have hmap : P.map (fun t => (t.2 j, t.1)) = (ProbDist.uniform (α := X)).map (fun x => (detY x, x)) := by
          dsimp only [P]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hmap]; unfold condEntropy
        have hs1 := InfoTheory.Bridge.shannonEntropy_map_injective (ProbDist.uniform (α := X))
          (f := fun x => (detY x, x)) (fun a b h => (Prod.mk.inj h).2)
        have hsd : ((ProbDist.uniform (α := X)).map (fun x => (detY x, x))).snd = ProbDist.uniform (α := X) := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; exact map_id_eq _
        rw [hs1, hsd, sub_self]
      refine le_trans (le_of_eq ?_) hle
      unfold dot; rw [Fin.sum_univ_succ]; simp [hH0]
  -- Part 2: dot w v = 2
  have hdot2 : dot w v = 2 := by
    unfold dot w v; rw [Fin.sum_univ_four]; norm_num
  -- Part 3: Three n = 1 encoders realizing (1,0,0,*), (1,0,*,1), (1,*,0,1)
  -- Helper for n = 1 deterministic encoder f : X → β:
  have h1enc : ∀ {β : Type} [Fintype β] (f : X → β),
      let u : Fin 4 → ℝ := Fin.cases
        (condEntropy ((ProbDist.uniform (α := X)).map (fun x => (x, f x))))
        (fun j => condEntropy ((ProbDist.uniform (α := X)).map
          (fun x => (fin3OutEquiv Bool Bool (Bool × Bool) (x.2.1, x.2.2, (x.2.1, x.2.2)) j, f x))))
      u ∈ kSourceRegion P := by
    intro β _ f u
    have hKpos : 0 < Fintype.card β := by
      haveI : Nonempty β := ⟨f (false, false, false)⟩; exact Fintype.card_pos
    let eβ : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
    let enc : (Fin 1 → X) → Fin (Fintype.card β) := fun x => eβ (f (x 0))
    have hmem : kSourceTuple P 1 (Fintype.card β) enc ∈ kSourceRegion P :=
      subset_closure ⟨1, Fintype.card β, enc, le_rfl, hKpos, rfl⟩
    convert hmem using 1
    have hP1 : prodDist P 1 = (ProbDist.uniform (α := X)).map (fun x _ =>
        (x, fin3OutEquiv Bool Bool (Bool × Bool) (x.2.1, x.2.2, (x.2.1, x.2.2)))) := by
      dsimp only [P]
      have h1 := (prodDist_map (ProbDist.uniform (α := X))
        (fun x => (x, fin3OutEquiv Bool Bool (Bool × Bool) (x.2.1, x.2.2, (x.2.1, x.2.2)))) 1).symm
      rw [h1]
      have hu1 : prodDist (ProbDist.uniform (α := X)) 1 = (ProbDist.uniform (α := X)).map (fun x _ => x) := by
        apply ProbDist.ext_pmf; funext w
        dsimp only [prodDist, ProbDist.map, ProbDist.uniform]
        rw [Fin.prod_univ_one, Finset.sum_eq_single (w 0)]
        · have : (fun _ : Fin 1 => w 0) = w := funext fun i => by fin_cases i; rfl
          simp [this]
        · intro x _ hne; rw [if_neg (fun h => hne (congrFun h 0))]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hu1, InfoTheory.Bridge.map_comp_eq]; rfl
    let e1 : ∀ {α : Type}, α ≃ (Fin 1 → α) := fun {α} =>
      { toFun := fun a _ => a, invFun := fun g => g 0
        left_inv := fun _ => rfl, right_inv := fun g => funext fun i => by fin_cases i; rfl }
    funext i; refine Fin.cases ?_ ?_ i
    · simp only [u, kSourceTuple, Fin.cases_zero, Nat.cast_one, div_one, hP1, InfoTheory.Bridge.map_comp_eq]
      have h := condEntropy_map_prodCongr
        ((ProbDist.uniform (α := X)).map (fun x => (x, f x))) e1 eβ
      rw [InfoTheory.Bridge.map_comp_eq] at h; exact h.symm
    · intro j
      simp only [u, kSourceTuple, Fin.cases_succ, Nat.cast_one, div_one, hP1, InfoTheory.Bridge.map_comp_eq]
      have h := condEntropy_map_prodCongr
        ((ProbDist.uniform (α := X)).map (fun x =>
          (fin3OutEquiv Bool Bool (Bool × Bool) (x.2.1, x.2.2, (x.2.1, x.2.2)) j, f x))) e1 eβ
      rw [InfoTheory.Bridge.map_comp_eq] at h; exact h.symm
  -- Helper: H(A_k | A_other) = 1 for independent uniform bits, and H(A_k | (..., A_k)) = 0!
  have hce_eq : ∀ {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (e : X ≃ α × β),
      condEntropy ((ProbDist.uniform (α := X)).map (fun x => ((e x).1, (e x).2))) =
      shannonEntropy (ProbDist.uniform (α := α)) := by
    intro α β _ _ _ _ e
    have hmap : (ProbDist.uniform (α := X)).map (fun x => ((e x).1, (e x).2)) =
        (ProbDist.uniform (α := α)).prod (ProbDist.uniform (α := β)) := by
      apply ProbDist.ext_pmf; funext ⟨a, b⟩
      dsimp only [ProbDist.map, ProbDist.prod, ProbDist.uniform]
      rw [Finset.sum_eq_single (e.symm (a, b))]
      · rw [if_pos (by simp), Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
      · intro x _ hne
        rw [if_neg (fun h => hne (by rw [← h]; exact (e.symm_apply_apply x).symm))]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmap]; unfold condEntropy
    rw [InfoTheory.Bridge.shannonEntropy_prod, probDist_prod_snd']; ring
  have hce_det : ∀ {α β : Type} [Fintype α] [Fintype β] (f : X → β) (g : β → α),
      condEntropy ((ProbDist.uniform (α := X)).map (fun x => (g (f x), f x))) = 0 := by
    intro α β _ _ f g
    unfold condEntropy
    have hs := InfoTheory.Bridge.shannonEntropy_map_injective
      ((ProbDist.uniform (α := X)).map f) (f := fun b => (g b, b)) (fun a b h => (Prod.mk.inj h).2)
    rw [InfoTheory.Bridge.map_comp_eq] at hs
    dsimp only [Function.comp_def] at hs
    have hsd : ((ProbDist.uniform (α := X)).map (fun x => (g (f x), f x))).snd = (ProbDist.uniform (α := X)).map f := by
      rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hs, hsd, sub_self]
  -- Projection 1: F = (A₂, A₃) gives (1, 0, 0, 0)
  have hproj1 : ∃ u ∈ kSourceRegion P, u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 := by
    refine ⟨_, h1enc (fun x : X => (x.2.1, x.2.2)), ?_, ?_, ?_⟩
    · -- H(X | A₂, A₃) = H(A₁ | A₂, A₃) = 1
      let e : X ≃ Bool × (Bool × Bool) := Equiv.refl _
      have h1 : condEntropy ((ProbDist.uniform (α := X)).map (fun x => (x, (x.2.1, x.2.2)))) =
          condEntropy ((ProbDist.uniform (α := X)).map (fun x => (x.1, (x.2.1, x.2.2)))) := by
        unfold condEntropy
        have hs := InfoTheory.Bridge.shannonEntropy_map_injective
          ((ProbDist.uniform (α := X)).map (fun x => (x.1, (x.2.1, x.2.2))))
          (f := fun p => ((p.1, p.2), p.2)) (fun a b h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2)
        rw [InfoTheory.Bridge.map_comp_eq] at hs
        dsimp only [Function.comp_def] at hs
        have hsd : ((ProbDist.uniform (α := X)).map (fun x => (x, (x.2.1, x.2.2)))).snd =
            ((ProbDist.uniform (α := X)).map (fun x => (x.1, (x.2.1, x.2.2)))).snd := by
          rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hs, hsd]
      change condEntropy ((ProbDist.uniform (α := X)).map (fun x => (x, (x.2.1, x.2.2)))) = 1
      rw [h1]; exact (hce_eq e).trans hH_bool
    · exact hce_det (fun x : X => (x.2.1, x.2.2)) Prod.fst
    · exact hce_det (fun x : X => (x.2.1, x.2.2)) Prod.snd
  -- Projection 2: F = (A₁, A₂) gives (1, 0, 1, 1)
  have hproj2 : ∃ u ∈ kSourceRegion P, u 0 = v 0 ∧ u 1 = v 1 ∧ u 3 = v 3 := by
    refine ⟨_, h1enc (fun x : X => (x.1, x.2.1)), ?_, ?_, ?_⟩
    · let e : X ≃ Bool × (Bool × Bool) :=
        { toFun := fun x => (x.2.2, (x.1, x.2.1)), invFun := fun p => (p.2.1, p.2.2, p.1)
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have h1 : condEntropy ((ProbDist.uniform (α := X)).map (fun x => (x, (x.1, x.2.1)))) =
          condEntropy ((ProbDist.uniform (α := X)).map (fun x => (x.2.2, (x.1, x.2.1)))) := by
        unfold condEntropy
        have hs := InfoTheory.Bridge.shannonEntropy_map_injective
          ((ProbDist.uniform (α := X)).map (fun x => (x.2.2, (x.1, x.2.1))))
          (f := fun p => ((p.2.1, p.2.2, p.1), p.2))
          (fun a b h => Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).2 (Prod.mk.inj h).2)
        rw [InfoTheory.Bridge.map_comp_eq] at hs
        dsimp only [Function.comp_def] at hs
        have hsd : ((ProbDist.uniform (α := X)).map (fun x => (x, (x.1, x.2.1)))).snd =
            ((ProbDist.uniform (α := X)).map (fun x => (x.2.2, (x.1, x.2.1)))).snd := by
          rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hs, hsd]
      change condEntropy ((ProbDist.uniform (α := X)).map (fun x => (x, (x.1, x.2.1)))) = 1
      rw [h1]; exact (hce_eq e).trans hH_bool
    · exact hce_det (fun x : X => (x.1, x.2.1)) Prod.snd
    · let e : X ≃ Bool × (Bool × Bool) :=
        { toFun := fun x => (x.2.2, (x.1, x.2.1)), invFun := fun p => (p.2.1, p.2.2, p.1)
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have h1 : condEntropy ((ProbDist.uniform (α := X)).map (fun x => ((x.2.1, x.2.2), (x.1, x.2.1)))) =
          condEntropy ((ProbDist.uniform (α := X)).map (fun x => (x.2.2, (x.1, x.2.1)))) := by
        unfold condEntropy
        have hs := InfoTheory.Bridge.shannonEntropy_map_injective
          ((ProbDist.uniform (α := X)).map (fun x => (x.2.2, (x.1, x.2.1))))
          (f := fun p => ((p.2.2, p.1), p.2))
          (fun a b h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2)
        rw [InfoTheory.Bridge.map_comp_eq] at hs
        dsimp only [Function.comp_def] at hs
        have hsd : ((ProbDist.uniform (α := X)).map (fun x => ((x.2.1, x.2.2), (x.1, x.2.1)))).snd =
            ((ProbDist.uniform (α := X)).map (fun x => (x.2.2, (x.1, x.2.1)))).snd := by
          rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hs, hsd]
      change condEntropy ((ProbDist.uniform (α := X)).map (fun x => ((x.2.1, x.2.2), (x.1, x.2.1)))) = 1
      rw [h1]; exact (hce_eq e).trans hH_bool
  -- Projection 3: F = (A₁, A₃) gives (1, 1, 0, 1)
  have hproj3 : ∃ u ∈ kSourceRegion P, u 0 = v 0 ∧ u 2 = v 2 ∧ u 3 = v 3 := by
    refine ⟨_, h1enc (fun x : X => (x.1, x.2.2)), ?_, ?_, ?_⟩
    · let e : X ≃ Bool × (Bool × Bool) :=
        { toFun := fun x => (x.2.1, (x.1, x.2.2)), invFun := fun p => (p.2.1, p.1, p.2.2)
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have h1 : condEntropy ((ProbDist.uniform (α := X)).map (fun x => (x, (x.1, x.2.2)))) =
          condEntropy ((ProbDist.uniform (α := X)).map (fun x => (x.2.1, (x.1, x.2.2)))) := by
        unfold condEntropy
        have hs := InfoTheory.Bridge.shannonEntropy_map_injective
          ((ProbDist.uniform (α := X)).map (fun x => (x.2.1, (x.1, x.2.2))))
          (f := fun p => ((p.2.1, p.1, p.2.2), p.2))
          (fun a b h => Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).1 (Prod.mk.inj h).2)
        rw [InfoTheory.Bridge.map_comp_eq] at hs
        dsimp only [Function.comp_def] at hs
        have hsd : ((ProbDist.uniform (α := X)).map (fun x => (x, (x.1, x.2.2)))).snd =
            ((ProbDist.uniform (α := X)).map (fun x => (x.2.1, (x.1, x.2.2)))).snd := by
          rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hs, hsd]
      change condEntropy ((ProbDist.uniform (α := X)).map (fun x => (x, (x.1, x.2.2)))) = 1
      rw [h1]; exact (hce_eq e).trans hH_bool
    · exact hce_det (fun x : X => (x.1, x.2.2)) Prod.snd
    · let e : X ≃ Bool × (Bool × Bool) :=
        { toFun := fun x => (x.2.1, (x.1, x.2.2)), invFun := fun p => (p.2.1, p.1, p.2.2)
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have h1 : condEntropy ((ProbDist.uniform (α := X)).map (fun x => ((x.2.1, x.2.2), (x.1, x.2.2)))) =
          condEntropy ((ProbDist.uniform (α := X)).map (fun x => (x.2.1, (x.1, x.2.2)))) := by
        unfold condEntropy
        have hs := InfoTheory.Bridge.shannonEntropy_map_injective
          ((ProbDist.uniform (α := X)).map (fun x => (x.2.1, (x.1, x.2.2))))
          (f := fun p => ((p.1, p.2.2), p.2))
          (fun a b h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2)
        rw [InfoTheory.Bridge.map_comp_eq] at hs
        dsimp only [Function.comp_def] at hs
        have hsd : ((ProbDist.uniform (α := X)).map (fun x => ((x.2.1, x.2.2), (x.1, x.2.2)))).snd =
            ((ProbDist.uniform (α := X)).map (fun x => (x.2.1, (x.1, x.2.2)))).snd := by
          rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hs, hsd]
      change condEntropy ((ProbDist.uniform (α := X)).map (fun x => ((x.2.1, x.2.2), (x.1, x.2.2)))) = 1
      rw [h1]; exact (hce_eq e).trans hH_bool
  exact ⟨hsup0, hdot2, hproj1, hproj2, hproj3⟩

end

end InfoTheory.PaperProofs.FourSourceEntropyBinning
