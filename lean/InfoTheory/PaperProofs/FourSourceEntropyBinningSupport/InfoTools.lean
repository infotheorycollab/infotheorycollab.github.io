import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Defs

/-!
# Basic Information-Theoretic and Region Properties (`InfoTools`)

Proves foundational `ProbDist`, conditional entropy, mutual information, Markov-chain, and
`kSourceRegion` properties (boundedness, compactness, convexity by block concatenation,
extreme points, pairwise-marginal invariance, and Remark 1 on monotone vs. non-monotone costs).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### `ProbDist` extensionality and basic map lemmas -/

lemma ProbDist.ext_pmf {α : Type*} [Fintype α] {P Q : ProbDist α} (h : P.pmf = Q.pmf) : P = Q := by
  cases P; cases Q; simp only [ProbDist.mk.injEq]; exact h

lemma probDist_nonempty {α : Type*} [Fintype α] (P : ProbDist α) : Nonempty α := by
  by_contra h
  have _ : IsEmpty α := not_nonempty_iff.mp h
  have h1 := P.sum_one
  rw [Fintype.sum_empty] at h1
  norm_num at h1

lemma map_pair_fst {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (Q : ProbDist Ω) (g₁ : Ω → α) (g₂ : Ω → β) :
    (Q.map (fun ω => (g₁ ω, g₂ ω))).fst = Q.map g₁ := by
  classical
  apply ProbDist.ext_pmf
  funext a
  simp only [ProbDist.fst, ProbDist.map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (g₂ ω)]
  · by_cases h : g₁ ω = a <;> simp [h]
  · intro b _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma map_pair_snd {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (Q : ProbDist Ω) (g₁ : Ω → α) (g₂ : Ω → β) :
    (Q.map (fun ω => (g₁ ω, g₂ ω))).snd = Q.map g₂ := by
  classical
  apply ProbDist.ext_pmf
  funext b
  simp only [ProbDist.snd, ProbDist.map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (g₁ ω)]
  · by_cases h : g₂ ω = b <;> simp [h]
  · intro a _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma map_id_eq {α : Type*} [Fintype α] (P : ProbDist α) : P.map id = P := by
  classical
  apply ProbDist.ext_pmf
  funext a
  simp only [ProbDist.map, id_eq]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma fst_eq_map {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.fst = P.map Prod.fst := by
  have h1 := map_pair_fst P Prod.fst Prod.snd
  have h2 : P.map (fun ω : α × β => (ω.1, ω.2)) = P := map_id_eq P
  rw [h2] at h1
  exact h1

lemma snd_eq_map {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.snd = P.map Prod.snd := by
  have h1 := map_pair_snd P Prod.fst Prod.snd
  have h2 : P.map (fun ω : α × β => (ω.1, ω.2)) = P := map_id_eq P
  rw [h2] at h1
  exact h1

/-! ### Conditional entropy, mutual information, and Markov chain identities -/

lemma mutualInfo_eq_fst_sub_condEntropy {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) :
    mutualInfo P = shannonEntropy P.fst - condEntropy P := by
  unfold mutualInfo condEntropy; ring

lemma condEntropy_le_shannonEntropy_fst {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) :
    condEntropy P ≤ shannonEntropy P.fst := by
  have hmi := InfoTheory.Bridge.mutualInfo_nonneg P
  rw [mutualInfo_eq_fst_sub_condEntropy] at hmi
  linarith

lemma condEntropy_eq_zero_of_det {Ω α : Type*} [Fintype Ω] [Fintype α]
    (P : ProbDist Ω) (f : Ω → α) :
    condEntropy (P.map (fun ω => (f ω, ω))) = 0 := by
  unfold condEntropy
  have h1 : shannonEntropy (P.map (fun ω => (f ω, ω))) = shannonEntropy P :=
    InfoTheory.Bridge.shannonEntropy_map_injective P (fun _ _ h => (Prod.mk.inj h).2)
  have h2 : (P.map (fun ω => (f ω, ω))).snd = P := by
    rw [map_pair_snd]; exact map_id_eq P
  rw [h1, h2, sub_self]

lemma condEntropy_const_unit {Ω α : Type*} [Fintype Ω] [Fintype α]
    (P : ProbDist Ω) (g : Ω → α) :
    condEntropy (P.map (fun ω => (g ω, ()))) = shannonEntropy (P.map g) := by
  unfold condEntropy
  have h1 : shannonEntropy (P.map (fun ω => (g ω, ()))) = shannonEntropy (P.map g) := by
    have hc : P.map (fun ω => (g ω, ())) = (P.map g).map (fun a => (a, ())) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hc]
    exact InfoTheory.Bridge.shannonEntropy_map_injective (P.map g) (fun _ _ h => (Prod.mk.inj h).1)
  have h2 : shannonEntropy (P.map (fun ω => (g ω, ()))).snd = 0 :=
    InfoTheory.Bridge.shannonEntropy_eq_zero_of_card_le_one _ (by simp)
  rw [h1, h2, sub_zero]

lemma condEntropy_map_prodCongr {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (Q : ProbDist (α₁ × β₁)) (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) :
    condEntropy (Q.map (fun ab => (e₁ ab.1, e₂ ab.2))) = condEntropy Q := by
  unfold condEntropy
  have h1 : shannonEntropy (Q.map (fun ab => (e₁ ab.1, e₂ ab.2))) = shannonEntropy Q :=
    InfoTheory.Bridge.shannonEntropy_map_equiv (Equiv.prodCongr e₁ e₂) Q
  have h2 : (Q.map (fun ab => (e₁ ab.1, e₂ ab.2))).snd = Q.snd.map e₂ := by
    rw [map_pair_snd, snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  rw [h1, h2, InfoTheory.Bridge.shannonEntropy_map_equiv e₂ Q.snd]

lemma condEntropy_chain_rule {Ω α β γ : Type*}
    [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    condEntropy (P.map (fun ω => ((f ω, g ω), h ω))) =
      condEntropy (P.map (fun ω => (f ω, h ω))) +
      condEntropy (P.map (fun ω => (g ω, (f ω, h ω)))) := by
  unfold condEntropy
  rw [map_pair_snd, map_pair_snd, map_pair_snd]
  have heq : shannonEntropy (P.map (fun ω => ((f ω, g ω), h ω))) =
      shannonEntropy (P.map (fun ω => (g ω, (f ω, h ω)))) := by
    let e : ((α × β) × γ) ≃ (β × (α × γ)) :=
      { toFun := fun t => (t.1.2, (t.1.1, t.2))
        invFun := fun t => ((t.2.1, t.1), t.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hc : P.map (fun ω => (g ω, (f ω, h ω))) =
        (P.map (fun ω => ((f ω, g ω), h ω))).map e := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hc, InfoTheory.Bridge.shannonEntropy_map_equiv e]
  rw [heq]; ring

lemma condMutualInfo_eq_sub_condEntropy {Ω α β γ : Type*}
    [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    condMutualInfo (P.map (fun ω => (f ω, g ω, h ω))) =
      condEntropy (P.map (fun ω => (f ω, h ω))) -
      condEntropy (P.map (fun ω => (f ω, (g ω, h ω)))) := by
  unfold condMutualInfo condEntropy
  simp only [InfoTheory.Bridge.map_comp_eq, Function.comp_def, map_pair_snd]
  have heq : shannonEntropy (P.map (fun ω => (f ω, g ω, h ω))) =
      shannonEntropy (P.map (fun ω => (f ω, (g ω, h ω)))) := rfl
  rw [heq]; ring

lemma condEntropy_mono_right {Ω α β γ : Type*}
    [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    condEntropy (P.map (fun ω => (f ω, (g ω, h ω)))) ≤
      condEntropy (P.map (fun ω => (f ω, h ω))) := by
  have hcmi := InfoTheory.Bridge.condMutualInfo_nonneg (P.map (fun ω => (f ω, g ω, h ω)))
  rw [condMutualInfo_eq_sub_condEntropy] at hcmi
  linarith

lemma condEntropy_le_of_factor {Ω α β γ : Type*}
    [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (φ : β → γ) :
    condEntropy (P.map (fun ω => (f ω, g ω))) ≤
      condEntropy (P.map (fun ω => (f ω, φ (g ω)))) := by
  have h1 := condEntropy_mono_right P f g (fun ω => φ (g ω))
  have h2 : condEntropy (P.map (fun ω => (f ω, (g ω, φ (g ω))))) =
      condEntropy (P.map (fun ω => (f ω, g ω))) := by
    unfold condEntropy
    have ha : shannonEntropy (P.map (fun ω => (f ω, (g ω, φ (g ω))))) =
        shannonEntropy (P.map (fun ω => (f ω, g ω))) := by
      have hc : P.map (fun ω => (f ω, (g ω, φ (g ω)))) =
          (P.map (fun ω => (f ω, g ω))).map (fun ab => (ab.1, (ab.2, φ ab.2))) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hc]
      exact InfoTheory.Bridge.shannonEntropy_map_injective (P.map (fun ω => (f ω, g ω)))
        (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
    have hb : shannonEntropy (P.map (fun ω => (f ω, (g ω, φ (g ω))))).snd =
        shannonEntropy (P.map (fun ω => (f ω, g ω))).snd := by
      rw [map_pair_snd, map_pair_snd]
      have hc : P.map (fun ω => (g ω, φ (g ω))) = (P.map g).map (fun b => (b, φ b)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hc]
      exact InfoTheory.Bridge.shannonEntropy_map_injective (P.map g) (fun _ _ h => (Prod.mk.inj h).1)
    rw [ha, hb]
  linarith

lemma markov_condEntropy_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β × γ)) (hM : IsMarkovChain P) :
    condEntropy (P.map (fun t => (t.1, (t.2.2, t.2.1)))) =
      condEntropy (P.map (fun t => (t.1, t.2.1))) := by
  unfold IsMarkovChain at hM
  rw [condMutualInfo_eq_sub_condEntropy] at hM
  linarith

lemma coupleAux_marg {X Ω U : Type} [Fintype X] [Fintype Ω] [Fintype U]
    (P : ProbDist (X × Ω)) (Q : Channel X U) :
    (coupleAux P Q).map (fun t => (t.2.1, t.2.2)) = P := by
  classical
  apply ProbDist.ext_pmf
  funext xω
  simp only [ProbDist.map, coupleAux]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single xω]
  · simp only [↓reduceIte]
    rw [← Finset.mul_sum, (Q xω.1).sum_one, mul_one]
  · intro y _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma coupleAux_isMarkovChain {X Ω U : Type} [Fintype X] [Fintype Ω] [Fintype U]
    (P : ProbDist (X × Ω)) (Q : Channel X U) :
    IsMarkovChain (coupleAux P Q) := by
  unfold IsMarkovChain
  rw [InfoTheory.Bridge.condMutualInfo_eq_zero_iff]
  apply ProbDist.ext_pmf
  funext ⟨u, ω, x⟩
  classical
  have h1 : ((coupleAux P Q).map (fun t => (t.1, t.2.2, t.2.1))).pmf (u, ω, x) =
      P.pmf (x, ω) * (Q x).pmf u := by
    simp only [ProbDist.map, coupleAux]
    rw [Finset.sum_eq_single (u, x, ω)]
    · simp
    · intro t _ hne
      have : (t.1, t.2.2, t.2.1) ≠ (u, ω, x) := by
        intro h
        apply hne
        rcases t with ⟨u', x', ω'⟩
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h.2.2, h.2.1⟩
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (((coupleAux P Q).map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => t.2.2)).pmf x =
      P.fst.pmf x := by
    rw [InfoTheory.Bridge.map_comp_eq]
    have hc : (coupleAux P Q).map (fun t => t.2.1) = ((coupleAux P Q).map (fun t => (t.2.1, t.2.2))).fst := by
      rw [map_pair_fst]
    change ((coupleAux P Q).map (fun t => t.2.1)).pmf x = P.fst.pmf x
    rw [hc, coupleAux_marg]
  have h3 : (((coupleAux P Q).map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.1, t.2.2))).pmf (u, x) =
      P.fst.pmf x * (Q x).pmf u := by
    rw [InfoTheory.Bridge.map_comp_eq]
    simp only [ProbDist.map, coupleAux, ProbDist.fst, Function.comp_def]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, ← Finset.sum_mul]
      · intro x' _ hne
        exact Finset.sum_eq_zero fun ω' _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u' _ hne
      exact Finset.sum_eq_zero fun xω _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h4 : (((coupleAux P Q).map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.2.1, t.2.2))).pmf (ω, x) =
      P.pmf (x, ω) := by
    rw [InfoTheory.Bridge.map_comp_eq]
    have hc : (coupleAux P Q).map (fun t => (t.2.2, t.2.1)) =
        ((coupleAux P Q).map (fun t => (t.2.1, t.2.2))).map Prod.swap := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    change ((coupleAux P Q).map (fun t => (t.2.2, t.2.1))).pmf (ω, x) = P.pmf (x, ω)
    rw [hc, coupleAux_marg]
    simp only [ProbDist.map]
    rw [Finset.sum_eq_single (x, ω)]
    · simp
    · intro ab _ hne
      have : Prod.swap ab ≠ (ω, x) := by
        intro h; apply hne
        rcases ab with ⟨a, b⟩; simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h ⊢
        exact ⟨h.2, h.1⟩
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold condIndepDist
  dsimp only
  rw [h1, h2, h3, h4]
  by_cases hx : P.fst.pmf x ≤ 0
  · have hx0 : P.fst.pmf x = 0 := le_antisymm hx (P.fst.nonneg x)
    have hP0 : P.pmf (x, ω) = 0 := by
      have hle : P.pmf (x, ω) ≤ ∑ ω' : Ω, P.pmf (x, ω') :=
        Finset.single_le_sum (fun ω' _ => P.nonneg (x, ω')) (Finset.mem_univ ω)
      exact le_antisymm (by change P.pmf (x, ω) ≤ P.fst.pmf x at hle; linarith) (P.nonneg _)
    simp [hx, hP0]
  · have hxpos : 0 < P.fst.pmf x := lt_of_not_ge hx
    rw [if_neg hxpos.ne']
    field_simp [hxpos.ne']

/-! ### Extreme points, boundedness, compactness, and convexity of `kSourceRegion` -/

lemma prodDist_one_map_eval {α : Type*} [Fintype α] (P : ProbDist α) :
    (prodDist P 1).map (fun z : Fin 1 → α => z 0) = P := by
  classical
  apply ProbDist.ext_pmf
  funext a
  simp only [ProbDist.map, prodDist]
  rw [Finset.sum_eq_single (fun _ : Fin 1 => a)]
  · simp
  · intro z _ hne
    have h0 : z 0 ≠ a := by
      intro hz0; apply hne; funext i
      rw [Subsingleton.elim i 0, hz0]
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem id_singleLetterTuple {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) :
    Fin.cases (0 : ℝ) (sourceHYGivenX P) =
      kSourceTuple P 1 (Fintype.card X) (fun x => Fintype.equivFin X (x 0)) := by
  let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let f : (Fin 1 → X) → Fin (Fintype.card X) := fun x => eX (x 0)
  change Fin.cases (0 : ℝ) (sourceHYGivenX P) = kSourceTuple P 1 (Fintype.card X) f
  funext i
  refine Fin.cases ?_ ?_ i
  · simp only [kSourceTuple, Fin.cases_zero, Nat.cast_one, div_one]
    unfold condEntropy
    have hmap : (prodDist P 1).map (fun z => (fun k : Fin 1 => (z k).1, f (fun k => (z k).1))) =
        ((prodDist P 1).map (fun z => f (fun k => (z k).1))).map
          (fun k => (fun _ : Fin 1 => eX.symm k, k)) := by
      rw [InfoTheory.Bridge.map_comp_eq]
      congr 1; funext z; ext k
      · simp [f, Subsingleton.elim k 0]
      · rfl
    rw [hmap, InfoTheory.Bridge.shannonEntropy_map_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      ← hmap, map_pair_snd, sub_self]
  · intro j
    simp only [kSourceTuple, Fin.cases_succ, Nat.cast_one, div_one, sourceHYGivenX]
    let e1 : Y j ≃ (Fin 1 → Y j) := (Equiv.funUnique (Fin 1) (Y j)).symm
    have hcomp :
        (prodDist P 1).map (fun z => (fun k : Fin 1 => (z k).2 j, f (fun k => (z k).1))) =
        (P.map (fun t => (t.2 j, t.1))).map (fun ab => (e1 ab.1, eX ab.2)) := by
      conv_rhs => rw [← prodDist_one_map_eval P]
      rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
      congr 1; funext z; ext k
      · simp [e1, Subsingleton.elim k 0]
      · rfl
    rw [hcomp, condEntropy_map_prodCongr]

theorem id_point_mem_kSourceRegion {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) :
    Fin.cases (0 : ℝ) (sourceHYGivenX P) ∈ kSourceRegion P := by
  haveI : Nonempty X := probDist_nonempty P.fst
  exact subset_closure ⟨1, Fintype.card X, fun x => Fintype.equivFin X (x 0),
    le_rfl, Fintype.card_pos, id_singleLetterTuple P⟩

theorem const_singleLetterTuple {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) :
    Fin.cases (sourceHX P) (sourceHY P) =
      kSourceTuple P 1 1 (fun _ => 0) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp only [kSourceTuple, Fin.cases_zero, Nat.cast_one, div_one, sourceHX, fst_eq_map]
    let e1 : X ≃ (Fin 1 → X) := (Equiv.funUnique (Fin 1) X).symm
    let eU : Unit ≃ Fin 1 :=
      { toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun k => Subsingleton.elim _ _ }
    have hcomp : (prodDist P 1).map (fun z => (fun k : Fin 1 => (z k).1, (0 : Fin 1))) =
        ((P.map (fun t => t.1)).map (fun a => (a, ()))).map
          (fun ab => (e1 ab.1, eU ab.2)) := by
      conv_rhs => rw [← prodDist_one_map_eval P]
      rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
      congr 1; funext z
      refine Prod.ext (funext fun k => ?_) (Subsingleton.elim _ _)
      simp [e1, Subsingleton.elim k 0]
    rw [hcomp, condEntropy_map_prodCongr]
    have := condEntropy_const_unit P Prod.fst
    rw [InfoTheory.Bridge.map_comp_eq]
    exact this.symm
  · intro j
    simp only [kSourceTuple, Fin.cases_succ, Nat.cast_one, div_one, sourceHY]
    let e1 : Y j ≃ (Fin 1 → Y j) := (Equiv.funUnique (Fin 1) (Y j)).symm
    let eU : Unit ≃ Fin 1 :=
      { toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun k => Subsingleton.elim _ _ }
    have hcomp : (prodDist P 1).map (fun z => (fun k : Fin 1 => (z k).2 j, (0 : Fin 1))) =
        ((P.map (fun t => t.2 j)).map (fun a => (a, ()))).map
          (fun ab => (e1 ab.1, eU ab.2)) := by
      conv_rhs => rw [← prodDist_one_map_eval P]
      rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
      congr 1; funext z
      refine Prod.ext (funext fun k => ?_) (Subsingleton.elim _ _)
      simp [e1, Subsingleton.elim k 0]
    rw [hcomp, condEntropy_map_prodCongr]
    have := condEntropy_const_unit P (fun t => t.2 j)
    rw [InfoTheory.Bridge.map_comp_eq]
    exact this.symm

theorem const_point_mem_kSourceRegion {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) :
    Fin.cases (sourceHX P) (sourceHY P) ∈ kSourceRegion P := by
  exact subset_closure ⟨1, 1, fun _ => 0, le_rfl, le_rfl, const_singleLetterTuple P⟩

lemma kSourceRegion_nonempty {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) :
    (kSourceRegion P).Nonempty :=
  ⟨_, const_point_mem_kSourceRegion P⟩

private lemma norm_condEntropy_le_log2_card {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    {n : ℕ} (hn : 1 ≤ n) (Q : ProbDist ((Fin n → α) × β)) :
    0 ≤ condEntropy Q / (n : ℝ) ∧ condEntropy Q / (n : ℝ) ≤ log2 (Fintype.card α : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ⟨div_nonneg (InfoTheory.Bridge.condEntropy_nonneg Q) hnpos.le, ?_⟩
  rw [div_le_iff₀ hnpos]
  have hle := InfoTheory.Bridge.condEntropy_le_log2_card Q
  have hcard : (Fintype.card (Fin n → α) : ℝ) = (Fintype.card α : ℝ) ^ n := by simp
  rw [hcard] at hle
  have hlog : log2 ((Fintype.card α : ℝ) ^ n) = (n : ℝ) * log2 (Fintype.card α : ℝ) := by
    unfold log2; rw [Real.log_pow, mul_div_assoc]
  rw [hlog] at hle
  linarith

theorem kSourceRegion_bounded {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    {v : Fin (m + 1) → ℝ} (hv : v ∈ kSourceRegion P) :
    (0 ≤ v 0 ∧ v 0 ≤ log2 (Fintype.card X : ℝ)) ∧
    ∀ j : Fin m, 0 ≤ v j.succ ∧ v j.succ ≤ log2 (Fintype.card (Y j) : ℝ) := by
  have ⟨t₀⟩ := probDist_nonempty P
  have _ : Nonempty X := ⟨t₀.1⟩
  have _ : ∀ j, Nonempty (Y j) := fun j => ⟨t₀.2 j⟩
  let hi : Fin (m + 1) → ℝ := Fin.cases (log2 (Fintype.card X : ℝ)) (fun j => log2 (Fintype.card (Y j) : ℝ))
  let box : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ (fun i => Set.Icc 0 (hi i))
  have hclosed : IsClosed box := isClosed_set_pi fun i _ => isClosed_Icc
  have hsub : kSourceSet P ⊆ box := by
    rintro u ⟨n, K, f, hn, _, rfl⟩ i _
    refine Fin.cases ?_ ?_ i
    · exact norm_condEntropy_le_log2_card hn _
    · intro j; exact norm_condEntropy_le_log2_card hn _
  have hmem := closure_minimal hsub hclosed hv
  exact ⟨hmem 0 (Set.mem_univ _), fun j => hmem j.succ (Set.mem_univ _)⟩

theorem kSourceRegion_compact {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) :
    IsCompact (kSourceRegion P) := by
  let hi : Fin (m + 1) → ℝ := Fin.cases (log2 (Fintype.card X : ℝ)) (fun j => log2 (Fintype.card (Y j) : ℝ))
  let box : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ (fun i => Set.Icc 0 (hi i))
  have hbox_cmp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox_cmp.of_isClosed_subset isClosed_closure fun v hv => ?_
  intro i _
  have hb := kSourceRegion_bounded P hv
  refine Fin.cases ?_ ?_ i
  · exact hb.1
  · intro j; exact hb.2 j

theorem kSourceOutRegion_compact {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) :
    IsCompact (kSourceOutRegion P) :=
  (kSourceRegion_compact P).image (continuous_pi fun j => continuous_apply j.succ)

theorem kSourceSupport_attained {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (w : Fin (m + 1) → ℝ) :
    ∃ v ∈ kSourceRegion P, dot w v = kSourceSupport P w := by
  have hcont : Continuous (fun v : Fin (m + 1) → ℝ => dot w v) := by
    unfold dot
    fun_prop
  obtain ⟨v, hv, hmax⟩ := (kSourceRegion_compact P).exists_isMaxOn (kSourceRegion_nonempty P) hcont.continuousOn
  refine ⟨v, hv, le_antisymm ?_ ?_⟩
  · exact le_csSup ⟨dot w v, by rintro _ ⟨u, hu, rfl⟩; exact hmax hu⟩ ⟨v, hv, rfl⟩
  · exact csSup_le ⟨dot w v, v, hv, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hmax hu)

/-! ### Remark 1: Equivalence of monotone and non-monotone cost parameterizations -/

/-- Non-monotone cost feasibility for `NestedChain`: `c 0 = 0` and
    `0 ≤ c s` and `c (s + 1) ≤ c s + I(X; U_{s+1} | U_s)`. -/
def NestedChain.NonMonotoneFeasibleCosts {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)] {P : ProbDist (X × (∀ j : Fin m, Y j))} {r : ℕ}
    (C : NestedChain P r) (c : Fin (r + 2) → ℝ) : Prop :=
  c 0 = 0 ∧ (∀ s : Fin (r + 2), 0 ≤ c s) ∧
    ∀ s : Fin (r + 1), c s.succ ≤ c s.castSucc + C.stageStepInfo s

/-- **Remark 1 (`rem:rm-monotone`)**: Every non-monotone feasible cost vector `ctilde` on a
    nested chain `C` can be replaced by the suffix-minimum monotone feasible cost vector
    `c s := min_{s ≤ t} ctilde t` with the exact same tuple `C.tuple c = C.tuple ctilde`. -/
theorem nestedChain_monotone_equiv {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)] {P : ProbDist (X × (∀ j : Fin m, Y j))} {r : ℕ}
    (C : NestedChain P r) (ctilde : Fin (r + 2) → ℝ)
    (hfeas : C.NonMonotoneFeasibleCosts ctilde)
    (hmonoH : ∀ (j : Fin m) (s t : Fin (r + 2)), s ≤ t →
      condEntropy (C.joint.map (fun ω => (ω.2.2 j, C.stageVal t ω))) ≤
        condEntropy (C.joint.map (fun ω => (ω.2.2 j, C.stageVal s ω)))) :
    ∃ c : Fin (r + 2) → ℝ, C.FeasibleCosts c ∧ C.tuple c = C.tuple ctilde := by
  let c : Fin (r + 2) → ℝ := fun s =>
    (Finset.Ici s).inf' ⟨s, Finset.mem_Ici.mpr le_rfl⟩ ctilde
  have hc_le : ∀ s t : Fin (r + 2), s ≤ t → c s ≤ ctilde t := fun s t hst =>
    Finset.inf'_le ctilde (Finset.mem_Ici.mpr hst)
  have hc_att : ∀ s : Fin (r + 2), ∃ t : Fin (r + 2), s ≤ t ∧ c s = ctilde t := fun s => by
    obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_inf' ⟨s, Finset.mem_Ici.mpr le_rfl⟩ ctilde
    exact ⟨t, Finset.mem_Ici.mp ht, heq⟩
  have hc_nonneg : ∀ s, 0 ≤ c s := fun s => by
    obtain ⟨t, _, ht⟩ := hc_att s; rw [ht]; exact hfeas.2.1 t
  have hc0 : c 0 = 0 := le_antisymm (by simpa [hfeas.1] using hc_le 0 0 le_rfl) (hc_nonneg 0)
  have hc_mono : ∀ s t : Fin (r + 2), s ≤ t → c s ≤ c t := fun s t hst => by
    obtain ⟨u, htu, hcu⟩ := hc_att t
    rw [hcu]
    exact hc_le s u (le_trans hst htu)
  have hc_last : c (Fin.last (r + 1)) = ctilde (Fin.last (r + 1)) := by
    obtain ⟨t, hlt, ht⟩ := hc_att (Fin.last (r + 1))
    have : t = Fin.last (r + 1) := le_antisymm (Fin.le_last t) hlt
    rw [ht, this]
  refine ⟨c, ⟨hc0, fun s => ?_⟩, ?_⟩
  · have hle : c s.castSucc ≤ c s.succ := hc_mono _ _ (Fin.castSucc_le_succ s)
    refine ⟨sub_nonneg.mpr hle, ?_⟩
    by_cases heq : c s.castSucc = c s.succ
    · rw [heq, sub_self]
      exact InfoTheory.Bridge.condMutualInfo_nonneg _
    · have hlt : c s.castSucc < c s.succ := lt_of_le_of_ne hle heq
      obtain ⟨t, hst, hct⟩ := hc_att s.castSucc
      have ht_eq : t = s.castSucc := by
        by_contra hne
        have hsucc_le : s.succ ≤ t := by
          have : s.castSucc < t := lt_of_le_of_ne hst (Ne.symm hne)
          exact Fin.le_iff_val_le_val.mpr (by simpa [Fin.lt_def] using this)
        have := hc_le s.succ t hsucc_le
        linarith
      rw [ht_eq] at hct
      have hsucc_le_tilde : c s.succ ≤ ctilde s.succ := hc_le s.succ s.succ le_rfl
      linarith [hfeas.2.2 s]
  · funext i
    refine Fin.cases ?_ ?_ i
    · simp only [NestedChain.tuple, Fin.cases_zero, hc_last]
    · intro j
      simp only [NestedChain.tuple, Fin.cases_succ]
      refine le_antisymm ?_ ?_
      · rw [Finset.le_inf'_iff]
        intro s _
        exact le_trans (Finset.inf'_le _ (Finset.mem_univ s)) (add_le_add_right (hc_le s s le_rfl) _)
      · rw [Finset.le_inf'_iff]
        intro s _
        obtain ⟨t, hst, hct⟩ := hc_att s
        rw [hct]
        exact le_trans (Finset.inf'_le _ (Finset.mem_univ t)) (add_le_add_left (hmonoH j s t hst) _)

end InfoTheory.PaperProofs.FourSourceEntropyBinning
