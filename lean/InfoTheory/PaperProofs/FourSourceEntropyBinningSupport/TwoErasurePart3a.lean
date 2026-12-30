import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart3a1

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### 3. Compactness of `RmBounded P m B` and Its Convex Hull -/

private lemma continuous_sum_finset {ι T : Type} [Fintype ι] [TopologicalSpace T]
    (s : Finset ι) (f : ι → T → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [this]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

noncomputable def condEntropyFun {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (g : Ω → α × β) (q : Ω → ℝ) : ℝ :=
  (∑ ab : α × β, negPLogP (∑ t : Ω, if g t = ab then q t else 0)) -
  (∑ b : β, negPLogP (∑ a : α, ∑ t : Ω, if g t = (a, b) then q t else 0))

theorem condEntropyFun_continuous {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (g : Ω → α × β) :
    Continuous (condEntropyFun g) := by
  have h1 : Continuous (fun q : Ω → ℝ =>
      ∑ ab : α × β, negPLogP (∑ t : Ω, if g t = ab then q t else 0)) :=
    continuous_sum_finset _ _ fun ab _ =>
      continuous_negPLogP.comp <| continuous_sum_finset _ _ fun t _ => by
        by_cases h : g t = ab
        · simp only [h, ↓reduceIte]; exact continuous_apply t
        · simp only [h, ↓reduceIte]; exact continuous_const
  have h2 : Continuous (fun q : Ω → ℝ =>
      ∑ b : β, negPLogP (∑ a : α, ∑ t : Ω, if g t = (a, b) then q t else 0)) :=
    continuous_sum_finset _ _ fun b _ =>
      continuous_negPLogP.comp <| continuous_sum_finset _ _ fun a _ =>
        continuous_sum_finset _ _ fun t _ => by
          by_cases h : g t = (a, b)
          · simp only [h, ↓reduceIte]; exact continuous_apply t
          · simp only [h, ↓reduceIte]; exact continuous_const
  exact h1.sub h2

theorem condEntropyFun_eq_condEntropy {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (joint0 : ProbDist Ω) (g : Ω → α × β) :
    condEntropyFun g joint0.pmf = condEntropy (joint0.map g) := by
  dsimp only [condEntropyFun, condEntropy, shannonEntropy, ProbDist.snd, ProbDist.map]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => congrArg negPLogP ?_
    refine Finset.sum_congr rfl fun t _ => by split_ifs <;> rfl
  · refine Finset.sum_congr rfl fun b _ => congrArg negPLogP ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => by split_ifs <;> rfl

/-- Non-dependent stage value in `Unit ⊕ Fin B ⊕ X`, avoiding dependent `if` types. -/
def stageValFlat {k m B : ℕ} {X : Type} {Y : Fin k → Type}
    (s : Fin (m + 2)) (t : (Fin m → Fin B) × X × (∀ j : Fin k, Y j)) : Unit ⊕ Fin B ⊕ X :=
  if h0 : s.1 = 0 then Sum.inl ()
  else if h : s.1 ≤ m then Sum.inr (Sum.inl (t.1 ⟨s.1 - 1, by omega⟩))
  else Sum.inr (Sum.inr t.2.1)

/-- Injective map from `C.stageType s` into `Unit ⊕ Fin B ⊕ X` given stage embeddings `emb`. -/
private def stageEmbedFlat {k m B : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    {P : ProbDist (X × (∀ j : Fin k, Y j))} (C : NestedChain P m)
    (emb : ∀ s : Fin m, C.U s → Fin B) (s : Fin (m + 2)) :
    C.stageType s → Unit ⊕ Fin B ⊕ X :=
  if h0 : s.1 = 0 then fun _ => Sum.inl ()
  else if hm : s.1 ≤ m then fun u =>
    Sum.inr (Sum.inl (emb ⟨s.1 - 1, by omega⟩
      (Equiv.cast (show C.stageType s = C.U ⟨s.1 - 1, by omega⟩ by
        unfold NestedChain.stageType; rw [dif_neg h0, dif_pos hm]) u)))
  else fun x =>
    Sum.inr (Sum.inr
      (Equiv.cast (show C.stageType s = X by
        unfold NestedChain.stageType; rw [dif_neg h0, dif_neg hm]) x))

private lemma stageEmbedFlat_injective {k m B : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    {P : ProbDist (X × (∀ j : Fin k, Y j))} (C : NestedChain P m)
    (emb : ∀ s : Fin m, C.U s → Fin B) (hemb : ∀ s, Function.Injective (emb s))
    (s : Fin (m + 2)) : Function.Injective (stageEmbedFlat C emb s) := by
  unfold stageEmbedFlat
  split_ifs with h0 hm
  · intro a b _
    have hty : C.stageType s = Unit := by unfold NestedChain.stageType; rw [dif_pos h0]
    haveI : Subsingleton (C.stageType s) := Equiv.subsingleton (Equiv.cast hty)
    exact Subsingleton.elim a b
  · intro a b h
    have h1 := Sum.inr.inj h
    have h2 := Sum.inl.inj h1
    exact (Equiv.injective _) (hemb _ h2)
  · intro a b h
    have h1 := Sum.inr.inj h
    have h2 := Sum.inr.inj h1
    exact (Equiv.injective _) h2

private lemma stageEmbedFlat_comm {k m B : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    {P : ProbDist (X × (∀ j : Fin k, Y j))} (C : NestedChain P m)
    (emb : ∀ s : Fin m, C.U s → Fin B) (s : Fin (m + 2))
    (t : (∀ i : Fin m, C.U i) × X × (∀ j : Fin k, Y j)) :
    stageValFlat s (fun i => emb i (t.1 i), t.2) = stageEmbedFlat C emb s (C.stageVal s t) := by
  unfold stageValFlat stageEmbedFlat NestedChain.stageVal
  split_ifs with h0 hm
  · rfl
  · congr 2
    apply congrArg (emb ⟨s.1 - 1, by omega⟩)
    dsimp only [Equiv.cast_apply, id_eq, eq_mpr_eq_cast]
    apply eq_of_heq
    exact ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).symm
  · congr 2
    dsimp only [Equiv.cast_apply, id_eq, eq_mpr_eq_cast]
    apply eq_of_heq
    exact ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).symm

private lemma condEntropy_map_snd_injective {Ω α β₁ β₂ : Type}
    [Fintype Ω] [Fintype α] [Fintype β₁] [Fintype β₂]
    (D : ProbDist Ω) (f : Ω → α) (g : Ω → β₁) (ι : β₁ → β₂) (hι : Function.Injective ι) :
    condEntropy (D.map (fun t => (f t, ι (g t)))) = condEntropy (D.map (fun t => (f t, g t))) := by
  have hm : D.map (fun t => (f t, ι (g t))) = (D.map (fun t => (f t, g t))).map (fun p => (p.1, ι p.2)) := by
    rw [InfoTheory.Bridge.map_comp_eq]; rfl
  rw [hm]; unfold condEntropy
  have h1 := InfoTheory.Bridge.shannonEntropy_map_injective (D.map (fun t => (f t, g t)))
    (f := fun p : α × β₁ => (p.1, ι p.2)) (fun p₁ p₂ h => Prod.ext (Prod.mk.inj h).1 (hι (Prod.mk.inj h).2))
  have h2 : ((D.map (fun t => (f t, g t))).map (fun p => (p.1, ι p.2))).snd =
      (D.map (fun t => (f t, g t))).snd.map ι := by
    rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq,
      InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
  rw [h1, h2, InfoTheory.Bridge.shannonEntropy_map_injective _ hι]

private lemma condEntropy_map_fst_injective {Ω α₁ α₂ β : Type}
    [Fintype Ω] [Fintype α₁] [Fintype α₂] [Fintype β]
    (D : ProbDist Ω) (f : Ω → α₁) (g : Ω → β) (ι : α₁ → α₂) (hι : Function.Injective ι) :
    condEntropy (D.map (fun t => (ι (f t), g t))) = condEntropy (D.map (fun t => (f t, g t))) := by
  have hm : D.map (fun t => (ι (f t), g t)) = (D.map (fun t => (f t, g t))).map (fun p => (ι p.1, p.2)) := by
    rw [InfoTheory.Bridge.map_comp_eq]; rfl
  rw [hm]; unfold condEntropy
  have h1 := InfoTheory.Bridge.shannonEntropy_map_injective (D.map (fun t => (f t, g t)))
    (f := fun p : α₁ × β => (ι p.1, p.2)) (fun p₁ p₂ h => Prod.ext (hι (Prod.mk.inj h).1) (Prod.mk.inj h).2)
  have h2 : ((D.map (fun t => (f t, g t))).map (fun p => (ι p.1, p.2))).snd =
      (D.map (fun t => (f t, g t))).snd := by
    rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
  rw [h1, h2]

private lemma condEntropy_map_both_injective {Ω α₁ α₂ β₁ β₂ : Type}
    [Fintype Ω] [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (D : ProbDist Ω) (f : Ω → α₁) (g : Ω → β₁)
    (ι₁ : α₁ → α₂) (hι₁ : Function.Injective ι₁)
    (ι₂ : β₁ → β₂) (hι₂ : Function.Injective ι₂) :
    condEntropy (D.map (fun t => (ι₁ (f t), ι₂ (g t)))) = condEntropy (D.map (fun t => (f t, g t))) := by
  rw [condEntropy_map_fst_injective D f (fun t => ι₂ (g t)) ι₁ hι₁,
    condEntropy_map_snd_injective D f g ι₂ hι₂]

private lemma telescoping_fin_sum (n : ℕ) (g : Fin (n + 1) → ℝ) :
    ∑ s : Fin n, (g s.succ - g s.castSucc) = g (Fin.last n) - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun i => g i.castSucc)
    have hcongr : ∑ i : Fin n, (g i.castSucc.succ - g i.castSucc.castSucc) =
        ∑ i : Fin n, (g i.succ.castSucc - g i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ => by rw [Fin.castSucc_succ]
    rw [hcongr, hih]
    change (g (Fin.last n).castSucc - g 0) + (g (Fin.last (n + 1)) - g (Fin.last n).castSucc) = _
    ring

abbrev NestedParameterJoint {k : ℕ} {X : Type} {Y : Fin k → Type} (m B : ℕ) :=
  (Fin m → Fin B) × X × (∀ j : Fin k, Y j)

abbrev NestedParameter {k : ℕ} {X : Type} {Y : Fin k → Type} (m B : ℕ) :=
  (NestedParameterJoint (X := X) (Y := Y) m B → ℝ) × (Fin (m + 2) → ℝ)

/-- Joint-mass and cumulative-cost parameters for fixed auxiliary alphabets. -/
noncomputable def nestedParameterFeasible {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) (m B : ℕ) (L : ℝ) : Set (NestedParameter (X := X) (Y := Y) m B) := by
  classical
  let Ω := NestedParameterJoint (X := X) (Y := Y) m B
  let Param := NestedParameter (X := X) (Y := Y) m B
  let box : Set Param :=
    Set.Icc (fun _ : Ω => (0 : ℝ)) (fun _ => 1) ×ˢ
    Set.Icc (fun _ : Fin (m + 2) => (0 : ℝ)) (fun _ => L)
  let S : Set Param :=
    { qc ∈ box |
      (∑ t : Ω, qc.1 t = 1) ∧
      (∀ xy : X × (∀ j : Fin k, Y j), (∑ t : Ω, if t.2 = xy then qc.1 t else 0) = P.pmf xy) ∧
      (condEntropyFun (fun t : Ω => (t.1, t.2.1)) qc.1 -
       condEntropyFun (fun t : Ω => (t.1, (t.2.2, t.2.1))) qc.1 = 0) ∧
      (∀ s : Fin m,
        condEntropyFun (fun t : Ω => (fun i : {i : Fin m // i.1 < s.1} => t.1 i.1, t.1 s)) qc.1 -
        condEntropyFun (fun t : Ω => (fun i : {i : Fin m // i.1 < s.1} => t.1 i.1,
          ((fun i : {i : Fin m // s.1 < i.1} => t.1 i.1, t.2.1), t.1 s))) qc.1 = 0) ∧
      qc.2 0 = 0 ∧
      (∀ s : Fin (m + 1),
        0 ≤ qc.2 s.succ - qc.2 s.castSucc ∧
        qc.2 s.succ - qc.2 s.castSucc ≤
          condEntropyFun (fun t : Ω => (t.2.1, stageValFlat s.castSucc t)) qc.1 -
          condEntropyFun (fun t : Ω => (t.2.1, (stageValFlat s.succ t, stageValFlat s.castSucc t))) qc.1) }
  exact S

noncomputable def nestedParameterTuple {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (m B : ℕ) : NestedParameter (X := X) (Y := Y) m B → (Fin (k + 1) → ℝ) := by
  classical
  let Ω := NestedParameterJoint (X := X) (Y := Y) m B
  let Param := NestedParameter (X := X) (Y := Y) m B
  let Φ : Param → (Fin (k + 1) → ℝ) := fun qc =>
    Fin.cases (qc.2 (Fin.last (m + 1))) (fun j =>
      Finset.univ.inf' Finset.univ_nonempty fun s : Fin (m + 2) =>
        condEntropyFun (fun t : Ω => (t.2.2 j, stageValFlat s t)) qc.1 + qc.2 s)
  exact Φ

theorem nestedParameterFeasible_isCompact {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) (m B : ℕ) (L : ℝ) : IsCompact (nestedParameterFeasible P m B L) := by
  classical
  let Ω := NestedParameterJoint (X := X) (Y := Y) m B
  let Param := NestedParameter (X := X) (Y := Y) m B
  let box : Set Param :=
    Set.Icc (fun _ : Ω => (0 : ℝ)) (fun _ => 1) ×ˢ
    Set.Icc (fun _ : Fin (m + 2) => (0 : ℝ)) (fun _ => L)
  have hbox_cmp : IsCompact box := isCompact_Icc.prod isCompact_Icc
  let S := nestedParameterFeasible P m B L
  change IsCompact S
  have hS_closed : IsClosed S := by
    have hSeq : S = box ∩
      { qc : Param | ∑ t : Ω, qc.1 t = 1 } ∩
      (⋂ xy : X × (∀ j : Fin k, Y j), { qc : Param | (∑ t : Ω, if t.2 = xy then qc.1 t else 0) = P.pmf xy }) ∩
      { qc : Param |
        condEntropyFun (fun t : Ω => (t.1, t.2.1)) qc.1 -
        condEntropyFun (fun t : Ω => (t.1, (t.2.2, t.2.1))) qc.1 = 0 } ∩
      (⋂ s : Fin m, { qc : Param |
        condEntropyFun (fun t : Ω => (fun i : {i : Fin m // i.1 < s.1} => t.1 i.1, t.1 s)) qc.1 -
        condEntropyFun (fun t : Ω => (fun i : {i : Fin m // i.1 < s.1} => t.1 i.1,
          ((fun i : {i : Fin m // s.1 < i.1} => t.1 i.1, t.2.1), t.1 s))) qc.1 = 0 }) ∩
      { qc : Param | qc.2 0 = 0 } ∩
      (⋂ s : Fin (m + 1),
        { qc : Param | 0 ≤ qc.2 s.succ - qc.2 s.castSucc } ∩
        { qc : Param | qc.2 s.succ - qc.2 s.castSucc ≤
          condEntropyFun (fun t : Ω => (t.2.1, stageValFlat s.castSucc t)) qc.1 -
          condEntropyFun (fun t : Ω => (t.2.1, (stageValFlat s.succ t, stageValFlat s.castSucc t))) qc.1 }) := by
      ext qc
      simp only [S, nestedParameterFeasible, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
      rfl
    rw [hSeq]
    refine (((((hbox_cmp.isClosed.inter ?_).inter ?_).inter ?_).inter ?_).inter ?_).inter ?_
    · exact isClosed_eq (continuous_sum_finset _ _ fun t _ => (continuous_apply t).comp continuous_fst) continuous_const
    · exact isClosed_iInter fun xy => isClosed_eq
        (continuous_sum_finset _ _ fun t _ => by
          by_cases h : t.2 = xy
          · simp only [h, ↓reduceIte]; exact (continuous_apply t).comp continuous_fst
          · simp only [h, ↓reduceIte]; exact continuous_const) continuous_const
    · exact isClosed_eq (((condEntropyFun_continuous _).sub (condEntropyFun_continuous _)).comp continuous_fst) continuous_const
    · exact isClosed_iInter fun s => isClosed_eq
        (((condEntropyFun_continuous _).sub (condEntropyFun_continuous _)).comp continuous_fst) continuous_const
    · exact isClosed_eq ((continuous_apply 0).comp continuous_snd) continuous_const
    · exact isClosed_iInter fun s =>
        (isClosed_le continuous_const (((continuous_apply s.succ).comp continuous_snd).sub ((continuous_apply s.castSucc).comp continuous_snd))).inter
        (isClosed_le (((continuous_apply s.succ).comp continuous_snd).sub ((continuous_apply s.castSucc).comp continuous_snd))
          (((condEntropyFun_continuous _).sub (condEntropyFun_continuous _)).comp continuous_fst))
  have hS_cmp : IsCompact S := hbox_cmp.of_isClosed_subset hS_closed (fun _ h => h.1)
  exact hS_cmp

theorem nestedParameterTuple_continuous {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (m B : ℕ) : Continuous (nestedParameterTuple (X := X) (Y := Y) m B) := by
  classical
  let Ω := NestedParameterJoint (X := X) (Y := Y) m B
  let Param := NestedParameter (X := X) (Y := Y) m B
  let Φ : Param → (Fin (k + 1) → ℝ) := fun qc =>
    Fin.cases (qc.2 (Fin.last (m + 1))) (fun j =>
      Finset.univ.inf' Finset.univ_nonempty fun s : Fin (m + 2) =>
        condEntropyFun (fun t : Ω => (t.2.2 j, stageValFlat s t)) qc.1 + qc.2 s)
  change Continuous Φ
  have hΦ_cont : Continuous Φ := continuous_pi fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (continuous_apply (Fin.last (m + 1))).comp continuous_snd
    · have hinf : ∀ (T : Finset (Fin (m + 2))) (hT : T.Nonempty),
          Continuous (fun qc : Param => T.inf' hT fun s =>
            condEntropyFun (fun t : Ω => (t.2.2 j, stageValFlat s t)) qc.1 + qc.2 s) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro h; exact absurd h Finset.not_nonempty_empty
        | insert a s ha ih =>
          intro hT
          rcases Finset.eq_empty_or_nonempty s with rfl | hs
          · have heq : (fun qc : Param => (insert a ∅ : Finset (Fin (m + 2))).inf' hT fun s =>
                condEntropyFun (fun t : Ω => (t.2.2 j, stageValFlat s t)) qc.1 + qc.2 s) =
                fun qc : Param => condEntropyFun (fun t : Ω => (t.2.2 j, stageValFlat a t)) qc.1 + qc.2 a := by
              funext qc
              exact Finset.inf'_singleton (b := a) (f := fun s => condEntropyFun (fun t : Ω => (t.2.2 j, stageValFlat s t)) qc.1 + qc.2 s)
            rw [heq]
            exact ((condEntropyFun_continuous _).comp continuous_fst).add ((continuous_apply a).comp continuous_snd)
          · simp_rw [Finset.inf'_insert hs]
            exact (((condEntropyFun_continuous _).comp continuous_fst).add
              ((continuous_apply a).comp continuous_snd)).min (ih hs)
      exact hinf Finset.univ Finset.univ_nonempty
  exact hΦ_cont

/-- The fixed-alphabet nested region is exactly the image of feasible joint-mass and cost parameters. -/
theorem RmBounded_eq_nestedParameterImage {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) (m B : ℕ) (L : ℝ) (hB : 1 ≤ B) (hL : ((m + 1 : ℕ) : ℝ) * sourceHX P ≤ L) :
    RmBounded P m B = nestedParameterTuple m B '' nestedParameterFeasible P m B L := by
  classical
  haveI : Nonempty (Fin B) := ⟨⟨0, by omega⟩⟩
  let Ω := NestedParameterJoint (X := X) (Y := Y) m B
  let S := nestedParameterFeasible P m B L
  let Φ := nestedParameterTuple (X := X) (Y := Y) m B
  change RmBounded P m B = Φ '' S
  have hEq : RmBounded P m B = Φ '' S := by
    ext v; constructor
    · rintro ⟨C, c, hcard, hfeas, rfl⟩
      have hemb_ex : ∀ s : Fin m, ∃ f : C.U s → Fin B, Function.Injective f := fun s => by
        have hle : Fintype.card (C.U s) ≤ Fintype.card (Fin B) := by rw [Fintype.card_fin]; exact hcard s
        exact Function.Embedding.nonempty_of_card_le hle |>.elim fun e => ⟨e, e.injective⟩
      choose emb hemb_inj using hemb_ex
      let embedProd : ((∀ s : Fin m, C.U s) × X × (∀ j : Fin k, Y j)) → Ω :=
        fun t => (fun s => emb s (t.1 s), t.2)
      let joint0 : ProbDist Ω := C.joint.map embedProd
      have hc_mem : ∀ s : Fin (m + 2), 0 ≤ c s ∧ c s ≤ L := by
        have hc_mono : ∀ (a b : Fin (m + 2)), a ≤ b → c a ≤ c b := fun a b hle => by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hle)
          induction d generalizing b with
          | zero => rw [show a = b from Fin.ext (by omega)]
          | succ d ih =>
            have hb_lt := b.isLt
            let b' : Fin (m + 2) := ⟨a.1 + d, by omega⟩
            have h1 : c a ≤ c b' := ih b' (Fin.le_def.mpr (Nat.le_add_right a.1 d)) rfl
            have h2 := (hfeas.2 ⟨a.1 + d, by omega⟩).1
            have hb_eq : (⟨a.1 + d, by omega⟩ : Fin (m + 1)).succ = b := by ext; simp; omega
            have hb'_eq : (⟨a.1 + d, by omega⟩ : Fin (m + 1)).castSucc = b' := by ext; rfl
            rw [hb_eq, hb'_eq] at h2; linarith
        have hc_top : c (Fin.last (m + 1)) ≤ L := by
          have hsum : c (Fin.last (m + 1)) = ∑ s : Fin (m + 1), (c s.succ - c s.castSucc) := by
            have := telescoping_fin_sum (m + 1) c; rw [hfeas.1, sub_zero] at this; exact this.symm
          rw [hsum]
          calc ∑ s : Fin (m + 1), (c s.succ - c s.castSucc)
              ≤ ∑ s : Fin (m + 1), C.stageStepInfo s := Finset.sum_le_sum fun s _ => (hfeas.2 s).2
            _ ≤ ∑ _s : Fin (m + 1), sourceHX P := by
                refine Finset.sum_le_sum fun s _ => ?_
                unfold NestedChain.stageStepInfo
                rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
                change condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal s.castSucc t))) -
                  condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal s.succ t, C.stageVal s.castSucc t)))) ≤ sourceHX P
                have hnn := condEntropy_nonneg (C.joint.map (fun t => (t.2.1, (C.stageVal s.succ t, C.stageVal s.castSucc t))))
                have hle := condEntropy_le_shannonEntropy (C.joint.map (fun t => (t.2.1, C.stageVal s.castSucc t)))
                have hfst : (C.joint.map (fun t => (t.2.1, C.stageVal s.castSucc t))).fst = P.fst := by
                  rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
                  have := congrArg (fun d => d.map Prod.fst) C.margXY
                  rw [InfoTheory.Bridge.map_comp_eq] at this; exact this.trans (fst_eq_map _).symm
                rw [hfst] at hle; unfold sourceHX; linarith
            _ = ((m + 1 : ℕ) : ℝ) * sourceHX P := by simp
            _ ≤ L := hL
        intro s
        exact ⟨by rw [← hfeas.1]; exact hc_mono 0 s (Fin.zero_le s),
          le_trans (hc_mono s (Fin.last (m + 1)) (Fin.le_last s)) hc_top⟩
      have hstage_cH : ∀ {α : Type} [Fintype α] (f : X × (∀ j : Fin k, Y j) → α) (s : Fin (m + 2)),
          condEntropy (joint0.map (fun t => (f t.2, stageValFlat s t))) =
          condEntropy (C.joint.map (fun t => (f t.2, C.stageVal s t))) := fun f s => by
        dsimp only [joint0]; rw [InfoTheory.Bridge.map_comp_eq]
        have hfun : (fun t : Ω => (f t.2, stageValFlat s t)) ∘ embedProd =
            fun t => (f t.2, stageEmbedFlat C emb s (C.stageVal s t)) :=
          funext fun t => Prod.ext rfl (stageEmbedFlat_comm C emb s t)
        rw [hfun]
        exact condEntropy_map_snd_injective C.joint (fun t => f t.2) (C.stageVal s)
          (stageEmbedFlat C emb s) (stageEmbedFlat_injective C emb hemb_inj s)
      have hstage_pair_cH : ∀ (s : Fin (m + 1)),
          condEntropy (joint0.map (fun t => (t.2.1, (stageValFlat s.succ t, stageValFlat s.castSucc t)))) =
          condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal s.succ t, C.stageVal s.castSucc t)))) := fun s => by
        dsimp only [joint0]; rw [InfoTheory.Bridge.map_comp_eq]
        let ιp : C.stageType s.succ × C.stageType s.castSucc → (Unit ⊕ Fin B ⊕ X) × (Unit ⊕ Fin B ⊕ X) :=
          fun p => (stageEmbedFlat C emb s.succ p.1, stageEmbedFlat C emb s.castSucc p.2)
        have hιp : Function.Injective ιp := fun p₁ p₂ h =>
          Prod.ext (stageEmbedFlat_injective C emb hemb_inj s.succ (Prod.mk.inj h).1)
            (stageEmbedFlat_injective C emb hemb_inj s.castSucc (Prod.mk.inj h).2)
        have hfun : (fun t : Ω => (t.2.1, (stageValFlat s.succ t, stageValFlat s.castSucc t))) ∘ embedProd =
            fun t => (t.2.1, ιp (C.stageVal s.succ t, C.stageVal s.castSucc t)) :=
          funext fun t => Prod.ext rfl (Prod.ext (stageEmbedFlat_comm C emb s.succ t) (stageEmbedFlat_comm C emb s.castSucc t))
        rw [hfun]
        exact condEntropy_map_snd_injective C.joint (fun t => t.2.1)
          (fun t => (C.stageVal s.succ t, C.stageVal s.castSucc t)) ιp hιp
      refine ⟨(joint0.pmf, c), ?_, ?_⟩
      · refine ⟨⟨⟨fun t => joint0.nonneg t, fun t => by
            have := Finset.single_le_sum (fun t' _ => joint0.nonneg t') (Finset.mem_univ t); linarith [joint0.sum_one]⟩,
          ⟨fun s => (hc_mem s).1, fun s => (hc_mem s).2⟩⟩,
          joint0.sum_one, ?_, ?_, ?_, hfeas.1, ?_⟩
        · intro xy
          have hm : (joint0.map Prod.snd).pmf xy = P.pmf xy :=
            congrArg (fun d : ProbDist (X × (∀ j : Fin k, Y j)) => d.pmf xy)
              (by dsimp only [joint0]; rw [InfoTheory.Bridge.map_comp_eq]; exact C.margXY)
          dsimp only [ProbDist.map] at hm
          rw [← hm]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> rfl
        · have hMY := C.markovY
          unfold IsMarkovChain at hMY
          rw [InfoTheory.Bridge.map_comp_eq, condMutualInfo_eq_condEntropy_sub',
            InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hMY
          let ιU : (∀ s : Fin m, C.U s) → (Fin m → Fin B) := fun u s => emb s (u s)
          have hιU : Function.Injective ιU := fun u₁ u₂ h => funext fun s => hemb_inj s (congrFun h s)
          dsimp only
          rw [condEntropyFun_eq_condEntropy joint0 (fun t => (t.1, t.2.1)),
            condEntropyFun_eq_condEntropy joint0 (fun t => (t.1, (t.2.2, t.2.1)))]
          dsimp only [joint0]
          rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
          change condEntropy (C.joint.map (fun t => (ιU t.1, t.2.1))) -
            condEntropy (C.joint.map (fun t => (ιU t.1, (t.2.2, t.2.1)))) = 0
          rw [condEntropy_map_fst_injective C.joint (fun t => t.1) (fun t => t.2.1) ιU hιU,
            condEntropy_map_fst_injective C.joint (fun t => t.1) (fun t => (t.2.2, t.2.1)) ιU hιU]
          exact hMY
        · intro s
          have hMS := C.markovStep s
          unfold IsMarkovChain at hMS
          rw [InfoTheory.Bridge.map_comp_eq, condMutualInfo_eq_condEntropy_sub',
            InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hMS
          let ιL : (∀ i : {i : Fin m // i.1 < s.1}, C.U i.1) → (∀ i : {i : Fin m // i.1 < s.1}, Fin B) :=
            fun u i => emb i.1 (u i)
          have hιL : Function.Injective ιL := fun u₁ u₂ h => funext fun i => hemb_inj i.1 (congrFun h i)
          let ιR : (((∀ i : {i : Fin m // s.1 < i.1}, C.U i.1) × X) × C.U s) →
              (((∀ i : {i : Fin m // s.1 < i.1}, Fin B) × X) × Fin B) :=
            fun q => (((fun i => emb i.1 (q.1.1 i)), q.1.2), emb s q.2)
          have hιR : Function.Injective ιR := fun q₁ q₂ h =>
            Prod.ext (Prod.ext (funext fun i => hemb_inj i.1 (congrFun (Prod.mk.inj (Prod.mk.inj h).1).1 i))
              (Prod.mk.inj (Prod.mk.inj h).1).2) (hemb_inj s (Prod.mk.inj h).2)
          dsimp only
          rw [condEntropyFun_eq_condEntropy joint0 (fun t => ((fun i : {i : Fin m // i.1 < s.1} => t.1 i.1), t.1 s)),
            condEntropyFun_eq_condEntropy joint0 (fun t => ((fun i : {i : Fin m // i.1 < s.1} => t.1 i.1), (((fun i : {i : Fin m // s.1 < i.1} => t.1 i.1), t.2.1), t.1 s)))]
          dsimp only [joint0]
          rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
          change condEntropy (C.joint.map (fun t => (ιL (fun i => t.1 i.1), emb s (t.1 s)))) -
            condEntropy (C.joint.map (fun t => (ιL (fun i => t.1 i.1), ιR (((fun i => t.1 i.1), t.2.1), t.1 s)))) = 0
          rw [condEntropy_map_both_injective C.joint (fun t => fun i : {i : Fin m // i.1 < s.1} => t.1 i.1) (fun t => t.1 s) ιL hιL (emb s) (hemb_inj s),
            condEntropy_map_both_injective C.joint (fun t => fun i : {i : Fin m // i.1 < s.1} => t.1 i.1) (fun t => (((fun i : {i : Fin m // s.1 < i.1} => t.1 i.1), t.2.1), t.1 s)) ιL hιL ιR hιR]
          exact hMS
        · intro s
          refine ⟨(hfeas.2 s).1, ?_⟩
          have hs := (hfeas.2 s).2
          unfold NestedChain.stageStepInfo at hs
          rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hs
          dsimp only
          rw [condEntropyFun_eq_condEntropy joint0 (fun t => (t.2.1, stageValFlat s.castSucc t)),
            condEntropyFun_eq_condEntropy joint0 (fun t => (t.2.1, (stageValFlat s.succ t, stageValFlat s.castSucc t))),
            hstage_cH Prod.fst s.castSucc, hstage_pair_cH s]
          exact hs
      · funext i
        refine Fin.cases rfl (fun j => ?_) i
        dsimp only [Φ, nestedParameterTuple, NestedChain.tuple]
        simp only [Fin.cases_succ]
        congr 1; funext s; congr 1
        rw [condEntropyFun_eq_condEntropy joint0 (fun t => (t.2.2 j, stageValFlat s t))]
        exact hstage_cH (fun p => p.2 j) s
    · rintro ⟨⟨q, c⟩, ⟨⟨⟨hq0, _⟩, _⟩, hsum1, hmarg, hMY, hMS, hc0, hcf⟩, rfl⟩
      let joint0 : ProbDist Ω := { pmf := q, nonneg := hq0, sum_one := hsum1 }
      let C0 : NestedChain P m :=
        { U := fun _ => Fin B
          instFin := fun _ => inferInstance
          joint := joint0
          margXY := by
            apply ProbDist.ext_pmf; funext xy
            have hm := hmarg xy
            dsimp only [ProbDist.map, joint0]
            rw [← hm]
            refine Finset.sum_congr rfl fun t _ => by split_ifs <;> rfl
          markovY := by
            unfold IsMarkovChain
            rw [InfoTheory.Bridge.map_comp_eq, condMutualInfo_eq_condEntropy_sub',
              InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
            change condEntropy (joint0.map (fun t => (t.1, t.2.1))) -
              condEntropy (joint0.map (fun t => (t.1, t.2.2, t.2.1))) = 0
            rw [← condEntropyFun_eq_condEntropy joint0, ← condEntropyFun_eq_condEntropy joint0]
            exact hMY
          markovStep := fun s => by
            unfold IsMarkovChain
            rw [InfoTheory.Bridge.map_comp_eq, condMutualInfo_eq_condEntropy_sub',
              InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
            change condEntropy (joint0.map (fun t => (fun i : {i : Fin m // i.1 < s.1} => t.1 i.1, t.1 s))) -
              condEntropy (joint0.map (fun t => (fun i : {i : Fin m // i.1 < s.1} => t.1 i.1, ((fun i : {i : Fin m // s.1 < i.1} => t.1 i.1, t.2.1), t.1 s)))) = 0
            rw [← condEntropyFun_eq_condEntropy joint0, ← condEntropyFun_eq_condEntropy joint0]
            exact hMS s }
      have hC0_cH : ∀ {α : Type} [Fintype α] (f : Ω → α) (s : Fin (m + 2)),
          condEntropy (joint0.map (fun t => (f t, C0.stageVal s t))) =
          condEntropy (joint0.map (fun t => (f t, stageValFlat s t))) := fun f s => by
        have hfun : (fun t : Ω => (f t, stageValFlat s t)) =
            fun t => (f t, stageEmbedFlat C0 (fun _ => id) s (C0.stageVal s t)) :=
          funext fun t => Prod.ext rfl (stageEmbedFlat_comm C0 (fun _ => id) s t)
        rw [hfun]
        exact (condEntropy_map_snd_injective joint0 f (C0.stageVal s)
          (stageEmbedFlat C0 (fun _ => id) s) (stageEmbedFlat_injective C0 (fun _ => id) (fun _ => Function.injective_id) s)).symm
      refine ⟨C0, c, fun _ => by simp [C0], ⟨hc0, fun s => ⟨(hcf s).1, ?_⟩⟩, ?_⟩
      · unfold NestedChain.stageStepInfo
        rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        change c s.succ - c s.castSucc ≤
          condEntropy (joint0.map (fun t => (t.2.1, C0.stageVal s.castSucc t))) -
          condEntropy (joint0.map (fun t => (t.2.1, (C0.stageVal s.succ t, C0.stageVal s.castSucc t))))
        have h1 := hC0_cH (fun t => t.2.1) s.castSucc
        have h2 : condEntropy (joint0.map (fun t => (t.2.1, (C0.stageVal s.succ t, C0.stageVal s.castSucc t)))) =
            condEntropy (joint0.map (fun t => (t.2.1, (stageValFlat s.succ t, stageValFlat s.castSucc t)))) := by
          let ιp : C0.stageType s.succ × C0.stageType s.castSucc → (Unit ⊕ Fin B ⊕ X) × (Unit ⊕ Fin B ⊕ X) :=
            fun p => (stageEmbedFlat C0 (fun _ => id) s.succ p.1, stageEmbedFlat C0 (fun _ => id) s.castSucc p.2)
          have hιp : Function.Injective ιp := fun p₁ p₂ h =>
            Prod.ext (stageEmbedFlat_injective C0 (fun _ => id) (fun _ => Function.injective_id) s.succ (Prod.mk.inj h).1)
              (stageEmbedFlat_injective C0 (fun _ => id) (fun _ => Function.injective_id) s.castSucc (Prod.mk.inj h).2)
          have hfun : (fun t : Ω => (t.2.1, (stageValFlat s.succ t, stageValFlat s.castSucc t))) =
              fun t => (t.2.1, ιp (C0.stageVal s.succ t, C0.stageVal s.castSucc t)) :=
            funext fun t => Prod.ext rfl (Prod.ext (stageEmbedFlat_comm C0 (fun _ => id) s.succ t) (stageEmbedFlat_comm C0 (fun _ => id) s.castSucc t))
          rw [hfun]
          exact (condEntropy_map_snd_injective joint0 (fun t => t.2.1)
            (fun t => (C0.stageVal s.succ t, C0.stageVal s.castSucc t)) ιp hιp).symm
        rw [h1, h2, ← condEntropyFun_eq_condEntropy joint0, ← condEntropyFun_eq_condEntropy joint0]
        exact (hcf s).2
      · funext i
        refine Fin.cases rfl (fun j => ?_) i
        dsimp only [Φ, nestedParameterTuple, NestedChain.tuple]
        simp only [Fin.cases_succ]
        congr 1; funext s; congr 1
        rw [condEntropyFun_eq_condEntropy joint0 (fun t => (t.2.2 j, stageValFlat s t)), ← hC0_cH (fun t => t.2.2 j) s]
  exact hEq

/-- The fixed-alphabet nested region is compact. -/
theorem RmBounded_isCompact {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) (m B : ℕ) (hB : 1 ≤ B) :
    IsCompact (RmBounded P m B) := by
  let L := ((m + 1 : ℕ) : ℝ) * sourceHX P
  rw [RmBounded_eq_nestedParameterImage P m B L hB le_rfl]
  exact (nestedParameterFeasible_isCompact P m B L).image (nestedParameterTuple_continuous m B)

/-- `convexHull ℝ (RmBounded P m B)` is compact (and hence closed) in `Fin (k + 1) → ℝ`. -/
theorem convexHull_RmBounded_isCompact {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) (m B : ℕ) (hB : 1 ≤ B) :
    IsCompact (convexHull ℝ (RmBounded P m B)) := by
  classical
  set K : Set (Fin (k + 1) → ℝ) := RmBounded P m B
  have hK : IsCompact K := RmBounded_isCompact P m B hB
  rcases K.eq_empty_or_nonempty with hEmpty | ⟨x₀, hx₀⟩
  · rw [hEmpty, convexHull_empty]; exact isCompact_empty
  · let N := k + 2
    let Δ : Set (Fin N → ℝ) :=
      { w | (∀ i, 0 ≤ w i) ∧ ∑ i : Fin N, w i = 1 }
    have hΔ_cmp : IsCompact Δ := by
      have hΔeq : Δ = (⋂ i : Fin N, { w : Fin N → ℝ | 0 ≤ w i }) ∩ { w : Fin N → ℝ | ∑ i : Fin N, w i = 1 } := by
        ext w; simp [Δ]
      have hcl : IsClosed Δ := by
        rw [hΔeq]
        exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_sum_finset _ _ fun i _ => continuous_apply i) continuous_const)
      have hsub : Δ ⊆ Set.Icc (fun _ : Fin N => (0 : ℝ)) (fun _ => 1) := fun w ⟨hnn, hsum⟩ =>
        ⟨hnn, fun i => by have := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i); linarith⟩
      exact isCompact_Icc.of_isClosed_subset hcl hsub
    let dom : Set ((Fin N → ℝ) × (Fin N → (Fin (k + 1) → ℝ))) :=
      Δ ×ˢ Set.pi Set.univ (fun _ => K)
    have hdom_cmp : IsCompact dom := hΔ_cmp.prod (isCompact_univ_pi fun _ => hK)
    let eval : (Fin N → ℝ) × (Fin N → (Fin (k + 1) → ℝ)) → (Fin (k + 1) → ℝ) :=
      fun p => ∑ i : Fin N, p.1 i • p.2 i
    have heval_cont : Continuous eval := by
      refine continuous_pi fun j => ?_
      have hfun : (fun p : (Fin N → ℝ) × (Fin N → (Fin (k + 1) → ℝ)) => eval p j) =
          fun p => ∑ i : Fin N, p.1 i * p.2 i j := by
        funext p; dsimp only [eval]; rw [Finset.sum_apply]; rfl
      rw [hfun]
      exact continuous_sum_finset _ _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).mul
          ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
    have hEq : convexHull ℝ K = eval '' dom := by
      apply Set.Subset.antisymm
      · intro x hx
        rw [convexHull_eq_union] at hx
        simp only [Set.mem_iUnion] at hx
        rcases hx with ⟨t, ht_sub, ht_ind, ht_mem⟩
        have hcard : t.card ≤ N := by
          have h1 := ht_ind.card_le_finrank_succ
          rw [Fintype.card_coe] at h1
          have hfin : Module.finrank ℝ (Fin (k + 1) → ℝ) = k + 1 := Module.finrank_fin_fun ℝ
          have hle := le_trans h1 (Nat.add_le_add_right (le_trans (Submodule.finrank_le _) hfin.le) 1)
          dsimp only [N]; omega
        rw [Finset.convexHull_eq] at ht_mem
        rcases ht_mem with ⟨w, hw0, hw1, rfl⟩
        let e : t ≃ Fin t.card := Fintype.equivFinOfCardEq (Fintype.card_coe t)
        let emb : Fin t.card ↪ Fin N := Fin.castLEEmb hcard
        let idx : t → Fin N := fun a => emb (e a)
        have hidx_inj : Function.Injective idx := emb.injective.comp e.injective
        let w' : Fin N → ℝ := fun i =>
          if h : ∃ a : t, idx a = i then w (Classical.choose h).1 else 0
        let v' : Fin N → (Fin (k + 1) → ℝ) := fun i =>
          if h : ∃ a : t, idx a = i then (Classical.choose h).1 else x₀
        have hw'_at : ∀ a : t, w' (idx a) = w a.1 := fun a => by
          have hex : ∃ b : t, idx b = idx a := ⟨a, rfl⟩
          dsimp only [w']; rw [dif_pos hex]
          have := hidx_inj (Classical.choose_spec hex); rw [this]
        have hv'_at : ∀ a : t, v' (idx a) = a.1 := fun a => by
          have hex : ∃ b : t, idx b = idx a := ⟨a, rfl⟩
          dsimp only [v']; rw [dif_pos hex]
          have := hidx_inj (Classical.choose_spec hex); rw [this]
        have hsum_w : ∑ i : Fin N, w' i = 1 := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))]
          · rw [Finset.sum_image (fun a₁ _ a₂ _ h => hidx_inj h)]
            simp_rw [hw'_at]; rw [Finset.sum_coe_sort]; exact hw1
          · intro i _ hi
            have hnot : ¬ ∃ a : t, idx a = i := fun ⟨a, ha⟩ => hi (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
            dsimp only [w']; rw [dif_neg hnot]
        have hsum_v : eval (w', v') = t.centerMass w id := by
          rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
          dsimp only [eval]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))]
          · rw [Finset.sum_image (fun a₁ _ a₂ _ h => hidx_inj h)]
            simp_rw [hw'_at, hv'_at]
            exact Finset.sum_coe_sort t (fun i => w i • i)
          · intro i _ hi
            have hnot : ¬ ∃ a : t, idx a = i := fun ⟨a, ha⟩ => hi (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
            dsimp only [w']; rw [dif_neg hnot, zero_smul]
        refine ⟨(w', v'), ⟨⟨fun i => by
            dsimp only [w']; split_ifs with hex
            · exact hw0 _ (Classical.choose hex).2
            · exact le_rfl,
          hsum_w⟩, fun i _ => by
            dsimp only [v']; split_ifs with hex
            · exact ht_sub (Classical.choose hex).2
            · exact hx₀⟩, hsum_v⟩
      · rintro _ ⟨⟨w, v⟩, ⟨⟨hw0, hw1⟩, hv⟩, rfl⟩
        exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw0 i) hw1 (fun i _ => subset_convexHull ℝ K (hv i (Set.mem_univ i)))
    rw [hEq]
    exact hdom_cmp.image heval_cont

end InfoTheory.PaperProofs.FourSourceEntropyBinning
