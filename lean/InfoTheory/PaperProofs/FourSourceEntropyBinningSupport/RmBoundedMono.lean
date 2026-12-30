import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart3a

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

private lemma condEntropy_map_snd_inj {Ω α β₁ β₂ : Type}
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

private lemma condEntropy_map_fst_inj {Ω α₁ α₂ β : Type}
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

private lemma condEntropy_map_both_inj {Ω α₁ α₂ β₁ β₂ : Type}
    [Fintype Ω] [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (D : ProbDist Ω) (f : Ω → α₁) (g : Ω → β₁)
    (ι₁ : α₁ → α₂) (hι₁ : Function.Injective ι₁)
    (ι₂ : β₁ → β₂) (hι₂ : Function.Injective ι₂) :
    condEntropy (D.map (fun t => (ι₁ (f t), ι₂ (g t)))) = condEntropy (D.map (fun t => (f t, g t))) := by
  rw [condEntropy_map_fst_inj D f (fun t => ι₂ (g t)) ι₁ hι₁,
    condEntropy_map_snd_inj D f g ι₂ hι₂]

private lemma condEntropy_map_const_right {Ω α β : Type}
    [Fintype Ω] [Fintype α] [Fintype β] (D : ProbDist Ω) (f : Ω → α) (b₀ : β) :
    condEntropy (D.map (fun t => (f t, b₀))) = shannonEntropy (D.map f) := by
  let ι : Unit → β := fun _ => b₀
  have hι : Function.Injective ι := fun _ _ _ => Subsingleton.elim _ _
  have h1 : condEntropy (D.map (fun t => (f t, ι ()))) = condEntropy (D.map (fun t => (f t, ()))) :=
    condEntropy_map_snd_inj D f (fun _ => ()) ι hι
  rw [show (fun t => (f t, b₀)) = (fun t => (f t, ι ())) from rfl, h1, condEntropy_unit]
  congr 1; rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl

private lemma condEntropy_map_const_left {Ω α β : Type}
    [Fintype Ω] [Fintype α] [Fintype β] (D : ProbDist Ω) (a₀ : α) (g : Ω → β) :
    condEntropy (D.map (fun t => (a₀, g t))) = 0 := by
  apply le_antisymm _ (condEntropy_nonneg _)
  let ι : Unit → α := fun _ => a₀
  have hι : Function.Injective ι := fun _ _ _ => Subsingleton.elim _ _
  have h1 : condEntropy (D.map (fun t => (ι (), g t))) = condEntropy (D.map (fun t => ((), g t))) :=
    condEntropy_map_fst_inj D (fun _ => ()) g ι hι
  rw [show (fun t => (a₀, g t)) = (fun t => (ι (), g t)) from rfl, h1]
  calc condEntropy (D.map (fun t => ((), g t)))
      ≤ shannonEntropy (D.map (fun t => ((), g t))).fst := condEntropy_le_shannonEntropy _
    _ ≤ log2 (Fintype.card Unit : ℝ) := shannonEntropy_le_log2_card _
    _ = 0 := by simp [log2]

/-- Any `RmBounded P m B` embeds into `RmBounded P M B` for `m ≤ M` (provided `1 ≤ B`),
    by padding `M - m` constant stages (`b₀ : Fin B`) at the front with cost `0`. -/
lemma RmBounded_mono_stages {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) {m M B : ℕ} (hm : m ≤ M) (hB : 1 ≤ B) :
    RmBounded P m B ⊆ RmBounded P M B := by
  classical
  rintro v ⟨C, c, hcard, hfeas, rfl⟩
  let b₀ : Fin B := ⟨0, by omega⟩
  have hemb_ex : ∀ s : Fin m, ∃ f : C.U s → Fin B, Function.Injective f := fun s => by
    have hle : Fintype.card (C.U s) ≤ Fintype.card (Fin B) := by rw [Fintype.card_fin]; exact hcard s
    exact Function.Embedding.nonempty_of_card_le hle |>.elim fun e => ⟨e, e.injective⟩
  choose emb hemb_inj using hemb_ex
  let d := M - m
  have hd : d = M - m := rfl
  let liftU : (∀ s : Fin m, C.U s) → (Fin M → Fin B) := fun u s =>
    if h : s.1 < d then b₀ else emb ⟨s.1 - d, by omega⟩ (u ⟨s.1 - d, by omega⟩)
  have hlift_inj : Function.Injective liftU := fun u₁ u₂ h => funext fun s => by
    have hs := congrFun h ⟨d + s.1, by omega⟩
    dsimp only [liftU] at hs
    rw [dif_neg (by omega), dif_neg (by omega)] at hs
    have h1 := hemb_inj _ hs
    have hidx : (⟨d + s.1 - d, by omega⟩ : Fin m) = s := by ext; dsimp; omega
    rw [hidx] at h1; exact h1
  let joint' : ProbDist ((Fin M → Fin B) × X × (∀ j : Fin k, Y j)) :=
    C.joint.map (fun t => (liftU t.1, t.2))
  let C' : NestedChain P M :=
    { U := fun _ => Fin B, instFin := fun _ => inferInstance, joint := joint'
      margXY := by dsimp only [joint']; rw [InfoTheory.Bridge.map_comp_eq]; exact C.margXY
      markovY := by
        unfold IsMarkovChain
        rw [InfoTheory.Bridge.map_comp_eq, condMutualInfo_eq_condEntropy_sub',
          InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        dsimp only [joint']
        rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        change condEntropy (C.joint.map (fun t => (liftU t.1, t.2.1))) -
          condEntropy (C.joint.map (fun t => (liftU t.1, (t.2.2, t.2.1)))) = 0
        rw [condEntropy_map_fst_inj C.joint (fun t => t.1) (fun t => t.2.1) liftU hlift_inj,
          condEntropy_map_fst_inj C.joint (fun t => t.1) (fun t => (t.2.2, t.2.1)) liftU hlift_inj]
        have hMY := C.markovY; unfold IsMarkovChain at hMY
        rw [InfoTheory.Bridge.map_comp_eq, condMutualInfo_eq_condEntropy_sub',
          InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hMY
        exact hMY
      markovStep := fun s => by
        unfold IsMarkovChain
        rw [InfoTheory.Bridge.map_comp_eq, condMutualInfo_eq_condEntropy_sub',
          InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        dsimp only [joint']
        rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        by_cases hs : s.1 < d
        · have hpre : ∀ u : ∀ i : Fin m, C.U i,
              (fun i : {i : Fin M // i.1 < s.1} => liftU u i.1) = fun _ => b₀ := fun u =>
            funext fun ⟨i, hi⟩ => by dsimp only [liftU]; exact dif_pos (by omega)
          have h1 : condEntropy (C.joint.map (fun t => (fun i : {i : Fin M // i.1 < s.1} => liftU t.1 i.1, liftU t.1 s))) = 0 := by
            have heq : (fun t : (∀ i : Fin m, C.U i) × X × (∀ j : Fin k, Y j) =>
                (fun i : {i : Fin M // i.1 < s.1} => liftU t.1 i.1, liftU t.1 s)) =
                fun t => (fun _ => b₀, liftU t.1 s) := funext fun t => Prod.ext (hpre t.1) rfl
            rw [heq]; exact condEntropy_map_const_left _ _ _
          have h2 : condEntropy (C.joint.map (fun t => (fun i : {i : Fin M // i.1 < s.1} => liftU t.1 i.1,
              (((fun i : {i : Fin M // s.1 < i.1} => liftU t.1 i.1), t.2.1), liftU t.1 s)))) = 0 := by
            have heq : (fun t : (∀ i : Fin m, C.U i) × X × (∀ j : Fin k, Y j) =>
                (fun i : {i : Fin M // i.1 < s.1} => liftU t.1 i.1,
                  (((fun i : {i : Fin M // s.1 < i.1} => liftU t.1 i.1), t.2.1), liftU t.1 s))) =
                fun t => (fun _ => b₀, (((fun i : {i : Fin M // s.1 < i.1} => liftU t.1 i.1), t.2.1), liftU t.1 s)) :=
              funext fun t => Prod.ext (hpre t.1) rfl
            rw [heq]; exact condEntropy_map_const_left _ _ _
          change condEntropy (C.joint.map (fun t => (fun i : {i : Fin M // i.1 < s.1} => liftU t.1 i.1, liftU t.1 s))) -
            condEntropy (C.joint.map (fun t => (fun i : {i : Fin M // i.1 < s.1} => liftU t.1 i.1,
              (((fun i : {i : Fin M // s.1 < i.1} => liftU t.1 i.1), t.2.1), liftU t.1 s)))) = 0
          rw [h1, h2, sub_self]
        · let s' : Fin m := ⟨s.1 - d, by omega⟩
          let ιL : (∀ i : {i : Fin m // i.1 < s'.1}, C.U i.1) → (∀ i : {i : Fin M // i.1 < s.1}, Fin B) :=
            fun f ⟨i, hi⟩ => if h : i.1 < d then b₀ else emb ⟨i.1 - d, by omega⟩ (f ⟨⟨i.1 - d, by omega⟩, by dsimp [s']; omega⟩)
          have hιL : Function.Injective ιL := fun f₁ f₂ h => funext fun ⟨i, hi⟩ => by
            have hs' : s'.1 = s.1 - d := rfl
            have hi' := congrFun h ⟨⟨d + i.1, by have := s.2; omega⟩, by dsimp; omega⟩
            dsimp only [ιL] at hi'
            rw [dif_neg (by omega), dif_neg (by omega)] at hi'
            have h1 := hemb_inj _ hi'
            have hidx : (⟨⟨d + i.1 - d, by omega⟩, by dsimp; omega⟩ : {j : Fin m // j.1 < s'.1}) = ⟨i, hi⟩ := by
              ext; dsimp; omega
            exact (show ∀ a b : {j : Fin m // j.1 < s'.1}, a = b → f₁ a = f₂ a → f₁ b = f₂ b by rintro _ _ rfl hf; exact hf) _ _ hidx h1
          let ιR : (((∀ i : {i : Fin m // s'.1 < i.1}, C.U i.1) × X) × C.U s') →
              (((∀ i : {i : Fin M // s.1 < i.1}, Fin B) × X) × Fin B) :=
            fun q => (((fun ⟨i, hi⟩ => emb ⟨i.1 - d, by omega⟩ (q.1.1 ⟨⟨i.1 - d, by omega⟩, by dsimp [s']; omega⟩)), q.1.2), emb s' q.2)
          have hιR : Function.Injective ιR := fun q₁ q₂ h => by
            have hs' : s'.1 = s.1 - d := rfl
            refine Prod.ext (Prod.ext (funext fun ⟨i, hi⟩ => ?_) (Prod.mk.inj (Prod.mk.inj h).1).2) (hemb_inj s' (Prod.mk.inj h).2)
            have hi' := congrFun (Prod.mk.inj (Prod.mk.inj h).1).1 ⟨⟨d + i.1, by have := i.2; omega⟩, by dsimp; omega⟩
            have h1 := hemb_inj _ hi'
            have hidx : (⟨⟨d + i.1 - d, by omega⟩, by dsimp; omega⟩ : {j : Fin m // s'.1 < j.1}) = ⟨i, hi⟩ := by
              ext; dsimp; omega
            exact (show ∀ a b : {j : Fin m // s'.1 < j.1}, a = b → q₁.1.1 a = q₂.1.1 a → q₁.1.1 b = q₂.1.1 b by rintro _ _ rfl hf; exact hf) _ _ hidx h1
          have hcommL : ∀ t : (∀ i : Fin m, C.U i) × X × (∀ j : Fin k, Y j),
              (fun i : {i : Fin M // i.1 < s.1} => liftU t.1 i.1) = ιL (fun i => t.1 i.1) := fun t =>
            funext fun ⟨i, hi⟩ => rfl
          have hcommS : ∀ t : (∀ i : Fin m, C.U i) × X × (∀ j : Fin k, Y j),
              liftU t.1 s = emb s' (t.1 s') := fun t => by dsimp only [liftU, s']; rw [dif_neg hs]
          have hcommR : ∀ t : (∀ i : Fin m, C.U i) × X × (∀ j : Fin k, Y j),
              (((fun i : {i : Fin M // s.1 < i.1} => liftU t.1 i.1), t.2.1), liftU t.1 s) =
              ιR (((fun i => t.1 i.1), t.2.1), t.1 s') := fun t => by
            refine Prod.ext (Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl) (hcommS t)
            dsimp only [liftU, ιR]; rw [dif_neg (by omega)]
          change condEntropy (C.joint.map (fun t => (fun i : {i : Fin M // i.1 < s.1} => liftU t.1 i.1, liftU t.1 s))) -
            condEntropy (C.joint.map (fun t => (fun i : {i : Fin M // i.1 < s.1} => liftU t.1 i.1,
              (((fun i : {i : Fin M // s.1 < i.1} => liftU t.1 i.1), t.2.1), liftU t.1 s)))) = 0
          have heq1 : (fun t : (∀ i : Fin m, C.U i) × X × (∀ j : Fin k, Y j) =>
              (fun i : {i : Fin M // i.1 < s.1} => liftU t.1 i.1, liftU t.1 s)) =
              fun t => (ιL (fun i => t.1 i.1), emb s' (t.1 s')) := funext fun t => Prod.ext (hcommL t) (hcommS t)
          have heq2 : (fun t : (∀ i : Fin m, C.U i) × X × (∀ j : Fin k, Y j) =>
              (fun i : {i : Fin M // i.1 < s.1} => liftU t.1 i.1,
                (((fun i : {i : Fin M // s.1 < i.1} => liftU t.1 i.1), t.2.1), liftU t.1 s))) =
              fun t => (ιL (fun i => t.1 i.1), ιR (((fun i => t.1 i.1), t.2.1), t.1 s')) :=
            funext fun t => Prod.ext (hcommL t) (hcommR t)
          rw [heq1, heq2,
            condEntropy_map_both_inj C.joint (fun t => fun i : {i : Fin m // i.1 < s'.1} => t.1 i.1) (fun t => t.1 s') ιL hιL (emb s') (hemb_inj s'),
            condEntropy_map_both_inj C.joint (fun t => fun i : {i : Fin m // i.1 < s'.1} => t.1 i.1)
              (fun t => (((fun i : {i : Fin m // s'.1 < i.1} => t.1 i.1), t.2.1), t.1 s')) ιL hιL ιR hιR]
          have hMS := C.markovStep s'; unfold IsMarkovChain at hMS
          rw [InfoTheory.Bridge.map_comp_eq, condMutualInfo_eq_condEntropy_sub',
            InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hMS
          exact hMS }
  -- Stage value helper: map C'.stageVal s into Unit ⊕ Fin B ⊕ X cleanly!
  let toFlat : ∀ s : Fin (M + 2), C'.stageType s → Unit ⊕ Fin B ⊕ X := fun s =>
    if h0 : s.1 = 0 then fun _ => Sum.inl ()
    else if hm' : s.1 ≤ M then fun u =>
      Sum.inr (Sum.inl (Equiv.cast (show C'.stageType s = Fin B by unfold NestedChain.stageType C'; rw [dif_neg h0, dif_pos hm']) u))
    else fun x =>
      Sum.inr (Sum.inr (Equiv.cast (show C'.stageType s = X by unfold NestedChain.stageType C'; rw [dif_neg h0, dif_neg hm']) x))
  have htoFlat_inj : ∀ s, Function.Injective (toFlat s) := fun s => by
    unfold toFlat; split_ifs with h0 hm'
    · intro a b _
      haveI : Subsingleton (C'.stageType s) := Equiv.subsingleton (Equiv.cast (by unfold NestedChain.stageType C'; rw [dif_pos h0]))
      exact Subsingleton.elim a b
    · intro a b h; exact (Equiv.injective _) (Sum.inl.inj (Sum.inr.inj h))
    · intro a b h; exact (Equiv.injective _) (Sum.inr.inj (Sum.inr.inj h))
  let fromC : ∀ s : Fin (m + 2), C.stageType s → Unit ⊕ Fin B ⊕ X := fun s =>
    if h0 : s.1 = 0 then fun _ => Sum.inl ()
    else if hm' : s.1 ≤ m then fun u =>
      Sum.inr (Sum.inl (emb ⟨s.1 - 1, by omega⟩
        (Equiv.cast (show C.stageType s = C.U ⟨s.1 - 1, by omega⟩ by unfold NestedChain.stageType; rw [dif_neg h0, dif_pos hm']) u)))
    else fun x =>
      Sum.inr (Sum.inr (Equiv.cast (show C.stageType s = X by unfold NestedChain.stageType; rw [dif_neg h0, dif_neg hm']) x))
  have hfromC_inj : ∀ s, Function.Injective (fromC s) := fun s => by
    unfold fromC; split_ifs with h0 hm'
    · intro a b _
      haveI : Subsingleton (C.stageType s) := Equiv.subsingleton (Equiv.cast (by unfold NestedChain.stageType; rw [dif_pos h0]))
      exact Subsingleton.elim a b
    · intro a b h; exact (Equiv.injective _) (hemb_inj _ (Sum.inl.inj (Sum.inr.inj h)))
    · intro a b h; exact (Equiv.injective _) (Sum.inr.inj (Sum.inr.inj h))
  have hflat_le : ∀ (s : Fin (M + 2)), s.1 ≤ d → ∃ z₀ : Unit ⊕ Fin B ⊕ X,
      ∀ t : (∀ i : Fin m, C.U i) × X × (∀ j : Fin k, Y j), toFlat s (C'.stageVal s (liftU t.1, t.2)) = z₀ := fun s hs => by
    by_cases h0 : s.1 = 0
    · refine ⟨Sum.inl (), fun t => ?_⟩
      dsimp only [toFlat]; rw [dif_pos h0]
    · have hm' : s.1 ≤ M := by omega
      refine ⟨Sum.inr (Sum.inl b₀), fun t => ?_⟩
      dsimp only [toFlat]; rw [dif_neg h0, dif_pos hm']
      congr 2
      apply eq_of_heq; dsimp only [Equiv.cast_apply]; refine (cast_heq _ _).trans ?_
      unfold NestedChain.stageVal; rw [dif_neg h0]; dsimp only [eq_mpr_eq_cast, id_eq]
      refine (cast_heq _ _).trans ?_; split_ifs
      refine (cast_heq _ _).trans ?_; dsimp only [liftU]; rw [dif_pos (by omega)]
  have hflat_gt : ∀ (s : Fin (M + 2)) (hs : ¬ s.1 ≤ d) (t : (∀ i : Fin m, C.U i) × X × (∀ j : Fin k, Y j)),
      toFlat s (C'.stageVal s (liftU t.1, t.2)) = fromC ⟨s.1 - d, by omega⟩ (C.stageVal ⟨s.1 - d, by omega⟩ t) := fun s hs t => by
    have h0 : s.1 ≠ 0 := by omega
    have h0' : (⟨s.1 - d, by omega⟩ : Fin (m + 2)).1 ≠ 0 := by dsimp; omega
    by_cases hm' : s.1 ≤ M
    · have hm'' : (⟨s.1 - d, by omega⟩ : Fin (m + 2)).1 ≤ m := by dsimp; omega
      dsimp only [toFlat, fromC]; rw [dif_neg h0, dif_pos hm', dif_neg h0', dif_pos hm'']
      congr 2
      have hlhs : Equiv.cast (show C'.stageType s = Fin B by unfold NestedChain.stageType C'; rw [dif_neg h0, dif_pos hm'])
          (C'.stageVal s (liftU t.1, t.2)) = emb ⟨s.1 - 1 - d, by omega⟩ (t.1 ⟨s.1 - 1 - d, by omega⟩) := by
        apply eq_of_heq; dsimp only [Equiv.cast_apply]; refine (cast_heq _ _).trans ?_
        unfold NestedChain.stageVal; rw [dif_neg h0]; dsimp only [eq_mpr_eq_cast, id_eq]
        refine (cast_heq _ _).trans ?_; split_ifs
        refine (cast_heq _ _).trans ?_; dsimp only [liftU]; rw [dif_neg (by omega)]
      have hrhs : Equiv.cast (show C.stageType ⟨s.1 - d, by omega⟩ = C.U ⟨s.1 - d - 1, by omega⟩ by
            unfold NestedChain.stageType; rw [dif_neg h0', dif_pos hm''])
          (C.stageVal ⟨s.1 - d, by omega⟩ t) = t.1 ⟨s.1 - d - 1, by omega⟩ := by
        have hm''_val : s.1 - d ≤ m := hm''
        apply eq_of_heq; dsimp only [Equiv.cast_apply]; refine (cast_heq _ _).trans ?_
        unfold NestedChain.stageVal; rw [dif_neg h0']; dsimp only [eq_mpr_eq_cast, id_eq]
        refine (cast_heq _ _).trans ?_; split_ifs
        exact cast_heq _ _
      rw [hlhs, hrhs]
      have hidx : (⟨s.1 - 1 - d, by omega⟩ : Fin m) = ⟨s.1 - d - 1, by omega⟩ := by ext; dsimp; omega
      rw [hidx]
    · have hm'' : ¬ (⟨s.1 - d, by omega⟩ : Fin (m + 2)).1 ≤ m := by dsimp; omega
      dsimp only [toFlat, fromC]; rw [dif_neg h0, dif_neg hm', dif_neg h0', dif_neg hm'']
      congr 2
      have hlhs : Equiv.cast (show C'.stageType s = X by unfold NestedChain.stageType C'; rw [dif_neg h0, dif_neg hm'])
          (C'.stageVal s (liftU t.1, t.2)) = t.2.1 := by
        apply eq_of_heq; dsimp only [Equiv.cast_apply]; refine (cast_heq _ _).trans ?_
        unfold NestedChain.stageVal; rw [dif_neg h0]; dsimp only [eq_mpr_eq_cast, id_eq]
        refine (cast_heq _ _).trans ?_; split_ifs
        exact cast_heq _ _
      have hrhs : Equiv.cast (show C.stageType ⟨s.1 - d, by omega⟩ = X by unfold NestedChain.stageType; rw [dif_neg h0', dif_neg hm''])
          (C.stageVal ⟨s.1 - d, by omega⟩ t) = t.2.1 := by
        have hm''_val : ¬ (s.1 - d ≤ m) := hm''
        apply eq_of_heq; dsimp only [Equiv.cast_apply]; refine (cast_heq _ _).trans ?_
        unfold NestedChain.stageVal; rw [dif_neg h0']; dsimp only [eq_mpr_eq_cast, id_eq]
        refine (cast_heq _ _).trans ?_; split_ifs
        exact cast_heq _ _
      rw [hlhs, hrhs]
  have hst_eq : ∀ (s : Fin (M + 2)) {α : Type} [Fintype α] (g : X × (∀ j : Fin k, Y j) → α),
      condEntropy (C'.joint.map (fun t => (g t.2, C'.stageVal s t))) =
      condEntropy (C.joint.map (fun t => (g t.2, C.stageVal (if h : s.1 ≤ d then 0 else ⟨s.1 - d, by omega⟩) t))) := fun s {α} _ g => by
    have h1 := (condEntropy_map_snd_inj C'.joint (fun t => g t.2) (C'.stageVal s) (toFlat s) (htoFlat_inj s)).symm
    rw [h1]; dsimp only [C', joint']; rw [InfoTheory.Bridge.map_comp_eq]
    by_cases hs : s.1 ≤ d
    · rw [dif_pos hs]
      obtain ⟨z₀, hz₀⟩ := hflat_le s hs
      have hfun : (fun t : (Fin M → Fin B) × X × (∀ j : Fin k, Y j) => (g t.2, toFlat s (C'.stageVal s t))) ∘
          (fun t : (∀ i : Fin m, C.U i) × X × (∀ j : Fin k, Y j) => (liftU t.1, t.2)) = fun t => (g t.2, z₀) :=
        funext fun t => Prod.ext rfl (hz₀ t)
      rw [hfun, condEntropy_map_const_right]
      have h0 := (condEntropy_map_snd_inj C.joint (fun t => g t.2) (C.stageVal 0) (fromC 0) (hfromC_inj 0)).symm
      rw [h0]
      have hfun0 : (fun t : (∀ i : Fin m, C.U i) × X × (∀ j : Fin k, Y j) => (g t.2, fromC 0 (C.stageVal 0 t))) =
          fun t => (g t.2, Sum.inl ()) := funext fun t => Prod.ext rfl (by dsimp only [fromC]; rw [dif_pos (Fin.val_zero _)])
      rw [hfun0, condEntropy_map_const_right]
    · rw [dif_neg hs]
      have hfun : (fun t : (Fin M → Fin B) × X × (∀ j : Fin k, Y j) => (g t.2, toFlat s (C'.stageVal s t))) ∘
          (fun t : (∀ i : Fin m, C.U i) × X × (∀ j : Fin k, Y j) => (liftU t.1, t.2)) =
          fun t => (g t.2, fromC ⟨s.1 - d, by omega⟩ (C.stageVal ⟨s.1 - d, by omega⟩ t)) :=
        funext fun t => Prod.ext rfl (hflat_gt s hs t)
      rw [hfun]
      exact condEntropy_map_snd_inj C.joint (fun t => g t.2) (C.stageVal ⟨s.1 - d, by omega⟩)
        (fromC ⟨s.1 - d, by omega⟩) (hfromC_inj _)
  let c' : Fin (M + 2) → ℝ := fun s => if h : s.1 ≤ d then 0 else c ⟨s.1 - d, by omega⟩
  have hfeas' : C'.FeasibleCosts c' := by
    refine ⟨by simp [c'], fun s => ?_⟩
    by_cases hs : s.1 < d
    · have h1 : s.castSucc.1 ≤ d := by simp; omega
      have h2 : s.succ.1 ≤ d := by simp; omega
      dsimp only [c']; rw [dif_pos h1, dif_pos h2, sub_self]
      exact ⟨le_rfl, InfoTheory.Bridge.condMutualInfo_nonneg _⟩
    · let s0 : Fin (m + 1) := ⟨s.1 - d, by omega⟩
      have hsucc : ¬ s.succ.1 ≤ d := by simp; omega
      have hc_diff : c' s.succ - c' s.castSucc = c s0.succ - c s0.castSucc := by
        dsimp only [c']; rw [dif_neg hsucc]
        have hidx1 : (⟨s.succ.1 - d, by omega⟩ : Fin (m + 2)) = s0.succ := by ext; simp [s0]; omega
        rw [hidx1]
        by_cases heq : s.1 = d
        · rw [dif_pos (by simp; omega)]
          have h0 : s0.castSucc = 0 := by ext; simp [s0, heq]
          rw [h0, hfeas.1]
        · rw [dif_neg (by simp; omega)]
          have hidx0 : (⟨s.castSucc.1 - d, by omega⟩ : Fin (m + 2)) = s0.castSucc := by ext; simp [s0]
          rw [hidx0]
      rw [hc_diff]
      refine ⟨(hfeas.2 s0).1, le_trans (hfeas.2 s0).2 (le_of_eq ?_)⟩
      unfold NestedChain.stageStepInfo
      rw [condMutualInfo_eq_condEntropy_sub', condMutualInfo_eq_condEntropy_sub']
      have hL1 : (C.joint.map (fun t => (t.2.1, C.stageVal s0.succ t, C.stageVal s0.castSucc t))).map (fun t => (t.1, t.2.2)) =
          C.joint.map (fun t => (t.2.1, C.stageVal s0.castSucc t)) := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hL2 : (C.joint.map (fun t => (t.2.1, C.stageVal s0.succ t, C.stageVal s0.castSucc t))).map (fun t => (t.1, (t.2.1, t.2.2))) =
          C.joint.map (fun t => (t.2.1, (C.stageVal s0.succ t, C.stageVal s0.castSucc t))) := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hR1 : (C'.joint.map (fun t => (t.2.1, C'.stageVal s.succ t, C'.stageVal s.castSucc t))).map (fun t => (t.1, t.2.2)) =
          C'.joint.map (fun t => (t.2.1, C'.stageVal s.castSucc t)) := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hR2 : (C'.joint.map (fun t => (t.2.1, C'.stageVal s.succ t, C'.stageVal s.castSucc t))).map (fun t => (t.1, (t.2.1, t.2.2))) =
          C'.joint.map (fun t => (t.2.1, (C'.stageVal s.succ t, C'.stageVal s.castSucc t))) := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hL1, hL2, hR1, hR2]
      have hA : condEntropy (C'.joint.map (fun t => (t.2.1, C'.stageVal s.castSucc t))) =
          condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal s0.castSucc t))) := by
        rw [hst_eq s.castSucc Prod.fst]
        by_cases heq : s.1 = d
        · rw [dif_pos (by simp; omega)]
          have h0 : s0.castSucc = 0 := by ext; simp [s0, heq]
          rw [h0]
        · rw [dif_neg (by simp; omega)]
          have hidx0 : (⟨s.castSucc.1 - d, by omega⟩ : Fin (m + 2)) = s0.castSucc := by ext; simp [s0]
          rw [hidx0]
      have hB : condEntropy (C'.joint.map (fun t => (t.2.1, (C'.stageVal s.succ t, C'.stageVal s.castSucc t)))) =
          condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal s0.succ t, C.stageVal s0.castSucc t)))) := by
        let ι' : C'.stageType s.succ × C'.stageType s.castSucc → (Unit ⊕ Fin B ⊕ X) × (Unit ⊕ Fin B ⊕ X) :=
          fun p => (toFlat s.succ p.1, toFlat s.castSucc p.2)
        have hι' : Function.Injective ι' := fun _ _ h =>
          Prod.ext (htoFlat_inj _ (Prod.mk.inj h).1) (htoFlat_inj _ (Prod.mk.inj h).2)
        rw [(condEntropy_map_snd_inj C'.joint (fun t => t.2.1) _ ι' hι').symm]
        dsimp only [C', joint']; rw [InfoTheory.Bridge.map_comp_eq]
        have hidx1 : (⟨s.succ.1 - d, by omega⟩ : Fin (m + 2)) = s0.succ := by ext; simp [s0]; omega
        by_cases heq : s.1 = d
        · have h0 : s0.castSucc = 0 := by ext; simp [s0, heq]
          obtain ⟨z₀, hz₀⟩ := hflat_le s.castSucc (by simp; omega)
          let ι0 : C.stageType s0.succ × C.stageType s0.castSucc → (Unit ⊕ Fin B ⊕ X) × (Unit ⊕ Fin B ⊕ X) :=
            fun p => (fromC s0.succ p.1, z₀)
          -- Actually pair with constant z₀ has same entropy as pairing with Sum.inl ()!
          let sw : (Unit ⊕ Fin B ⊕ X) → (Unit ⊕ Fin B ⊕ X) × (Unit ⊕ Fin B ⊕ X) := fun a => (a, z₀)
          have hsw : Function.Injective sw := fun _ _ h => (Prod.mk.inj h).1
          let sw0 : (Unit ⊕ Fin B ⊕ X) → (Unit ⊕ Fin B ⊕ X) × (Unit ⊕ Fin B ⊕ X) := fun a => (a, Sum.inl ())
          have hsw0 : Function.Injective sw0 := fun _ _ h => (Prod.mk.inj h).1
          have hfun1 : (fun t : (Fin M → Fin B) × X × (∀ j : Fin k, Y j) => (t.2.1, ι' (C'.stageVal s.succ t, C'.stageVal s.castSucc t))) ∘
              (fun t => (liftU t.1, t.2)) = fun t => (t.2.1, sw (fromC s0.succ (C.stageVal s0.succ t))) :=
            funext fun t => by
              have h1 := hflat_gt s.succ hsucc t
              rw [hidx1] at h1
              exact Prod.ext rfl (Prod.ext h1 (hz₀ t))
          rw [hfun1, condEntropy_map_snd_inj C.joint (fun t => t.2.1) _ sw hsw,
            condEntropy_map_snd_inj C.joint (fun t => t.2.1) _ (fromC s0.succ) (hfromC_inj _)]
          let ιc : C.stageType s0.succ × C.stageType s0.castSucc → (Unit ⊕ Fin B ⊕ X) × (Unit ⊕ Fin B ⊕ X) :=
            fun p => (fromC s0.succ p.1, fromC s0.castSucc p.2)
          have hιc : Function.Injective ιc := fun _ _ h =>
            Prod.ext (hfromC_inj _ (Prod.mk.inj h).1) (hfromC_inj _ (Prod.mk.inj h).2)
          rw [(condEntropy_map_snd_inj C.joint (fun t => t.2.1) _ ιc hιc).symm]
          have hfun2 : (fun t : (∀ i : Fin m, C.U i) × X × (∀ j : Fin k, Y j) =>
              (t.2.1, ιc (C.stageVal s0.succ t, C.stageVal s0.castSucc t))) =
              fun t => (t.2.1, sw0 (fromC s0.succ (C.stageVal s0.succ t))) :=
            funext fun t => by
              have hfc : fromC s0.castSucc (C.stageVal s0.castSucc t) = Sum.inl () := by
                dsimp only [fromC]; rw [dif_pos (show s0.castSucc.1 = 0 by simp [s0, Fin.val_castSucc]; omega)]
              exact Prod.ext rfl (Prod.ext rfl hfc)
          rw [hfun2, condEntropy_map_snd_inj C.joint (fun t => t.2.1) _ sw0 hsw0,
            condEntropy_map_snd_inj C.joint (fun t => t.2.1) _ (fromC s0.succ) (hfromC_inj _)]
        · have hidx0 : (⟨s.castSucc.1 - d, by omega⟩ : Fin (m + 2)) = s0.castSucc := by ext; simp [s0]
          let ιc : C.stageType s0.succ × C.stageType s0.castSucc → (Unit ⊕ Fin B ⊕ X) × (Unit ⊕ Fin B ⊕ X) :=
            fun p => (fromC s0.succ p.1, fromC s0.castSucc p.2)
          have hιc : Function.Injective ιc := fun _ _ h =>
            Prod.ext (hfromC_inj _ (Prod.mk.inj h).1) (hfromC_inj _ (Prod.mk.inj h).2)
          have hfun : (fun t : (Fin M → Fin B) × X × (∀ j : Fin k, Y j) => (t.2.1, ι' (C'.stageVal s.succ t, C'.stageVal s.castSucc t))) ∘
              (fun t => (liftU t.1, t.2)) = fun t => (t.2.1, ιc (C.stageVal s0.succ t, C.stageVal s0.castSucc t)) :=
            funext fun t => by
              have h1 := hflat_gt s.succ hsucc t; rw [hidx1] at h1
              have h2 := hflat_gt s.castSucc (by simp; omega) t; rw [hidx0] at h2
              exact Prod.ext rfl (Prod.ext h1 h2)
          rw [hfun]
          exact condEntropy_map_snd_inj C.joint (fun t => t.2.1) _ ιc hιc
      rw [hA, hB]
  refine ⟨C', c', fun _ => by simp [C'], hfeas', ?_⟩
  funext i; refine Fin.cases ?_ (fun j => ?_) i
  · change c (Fin.last (m + 1)) = c' (Fin.last (M + 1))
    dsimp only [c', Fin.last]; rw [dif_neg (by omega)]; congr 1; ext; dsimp; omega
  · symm
    change (Finset.univ.inf' Finset.univ_nonempty fun s : Fin (M + 2) =>
        condEntropy (C'.joint.map (fun t => (t.2.2 j, C'.stageVal s t))) + c' s) =
      (Finset.univ.inf' Finset.univ_nonempty fun s : Fin (m + 2) =>
        condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))) + c s)
    apply le_antisymm
    · rw [Finset.le_inf'_iff]; intro s0 _
      let s : Fin (M + 2) := ⟨d + s0.1, by omega⟩
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ s)) (le_of_eq ?_)
      rw [hst_eq s (fun p => p.2 j)]
      by_cases h0 : s0.1 = 0
      · have hs0 : s0 = 0 := by ext; exact h0
        subst hs0
        rw [dif_pos (show s.1 ≤ d by dsimp [s]; omega)]
        simp [s, c', hfeas.1]
      · have hnd : ¬(s.1 ≤ d) := by dsimp [s]; omega
        rw [dif_neg hnd]; dsimp only [c']; rw [dif_neg hnd]
        have hidx : (⟨s.1 - d, by omega⟩ : Fin (m + 2)) = s0 := by ext; dsimp [s]; omega
        rw [hidx]
    · rw [Finset.le_inf'_iff]; intro s _
      let s0 : Fin (m + 2) := if h : s.1 ≤ d then 0 else ⟨s.1 - d, by omega⟩
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ s0)) (le_of_eq ?_)
      rw [hst_eq s (fun p => p.2 j)]
      by_cases hs : s.1 ≤ d
      · simp [s0, hs, c', hfeas.1]
      · simp [s0, hs, c']

end InfoTheory.PaperProofs.FourSourceEntropyBinning
