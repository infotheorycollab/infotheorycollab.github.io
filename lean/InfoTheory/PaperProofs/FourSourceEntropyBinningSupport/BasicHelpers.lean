import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.MultiLetterTools
import InfoTheory.Bridge.ContinuityAndShearer

/-!
# Basic Information-Theoretic Helper Lemmas

Short, self-contained wrappers (commutativity of mutual information / conditional mutual
information, data processing for conditional mutual information, `condEntropy` against `Unit`,
product-distribution maps, and concavity of pushforward entropy) shared across downstream modules.
-/

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

lemma condEntropy_unit {α : Type*} [Fintype α] (P : ProbDist (α × Unit)) :
    condEntropy P = shannonEntropy P.fst := by
  unfold condEntropy
  have h1 : shannonEntropy P = shannonEntropy P.fst := by
    have he : P.fst = P.map Prod.fst := fst_eq_map P
    rw [he]
    exact (InfoTheory.Bridge.shannonEntropy_map_injective P (f := Prod.fst)
      (fun a b h => Prod.ext h (Subsingleton.elim _ _))).symm
  have h2 : shannonEntropy P.snd = 0 := by
    apply le_antisymm _ (InfoTheory.Bridge.shannonEntropy_nonneg _)
    calc shannonEntropy P.snd ≤ log2 (Fintype.card Unit : ℝ) :=
          InfoTheory.Bridge.shannonEntropy_le_log2_card _
      _ = 0 := by simp [log2]
  linarith

lemma condEntropy_self_eq_zero {α : Type*} [Fintype α] (P : ProbDist α) :
    condEntropy (P.map (fun x => (x, x))) = 0 := by
  unfold condEntropy
  have h1 : shannonEntropy (P.map (fun x => (x, x))) = shannonEntropy P :=
    InfoTheory.Bridge.shannonEntropy_map_injective P (f := fun x => (x, x))
      (fun _ _ h => (Prod.mk.inj h).1)
  have h2 : (P.map (fun x => (x, x))).snd = P := by
    classical
    rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
    apply ProbDist.ext_pmf; funext x; dsimp only [ProbDist.map]
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, sub_self]

lemma mutualInfo_comm' {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    mutualInfo P = mutualInfo (P.map Prod.swap) := by
  unfold mutualInfo
  have h1 : (P.map Prod.swap).fst = P.snd := by
    rw [fst_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  have h2 : (P.map Prod.swap).snd = P.fst := by
    rw [fst_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  have h3 : shannonEntropy (P.map Prod.swap) = shannonEntropy P :=
    InfoTheory.Bridge.shannonEntropy_map_injective P (f := Prod.swap) Prod.swap_injective
  rw [h1, h2, h3]; ring

lemma mutualInfo_eq_shannon_sub_cond' {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) :
    mutualInfo P = shannonEntropy P.fst - condEntropy P := by
  unfold mutualInfo condEntropy; ring

lemma condMutualInfo_comm' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β × γ)) :
    condMutualInfo P = condMutualInfo (P.map (fun t => (t.2.1, t.1, t.2.2))) := by
  unfold condMutualInfo
  have h1 : (P.map (fun t => (t.2.1, t.1, t.2.2))).map (fun x => (x.1, x.2.2)) =
      P.map (fun x => (x.2.1, x.2.2)) := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
  have h2 : (P.map (fun t => (t.2.1, t.1, t.2.2))).map (fun x => (x.2.1, x.2.2)) =
      P.map (fun x => (x.1, x.2.2)) := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
  have h3 : (P.map (fun t => (t.2.1, t.1, t.2.2))).map (fun x => x.2.2) =
      P.map (fun x => x.2.2) := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
  have h4 : shannonEntropy (P.map (fun t => (t.2.1, t.1, t.2.2))) = shannonEntropy P :=
    InfoTheory.Bridge.shannonEntropy_map_injective P
      (fun a b h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1
        (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2))
  rw [h1, h2, h3, h4]; ring

lemma condMutualInfo_eq_condEntropy_sub' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β × γ)) :
    condMutualInfo P =
      condEntropy (P.map (fun t => (t.1, t.2.2))) -
      condEntropy (P.map (fun t => (t.1, (t.2.1, t.2.2)))) := by
  unfold condMutualInfo condEntropy
  have hs1 : shannonEntropy (P.map (fun t => (t.1, (t.2.1, t.2.2)))) = shannonEntropy P :=
    InfoTheory.Bridge.shannonEntropy_map_injective P
      (fun a b h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
  have hs2 : (P.map (fun t => (t.1, (t.2.1, t.2.2)))).snd = P.map (fun t => (t.2.1, t.2.2)) := by
    rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  have hs3 : (P.map (fun t => (t.1, t.2.2))).snd = P.map (fun t => t.2.2) := by
    rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  rw [hs1, hs2, hs3]; ring

lemma condMutualInfo_map_snd_le' {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : ProbDist (α × β × γ)) (f : β → δ) :
    condMutualInfo (P.map (fun t => (t.1, f t.2.1, t.2.2))) ≤ condMutualInfo P := by
  rw [condMutualInfo_eq_condEntropy_sub', condMutualInfo_eq_condEntropy_sub',
    InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
  have h1 : P.map ((fun t : α × δ × γ => (t.1, t.2.2)) ∘ fun t => (t.1, f t.2.1, t.2.2)) =
      P.map (fun t => (t.1, t.2.2)) := rfl
  have h2 : condEntropy (P.map (fun t => (t.1, (t.2.1, t.2.2)))) ≤
      condEntropy (P.map ((fun t : α × δ × γ => (t.1, (t.2.1, t.2.2))) ∘ fun t => (t.1, f t.2.1, t.2.2))) := by
    have := InfoTheory.Bridge.condEntropy_le_map_right (P.map (fun t => (t.1, (t.2.1, t.2.2))))
      (fun p : β × γ => (f p.1, p.2))
    rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
  rw [h1]; linarith

lemma condMutualInfo_map_fst_le' {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : ProbDist (α × β × γ)) (f : α → δ) :
    condMutualInfo (P.map (fun t => (f t.1, t.2.1, t.2.2))) ≤ condMutualInfo P := by
  rw [condMutualInfo_comm', condMutualInfo_comm' P, InfoTheory.Bridge.map_comp_eq]
  have h := condMutualInfo_map_snd_le' (P.map (fun t => (t.2.1, t.1, t.2.2))) f
  rw [InfoTheory.Bridge.map_comp_eq] at h; exact h

lemma probDist_map_prod {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (P : ProbDist α₁) (Q : ProbDist α₂) (f : α₁ → β₁) (g : α₂ → β₂) :
    (P.map f).prod (Q.map g) = (P.prod Q).map (fun p => (f p.1, g p.2)) := by
  classical
  apply ProbDist.ext_pmf; funext ⟨b1, b2⟩
  dsimp only [ProbDist.prod, ProbDist.map]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a2 _ => ?_
  by_cases h1 : f a1 = b1 <;> by_cases h2 : g a2 = b2 <;> simp [h1, h2]

lemma prodDist_map {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist α) (f : α → β) (n : ℕ) :
    (prodDist P n).map (fun x i => f (x i)) = prodDist (P.map f) n := by
  classical
  apply ProbDist.ext_pmf; funext y
  dsimp only [ProbDist.map, prodDist]
  rw [Fintype.prod_sum (fun (i : Fin n) (a : α) => if f a = y i then P.pmf a else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : (fun i => f (x i)) = y
  · rw [if_pos h]
    refine Finset.prod_congr rfl fun i _ => by rw [if_pos (congrFun h i)]
  · rw [if_neg h]; symm
    have ⟨i, hi⟩ : ∃ i, f (x i) ≠ y i := by by_contra hall; push_neg at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma prodDist_eval {α : Type*} [Fintype α] (P : ProbDist α) (n : ℕ) (i : Fin n) :
    (prodDist P n).map (fun x => x i) = P := by
  classical
  apply ProbDist.ext_pmf; funext a
  dsimp only [ProbDist.map, prodDist]
  have hrew : ∑ x : Fin n → α, (if x i = a then ∏ j : Fin n, P.pmf (x j) else 0) =
      ∑ x : Fin n → α, ∏ j : Fin n, (if j = i then (if x j = a then P.pmf (x j) else 0) else P.pmf (x j)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x i = a
    · simp only [h, ↓reduceIte]
      refine Finset.prod_congr rfl fun j _ => by
        by_cases hji : j = i
        · subst hji; simp [h]
        · simp [hji]
    · simp only [h, ↓reduceIte]; symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])
  rw [hrew, ← Fintype.prod_sum (fun (j : Fin n) (aj : α) =>
    if j = i then (if aj = a then P.pmf aj else 0) else P.pmf aj)]
  rw [Finset.prod_eq_single i]
  · simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
  · intro j _ hne; simp only [if_neg hne]; exact P.sum_one
  · intro h; exact absurd (Finset.mem_univ _) h

lemma jointOfChannel_fst {α β : Type} [Fintype α] [Fintype β]
    (P : ProbDist α) (W : Channel α β) :
    (jointOfChannel P W).fst = P := by
  classical
  apply ProbDist.ext_pmf; funext a
  dsimp only [ProbDist.fst, jointOfChannel]
  rw [← Finset.mul_sum, (W a).sum_one, mul_one]

lemma jointOfChannel_snd {α β : Type} [Fintype α] [Fintype β]
    (P : ProbDist α) (W : Channel α β) :
    (jointOfChannel P W).snd = pushforward P W := by
  classical
  apply ProbDist.ext_pmf; funext b
  rfl

lemma shannonEntropy_pushforward_ge {α β : Type} [Fintype α] [Fintype β]
    (P : ProbDist α) (W : Channel α β) :
    ∑ a : α, P.pmf a * shannonEntropy (W a) ≤ shannonEntropy (pushforward P W) := by
  have h1 : condEntropy ((jointOfChannel P W).map Prod.swap) =
      ∑ a : α, P.pmf a * shannonEntropy (W a) := by
    -- H(Y | X) = ∑_x P(x) H(W(x))
    classical
    unfold condEntropy
    have hsnd : ((jointOfChannel P W).map Prod.swap).snd = P := by
      rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
      exact (fst_eq_map _).symm.trans (jointOfChannel_fst P W)
    rw [hsnd]
    have hsw : shannonEntropy ((jointOfChannel P W).map Prod.swap) = shannonEntropy (jointOfChannel P W) :=
      InfoTheory.Bridge.shannonEntropy_map_injective _ (f := Prod.swap) Prod.swap_injective
    rw [hsw]
    -- H(X, Y) - H(X) = ∑_x P(x) H(W(x))
    unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    have hterm : ∀ x : α, ∑ y : β, negPLogP ((jointOfChannel P W).pmf (x, y)) =
        negPLogP (P.pmf x) + P.pmf x * ∑ y : β, negPLogP ((W x).pmf y) := fun x => by
      dsimp only [jointOfChannel]
      by_cases hpx : P.pmf x = 0
      · rw [hpx]; simp [negPLogP]
      · have hpxp : 0 < P.pmf x := lt_of_le_of_ne (P.nonneg x) (Ne.symm hpx)
        have h1 : ∀ y : β, negPLogP (P.pmf x * (W x).pmf y) =
            negPLogP (P.pmf x) * (W x).pmf y + P.pmf x * negPLogP ((W x).pmf y) := fun y => by
          by_cases hwy : (W x).pmf y = 0
          · rw [hwy]; simp [negPLogP]
          · have hwyp : 0 < (W x).pmf y := lt_of_le_of_ne ((W x).nonneg y) (Ne.symm hwy)
            unfold negPLogP
            rw [if_neg (not_le.mpr (mul_pos hpxp hwyp)), if_neg (not_le.mpr hpxp), if_neg (not_le.mpr hwyp)]
            unfold log2; rw [Real.log_mul hpxp.ne' hwyp.ne', add_div]; ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, (W x).sum_one, mul_one]
    simp_rw [hterm, Finset.sum_add_distrib]; ring
  have h2 := InfoTheory.Bridge.condEntropy_le_shannonEntropy ((jointOfChannel P W).map Prod.swap)
  have hfst : ((jointOfChannel P W).map Prod.swap).fst = pushforward P W := by
    rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
    exact (snd_eq_map _).symm.trans (jointOfChannel_snd P W)
  rw [hfst] at h2
  linarith

end InfoTheory.PaperProofs.FourSourceEntropyBinning
