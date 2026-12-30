import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.Basics

/-!
# Finite-Block Marker Bracket (`J_n(p) ≤ n F(p) + H(Bin(n, p))`)

Provides the `m`-block i.i.d. input concatenation decomposition
`I(X; Y) = m I_P(X^n; Y(p)) - H(L | Y) + H(L | X, Y)`
and deduces the classical Fertonani--Duman finite-block bracket
`J_n(p) ≤ n F(p) + H(Bin(n, p)) ≤ n F(p) + log₂(n + 1)`
needed by Theorems 2, 4, and 6(2).
-/

open scoped BigOperators
open Finset Filter Topology InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

/-! ### Binomial distribution `Bin(n, p)` -/

/-- The binomial distribution `Bin(n, p)` on `Fin (n + 1)`, defined as the pushforward of
`maskDist p hp0 hp1 n` under the survivor-count map. -/
noncomputable def binomDist (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbDist (Fin (n + 1)) :=
  (maskDist p hp0 hp1 n).map (fun D =>
    ⟨(Finset.univ.filter (fun i : Fin n => D i = true)).card,
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩)

lemma shannonEntropy_binomDist_le_log2 (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    shannonEntropy (binomDist n p hp0 hp1) ≤ log2 ((n : ℝ) + 1) := by
  have h := shannonEntropy_le_log2_card (binomDist n p hp0 hp1)
  simpa [Fintype.card_fin] using h

lemma binomDist_pmf (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : Fin (n + 1)) :
    (binomDist n p hp0 hp1).pmf k = (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1) := by
  classical
  unfold binomDist ProbDist.map maskDist
  dsimp only
  have hfilt_eq :
      (∑ D : Fin n → Bool,
        if (⟨(Finset.univ.filter (fun i : Fin n => D i = true)).card,
          Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩ : Fin (n + 1)) = k
        then maskWeight p D else 0) =
      ∑ D ∈ Finset.univ.filter (fun D : Fin n → Bool =>
        (⟨(Finset.univ.filter (fun i : Fin n => D i = true)).card,
          Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩ : Fin (n + 1)) = k),
        maskWeight p D := by
    rw [Finset.sum_filter]
  trans (∑ D ∈ Finset.univ.filter (fun D : Fin n → Bool =>
      (⟨(Finset.univ.filter (fun i : Fin n => D i = true)).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩ : Fin (n + 1)) = k),
      maskWeight p D)
  · convert hfilt_eq
  · have hconst : ∀ D ∈ Finset.univ.filter (fun D : Fin n → Bool =>
        (⟨(Finset.univ.filter (fun i : Fin n => D i = true)).card,
          Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩ : Fin (n + 1)) = k),
        maskWeight p D = p ^ k.1 * (1 - p) ^ (n - k.1) := by
      intro D hD
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hD
      rw [maskWeight_eq_pow, hD]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun D : Fin n → Bool =>
        (⟨(Finset.univ.filter (fun i : Fin n => D i = true)).card,
          Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩ : Fin (n + 1)) = k)).card =
        Nat.choose n k.1 := by
      have hpc : (Finset.powersetCard k.1 (Finset.univ : Finset (Fin n))).card = Nat.choose n k.1 := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [← hpc]
      refine Finset.card_bij (fun D _ => Finset.univ.filter (fun i : Fin n => D i = true)) ?_ ?_ ?_
      · intro D hD
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hD
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hD⟩
      · intro D₁ _ D₂ _ h
        funext i
        have hi : (D₁ i = true) ↔ (D₂ i = true) := by
          simpa [Finset.mem_filter] using Finset.ext_iff.mp h i
        cases h1 : D₁ i <;> cases h2 : D₂ i <;> simp_all
      · intro s hs
        rcases Finset.mem_powersetCard.mp hs with ⟨_, hscard⟩
        refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
          have hf : Finset.univ.filter (fun i : Fin n => decide (i ∈ s) = true) = s := by
            ext i; simp
          rw [hf]; exact hscard
        · ext i; simp
    rw [hcard]; ring

/-! ### General entropy helper lemmas -/

/-- Entropy is invariant under bijections. -/
lemma shannonEntropy_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (e : α ≃ β) :
    shannonEntropy (P.map e) = shannonEntropy P := by
  classical
  unfold shannonEntropy
  symm
  refine Fintype.sum_equiv e _ _ (fun a => ?_)
  congr 1
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; rw [ite_eq_right_iff]; intro h; exact absurd (e.injective h) ha'
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Entropy of a deterministic function is at most the entropy of the source. -/
lemma shannonEntropy_map_le {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (f : α → β) :
    shannonEntropy (P.map f) ≤ shannonEntropy P := by
  classical
  unfold shannonEntropy ProbDist.map
  dsimp only
  have hfiber : ∑ a : α, negPLogP (P.pmf a) =
      ∑ b : β, ∑ a : α, if f a = b then negPLogP (P.pmf a) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_eq_single (f a)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hfiber]
  refine Finset.sum_le_sum (fun b _ => ?_)
  set S := ∑ a : α, if f a = b then P.pmf a else 0
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun a _ => by split_ifs; exact P.nonneg a; exact le_rfl)
  by_cases hS : S = 0
  · rw [hS, negPLogP_zero]
    refine Finset.sum_nonneg (fun a _ => ?_)
    split_ifs
    · exact negPLogP_nonneg (by
        calc P.pmf a ≤ ∑ x : α, P.pmf x := Finset.single_le_sum (fun x _ => P.nonneg x) (Finset.mem_univ a)
          _ = 1 := P.sum_one)
    · exact le_rfl
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
    rw [negPLogP, ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hSpos))]
    have hrewrite : -S * log2 S = ∑ a : α, (if f a = b then -P.pmf a * log2 S else 0) := by
      simp only [S, neg_mul, ← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      split_ifs <;> ring
    rw [hrewrite]
    refine Finset.sum_le_sum (fun a _ => ?_)
    by_cases hfa : f a = b
    · rw [if_pos hfa, if_pos hfa]
      by_cases hpa : P.pmf a = 0
      · simp [hpa, negPLogP_zero]
      · have hpa_pos : 0 < P.pmf a := lt_of_le_of_ne (P.nonneg a) (Ne.symm hpa)
        have hpa_le : P.pmf a ≤ S := by
          have hmem : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
          have hle := Finset.single_le_sum
            (f := fun x : α => if f x = b then P.pmf x else 0)
            (fun x _ => by split_ifs; exact P.nonneg x; exact le_rfl) hmem
          simpa [hfa] using hle
        rw [negPLogP, ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hpa_pos))]
        have hlog : log2 (P.pmf a) ≤ log2 S :=
          div_le_div_of_nonneg_right (Real.log_le_log hpa_pos hpa_le) (Real.log_pos one_lt_two).le
        nlinarith
    · simp [hfa]

/-- Conditional entropy is nonnegative: `H(X, Y) ≥ H(Y)`. -/
lemma shannonEntropy_snd_le {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    shannonEntropy P.snd ≤ shannonEntropy P := by
  have heq : P.snd = P.map Prod.snd := by
    apply probDist_ext; intro b
    simp only [ProbDist.snd, ProbDist.map, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [hb']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  exact shannonEntropy_map_le P Prod.snd

/-- Subadditivity of Shannon entropy: `H(X, Y) ≤ H(X) + H(Y)`. -/
lemma shannonEntropy_le_fst_add_snd {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    shannonEntropy P ≤ shannonEntropy P.fst + shannonEntropy P.snd := by
  have h := mutualInfo_nonneg P
  unfold mutualInfo at h
  linarith

/-- Product distribution entropy equals sum of entropies: `H(P ⊗ Q) = H(P) + H(Q)`. -/
lemma shannonEntropy_prod {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (Q : ProbDist β) :
    shannonEntropy (P.prod Q) = shannonEntropy P + shannonEntropy Q := by
  unfold shannonEntropy ProbDist.prod
  dsimp only
  rw [Fintype.sum_prod_type]
  simp_rw [negPLogP_mul_nonneg (P.nonneg _) (Q.nonneg _), Finset.sum_add_distrib]
  have h1 : ∀ a : α, ∑ b : β, P.pmf a * negPLogP (Q.pmf b) = P.pmf a * ∑ b : β, negPLogP (Q.pmf b) :=
    fun a => (Finset.mul_sum _ _ _).symm
  have h2 : ∀ a : α, ∑ b : β, Q.pmf b * negPLogP (P.pmf a) = negPLogP (P.pmf a) := by
    intro a; rw [← Finset.sum_mul, Q.sum_one, one_mul]
  simp_rw [h1, h2]
  rw [← Finset.sum_mul, P.sum_one, one_mul, add_comm]

/-- Mutual information of a product of two independent pairs `(X₁, Y₁) ⊗ (X₂, Y₂)` equals the sum
of their mutual informations. -/
lemma prodDMC_mutualInfo_prod {α₁ β₁ α₂ β₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    (W₁ : DMC α₁ β₁) (W₂ : DMC α₂ β₂) (P₁ : ProbDist α₁) (P₂ : ProbDist α₂) :
    (prodDMC W₁ W₂).mutualInfo (P₁.prod P₂) = W₁.mutualInfo P₁ + W₂.mutualInfo P₂ := by
  rw [mutualInfo_eq_entropy_output_sub, mutualInfo_eq_entropy_output_sub,
      mutualInfo_eq_entropy_output_sub]
  have hY : ((prodDMC W₁ W₂).joint (P₁.prod P₂)).snd =
      (W₁.joint P₁).snd.prod (W₂.joint P₂).snd := by
    apply probDist_ext; rintro ⟨y₁, y₂⟩
    simp only [ProbDist.snd, ProbDist.prod, DMC.joint, prodDMC]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x₁ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x₂ _ => by ring)
  rw [hY, shannonEntropy_prod]
  have hcond :
      (∑ x : α₁ × α₂, (P₁.prod P₂).pmf x * ∑ y : β₁ × β₂, negPLogP ((prodDMC W₁ W₂).trans x y)) =
      (∑ x₁ : α₁, P₁.pmf x₁ * ∑ y₁ : β₁, negPLogP (W₁.trans x₁ y₁)) +
      (∑ x₂ : α₂, P₂.pmf x₂ * ∑ y₂ : β₂, negPLogP (W₂.trans x₂ y₂)) := by
    have hrow : ∀ x : α₁ × α₂,
        ∑ y : β₁ × β₂, negPLogP ((prodDMC W₁ W₂).trans x y) =
        (∑ y₁ : β₁, negPLogP (W₁.trans x.1 y₁)) + (∑ y₂ : β₂, negPLogP (W₂.trans x.2 y₂)) := by
      intro x
      rw [Fintype.sum_prod_type]
      simp_rw [prodDMC, negPLogP_mul_nonneg (W₁.nonneg x.1 _) (W₂.nonneg x.2 _),
        Finset.sum_add_distrib]
      have h1 : ∀ y₁ : β₁, ∑ y₂ : β₂, W₁.trans x.1 y₁ * negPLogP (W₂.trans x.2 y₂) =
          W₁.trans x.1 y₁ * ∑ y₂ : β₂, negPLogP (W₂.trans x.2 y₂) :=
        fun y₁ => (Finset.mul_sum _ _ _).symm
      have h2 : ∀ y₁ : β₁, ∑ y₂ : β₂, W₂.trans x.2 y₂ * negPLogP (W₁.trans x.1 y₁) =
          negPLogP (W₁.trans x.1 y₁) := by
        intro y₁; rw [← Finset.sum_mul, W₂.sum_one, one_mul]
      simp_rw [h1, h2]
      rw [← Finset.sum_mul, W₁.sum_one, one_mul, add_comm]
    simp_rw [hrow, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      simp only [ProbDist.prod]
      have : ∀ x₂ : α₂, P₁.pmf x₁ * P₂.pmf x₂ * (∑ y₁ : β₁, negPLogP (W₁.trans x₁ y₁)) =
          P₂.pmf x₂ * (P₁.pmf x₁ * ∑ y₁ : β₁, negPLogP (W₁.trans x₁ y₁)) := fun x₂ => by ring
      simp_rw [this, ← Finset.sum_mul, P₂.sum_one, one_mul]
    · rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      simp only [ProbDist.prod]
      have : ∀ x₁ : α₁, P₁.pmf x₁ * P₂.pmf x₂ * (∑ y₂ : β₂, negPLogP (W₂.trans x₂ y₂)) =
          P₁.pmf x₁ * (P₂.pmf x₂ * ∑ y₂ : β₂, negPLogP (W₂.trans x₂ y₂)) := fun x₁ => by ring
      simp_rw [this, ← Finset.sum_mul, P₁.sum_one, one_mul]
  rw [hcond]; ring

/-! ### Superadditivity up to `H(Bin(n, p))` and the Fertonani--Duman bracket -/

/-- Exact cut-length bijection: `(concatOut y₁ y₂, y₁.1)` determines `(y₁, y₂)` uniquely. -/
lemma concatOut_length_injective {m n : ℕ} :
    Function.Injective (fun p : DelOut m × DelOut n => (concatOut p.1 p.2, p.1.1)) := by
  rintro ⟨⟨⟨k₁, hk₁⟩, v₁⟩, ⟨⟨l₁, hl₁⟩, w₁⟩⟩ ⟨⟨⟨k₂, hk₂⟩, v₂⟩, ⟨⟨l₂, hl₂⟩, w₂⟩⟩ h
  have hk : k₁ = k₂ := by
    have := congrArg (fun q => q.2.1) h
    simpa using this
  subst hk
  have hlist : List.ofFn v₁ ++ List.ofFn w₁ = List.ofFn v₂ ++ List.ofFn w₂ := by
    have h1 := congrArg (fun q => List.ofFn q.1.2) h
    simpa [ofFn_concatOut] using h1
  have hlen1 : (List.ofFn v₁).length = (List.ofFn v₂).length := by simp
  have hpair := List.append_inj hlist hlen1
  have hv : v₁ = v₂ := List.ofFn_injective hpair.1
  subst hv
  have hl : l₁ = l₂ := by
    have := congrArg List.length hpair.2
    simpa using this
  subst hl
  have hw : w₁ = w₂ := List.ofFn_injective hpair.2
  subst hw
  rfl

/-- Two-block marker lower bound: for independent inputs `P₁` on `Word m` and `P₂` on `Word n`,
`I(X₁, X₂; Y₁ ++ Y₂) ≥ I(X₁; Y₁) + I(X₂; Y₂) - H(Bin(m, p))`. -/
theorem deletionChannelMI_prod_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m n : ℕ}
    (P₁ : ProbDist (Word m)) (P₂ : ProbDist (Word n)) :
    deletionChannelMI (1 - p) (m + n) ((P₁.prod P₂).map (splitWordEquiv m n).symm) ≥
      deletionChannelMI (1 - p) m P₁ + deletionChannelMI (1 - p) n P₂ -
        shannonEntropy (binomDist m p hp0 hp1) := by
  set W₁ := deletionDMC p hp0 hp1 m
  set W₂ := deletionDMC p hp0 hp1 n
  set Q := (prodDMC W₁ W₂).joint (P₁.prod P₂)
  set P := (P₁.prod P₂).map (splitWordEquiv m n).symm
  -- Step 1: I(X; Y) = mutualInfo (Q.map (fun xy => (xy.1, concatOut xy.2.1 xy.2.2)))
  have hI_eq : deletionChannelMI (1 - p) (m + n) P =
      mutualInfo (Q.map (fun xy => (xy.1, concatOut xy.2.1 xy.2.2))) := by
    rw [← deletionDMC_mutualInfo_eq p hp0 hp1 (m + n) P]
    let e := (splitWordEquiv m n).prodCongr (Equiv.refl (DelOut (m + n)))
    have hmap : ((deletionDMC p hp0 hp1 (m + n)).joint P).map e =
        Q.map (fun xy => (xy.1, concatOut xy.2.1 xy.2.2)) := by
      apply probDist_ext; rintro ⟨⟨x₁, x₂⟩, y⟩
      simp only [ProbDist.map, Q, DMC.joint, prodDMC, deletionDMC, e, Equiv.prodCongr_apply]
      rw [Fintype.sum_prod_type]
      have hP_eval : P.pmf (Fin.append x₁ x₂) = P₁.pmf x₁ * P₂.pmf x₂ := by
        simp only [P, ProbDist.map, ProbDist.prod]
        rw [Finset.sum_eq_single (x₁, x₂)]
        · have heq : (splitWordEquiv m n).symm (x₁, x₂) = Fin.append x₁ x₂ := rfl
          simp [heq]
        · intro ab _ hab
          split_ifs with h
          · have heq : (splitWordEquiv m n).symm (x₁, x₂) = Fin.append x₁ x₂ := rfl
            rw [← heq] at h
            exact absurd ((splitWordEquiv m n).symm.injective h) hab
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      have hLHS :
          ∑ x : Word (m + n), ∑ y' : DelOut (m + n),
            (if Prod.map ⇑(splitWordEquiv m n) ⇑(Equiv.refl (DelOut (m + n))) (x, y') = ((x₁, x₂), y)
             then P.pmf x * deletionProb (1 - p) (List.ofFn x) (List.ofFn y'.2) else 0) =
          P.pmf (Fin.append x₁ x₂) *
            deletionProb (1 - p) (List.ofFn (Fin.append x₁ x₂)) (List.ofFn y.2) := by
        rw [Finset.sum_eq_single (Fin.append x₁ x₂)]
        · rw [Finset.sum_eq_single y]
          · have hrinv : splitWordEquiv m n (Fin.append x₁ x₂) = (x₁, x₂) :=
              (splitWordEquiv m n).right_inv (x₁, x₂)
            simp [hrinv]
          · intro y' _ hy'; simp [hy']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx
          refine Finset.sum_eq_zero (fun y' _ => ?_)
          rw [ite_eq_right_iff]; intro h
          have h1 : splitWordEquiv m n x = (x₁, x₂) := by simpa using congrArg Prod.fst h
          have h2 : x = (splitWordEquiv m n).symm (x₁, x₂) :=
            (splitWordEquiv m n).left_inv x ▸ congrArg (splitWordEquiv m n).symm h1
          exact absurd h2 hx
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hLHS, hP_eval, deletionProb_append p x₁ x₂ y, Finset.mul_sum]
      symm
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (x₁, x₂)]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun y₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y₂ _ => ?_)
        dsimp only [W₁, W₂, deletionDMC, ProbDist.prod]
        by_cases hc : concatOut y₁ y₂ = y <;> simp [hc]
      · intro x' _ hx'
        refine Finset.sum_eq_zero (fun y' _ => ?_)
        rw [ite_eq_right_iff]; intro h
        exact absurd (congrArg Prod.fst h) hx'
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hmap]
    unfold DMC.mutualInfo mutualInfo
    have hH := shannonEntropy_map_equiv ((deletionDMC p hp0 hp1 (m + n)).joint P) e
    have hHfst : shannonEntropy ((((deletionDMC p hp0 hp1 (m + n)).joint P).map e).fst) =
        shannonEntropy ((deletionDMC p hp0 hp1 (m + n)).joint P).fst := by
      have hfst_eq : ((((deletionDMC p hp0 hp1 (m + n)).joint P).map e).fst) =
          (((deletionDMC p hp0 hp1 (m + n)).joint P).fst).map (splitWordEquiv m n) := by
        apply probDist_ext; intro x'
        simp only [ProbDist.fst, ProbDist.map, e, Equiv.prodCongr_apply]
        rw [Finset.sum_comm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hx : splitWordEquiv m n x = x'
        · subst hx; simp only [↓reduceIte]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_eq_single y]
          · simp
          · intro y' _ hy'; simp [hy']
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [hx]
      rw [hfst_eq]
      exact shannonEntropy_map_equiv _ (splitWordEquiv m n)
    have hHsnd : ((((deletionDMC p hp0 hp1 (m + n)).joint P).map e).snd) =
        ((deletionDMC p hp0 hp1 (m + n)).joint P).snd := by
      apply probDist_ext; intro y
      simp only [ProbDist.snd, ProbDist.map, e, Equiv.prodCongr_apply]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (splitWordEquiv m n x)]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'; simp [hy']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hx'
        refine Finset.sum_eq_zero (fun y' _ => ?_)
        rw [ite_eq_right_iff]; intro h; exact absurd (congrArg Prod.fst h).symm hx'
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hH, hHfst, hHsnd]
  -- Step 2: Compare mutualInfo (Q.map (x, Y)) with mutualInfo Q = I(X₁; Y₁) + I(X₂; Y₂)
  -- Since (Y, L₁) determines (Y₁, Y₂) injectively:
  -- H(Y₁, Y₂) = H(Y, L₁) ≤ H(Y) + H(L₁), and H(X, Y) ≤ H(X, Y₁, Y₂)
  -- Wait: I(X; Y₁, Y₂) - I(X; Y) = [H(Y₁, Y₂) - H(Y)] - [H(X, Y₁, Y₂) - H(X, Y)]
  -- Since H(X, Y) ≤ H(X, Y₁, Y₂) (by shannonEntropy_map_le), I(X; Y₁, Y₂) - I(X; Y) ≤ H(Y₁, Y₂) - H(Y) ≤ H(L₁)!
  set Q_XY := Q.map (fun xy => (xy.1, concatOut xy.2.1 xy.2.2))
  have hQ_mi : mutualInfo Q = deletionChannelMI (1 - p) m P₁ + deletionChannelMI (1 - p) n P₂ := by
    have := prodDMC_mutualInfo_prod W₁ W₂ P₁ P₂
    rw [deletionDMC_mutualInfo_eq, deletionDMC_mutualInfo_eq] at this
    exact this
  have hfst_eq : Q_XY.fst = Q.fst := by
    apply probDist_ext; intro x
    simp only [Q_XY, ProbDist.fst, ProbDist.map]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.sum_eq_single (concatOut y.1 y.2)]
      · simp
      · intro y' _ hy'; simp [Ne.symm hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hx'
      refine Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero (fun y' _ => by simp [hx']))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hHXY_le : shannonEntropy Q_XY ≤ shannonEntropy Q :=
    shannonEntropy_map_le Q (fun xy => (xy.1, concatOut xy.2.1 xy.2.2))
  -- H(Y₁, Y₂) ≤ H(Y) + H(L₁) where L₁ = y₁.1 ~ Bin(m, p)
  have hYL_sub : shannonEntropy Q.snd ≤ shannonEntropy Q_XY.snd + shannonEntropy (binomDist m p hp0 hp1) := by
    -- Inject (y₁, y₂) ↦ (concatOut y₁ y₂, y₁.1)
    let f : DelOut m × DelOut n → DelOut (m + n) × Fin (m + 1) := fun y => (concatOut y.1 y.2, y.1.1)
    have hH_inj : shannonEntropy Q.snd = shannonEntropy (Q.snd.map f) := by
      classical
      unfold shannonEntropy ProbDist.map
      dsimp only
      symm
      have hconv :
          (∑ z : DelOut (m + n) × Fin (m + 1),
            negPLogP (∑ y : DelOut m × DelOut n, if f y = z then Q.snd.pmf y else 0)) =
          ∑ y : DelOut m × DelOut n, negPLogP (Q.snd.pmf y) := by
        calc ∑ z : DelOut (m + n) × Fin (m + 1),
              negPLogP (∑ y : DelOut m × DelOut n, if f y = z then Q.snd.pmf y else 0)
            = ∑ z ∈ Finset.univ.image f,
                negPLogP (∑ y : DelOut m × DelOut n, if f y = z then Q.snd.pmf y else 0) := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => ?_)
              have h0 : ∑ y : DelOut m × DelOut n, (if f y = z then Q.snd.pmf y else 0) = 0 := by
                refine Finset.sum_eq_zero (fun y _ => ?_)
                rw [ite_eq_right_iff]; intro h; exact absurd (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, h⟩) hz
              rw [h0, negPLogP_zero]
          _ = ∑ y : DelOut m × DelOut n,
                negPLogP (∑ y' : DelOut m × DelOut n, if f y' = f y then Q.snd.pmf y' else 0) :=
              Finset.sum_image (fun y₁ _ y₂ _ h => concatOut_length_injective h)
          _ = ∑ y : DelOut m × DelOut n, negPLogP (Q.snd.pmf y) := by
              refine Finset.sum_congr rfl (fun y _ => ?_)
              congr 1
              rw [Finset.sum_eq_single y]
              · simp
              · intro y' _ hy'; rw [ite_eq_right_iff]; intro h
                exact absurd (concatOut_length_injective h) hy'
              · intro h; exact absurd (Finset.mem_univ _) h
      convert hconv
    rw [hH_inj]
    have hsub := shannonEntropy_le_fst_add_snd (Q.snd.map f)
    have h1 : (Q.snd.map f).fst = Q_XY.snd := by
      classical
      apply probDist_ext; intro y
      simp only [Q_XY, ProbDist.fst, ProbDist.snd, ProbDist.map, f]
      rw [Finset.sum_comm]
      have hL :
          (∑ y' : DelOut m × DelOut n, ∑ l : Fin (m + 1),
            if (concatOut y'.1 y'.2, y'.1.1) = (y, l) then ∑ x : Word m × Word n, Q.pmf (x, y') else 0) =
          ∑ x : Word m × Word n, ∑ y' : DelOut m × DelOut n,
            if concatOut y'.1 y'.2 = y then Q.pmf (x, y') else 0 := by
        calc ∑ y' : DelOut m × DelOut n, ∑ l : Fin (m + 1),
              (if (concatOut y'.1 y'.2, y'.1.1) = (y, l) then ∑ x : Word m × Word n, Q.pmf (x, y') else 0)
            = ∑ y' : DelOut m × DelOut n,
                if concatOut y'.1 y'.2 = y then ∑ x : Word m × Word n, Q.pmf (x, y') else 0 := by
              refine Finset.sum_congr rfl (fun y' _ => ?_)
              rw [Finset.sum_eq_single y'.1.1]
              · simp
              · intro l _ hl; simp [Ne.symm hl]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = ∑ y' : DelOut m × DelOut n, ∑ x : Word m × Word n,
                if concatOut y'.1 y'.2 = y then Q.pmf (x, y') else 0 := by
              refine Finset.sum_congr rfl (fun y' _ => ?_)
              by_cases hc : concatOut y'.1 y'.2 = y <;> simp [hc]
          _ = ∑ x : Word m × Word n, ∑ y' : DelOut m × DelOut n,
                if concatOut y'.1 y'.2 = y then Q.pmf (x, y') else 0 := Finset.sum_comm
      have hR :
          (∑ a : Word m × Word n,
            ∑ x : (Word m × Word n) × (DelOut m × DelOut n),
              if (x.1, concatOut x.2.1 x.2.2) = (a, y) then Q.pmf x else 0) =
          ∑ x : Word m × Word n, ∑ y' : DelOut m × DelOut n,
            if concatOut y'.1 y'.2 = y then Q.pmf (x, y') else 0 := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl (fun y' _ => by simp)
        · intro a' _ ha'
          refine Finset.sum_eq_zero (fun y' _ => by simp [ha'])
        · intro h; exact absurd (Finset.mem_univ _) h
      convert hL.trans hR.symm
    have h2 : (Q.snd.map f).snd = binomDist m p hp0 hp1 := by
      classical
      apply probDist_ext; intro k
      change ∑ y : DelOut (m + n), (Q.snd.map f).pmf (y, k) = (binomDist m p hp0 hp1).pmf k
      simp only [ProbDist.map, f]
      rw [Finset.sum_comm]
      have hLHS :
          ∑ y' : DelOut m × DelOut n, ∑ y : DelOut (m + n),
            (if (concatOut y'.1 y'.2, y'.1.1) = (y, k) then Q.snd.pmf y' else 0) =
          ∑ y₁ : DelOut m, if y₁.1 = k then
            ∑ y₂ : DelOut n, Q.snd.pmf (y₁, y₂) else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun y₁ _ => ?_)
        by_cases hk : y₁.1 = k
        · rw [if_pos hk]
          refine Finset.sum_congr rfl (fun y₂ _ => ?_)
          rw [Finset.sum_eq_single (concatOut y₁ y₂)]
          · simp [hk]
          · intro y _ hy; simp [Ne.symm hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hk]
          refine Finset.sum_eq_zero (fun y₂ _ => Finset.sum_eq_zero (fun y _ => by simp [hk]))
      have hLHS_goal :
          (∑ y : DelOut m × DelOut n, ∑ x : DelOut (m + n),
            @ite ℝ ((concatOut y.1 y.2, y.1.fst) = (x, k))
              (Classical.propDecidable ((concatOut y.1 y.2, y.1.fst) = (x, k)))
              (Q.snd.pmf y) 0) =
          ∑ y₁ : DelOut m, if y₁.1 = k then ∑ y₂ : DelOut n, Q.snd.pmf (y₁, y₂) else 0 := by
        convert hLHS
      rw [hLHS_goal]
      -- For fixed y₁, ∑ y₂, Q.snd.pmf (y₁, y₂) = ∑ x₁, P₁.pmf x₁ * W₁.trans x₁ y₁
      have hmarg : ∀ y₁ : DelOut m,
          ∑ y₂ : DelOut n, Q.snd.pmf (y₁, y₂) =
            ∑ x₁ : Word m, P₁.pmf x₁ * deletionProb (1 - p) (List.ofFn x₁) (List.ofFn y₁.2) := by
        intro y₁
        simp only [Q, ProbDist.snd, DMC.joint, prodDMC, ProbDist.prod, W₁, W₂, deletionDMC]
        rw [Finset.sum_comm]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x₁ _ => ?_)
        rw [Finset.sum_comm]
        have hinner : ∀ x₂ : Word n,
            ∑ y₂ : DelOut n,
              P₁.pmf x₁ * P₂.pmf x₂ *
                (deletionProb (1 - p) (List.ofFn x₁) (List.ofFn y₁.2) *
                 deletionProb (1 - p) (List.ofFn x₂) (List.ofFn y₂.2)) =
            P₂.pmf x₂ * (P₁.pmf x₁ * deletionProb (1 - p) (List.ofFn x₁) (List.ofFn y₁.2)) := by
          intro x₂
          have hr : ∀ y₂ : DelOut n,
              P₁.pmf x₁ * P₂.pmf x₂ *
                (deletionProb (1 - p) (List.ofFn x₁) (List.ofFn y₁.2) *
                 deletionProb (1 - p) (List.ofFn x₂) (List.ofFn y₂.2)) =
              (P₂.pmf x₂ * (P₁.pmf x₁ * deletionProb (1 - p) (List.ofFn x₁) (List.ofFn y₁.2))) *
                deletionProb (1 - p) (List.ofFn x₂) (List.ofFn y₂.2) := fun y₂ => by ring
          simp only [hr]
          rw [← Finset.mul_sum, sum_deletionProb, mul_one]
        rw [Finset.sum_comm]
        simp only [hinner]
        rw [← Finset.sum_mul, P₂.sum_one, one_mul]
      have hstep_marg :
          (∑ y₁ : DelOut m, if y₁.1 = k then ∑ y₂ : DelOut n, Q.snd.pmf (y₁, y₂) else 0) =
          ∑ y₁ : DelOut m, if y₁.1 = k then
            ∑ x₁ : Word m, P₁.pmf x₁ * deletionProb (1 - p) (List.ofFn x₁) (List.ofFn y₁.2) else 0 :=
        Finset.sum_congr rfl (fun y₁ _ => by by_cases hk : y₁.1 = k <;> simp [hk, hmarg])
      rw [hstep_marg]
      -- Swap ∑ y₁ and ∑ x₁; for every x₁, ∑_{y₁ : y₁.1 = k} deletionProb = (binomDist m p).pmf k
      have hrow : ∀ x₁ : Word m,
          ∑ y₁ : DelOut m, (if y₁.1 = k then deletionProb (1 - p) (List.ofFn x₁) (List.ofFn y₁.2) else 0) =
            (binomDist m p hp0 hp1).pmf k := by
        intro x₁
        simp_rw [deletionProb_eq_sum_maskWeight]
        have hpush : ∀ y₁ : DelOut m,
            (if y₁.1 = k then ∑ D : Fin m → Bool, if applyMask x₁ D = List.ofFn y₁.2 then maskWeight p D else 0 else 0) =
            ∑ D : Fin m → Bool, if y₁.1 = k ∧ applyMask x₁ D = List.ofFn y₁.2 then maskWeight p D else 0 := by
          intro y₁
          by_cases hk : y₁.1 = k <;> simp [hk]
        simp_rw [hpush]
        rw [Finset.sum_comm]
        unfold binomDist ProbDist.map maskDist
        dsimp only
        refine Finset.sum_congr rfl (fun D _ => ?_)
        rw [Finset.sum_eq_single (applyMaskOut x₁ D)]
        · rw [ofFn_applyMaskOut]
          have hfst : (applyMaskOut x₁ D).1 =
              ⟨(Finset.univ.filter (fun i : Fin m => D i = true)).card,
                Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩ := by
            ext; exact length_applyMask x₁ D
          rw [hfst]
          simp only [and_true]
          split_ifs <;> rfl
        · intro y₁ _ hy₁
          rw [ite_eq_right_iff]; rintro ⟨_, h2'⟩
          exact absurd ((applyMaskOut_eq_iff x₁ D y₁).mpr h2').symm hy₁
        · intro h; exact absurd (Finset.mem_univ _) h
      have hswap :
          (∑ y₁ : DelOut m, if y₁.1 = k then
            ∑ x₁ : Word m, P₁.pmf x₁ * deletionProb (1 - p) (List.ofFn x₁) (List.ofFn y₁.2) else 0) =
          ∑ x₁ : Word m, P₁.pmf x₁ *
            ∑ y₁ : DelOut m, if y₁.1 = k then deletionProb (1 - p) (List.ofFn x₁) (List.ofFn y₁.2) else 0 := by
        have h1' : ∀ y₁ : DelOut m,
            (if y₁.1 = k then ∑ x₁ : Word m, P₁.pmf x₁ * deletionProb (1 - p) (List.ofFn x₁) (List.ofFn y₁.2) else 0) =
            ∑ x₁ : Word m, P₁.pmf x₁ * (if y₁.1 = k then deletionProb (1 - p) (List.ofFn x₁) (List.ofFn y₁.2) else 0) := by
          intro y₁; by_cases hk : y₁.1 = k <;> simp [hk]
        simp_rw [h1']
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x₁ _ => (Finset.mul_sum _ _ _).symm)
      rw [hswap]
      simp_rw [hrow, ← Finset.sum_mul, P₁.sum_one, one_mul]
    rw [h1, h2] at hsub
    exact hsub
  rw [hI_eq]
  unfold mutualInfo at hQ_mi ⊢
  rw [hfst_eq]
  linarith

/-- Near-superadditivity of `J`: `J_{m+n}(p) ≥ J_m(p) + J_n(p) - H(Bin(m, p))`. -/
theorem J_add_ge_sub_binom {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m n : ℕ) :
    J m p + J n p - shannonEntropy (binomDist m p hp0 hp1) ≤ J (m + n) p := by
  have h1 : ∀ P₁ : ProbDist (Word m), ∀ P₂ : ProbDist (Word n),
      deletionChannelMI (1 - p) m P₁ + deletionChannelMI (1 - p) n P₂ -
        shannonEntropy (binomDist m p hp0 hp1) ≤ J (m + n) p := by
    intro P₁ P₂
    calc deletionChannelMI (1 - p) m P₁ + deletionChannelMI (1 - p) n P₂ -
          shannonEntropy (binomDist m p hp0 hp1)
        ≤ deletionChannelMI (1 - p) (m + n) ((P₁.prod P₂).map (splitWordEquiv m n).symm) :=
          deletionChannelMI_prod_ge hp0 hp1 P₁ P₂
      _ ≤ J (m + n) p := deletionChannelMI_le_J hp0 hp1 (m + n) _
  have h2 : ∀ P₁ : ProbDist (Word m),
      deletionChannelMI (1 - p) m P₁ + J n p - shannonEntropy (binomDist m p hp0 hp1) ≤ J (m + n) p := by
    intro P₁
    have hsup : J n p ≤ J (m + n) p + shannonEntropy (binomDist m p hp0 hp1) -
        deletionChannelMI (1 - p) m P₁ := by
      refine csSup_le ⟨_, ProbDist.uniform, rfl⟩ ?_
      rintro _ ⟨P₂, rfl⟩
      linarith [h1 P₁ P₂]
    linarith
  have hsup1 : J m p ≤ J (m + n) p + shannonEntropy (binomDist m p hp0 hp1) - J n p := by
    refine csSup_le ⟨_, ProbDist.uniform, rfl⟩ ?_
    rintro _ ⟨P₁, rfl⟩
    linarith [h2 P₁]
  linarith

/-- Iterated marker lower bound on `k` blocks of length `n`:
`J_{k n}(p) ≥ k J_n(p) - (k - 1) H(Bin(n, p))` for `k ≥ 1`. -/
lemma J_mul_ge_sub_binom {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) * J n p - ((k - 1 : ℕ) : ℝ) * shannonEntropy (binomDist n p hp0 hp1) ≤ J (k * n) p := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hstep := J_add_ge_sub_binom hp0 hp1 n ((k + 1) * n)
      have hih := ih (by omega)
      have hidx : n + (k + 1) * n = (k + 2) * n := by ring
      rw [hidx] at hstep
      have hcast1 : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((k + 2 - 1 : ℕ) : ℝ) = ((k + 1 - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show k + 2 - 1 = (k + 1 - 1) + 1 by omega)
      rw [hcast1, hcast2]
      linarith

/-- **Fertonani--Duman (2010) finite-block marker bracket:**
`J_n(p) ≤ n F(p) + H(Bin(n, p))` for all `n ≥ 0` and `p ∈ [0, 1]`. -/
theorem J_le_mul_F_add_binom {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    J n p ≤ (n : ℝ) * F p + shannonEntropy (binomDist n p hp0 hp1) := by
  cases n with
  | zero =>
    rw [J_zero p hp0 hp1, Nat.cast_zero, zero_mul, zero_add]
    exact shannonEntropy_nonneg _
  | succ n =>
    set m := n + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    -- For every k ≥ 1, (J_m - H(Bin(m, p))) / m ≤ J_{k m} / (k m) + H(Bin(m, p)) / (k m)
    have hlim_lhs : Tendsto (fun k : ℕ =>
        (J m p - shannonEntropy (binomDist m p hp0 hp1)) / (m : ℝ) +
          shannonEntropy (binomDist m p hp0 hp1) / ((k : ℝ) * (m : ℝ)))
        atTop (𝓝 ((J m p - shannonEntropy (binomDist m p hp0 hp1)) / (m : ℝ))) := by
      have h0 : Tendsto (fun k : ℕ => (shannonEntropy (binomDist m p hp0 hp1) / (m : ℝ)) / (k : ℝ))
          atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
      have h0' : Tendsto (fun k : ℕ => shannonEntropy (binomDist m p hp0 hp1) / ((k : ℝ) * (m : ℝ)))
          atTop (𝓝 0) := h0.congr (fun k => by ring)
      simpa using tendsto_const_nhds.add h0'
    have hlim_rhs : Tendsto (fun k : ℕ => J (k * m) p / ((k * m : ℕ) : ℝ)) atTop (𝓝 (F p)) := by
      have hkm : Tendsto (fun k : ℕ => k * m) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        have hm1 : 1 ≤ m := Nat.succ_pos n
        exact ⟨b, fun k hk => by nlinarith⟩
      exact (tendsto_J_div_F hp0 hp1).comp hkm
    have hle_ev : ∀ᶠ k : ℕ in atTop,
        (J m p - shannonEntropy (binomDist m p hp0 hp1)) / (m : ℝ) +
          shannonEntropy (binomDist m p hp0 hp1) / ((k : ℝ) * (m : ℝ)) ≤
        J (k * m) p / ((k * m : ℕ) : ℝ) := by
      refine eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hmul := J_mul_ge_sub_binom hp0 hp1 m k hk
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk, Nat.cast_one]
      rw [hcast] at hmul
      rw [Nat.cast_mul]
      have hkm_pos : (0 : ℝ) < (k : ℝ) * (m : ℝ) := mul_pos hk_pos hm_pos
      rw [le_div_iff₀ hkm_pos]
      have hlhs :
          ((J m p - shannonEntropy (binomDist m p hp0 hp1)) / (m : ℝ) +
            shannonEntropy (binomDist m p hp0 hp1) / ((k : ℝ) * (m : ℝ))) * ((k : ℝ) * (m : ℝ)) =
          (k : ℝ) * J m p - ((k : ℝ) - 1) * shannonEntropy (binomDist m p hp0 hp1) := by
        field_simp [hm_pos.ne', hk_pos.ne']
        ring
      linarith
    have hdiv : (J m p - shannonEntropy (binomDist m p hp0 hp1)) / (m : ℝ) ≤ F p :=
      le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hle_ev
    rw [div_le_iff₀ hm_pos] at hdiv
    linarith

/-- Corollary: `J_n(p) ≤ n F(p) + log₂(n + 1)` for all `n ≥ 0` and `p ∈ [0, 1]`. -/
theorem J_le_mul_F_add_log2 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    J n p ≤ (n : ℝ) * F p + log2 ((n : ℝ) + 1) :=
  (J_le_mul_F_add_binom hp0 hp1 n).trans
    (add_le_add le_rfl (shannonEntropy_binomDist_le_log2 n p hp0 hp1))

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
