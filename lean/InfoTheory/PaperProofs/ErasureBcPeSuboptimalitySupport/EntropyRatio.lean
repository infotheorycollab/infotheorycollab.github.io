import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.Defs
import InfoTheory.Bridge.CoverThomas

/-!
# Erasure-Ratio Inequality for Feedback Codes (Lemma 4)

Formalizes Lemma 4 (`lem:ratio`) of
*The Packet-Evolution Inner Bound Is Strictly Inside the Outer Bound for Asymmetric Broadcast
Erasure Channels With Feedback and Four or More Receivers*:

For any feedback code of length `N` over a finite alphabet `Fq` (`|Fq| ≥ 2`), any nonempty
`S ⊆ S' ⊆ [K]`, and any random variable `Z` such that `(M, Z)` is independent of the i.i.d.
erasure sequence `E^N ~ P^N`:
`H_q(Y_{S'}^N | Z, E^N) / p(S') ≤ H_q(Y_S^N | Z, E^N) / p(S) ≤ N`,
where `H_q` denotes entropy in base `q = |Fq|`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ErasureBcPeSuboptimality

section EntropyHelpers

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Base-`q` entropy of a finite distribution (`H_q(X) = H_2(X) / log₂ q`). -/
noncomputable def entropyBaseQ (q : ℕ) (P : ProbDist α) : ℝ :=
  shannonEntropy P / log2 (q : ℝ)

/-- Base-`q` conditional entropy `H_q(X | Y) = H_2(X | Y) / log₂ q`. -/
noncomputable def condEntropyBaseQ (q : ℕ) (P : ProbDist (α × β)) : ℝ :=
  condEntropy P / log2 (q : ℝ)

lemma log2_nat_pos {q : ℕ} (hq : 2 ≤ q) : 0 < log2 (q : ℝ) := by
  unfold log2
  have h1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  exact div_pos (Real.log_pos h1) (Real.log_pos (by norm_num))

/-- `negPLogP (a * b) = b * negPLogP a + a * negPLogP b` for `a, b ≥ 0`. -/
lemma negPLogP_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negPLogP (a * b) = b * negPLogP a + a * negPLogP b := by
  by_cases ha0 : a = 0
  · subst ha0; simp [negPLogP]
  · by_cases hb0 : b = 0
    · subst hb0; simp [negPLogP]
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hab : 0 < a * b := mul_pos hap hbp
      unfold negPLogP
      simp only [not_le.mpr hap, not_le.mpr hbp, not_le.mpr hab, ite_false]
      rw [log2_mul_pos hap hbp]
      ring

/-- Pushforward by an injective map preserves Shannon entropy. -/
private lemma shannonEntropy_map_injective (P : ProbDist α) {f : α → β}
    (hf : Function.Injective f) :
    shannonEntropy (P.map f) = shannonEntropy P := by
  classical
  unfold shannonEntropy ProbDist.map
  dsimp only
  have hterm : ∀ b : β,
      (∑ a : α, if f a = b then P.pmf a else 0) =
        if h : ∃ a : α, f a = b then P.pmf (Classical.choose h) else 0 := by
    intro b
    by_cases h : ∃ a : α, f a = b
    · rw [dif_pos h]
      let a₀ := Classical.choose h
      have ha₀ : f a₀ = b := Classical.choose_spec h
      rw [Finset.sum_eq_single a₀]
      · simp [ha₀, a₀]
      · intro a _ hne
        have : f a ≠ b := fun hEq => hne (hf (hEq.trans ha₀.symm))
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dif_neg h]
      exact Finset.sum_eq_zero fun a _ => by
        have : f a ≠ b := fun hEq => h ⟨a, hEq⟩
        simp [this]
  simp_rw [hterm]
  calc ∑ b : β, negPLogP (if h : ∃ a : α, f a = b then P.pmf (Classical.choose h) else 0)
      = ∑ b ∈ Finset.univ.image f,
          negPLogP (if h : ∃ a : α, f a = b then P.pmf (Classical.choose h) else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
        have hnex : ¬ ∃ a : α, f a = b := fun ⟨a, ha⟩ => hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
        simp [hnex, negPLogP_zero]
    _ = ∑ a : α, negPLogP (if h : ∃ a' : α, f a' = f a then P.pmf (Classical.choose h) else 0) :=
        Finset.sum_image fun a₁ _ a₂ _ hEq => hf hEq
    _ = ∑ a : α, negPLogP (P.pmf a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hex : ∃ a' : α, f a' = f a := ⟨a, rfl⟩
        rw [dif_pos hex, hf (Classical.choose_spec hex)]

/-- Conditioning reduces entropy under deterministic maps of the conditioning variable:
`H(X | Y) ≤ H(X | f(Y))`. -/
lemma condEntropy_le_map_snd (P : ProbDist (α × β)) (f : β → γ) :
    condEntropy P ≤ condEntropy (P.map (fun ab => (ab.1, f ab.2))) := by
  classical
  let Q : ProbDist (α × β × γ) := P.map (fun ab => (ab.1, ab.2, f ab.2))
  have hI : 0 ≤ condMutualInfo Q := condMutualInfo_nonneg Q
  have hXY : shannonEntropy Q = shannonEntropy P :=
    shannonEntropy_map_injective P (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h =>
      Prod.ext (congrArg (fun t => t.1) h) (congrArg (fun t => t.2.1) h))
  have hPyz : Q.map (fun t => (t.2.1, t.2.2)) = P.snd.map (fun b => (b, f b)) := by
    dsimp only [Q]
    rw [map_comp_eq]
    unfold ProbDist.snd ProbDist.map
    congr 1; funext bg
    dsimp only [Function.comp_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : (b, f b) = bg <;> simp only [h, ite_true, ite_false, Finset.sum_const_zero]
  have hY : shannonEntropy (Q.map (fun t => (t.2.1, t.2.2))) = shannonEntropy P.snd := by
    rw [hPyz]
    exact shannonEntropy_map_injective P.snd (fun b₁ b₂ h => congrArg Prod.fst h)
  have hXZ : Q.map (fun t => (t.1, t.2.2)) = P.map (fun ab => (ab.1, f ab.2)) := by
    rw [map_comp_eq]; rfl
  have hZ : Q.map (fun t => t.2.2) = (P.map (fun ab => (ab.1, f ab.2))).snd := by
    rw [← hXZ]
    unfold ProbDist.snd ProbDist.map
    congr 1; funext c
    dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t.1]
    · by_cases h : t.2.2 = c <;> simp [h]
    · intro a _ hne; simp [hne.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  unfold condMutualInfo at hI
  dsimp only at hI
  unfold condEntropy
  rw [hXY, hY, hXZ, hZ] at hI
  linarith

/-- Dropping an independent component from the conditioning variable does not change
conditional entropy: `H(A | B, V) = H(A | B)` when `(A, B)` is independent of `V`. -/
lemma condEntropy_drop_indep (Q : ProbDist (α × β)) (R : ProbDist γ) :
    condEntropy ((Q.prod R).map (fun ((a, b), c) => (a, (b, c)))) = condEntropy Q := by
  classical
  let e : (α × β) × γ ≃ α × (β × γ) := Equiv.prodAssoc α β γ
  have h1 : shannonEntropy ((Q.prod R).map (fun ((a, b), c) => (a, (b, c)))) =
      shannonEntropy Q + shannonEntropy R := by
    change shannonEntropy ((Q.prod R).map e) = _
    rw [shannonEntropy_map_equiv e, shannonEntropy_prod]
  have h2 : ((Q.prod R).map (fun ((a, b), c) => (a, (b, c)))).snd = Q.snd.prod R := by
    unfold ProbDist.snd ProbDist.map ProbDist.prod
    congr 1; funext ⟨b, c⟩
    dsimp only
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    have hsum : ∀ ab : α × β,
        (∑ c' : γ, ∑ a : α, if (ab.1, ab.2, c') = (a, b, c) then Q.pmf ab * R.pmf c' else 0) =
        if ab.2 = b then Q.pmf ab * R.pmf c else 0 := by
      intro ⟨a', b'⟩
      by_cases hb : b' = b
      · subst hb
        rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single a']
          · simp
          · intro a _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro c' _ hne
          exact Finset.sum_eq_zero fun a _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hb, ite_false]
        exact Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun a _ => by simp [hb]
    have hsum2 : (∑ ab : α × β, ∑ c' : γ, ∑ a : α,
        if (ab.1, ab.2, c') = (a, b, c) then Q.pmf ab * R.pmf c' else 0) =
        ∑ ab : α × β, if ab.2 = b then Q.pmf ab * R.pmf c else 0 :=
      Finset.sum_congr rfl fun ab _ => hsum ab
    have hdec : (∑ ab : α × β, ∑ c' : γ, ∑ a : α,
        @ite ℝ ((ab.1, ab.2, c') = (a, b, c))
          (Classical.propDecidable ((fun x : (α × β) × γ => (x.1.1, x.1.2, x.2)) (ab, c') = (a, b, c)))
          (Q.pmf ab * R.pmf c') 0) =
        ∑ ab : α × β, ∑ c' : γ, ∑ a : α,
          if (ab.1, ab.2, c') = (a, b, c) then Q.pmf ab * R.pmf c' else 0 :=
      Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun a _ => by
        by_cases h : (ab.1, ab.2, c') = (a, b, c) <;> simp [h]
    rw [show (∑ x : α × β, ∑ y : γ, ∑ x_1 : α,
          @ite ℝ (((x, y).1.1, (x, y).1.2, (x, y).2) = (x_1, b, c))
            (Classical.propDecidable _) (Q.pmf (x, y).1 * R.pmf (x, y).2) 0) =
        ∑ ab : α × β, ∑ c' : γ, ∑ a : α,
          if (ab.1, ab.2, c') = (a, b, c) then Q.pmf ab * R.pmf c' else 0 from hdec]
    rw [hsum2, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold condEntropy
  rw [h1, h2, shannonEntropy_prod]
  ring

/-- Chain rule for conditional entropy: `H(X₁, X₂ | W) = H(X₁ | W) + H(X₂ | X₁, W)`. -/
lemma condEntropy_pair_fst_snd (P : ProbDist ((α × β) × γ)) :
    condEntropy P =
      condEntropy (P.map (fun ((a, _), c) => (a, c))) +
      condEntropy (P.map (fun ((a, b), c) => (b, (a, c)))) := by
  let e : (α × β) × γ ≃ β × (α × γ) :=
    { toFun := fun ((a, b), c) => (b, (a, c))
      invFun := fun (b, (a, c)) => ((a, b), c)
      left_inv := fun ((_, _), _) => rfl
      right_inv := fun (_, (_, _)) => rfl }
  have h1 : shannonEntropy (P.map (fun ((a, b), c) => (b, (a, c)))) = shannonEntropy P :=
    shannonEntropy_map_equiv e P
  have h2 : (P.map (fun ((a, b), c) => (b, (a, c)))).snd = P.map (fun ((a, _), c) => (a, c)) := by
    unfold ProbDist.snd ProbDist.map
    congr 1; funext ⟨a, c⟩
    dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ⟨⟨a', b'⟩, c'⟩ _ => ?_
    by_cases h : a' = a ∧ c' = c
    · rcases h with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single b']
      · simp
      · intro b _ hne; simp [hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [Prod.mk.injEq, h, ite_false]
      exact Finset.sum_eq_zero fun b _ => by
        have : ¬(b' = b ∧ a' = a ∧ c' = c) := fun hc => h hc.2
        simp [this]
  have h3 : (P.map (fun ((a, _), c) => (a, c))).snd = P.snd := by
    unfold ProbDist.snd ProbDist.map
    congr 1; funext c
    dsimp only
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ⟨a', b'⟩ _ => ?_
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single a']
      · simp
      · intro a _ hne; simp [hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro c' _ hne
      exact Finset.sum_eq_zero fun a _ => by simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  unfold condEntropy
  rw [h1, h2, h3]
  ring

/-- Single-slot erasure step: if `(X, W) ~ Q` is independent of `E ~ P`, and
`Y(x, e) = if (e ∩ S).Nonempty then some x else none`, then
`H(Y | W, E) = p(S) * H(X | W)`. -/
lemma condEntropy_erasure_step {K : ℕ} (P : ReceptionLaw K) (S : Finset (Fin K))
    (Q : ProbDist (α × β)) :
    condEntropy ((Q.prod P).map (fun ((x, w), e) =>
      ((if (e ∩ S).Nonempty then some x else none), (w, e)))) =
      pRec P S * condEntropy Q := by
  classical
  let f : (α × β) × Finset (Fin K) → Option α × (β × Finset (Fin K)) :=
    fun ((x, w), e) => ((if (e ∩ S).Nonempty then some x else none), (w, e))
  let R := (Q.prod P).map f
  have hRsnd : R.snd = Q.snd.prod P := by
    unfold R ProbDist.snd ProbDist.map ProbDist.prod
    congr 1; funext ⟨w, e⟩
    dsimp only [f]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    have hinner : ∀ xw : α × β,
        (∑ e' : Finset (Fin K), ∑ y : Option α,
          if ((if (e' ∩ S).Nonempty then some xw.1 else none), (xw.2, e')) = (y, (w, e))
          then Q.pmf xw * P.pmf e' else 0) =
        if xw.2 = w then Q.pmf xw * P.pmf e else 0 := by
      intro ⟨x', w'⟩
      by_cases hw : w' = w
      · subst hw
        rw [Finset.sum_eq_single e]
        · rw [Finset.sum_eq_single (if (e ∩ S).Nonempty then some x' else none)]
          · simp
          · intro y _ hne; simp [hne.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro e' _ hne
          exact Finset.sum_eq_zero fun y _ => by simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [hw, ite_false]
        exact Finset.sum_eq_zero fun e' _ => Finset.sum_eq_zero fun y _ => by simp [hw]
    simp_rw [hinner]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  -- Compute `shannonEntropy R` by summing over `e`, then `(y, w)`.
  have hRpmf : ∀ (y : Option α) (w : β) (e : Finset (Fin K)),
      R.pmf (y, (w, e)) =
        if (e ∩ S).Nonempty then
          match y with
          | none => 0
          | some x => Q.pmf (x, w) * P.pmf e
        else
          match y with
          | none => Q.snd.pmf w * P.pmf e
          | some _ => 0 := by
    intro y w e
    unfold R ProbDist.map ProbDist.prod
    dsimp only [f]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ xw : α × β,
        (∑ e' : Finset (Fin K),
          if ((if (e' ∩ S).Nonempty then some xw.1 else none), (xw.2, e')) = (y, (w, e))
          then Q.pmf xw * P.pmf e' else 0) =
        if (if (e ∩ S).Nonempty then some xw.1 else none) = y ∧ xw.2 = w
        then Q.pmf xw * P.pmf e else 0 := by
      intro xw
      rw [Finset.sum_eq_single e]
      · simp [Prod.mk.injEq]
      · intro e' _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hinner]
    by_cases he : (e ∩ S).Nonempty
    · simp only [he, ite_true]
      cases y with
      | none =>
        exact Finset.sum_eq_zero fun xw _ => by simp
      | some x =>
        rw [Finset.sum_eq_single (x, w)]
        · simp
        · intro ⟨x', w'⟩ _ hne
          have : ¬(x' = x ∧ w' = w) := fun h => hne (Prod.ext h.1 h.2)
          simp [this]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [he, ite_false]
      cases y with
      | none =>
        rw [Fintype.sum_prod_type]
        unfold ProbDist.snd
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single w]
        · simp
        · intro w' _ hne; simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      | some x =>
        exact Finset.sum_eq_zero fun xw _ => by simp
  have hHR : shannonEntropy R =
      pRec P S * shannonEntropy Q + (1 - pRec P S) * shannonEntropy Q.snd + shannonEntropy P := by
    unfold shannonEntropy
    -- Reorder sum over `Option α × (β × Finset (Fin K))` to outer sum over `e`.
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hreord :
        ∑ we : β × Finset (Fin K), ∑ y : Option α, negPLogP (R.pmf (y, we)) =
        ∑ e : Finset (Fin K), ∑ w : β, ∑ y : Option α, negPLogP (R.pmf (y, (w, e))) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hreord]
    have hper_e : ∀ e : Finset (Fin K),
        (∑ w : β, ∑ y : Option α, negPLogP (R.pmf (y, (w, e)))) =
        (if (e ∩ S).Nonempty then P.pmf e * shannonEntropy Q else P.pmf e * shannonEntropy Q.snd) +
          negPLogP (P.pmf e) := by
      intro e
      by_cases he : (e ∩ S).Nonempty
      · simp only [he, ite_true]
        have hsum_w :
            ∑ w : β, ∑ y : Option α, negPLogP (R.pmf (y, (w, e))) =
            ∑ w : β, ∑ x : α, negPLogP (Q.pmf (x, w) * P.pmf e) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Fintype.sum_option, hRpmf none w e]
          simp only [he, ite_true, negPLogP_zero, zero_add]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hRpmf (some x) w e]; simp [he]
        rw [hsum_w]
        have hexp :
            ∑ w : β, ∑ x : α, negPLogP (Q.pmf (x, w) * P.pmf e) =
            ∑ w : β, ∑ x : α, (P.pmf e * negPLogP (Q.pmf (x, w)) + Q.pmf (x, w) * negPLogP (P.pmf e)) :=
          Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ =>
            negPLogP_mul (Q.nonneg (x, w)) (P.nonneg e)
        rw [hexp]
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        have hQsum : ∑ w : β, ∑ x : α, Q.pmf (x, w) = 1 := by
          rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact Q.sum_one
        have hHQ : ∑ w : β, ∑ x : α, negPLogP (Q.pmf (x, w)) = shannonEntropy Q := by
          rw [Finset.sum_comm]
          exact (Fintype.sum_prod_type (fun p : α × β => negPLogP (Q.pmf p))).symm
        rw [hHQ, hQsum, one_mul]
      · simp only [he, ite_false]
        have hsum_w :
            ∑ w : β, ∑ y : Option α, negPLogP (R.pmf (y, (w, e))) =
            ∑ w : β, negPLogP (Q.snd.pmf w * P.pmf e) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Fintype.sum_option, hRpmf none w e]
          simp only [he, ite_false]
          have hzero : ∑ x : α, negPLogP (R.pmf (some x, (w, e))) = 0 :=
            Finset.sum_eq_zero fun x _ => by rw [hRpmf (some x) w e]; simp [he, negPLogP_zero]
          rw [hzero, add_zero]
        rw [hsum_w]
        have hexp :
            ∑ w : β, negPLogP (Q.snd.pmf w * P.pmf e) =
            ∑ w : β, (P.pmf e * negPLogP (Q.snd.pmf w) + Q.snd.pmf w * negPLogP (P.pmf e)) :=
          Finset.sum_congr rfl fun w _ => negPLogP_mul (Q.snd.nonneg w) (P.nonneg e)
        rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Q.snd.sum_one, one_mul]
        rfl
    simp_rw [hper_e, Finset.sum_add_distrib]
    congr 1
    have hsplit :
        ∑ e : Finset (Fin K),
          (if (e ∩ S).Nonempty then P.pmf e * shannonEntropy Q else P.pmf e * shannonEntropy Q.snd) =
        (∑ e : Finset (Fin K), if (e ∩ S).Nonempty then P.pmf e else 0) * shannonEntropy Q +
        (∑ e : Finset (Fin K), if (e ∩ S).Nonempty then 0 else P.pmf e) * shannonEntropy Q.snd := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    rw [hsplit]
    have hcomp :
        ∑ e : Finset (Fin K), (if (e ∩ S).Nonempty then 0 else P.pmf e) = 1 - pRec P S := by
      unfold pRec
      rw [← P.sum_one, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    rw [hcomp]; rfl
  unfold condEntropy
  rw [hHR, hRsnd, shannonEntropy_prod]
  ring

end EntropyHelpers

/-! ### Lemma 4: Erasure-Ratio Inequality for Feedback Codes -/

section ErasureRatio

/-- Causal transmitted symbol at slot `t` from a feedback encoder `enc`. -/
def causalTx {K N : ℕ} {Fq M Z : Type*}
    (enc : ∀ t : Fin N, M → Z → (Fin t.1 → Finset (Fin K)) → Fq)
    (mz : M × Z) (E : Fin N → Finset (Fin K)) (t : Fin N) : Fq :=
  enc t mz.1 mz.2 (fun j => E ⟨j.1, Nat.lt_trans j.2 t.2⟩)

/-- Channel output vector `Y_S^N` for receiver subset `S`. -/
def obsSubset {K N : ℕ} {Fq M Z : Type*}
    (enc : ∀ t : Fin N, M → Z → (Fin t.1 → Finset (Fin K)) → Fq)
    (S : Finset (Fin K)) (mz : M × Z) (E : Fin N → Finset (Fin K)) : Fin N → Option Fq :=
  fun t => if (E t ∩ S).Nonempty then some (causalTx enc mz E t) else none

/-- Joint distribution of `(Y_S^N, (Z, E^N))` under `(M, Z) ~ PMZ` independent of `E^N ~ P^N`. -/
noncomputable def outputCondDist {K N : ℕ} {Fq M Z : Type*}
    [Fintype Fq] [Fintype M] [Fintype Z]
    (P : ReceptionLaw K) (PMZ : ProbDist (M × Z))
    (enc : ∀ t : Fin N, M → Z → (Fin t.1 → Finset (Fin K)) → Fq)
    (S : Finset (Fin K)) :
    ProbDist ((Fin N → Option Fq) × (Z × (Fin N → Finset (Fin K)))) :=
  (PMZ.prod (iidDist P N)).map (fun (mz, E) => (obsSubset enc S mz E, (mz.2, E)))

private def snocEquiv (α : Type*) (n : ℕ) : (Fin (n + 1) → α) ≃ (Fin n → α) × α where
  toFun := fun y => (fun i => y i.castSucc, y (Fin.last n))
  invFun := fun p => Fin.snoc p.1 p.2
  left_inv := fun y => by
    funext i; refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv := fun ⟨_, _⟩ => by ext i <;> simp

private lemma iidDist_succ_map {α : Type*} [Fintype α] (P : ProbDist α) (n : ℕ) :
    (iidDist P (n + 1)).map (snocEquiv α n) = (iidDist P n).prod P := by
  classical
  unfold ProbDist.map ProbDist.prod iidDist
  congr 1; funext ⟨ys, b⟩
  dsimp only
  rw [Finset.sum_eq_single (Fin.snoc ys b)]
  · have hEq : snocEquiv α n (Fin.snoc ys b) = (ys, b) := (snocEquiv α n).right_inv (ys, b)
    simp only [hEq, ite_true]
    rw [Fin.prod_univ_castSucc]
    simp
  · intro y _ hne
    have : snocEquiv α n y ≠ (ys, b) := fun h => hne ((snocEquiv α n).injective (h.trans ((snocEquiv α n).right_inv _).symm))
    simp [this]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma prod_map_fst {α' β' γ' : Type*} [Fintype α'] [Fintype β'] [Fintype γ']
    (Q : ProbDist α') (P : ProbDist β') (f : α' → γ') :
    (Q.map f).prod P = (Q.prod P).map (fun ab => (f ab.1, ab.2)) := by
  classical
  unfold ProbDist.prod ProbDist.map
  congr 1; funext ⟨c, e⟩
  dsimp only
  rw [Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single e]
  · by_cases h : f a = c <;> simp [h]
  · intro e' _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma snd_map_prodCongr {α' α'' β' β'' : Type*}
    [Fintype α'] [Fintype α''] [Fintype β'] [Fintype β'']
    (Q : ProbDist (α' × β')) (eA : α' ≃ α'') (eB : β' ≃ β'') :
    (Q.map (eA.prodCongr eB)).snd = Q.snd.map eB := by
  classical
  unfold ProbDist.snd ProbDist.map
  congr 1; funext w
  dsimp only [Equiv.prodCongr_apply, Prod.map_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ ab : α' × β',
      (∑ a'' : α'', if (eA ab.1, eB ab.2) = (a'', w) then Q.pmf ab else 0) =
      if eB ab.2 = w then Q.pmf ab else 0 := by
    intro ab
    rw [Finset.sum_eq_single (eA ab.1)]
    · by_cases h : eB ab.2 = w <;> simp [h]
    · intro a'' _ hne; simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hdec : (∑ ab : α' × β', ∑ a'' : α'',
      @ite ℝ ((eA.prodCongr eB) ab = (a'', w)) (Classical.propDecidable _) (Q.pmf ab) 0) =
      ∑ ab : α' × β', ∑ a'' : α'', if (eA ab.1, eB ab.2) = (a'', w) then Q.pmf ab else 0 :=
    Finset.sum_congr rfl fun ⟨a, b⟩ _ => Finset.sum_congr rfl fun a'' _ => by
      have hEq : (eA.prodCongr eB) (a, b) = (eA a, eB b) := rfl
      rw [hEq]
      by_cases h : (eA a, eB b) = (a'', w)
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
  rw [hdec]
  simp_rw [hinner]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => by by_cases h : eB b = w <;> simp only [h, ite_true, ite_false, Finset.sum_const_zero]

/-- Base-2 form of Lemma 4, proved cleanly by induction on `N`. -/
lemma erasure_ratio_ineq_bits {K N : ℕ} {Fq M Z : Type*}
    [Fintype Fq] [Nonempty Fq] [Fintype M] [Fintype Z]
    (P : ReceptionLaw K) (PMZ : ProbDist (M × Z))
    (enc : ∀ t : Fin N, M → Z → (Fin t.1 → Finset (Fin K)) → Fq)
    {S S' : Finset (Fin K)} (hSS' : S ⊆ S')
    (hpS : 0 < pRec P S) :
    condEntropy (outputCondDist P PMZ enc S') / pRec P S' ≤
      condEntropy (outputCondDist P PMZ enc S) / pRec P S ∧
    condEntropy (outputCondDist P PMZ enc S) / pRec P S ≤ (N : ℝ) * log2 (Fintype.card Fq : ℝ) := by
  have hpS' : 0 < pRec P S' := lt_of_lt_of_le hpS (pRec_mono P hSS')
  induction N with
  | zero =>
    have hzero : ∀ T : Finset (Fin K), condEntropy (outputCondDist P PMZ enc T) = 0 := by
      intro T
      have hle := condEntropy_le_log2_card (outputCondDist P PMZ enc T)
      have hge := condEntropy_nonneg (outputCondDist P PMZ enc T)
      have hcard : Fintype.card (Fin 0 → Option Fq) = 1 := by simp
      rw [hcard] at hle
      simp only [Nat.cast_one, log2, Real.log_one, zero_div] at hle
      linarith
    rw [hzero S', hzero S]
    simp
  | succ n ih =>
    let encInit : ∀ t : Fin n, M → Z → (Fin t.1 → Finset (Fin K)) → Fq :=
      fun t => enc t.castSucc
    -- Decompose `outputCondDist P PMZ enc T` at `n + 1` into `init` + `last` step.
    have hstep : ∀ T : Finset (Fin K),
        condEntropy (outputCondDist P PMZ enc T) =
          condEntropy (outputCondDist P PMZ encInit T) +
          pRec P T * condEntropy ((PMZ.prod (iidDist P n)).map (fun (mz, Einit) =>
            (enc (Fin.last n) mz.1 mz.2 Einit,
             (obsSubset encInit T mz Einit, (mz.2, Einit))))) := by
      intro T
      let eOut : (Fin (n + 1) → Option Fq) × (Z × (Fin (n + 1) → Finset (Fin K))) ≃
          ((Fin n → Option Fq) × Option Fq) × (Z × ((Fin n → Finset (Fin K)) × Finset (Fin K))) :=
        (snocEquiv (Option Fq) n).prodCongr (Equiv.refl Z |>.prodCongr (snocEquiv (Finset (Fin K)) n))
      let D := (outputCondDist P PMZ enc T).map eOut
      have hD_ce : condEntropy D = condEntropy (outputCondDist P PMZ enc T) := by
        unfold condEntropy
        have h1 : shannonEntropy D = shannonEntropy (outputCondDist P PMZ enc T) :=
          shannonEntropy_map_equiv eOut _
        let eSnd : Z × (Fin (n + 1) → Finset (Fin K)) ≃
            Z × ((Fin n → Finset (Fin K)) × Finset (Fin K)) :=
          (Equiv.refl Z).prodCongr (snocEquiv (Finset (Fin K)) n)
        have h2 : D.snd = (outputCondDist P PMZ enc T).snd.map eSnd :=
          snd_map_prodCongr (outputCondDist P PMZ enc T) (snocEquiv (Option Fq) n) eSnd
        rw [h1, h2, shannonEntropy_map_equiv eSnd]
      rw [← hD_ce, condEntropy_pair_fst_snd D]
      -- Identify `D` as pushforward of `(PMZ.prod (iidDist P n)).prod P`.
      let base := (PMZ.prod (iidDist P n)).prod P
      have hbase_eq :
          (PMZ.prod (iidDist P (n + 1))).map (fun (mz, E) => (mz, snocEquiv (Finset (Fin K)) n E)) =
          base.map (fun ((mz, Einit), e) => (mz, (Einit, e))) := by
        classical
        unfold base ProbDist.map ProbDist.prod
        congr 1; funext ⟨mz, Einit, e⟩
        dsimp only
        rw [Finset.sum_eq_single (mz, Fin.snoc Einit e)]
        · have hsn : snocEquiv (Finset (Fin K)) n (Fin.snoc Einit e) = (Einit, e) :=
            (snocEquiv (Finset (Fin K)) n).right_inv (Einit, e)
          simp only [hsn, ite_true]
          rw [Finset.sum_eq_single ((mz, Einit), e)]
          · simp only [ite_true]
            unfold iidDist; dsimp only
            rw [Fin.prod_univ_castSucc]; simp [mul_assoc]
          · intro p _ hne
            have : (p.1.1, (p.1.2, p.2)) ≠ (mz, (Einit, e)) := fun h => hne (by
              rcases p with ⟨⟨mz', E'⟩, e'⟩
              simp only [Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩; rfl)
            simp [this]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro ⟨mz', E'⟩ _ hne
          have : (mz', snocEquiv (Finset (Fin K)) n E') ≠ (mz, (Einit, e)) := fun h => hne (by
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨rfl, hE⟩
            have hE' : E' = Fin.snoc Einit e := (snocEquiv (Finset (Fin K)) n).injective
              (hE.trans ((snocEquiv (Finset (Fin K)) n).right_inv (Einit, e)).symm)
            exact Prod.ext rfl hE')
          simp [this]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      -- Rewrite `D` in terms of `base`.
      have hD_eq : D = base.map (fun ((mz, Einit), e) =>
          ((obsSubset encInit T mz Einit,
            if (e ∩ T).Nonempty then some (enc (Fin.last n) mz.1 mz.2 Einit) else none),
           (mz.2, (Einit, e)))) := by
        unfold D outputCondDist
        rw [map_comp_eq]
        have hcomp :
            (eOut ∘ fun (mz, E) => (obsSubset enc T mz E, (mz.2, E))) =
            (fun (mz, (Einit, e)) =>
              ((obsSubset encInit T mz Einit,
                if (e ∩ T).Nonempty then some (enc (Fin.last n) mz.1 mz.2 Einit) else none),
               (mz.2, (Einit, e)))) ∘
            (fun (mz, E) => (mz, snocEquiv (Finset (Fin K)) n E)) := by
          funext ⟨mz, E⟩
          simp only [Function.comp_apply, eOut, Equiv.prodCongr_apply, Equiv.refl_apply,
            Prod.map_apply, snocEquiv, Equiv.coe_fn_mk, Prod.mk.injEq, and_true]
          constructor
          · funext i
            simp only [obsSubset, encInit, causalTx]
            have hpref : (fun j : Fin i.castSucc.1 => E ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩) =
                (fun j : Fin i.1 => E (⟨j.1, Nat.lt_trans j.2 i.2⟩ : Fin n).castSucc) := rfl
            rw [hpref]
          · simp only [obsSubset, causalTx]
            have hpref : (fun j : Fin (Fin.last n).1 => E ⟨j.1, Nat.lt_trans j.2 (Fin.last n).2⟩) =
                (fun i : Fin n => E i.castSucc) := rfl
            rw [hpref]
        rw [hcomp, ← map_comp_eq, hbase_eq, map_comp_eq]
        rfl
      congr 1
      · -- First term: `condEntropy (D.map (fun ((y1, _), w) => (y1, w))) = condEntropy (outputCondDist ... encInit T)`.
        rw [hD_eq, map_comp_eq]
        let Q1 := outputCondDist P PMZ encInit T
        have h1eq :
            base.map ((fun ((a, _), c) => (a, c)) ∘ fun ((mz, Einit), e) =>
              ((obsSubset encInit T mz Einit,
                if (e ∩ T).Nonempty then some (enc (Fin.last n) mz.1 mz.2 Einit) else none),
               (mz.2, (Einit, e)))) =
            ((Q1.prod P).map (fun ((a, b), c) => (a, (b, c)))).map
              (fun (y, ((z, Einit), e)) => (y, (z, (Einit, e)))) := by
          have hprod_map : Q1.prod P = base.map (fun ab =>
              ((obsSubset encInit T ab.1.1 ab.1.2, (ab.1.1.2, ab.1.2)), ab.2)) :=
            prod_map_fst (PMZ.prod (iidDist P n)) P (fun mzE => (obsSubset encInit T mzE.1 mzE.2, (mzE.1.2, mzE.2)))
          rw [hprod_map, map_comp_eq, map_comp_eq]; rfl
        rw [h1eq]
        let eZ : (Z × (Fin n → Finset (Fin K))) × Finset (Fin K) ≃
            Z × ((Fin n → Finset (Fin K)) × Finset (Fin K)) := Equiv.prodAssoc _ _ _
        let eTot : (Fin n → Option Fq) × ((Z × (Fin n → Finset (Fin K))) × Finset (Fin K)) ≃
            (Fin n → Option Fq) × (Z × ((Fin n → Finset (Fin K)) × Finset (Fin K))) :=
          (Equiv.refl _).prodCongr eZ
        have hce_eq : condEntropy (((Q1.prod P).map (fun ((a, b), c) => (a, (b, c)))).map
            (fun (y, ((z, Einit), e)) => (y, (z, (Einit, e))))) =
            condEntropy ((Q1.prod P).map (fun ((a, b), c) => (a, (b, c)))) := by
          unfold condEntropy
          have h1 := shannonEntropy_map_equiv eTot ((Q1.prod P).map (fun ((a, b), c) => (a, (b, c))))
          have h2 := snd_map_prodCongr ((Q1.prod P).map (fun ((a, b), c) => (a, (b, c)))) (Equiv.refl _) eZ
          change shannonEntropy (((Q1.prod P).map (fun ((a, b), c) => (a, (b, c)))).map eTot) -
            shannonEntropy (((Q1.prod P).map (fun ((a, b), c) => (a, (b, c)))).map eTot).snd = _
          rw [h1, h2, shannonEntropy_map_equiv eZ]
        rw [hce_eq, condEntropy_drop_indep]
      · -- Second term: apply `condEntropy_erasure_step`.
        rw [hD_eq, map_comp_eq]
        let Q2 := (PMZ.prod (iidDist P n)).map (fun (mz, Einit) =>
          (enc (Fin.last n) mz.1 mz.2 Einit,
           (obsSubset encInit T mz Einit, (mz.2, Einit))))
        have hprod2 : Q2.prod P = base.map (fun ab =>
            ((enc (Fin.last n) ab.1.1.1 ab.1.1.2 ab.1.2,
              (obsSubset encInit T ab.1.1 ab.1.2, (ab.1.1.2, ab.1.2))), ab.2)) :=
          prod_map_fst (PMZ.prod (iidDist P n)) P (fun mzE =>
            (enc (Fin.last n) mzE.1.1 mzE.1.2 mzE.2, (obsSubset encInit T mzE.1 mzE.2, (mzE.1.2, mzE.2))))
        let eW : ((Fin n → Option Fq) × (Z × (Fin n → Finset (Fin K)))) × Finset (Fin K) ≃
            (Fin n → Option Fq) × (Z × ((Fin n → Finset (Fin K)) × Finset (Fin K))) :=
          { toFun := fun ((y, (z, Einit)), e) => (y, (z, (Einit, e)))
            invFun := fun (y, (z, (Einit, e))) => ((y, (z, Einit)), e)
            left_inv := fun ((_, (_, _)), _) => rfl
            right_inv := fun (_, (_, (_, _))) => rfl }
        let eTot2 : Option Fq × (((Fin n → Option Fq) × (Z × (Fin n → Finset (Fin K)))) × Finset (Fin K)) ≃
            Option Fq × ((Fin n → Option Fq) × (Z × ((Fin n → Finset (Fin K)) × Finset (Fin K)))) :=
          (Equiv.refl _).prodCongr eW
        have h2eq :
            base.map ((fun ((a, b), c) => (b, (a, c))) ∘ fun ((mz, Einit), e) =>
              ((obsSubset encInit T mz Einit,
                if (e ∩ T).Nonempty then some (enc (Fin.last n) mz.1 mz.2 Einit) else none),
               (mz.2, (Einit, e)))) =
            ((Q2.prod P).map (fun ((x, w), e) =>
              ((if (e ∩ T).Nonempty then some x else none), (w, e)))).map eTot2 := by
          rw [hprod2, map_comp_eq, map_comp_eq]; rfl
        rw [h2eq]
        have hce2 : condEntropy (((Q2.prod P).map (fun ((x, w), e) =>
            ((if (e ∩ T).Nonempty then some x else none), (w, e)))).map eTot2) =
            condEntropy ((Q2.prod P).map (fun ((x, w), e) =>
              ((if (e ∩ T).Nonempty then some x else none), (w, e)))) := by
          unfold condEntropy
          have h1 := shannonEntropy_map_equiv eTot2 ((Q2.prod P).map (fun ((x, w), e) =>
            ((if (e ∩ T).Nonempty then some x else none), (w, e))))
          have h2 := snd_map_prodCongr ((Q2.prod P).map (fun ((x, w), e) =>
            ((if (e ∩ T).Nonempty then some x else none), (w, e)))) (Equiv.refl _) eW
          rw [h1, h2, shannonEntropy_map_equiv eW]
        rw [hce2, condEntropy_erasure_step]
    -- Apply `hstep` for `S'` and `S`, compare the last-slot conditional entropies, and combine with `ih`.
    have hlast_le :
        condEntropy ((PMZ.prod (iidDist P n)).map (fun (mz, Einit) =>
          (enc (Fin.last n) mz.1 mz.2 Einit,
           (obsSubset encInit S' mz Einit, (mz.2, Einit))))) ≤
        condEntropy ((PMZ.prod (iidDist P n)).map (fun (mz, Einit) =>
          (enc (Fin.last n) mz.1 mz.2 Einit,
           (obsSubset encInit S mz Einit, (mz.2, Einit))))) := by
      let fproj : ((Fin n → Option Fq) × (Z × (Fin n → Finset (Fin K)))) →
          ((Fin n → Option Fq) × (Z × (Fin n → Finset (Fin K)))) :=
        fun (y, (z, Einit)) =>
          (fun t => if (Einit t ∩ S).Nonempty then y t else none, (z, Einit))
      have hmap :
          ((PMZ.prod (iidDist P n)).map (fun (mz, Einit) =>
            (enc (Fin.last n) mz.1 mz.2 Einit,
             (obsSubset encInit S' mz Einit, (mz.2, Einit))))).map
            (fun ab => (ab.1, fproj ab.2)) =
          (PMZ.prod (iidDist P n)).map (fun (mz, Einit) =>
            (enc (Fin.last n) mz.1 mz.2 Einit,
             (obsSubset encInit S mz Einit, (mz.2, Einit)))) := by
        rw [map_comp_eq]
        congr 1; funext ⟨mz, Einit⟩
        simp only [Function.comp_apply, fproj, Prod.mk.injEq, true_and, and_true]
        funext t
        unfold obsSubset
        by_cases hS : (Einit t ∩ S).Nonempty
        · have hS' : (Einit t ∩ S').Nonempty := hS.mono (Finset.inter_subset_inter_left hSS')
          simp [hS, hS']
        · simp [hS]
      rw [← hmap]
      exact condEntropy_le_map_snd _ fproj
    have hlast_card :
        condEntropy ((PMZ.prod (iidDist P n)).map (fun (mz, Einit) =>
          (enc (Fin.last n) mz.1 mz.2 Einit,
           (obsSubset encInit S mz Einit, (mz.2, Einit))))) ≤
        log2 (Fintype.card Fq : ℝ) :=
      condEntropy_le_log2_card _
    obtain ⟨ih1, ih2⟩ := ih encInit
    rw [hstep S', hstep S, add_div, add_div, mul_div_cancel_left₀ _ (ne_of_gt hpS'),
      mul_div_cancel_left₀ _ (ne_of_gt hpS)]
    refine ⟨by linarith, ?_⟩
    push_cast
    linarith

/-- **Lemma 4 (`lem:ratio`, Erasure-ratio inequality)**:
For any length-`N` feedback code over `Fq` (`2 ≤ |Fq|`), any nonempty `S ⊆ S' ⊆ [K]` with
`p(S) > 0`, and any `(M, Z)` independent of `E^N ~ P^N`:
`H_q(Y_{S'}^N | Z, E^N) / p(S') ≤ H_q(Y_S^N | Z, E^N) / p(S) ≤ N`. -/
theorem erasure_ratio_ineq {K N : ℕ} {Fq M Z : Type*}
    [Fintype Fq] [Fintype M] [Fintype Z]
    (hq : 2 ≤ Fintype.card Fq)
    (P : ReceptionLaw K) (PMZ : ProbDist (M × Z))
    (enc : ∀ t : Fin N, M → Z → (Fin t.1 → Finset (Fin K)) → Fq)
    {S S' : Finset (Fin K)} (hSS' : S ⊆ S')
    (hpS : 0 < pRec P S) :
    condEntropyBaseQ (Fintype.card Fq) (outputCondDist P PMZ enc S') / pRec P S' ≤
      condEntropyBaseQ (Fintype.card Fq) (outputCondDist P PMZ enc S) / pRec P S ∧
    condEntropyBaseQ (Fintype.card Fq) (outputCondDist P PMZ enc S) / pRec P S ≤ (N : ℝ) := by
  have : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
  have hlog : 0 < log2 (Fintype.card Fq : ℝ) := log2_nat_pos hq
  obtain ⟨h1, h2⟩ := erasure_ratio_ineq_bits P PMZ enc hSS' hpS
  unfold condEntropyBaseQ
  simp_rw [div_right_comm _ (log2 (Fintype.card Fq : ℝ))]
  refine ⟨div_le_div_of_nonneg_right h1 (le_of_lt hlog), ?_⟩
  rw [div_le_iff₀ hlog]
  exact h2

end ErasureRatio

end InfoTheory.PaperProofs.ErasureBcPeSuboptimality
