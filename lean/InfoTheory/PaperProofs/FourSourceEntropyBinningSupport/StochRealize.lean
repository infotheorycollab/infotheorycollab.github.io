import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.MultiLetterTools

/-!
# Stochastic Auxiliary Realization (Lemma 1)

Proves **Lemma 1 (`lem:stoch-realize`)**: for any finite `(m + 1)`-source `P` and blocklength
`r ≥ 1`, if a finite auxiliary random variable `U` satisfies the Markov chain
`U - X^r - (Y_1^r, ..., Y_m^r)`, then
`((1 / r) H(X^r | U), (1 / r) H(Y_1^r | U), ..., (1 / r) H(Y_m^r | U)) ∈ kSourceRegion P`.

Proof follows Appendix A of the manuscript using `covering_lemma_subset`,
`strongTypicalSet_prob_tendsto_one`, `strongTypicalSet_mem_jointTypicalSet`, and `markov_lemma`
from `InfoTheory.Bridge`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### Conditional entropy splitting along a typicality indicator -/

/-- Support-restricted entropy bound: if `P` puts zero mass outside `S : Finset α` and
    `1 ≤ (S.card : ℝ) ≤ C`, then `shannonEntropy P ≤ log2 C`. -/
lemma shannonEntropy_le_log2_of_support {α : Type*} [Fintype α]
    (P : ProbDist α) (S : Finset α) (hsupp : ∀ a, a ∉ S → P.pmf a = 0)
    {C : ℝ} (hC : 1 ≤ C) (hcard : (S.card : ℝ) ≤ C) :
    shannonEntropy P ≤ log2 C := by
  by_cases hS : S.card = 0
  · exfalso
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    have h1 := P.sum_one
    have h0 : ∑ a : α, P.pmf a = 0 := Finset.sum_eq_zero fun a _ =>
      hsupp a (by rw [hSe]; exact Finset.notMem_empty a)
    linarith
  · have hSpos : 0 < S.card := Nat.pos_of_ne_zero hS
    let Q : ProbDist {a : α // a ∈ S} :=
      { pmf := fun x => P.pmf x.1
        nonneg := fun x => P.nonneg x.1
        sum_one := by
          rw [Finset.sum_coe_sort S P.pmf]
          have hsub : ∑ a ∈ S, P.pmf a = ∑ a : α, P.pmf a := by
            refine Finset.sum_subset (Finset.subset_univ S) fun a _ ha => hsupp a ha
          rw [hsub, P.sum_one] }
    have hH : shannonEntropy P = shannonEntropy Q := by
      unfold shannonEntropy
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun a _ ha => by
        simp [negPLogP, hsupp a ha])]
      exact (Finset.sum_coe_sort S (fun a => negPLogP (P.pmf a))).symm
    have hne : Nonempty {a : α // a ∈ S} :=
      let ⟨a, ha⟩ := Finset.card_pos.mp hSpos; ⟨⟨a, ha⟩⟩
    have hle := InfoTheory.Bridge.shannonEntropy_le_log2_card Q
    have hcardQ : (Fintype.card {a : α // a ∈ S} : ℝ) = (S.card : ℝ) := by simp
    rw [← hH, hcardQ] at hle
    refine le_trans hle ?_
    unfold log2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr hSpos) hcard) hlog2.le

/-- Conditional entropy expansion as expected slice entropy:
    `condEntropy P = ∑ b, if P.snd.pmf b = 0 then 0 else P.snd.pmf b * H(P_{·|b})`. -/
lemma condEntropy_eq_sum_slice {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (P : ProbDist (α × β)) :
    ∃ slice : β → ProbDist α,
      (∀ b a, P.snd.pmf b > 0 → (slice b).pmf a = P.pmf (a, b) / P.snd.pmf b) ∧
      condEntropy P = ∑ b : β, P.snd.pmf b * shannonEntropy (slice b) := by
  classical
  let a₀ : α := Classical.arbitrary α
  let slice : β → ProbDist α := fun b =>
    if hb : 0 < P.snd.pmf b then
      { pmf := fun a => P.pmf (a, b) / P.snd.pmf b
        nonneg := fun a => div_nonneg (P.nonneg (a, b)) hb.le
        sum_one := by
          rw [← Finset.sum_div]
          exact div_self hb.ne' }
    else pointMass a₀
  refine ⟨slice, fun b a hb => by simp [slice, hb], ?_⟩
  unfold condEntropy shannonEntropy
  rw [Fintype.sum_prod_type_right]
  have hterm : ∀ b : β,
      (∑ a : α, negPLogP (P.pmf (a, b))) - negPLogP (P.snd.pmf b) =
      P.snd.pmf b * ∑ a : α, negPLogP ((slice b).pmf a) := by
    intro b
    by_cases hb : 0 < P.snd.pmf b
    · have hslice : ∀ a, (slice b).pmf a = P.pmf (a, b) / P.snd.pmf b := fun a => by
        simp [slice, hb]
      simp_rw [hslice]
      rw [Finset.mul_sum]
      have hsub : negPLogP (P.snd.pmf b) =
          ∑ a : α, if P.pmf (a, b) ≤ 0 then 0 else -P.pmf (a, b) * log2 (P.snd.pmf b) := by
        have hnotle : ¬ (P.snd.pmf b ≤ 0) := not_le.mpr hb
        simp only [negPLogP, ite_eq_right_iff.mpr (fun h => absurd h hnotle)]
        have hsum_eq : ∑ a : α, (if P.pmf (a, b) ≤ 0 then 0 else -P.pmf (a, b) * log2 (P.snd.pmf b)) =
            -(∑ a : α, P.pmf (a, b)) * log2 (P.snd.pmf b) := by
          rw [← Finset.sum_neg_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : P.pmf (a, b) ≤ 0
          · have ha0 : P.pmf (a, b) = 0 := le_antisymm ha (P.nonneg _)
            simp [ha, ha0]
          · simp [ha]
        rw [hsum_eq]; rfl
      rw [hsub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : P.pmf (a, b) ≤ 0
      · have ha0 : P.pmf (a, b) = 0 := le_antisymm ha (P.nonneg _)
        have hdiv0 : P.pmf (a, b) / P.snd.pmf b ≤ 0 := by rw [ha0, zero_div]
        simp [negPLogP, ha, hdiv0]
      · have hapos : 0 < P.pmf (a, b) := lt_of_not_ge ha
        have hdivpos : 0 < P.pmf (a, b) / P.snd.pmf b := div_pos hapos hb
        have hdivnot : ¬ (P.pmf (a, b) / P.snd.pmf b ≤ 0) := not_le.mpr hdivpos
        simp only [negPLogP, ha, hdivnot, ↓reduceIte]
        have hlog : log2 (P.pmf (a, b) / P.snd.pmf b) = log2 (P.pmf (a, b)) - log2 (P.snd.pmf b) := by
          unfold log2
          rw [Real.log_div hapos.ne' hb.ne', sub_div]
        rw [hlog]
        field_simp [hb.ne']
        ring
    · have hb0 : P.snd.pmf b = 0 := le_antisymm (not_lt.mp hb) (P.snd.nonneg b)
      have ha0 : ∀ a : α, P.pmf (a, b) = 0 := fun a => by
        have hle : P.pmf (a, b) ≤ ∑ a' : α, P.pmf (a', b) :=
          Finset.single_le_sum (fun a' _ => P.nonneg (a', b)) (Finset.mem_univ a)
        exact le_antisymm (by change P.pmf (a, b) ≤ P.snd.pmf b at hle; linarith) (P.nonneg _)
      simp [hb0, ha0, negPLogP]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => hterm b

/-- **Indicator-splitting conditional entropy upper bound**:
    If an event `E : α × β → Prop` fails with probability `δ` under `P` and every `b`-fiber
    `{a | E (a, b)}` has cardinality at most `C` (`1 ≤ C`), then
    `condEntropy P ≤ log2 C + 1 + δ * log2 |α|`. -/
lemma condEntropy_indicator_split {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (P : ProbDist (α × β)) (E : α × β → Prop) [DecidablePred E]
    {C : ℝ} (hC : 1 ≤ C)
    (hcard : ∀ b : β, ((Finset.univ.filter (fun a : α => E (a, b))).card : ℝ) ≤ C) :
    condEntropy P ≤ log2 C + 1 +
      (∑ ab : α × β, if ¬ E ab then P.pmf ab else 0) * log2 (Fintype.card α : ℝ) := by
  classical
  let ind : α × β → Bool := fun ab => decide (E ab)
  -- H(A | B) ≤ H(A, I | B) = H(I | B) + H(A | B, I)
  have h1 : condEntropy P ≤ condEntropy (P.map (fun ab => ((ab.1, ind ab), ab.2))) := by
    unfold condEntropy
    have ha : shannonEntropy P ≤ shannonEntropy (P.map (fun ab => ((ab.1, ind ab), ab.2))) := by
      have hc : P = (P.map (fun ab => ((ab.1, ind ab), ab.2))).map (fun t => (t.1.1, t.2)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; exact (map_id_eq P).symm
      conv_lhs => rw [hc]
      exact InfoTheory.Bridge.shannonEntropy_map_le _ _
    have hb : (P.map (fun ab => ((ab.1, ind ab), ab.2))).snd = P.snd := by
      rw [map_pair_snd, snd_eq_map]
    rw [hb]; linarith
  have hchain := condEntropy_chain_rule P ind Prod.fst Prod.snd
  have hswap : condEntropy (P.map (fun ab => ((ab.1, ind ab), ab.2))) =
      condEntropy (P.map (fun ab => ((ind ab, ab.1), ab.2))) := by
    have h := condEntropy_map_prodCongr (P.map (fun ab => ((ab.1, ind ab), ab.2)))
      (Equiv.prodComm α Bool) (Equiv.refl β)
    rw [InfoTheory.Bridge.map_comp_eq] at h
    exact h.symm
  have hI_le : condEntropy (P.map (fun ab => (ind ab, ab.2))) ≤ 1 := by
    have hle := InfoTheory.Bridge.condEntropy_le_log2_card (P.map (fun ab => (ind ab, ab.2)))
    have hcardB : (Fintype.card Bool : ℝ) = 2 := by simp
    rw [hcardB] at hle
    have hlog2 : log2 2 = 1 := by
      unfold log2; exact div_self (Real.log_pos (by norm_num)).ne'
    linarith
  -- Bound H(A | I, B) via slices over (i, b) : Bool × β
  let Q := P.map (fun ab => (ab.1, (ind ab, ab.2)))
  obtain ⟨slice, hslice, hQeq⟩ := condEntropy_eq_sum_slice Q
  have hQ_snd : ∀ i b, Q.snd.pmf (i, b) = ∑ a : α, if ind (a, b) = i then P.pmf (a, b) else 0 := by
    intro i b
    rw [map_pair_snd]
    simp only [ProbDist.map, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b]
    · by_cases h : ind (a, b) = i <;> simp [h]
    · intro b' _ hne
      have : (ind (a, b'), b') ≠ (i, b) := fun h => hne (congrArg Prod.snd h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQ_pmf : ∀ a i b, Q.pmf (a, (i, b)) = if ind (a, b) = i then P.pmf (a, b) else 0 := by
    intro a i b
    simp only [Q, ProbDist.map]
    rw [Finset.sum_eq_single (a, b)]
    · by_cases h : ind (a, b) = i <;> simp [h]
    · intro ab _ hne
      have : (ab.1, (ind ab, ab.2)) ≠ (a, (i, b)) := fun h => hne (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQ_bound : condEntropy Q ≤ log2 C +
      (∑ ab : α × β, if ¬ E ab then P.pmf ab else 0) * log2 (Fintype.card α : ℝ) := by
    rw [hQeq, Fintype.sum_prod_type]
    have hsplit : ∑ i : Bool, ∑ b : β, Q.snd.pmf (i, b) * shannonEntropy (slice (i, b)) =
        (∑ b : β, Q.snd.pmf (true, b) * shannonEntropy (slice (true, b))) +
        (∑ b : β, Q.snd.pmf (false, b) * shannonEntropy (slice (false, b))) := by
      simp [Fintype.sum_bool]
    rw [hsplit]
    have htrue : ∑ b : β, Q.snd.pmf (true, b) * shannonEntropy (slice (true, b)) ≤ log2 C := by
      have hterm : ∀ b : β, Q.snd.pmf (true, b) * shannonEntropy (slice (true, b)) ≤
          Q.snd.pmf (true, b) * log2 C := by
        intro b
        by_cases hb : 0 < Q.snd.pmf (true, b)
        · refine mul_le_mul_of_nonneg_left ?_ hb.le
          refine shannonEntropy_le_log2_of_support (slice (true, b))
            (Finset.univ.filter fun a => E (a, b)) ?_ hC (hcard b)
          intro a ha
          rw [hslice (true, b) a hb, hQ_pmf]
          have hnotE : ¬ E (a, b) := by simpa using ha
          have hind : ind (a, b) ≠ true := by simp [ind, hnotE]
          simp [hind]
        · have hb0 : Q.snd.pmf (true, b) = 0 := le_antisymm (not_lt.mp hb) (Q.snd.nonneg _)
          simp [hb0]
      calc ∑ b : β, Q.snd.pmf (true, b) * shannonEntropy (slice (true, b))
          ≤ ∑ b : β, Q.snd.pmf (true, b) * log2 C := Finset.sum_le_sum fun b _ => hterm b
        _ = (∑ b : β, Q.snd.pmf (true, b)) * log2 C := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * log2 C := by
            have hlogC : 0 ≤ log2 C := div_nonneg (Real.log_nonneg hC) (Real.log_pos (by norm_num)).le
            refine mul_le_mul_of_nonneg_right ?_ hlogC
            have hle1 : (∑ b : β, Q.snd.pmf (true, b)) + (∑ b : β, Q.snd.pmf (false, b)) = 1 := by
              have := Q.snd.sum_one
              rw [Fintype.sum_prod_type] at this
              simpa [Fintype.sum_bool] using this
            have hnn : 0 ≤ ∑ b : β, Q.snd.pmf (false, b) :=
              Finset.sum_nonneg fun b _ => Q.snd.nonneg _
            linarith
        _ = log2 C := one_mul _
    have hfalse : ∑ b : β, Q.snd.pmf (false, b) * shannonEntropy (slice (false, b)) ≤
        (∑ ab : α × β, if ¬ E ab then P.pmf ab else 0) * log2 (Fintype.card α : ℝ) := by
      have hterm : ∀ b : β, Q.snd.pmf (false, b) * shannonEntropy (slice (false, b)) ≤
          Q.snd.pmf (false, b) * log2 (Fintype.card α : ℝ) := fun b =>
        mul_le_mul_of_nonneg_left (InfoTheory.Bridge.shannonEntropy_le_log2_card _) (Q.snd.nonneg _)
      have hsum_false : ∑ b : β, Q.snd.pmf (false, b) =
          ∑ ab : α × β, if ¬ E ab then P.pmf ab else 0 := by
        simp_rw [hQ_snd]
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        by_cases hE : E (a, b) <;> simp [ind, hE]
      calc ∑ b : β, Q.snd.pmf (false, b) * shannonEntropy (slice (false, b))
          ≤ ∑ b : β, Q.snd.pmf (false, b) * log2 (Fintype.card α : ℝ) :=
            Finset.sum_le_sum fun b _ => hterm b
        _ = (∑ b : β, Q.snd.pmf (false, b)) * log2 (Fintype.card α : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = (∑ ab : α × β, if ¬ E ab then P.pmf ab else 0) * log2 (Fintype.card α : ℝ) := by
            rw [hsum_false]
    linarith
  linarith

/-! ### Conditional typical-set fiber cardinality bound -/

lemma sum_ite_not_map {Ω α : Type*} [Fintype Ω] [Fintype α]
    (P : ProbDist Ω) (g : Ω → α) (E : α → Prop) [DecidablePred E] :
    (∑ a : α, if ¬ E a then (P.map g).pmf a else 0) =
      ∑ ω : Ω, if ¬ E (g ω) then P.pmf ω else 0 := by
  classical
  simp only [ProbDist.map]
  have hstep : ∀ a : α,
      (if ¬ E a then ∑ ω : Ω, if g ω = a then P.pmf ω else 0 else 0) =
      ∑ ω : Ω, if g ω = a then (if ¬ E a then P.pmf ω else 0) else 0 := by
    intro a
    by_cases h : E a <;> simp [h]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (g ω)]
  · simp
  · intro a _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For any joint distribution `Q` on `α × β`, blocklength `n`, tolerance `ε' ≥ 0`, and
    fixed `b : Fin n → β`, any `Finset` `F` of `a : Fin n → α` with
    `∀ a ∈ F, (a, b) ∈ jointTypicalSet Q n ε'` satisfies `F.card ≤ 2^(n (H(α | β) + 2 ε'))`. -/
lemma jointTypical_fiber_card_le {α β : Type*} [Fintype α] [Fintype β]
    (Q : ProbDist (α × β)) (n : ℕ) {ε' : ℝ} (_hε' : 0 ≤ ε') (b : Fin n → β)
    (fiber : Finset (Fin n → α))
    (hfiber : ∀ a ∈ fiber, (a, b) ∈ jointTypicalSet Q n ε') :
    (fiber.card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (condEntropy Q + 2 * ε')) := by
  classical
  by_cases hne : fiber.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    have ha₀_mem : (a₀, b) ∈ jointTypicalSet Q n ε' := hfiber a₀ ha₀
    rw [InfoTheory.Bridge.mem_jointTypicalSet] at ha₀_mem
    have hb_hi : (iidDist Q.snd n).pmf b ≤ (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Q.snd - ε'))) := by
      have hb := ha₀_mem.2.1
      simp only [weakTypicalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact hb.2
    have hlo : ∀ a ∈ fiber, (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Q + ε'))) ≤
        (jointIidDist Q n).pmf (a, b) := by
      intro a ha
      have hamem := hfiber a ha
      rw [InfoTheory.Bridge.mem_jointTypicalSet] at hamem
      have hj := hamem.2.2
      simp only [weakTypicalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hj.1
    have hsum_le : ∑ a ∈ fiber, (jointIidDist Q n).pmf (a, b) ≤ (iidDist Q.snd n).pmf b := by
      have h1 : ∑ a ∈ fiber, (jointIidDist Q n).pmf (a, b) ≤
          ∑ a : Fin n → α, (jointIidDist Q n).pmf (a, b) :=
        Finset.sum_le_univ_sum_of_nonneg fun a => (jointIidDist Q n).nonneg (a, b)
      have h2 : ∑ a : Fin n → α, (jointIidDist Q n).pmf (a, b) = (iidDist Q.snd n).pmf b := by
        simp only [jointIidDist, iidDist, ProbDist.snd]
        exact (Fintype.prod_sum (fun i a => Q.pmf (a, b i))).symm
      linarith
    have hcard_mul : (fiber.card : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Q + ε'))) ≤
        (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Q.snd - ε'))) := by
      calc (fiber.card : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Q + ε')))
          = ∑ _a ∈ fiber, (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Q + ε'))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ fiber, (jointIidDist Q n).pmf (a, b) := Finset.sum_le_sum hlo
        _ ≤ (iidDist Q.snd n).pmf b := hsum_le
        _ ≤ (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Q.snd - ε'))) := hb_hi
    have hpos : 0 < (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy Q + ε'))) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hdiv := (le_div_iff₀ hpos).mpr hcard_mul
    refine le_trans hdiv ?_
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    apply le_of_eq
    congr 1
    unfold condEntropy
    ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change (fiber.card : ℝ) ≤ _
    rw [hne, Finset.card_empty, Nat.cast_zero]
    exact le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)

/-! ### Single-letter stochastic auxiliary realization (`m = 1`) -/

set_option maxHeartbeats 800000 in
/-- **Lemma 1 (`m = 1` base case)**: Every unbinned single-auxiliary point
    `(H(X | U), H(Y₁ | U), ..., H(Y_m | U))` for `U - X - Y` lies in `kSourceRegion P`. -/
theorem stoch_realize_one {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    {U : Type} [Fintype U] (Q : Channel X U) :
    singleAuxPoint P Q ∈ kSourceRegion P := by
  classical
  have ⟨t₀⟩ := probDist_nonempty P
  have _ : Nonempty X := ⟨t₀.1⟩
  have _ : ∀ j, Nonempty (Y j) := fun j => ⟨t₀.2 j⟩
  have ⟨u₀⟩ := probDist_nonempty (Q t₀.1)
  have _ : Nonempty U := ⟨u₀⟩
  let J := coupleAux P Q
  let Qxu : ProbDist (X × U) := J.map (fun t => (t.2.1, t.1))
  let Qxyu : ∀ j : Fin m, ProbDist (X × Y j × U) := fun j =>
    J.map (fun t => (t.2.1, t.2.2 j, t.1))
  let Qyu : ∀ j : Fin m, ProbDist (Y j × U) := fun j =>
    J.map (fun t => (t.2.2 j, t.1))
  let Qx_yu : ∀ j : Fin m, ProbDist (X × (Y j × U)) := fun j =>
    J.map (fun t => (t.2.1, (t.2.2 j, t.1)))
  -- Show membership in closure (kSourceSet P) via Metric.mem_closure_iff
  unfold kSourceRegion
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- Set alphabet log bound L ≥ 1 and entropy scale Hscale ≥ 1
  let L : ℝ := 1 + log2 (Fintype.card X : ℝ) + ∑ j : Fin m, log2 (Fintype.card (Y j) : ℝ)
  have hL_ge1 : 1 ≤ L := by
    have hX : 0 ≤ log2 (Fintype.card X : ℝ) :=
      div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) (Real.log_pos (by norm_num)).le
    have hY : 0 ≤ ∑ j : Fin m, log2 (Fintype.card (Y j) : ℝ) :=
      Finset.sum_nonneg fun j _ =>
        div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) (Real.log_pos (by norm_num)).le
    dsimp only [L]; linarith
  let Hscale : ℝ := 1 + shannonEntropy Qxu + shannonEntropy Qxu.fst + shannonEntropy Qxu.snd +
    ∑ j : Fin m, (shannonEntropy (Qxyu j) + shannonEntropy (Qyu j) +
      shannonEntropy (Qyu j).fst + shannonEntropy (Qyu j).snd +
      shannonEntropy (Qx_yu j) + shannonEntropy (Qx_yu j).fst + shannonEntropy (Qx_yu j).snd)
  have hHscale_ge1 : 1 ≤ Hscale := by
    have h1 := InfoTheory.Bridge.shannonEntropy_nonneg Qxu
    have h2 := InfoTheory.Bridge.shannonEntropy_nonneg Qxu.fst
    have h3 := InfoTheory.Bridge.shannonEntropy_nonneg Qxu.snd
    have h4 : 0 ≤ ∑ j : Fin m, (shannonEntropy (Qxyu j) + shannonEntropy (Qyu j) +
        shannonEntropy (Qyu j).fst + shannonEntropy (Qyu j).snd +
        shannonEntropy (Qx_yu j) + shannonEntropy (Qx_yu j).fst + shannonEntropy (Qx_yu j).snd) :=
      Finset.sum_nonneg fun j _ => by
        linarith [InfoTheory.Bridge.shannonEntropy_nonneg (Qxyu j),
          InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j),
          InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j).fst,
          InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j).snd,
          InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j),
          InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j).fst,
          InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j).snd]
    dsimp only [Hscale]; linarith
  -- Choose small parameters η > 0, δ > 0 so that all error terms are < ε
  let δ : ℝ := ε / (8 * L)
  have hδ_pos : 0 < δ := by positivity
  let η : ℝ := ε / (64 * Hscale)
  have hη_pos : 0 < η := by positivity
  let ε' : ℝ := 2 * η * Hscale
  have hε'_pos : 0 < ε' := by positivity
  have hε'_eq : ε' = ε / 32 := by
    dsimp only [ε', η]
    have hne : Hscale ≠ 0 := by linarith
    field_simp [hne]; ring
  let R : ℝ := mutualInfo Qxu + 4 * ε'
  -- Step 1: Large N so that:
  -- (i) strongTypicalSet Qxu N η has probability ≥ 1 - δ / 2
  -- (ii) exp(-M * 2^(-N (I(X;U) + 3 ε'))) ≤ δ / 2
  -- (iii) Markov lemma failure prob for each j is ≤ δ
  -- (iv) 2 / N ≤ ε / 8 and 2^(N R) ≥ 2
  obtain ⟨N₁, hN₁⟩ := InfoTheory.Bridge.strongTypicalSet_prob_tendsto_one Qxu hη_pos (half_pos hδ_pos)
  -- For (ii), exp(-M * 2^(-N (I + 3 ε'))) ≤ δ / 2 when N is large enough.
  -- Since R = I + 4 ε', M = max 1 ⌊2^(N R)⌋ ≥ (1/2) 2^(N R) once 2^(N R) ≥ 2,
  -- so M * 2^(-N (I + 3 ε')) ≥ (1/2) 2^(N ε') ≥ (1/2) (1 + N ε' ln 2).
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Cmarkov : ℝ := ∑ j : Fin m, ∑ t : X × Y j × U, if 0 < (Qxyu j).pmf t then 1 / (Qxyu j).pmf t ^ 2 else 0
  have hCmarkov_nn : 0 ≤ Cmarkov :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun t _ => by split_ifs <;> positivity
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max (max (16 / ε) (2 / (ε' * Real.log 2)))
    (max ((2 * Real.log (2 / δ) + 4) / (ε' * Real.log 2)) (Cmarkov / (δ * η ^ 2) + 1)))
  let N := max 1 (max N₁ N₂)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ge_N1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN_ge_N2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hN_gt : max (max (16 / ε) (2 / (ε' * Real.log 2)))
      (max ((2 * Real.log (2 / δ) + 4) / (ε' * Real.log 2)) (Cmarkov / (δ * η ^ 2) + 1)) < (N : ℝ) :=
    lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hN_ge_N2)
  -- Define S := preimage of strongTypicalSet Qxu N η under zipEquiv
  let S : Finset ((Fin N → X) × (Fin N → U)) :=
    Finset.univ.filter fun xu => zipEquiv X U N xu ∈ strongTypicalSet Qxu N η
  have hS_sub : S ⊆ jointTypicalSet Qxu N ε' := by
    intro xu hxu
    have hmem : zipEquiv X U N xu ∈ strongTypicalSet Qxu N η := (Finset.mem_filter.mp hxu).2
    have hsumY_nn : 0 ≤ ∑ j : Fin m, (shannonEntropy (Qxyu j) + shannonEntropy (Qyu j) +
        shannonEntropy (Qyu j).fst + shannonEntropy (Qyu j).snd +
        shannonEntropy (Qx_yu j) + shannonEntropy (Qx_yu j).fst + shannonEntropy (Qx_yu j).snd) :=
      Finset.sum_nonneg fun j _ => by
        linarith [InfoTheory.Bridge.shannonEntropy_nonneg (Qxyu j),
          InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j),
          InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j).fst,
          InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j).snd,
          InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j),
          InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j).fst,
          InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j).snd]
    have h1 : shannonEntropy Qxu.fst ≤ Hscale := by
      dsimp only [Hscale]
      linarith [InfoTheory.Bridge.shannonEntropy_nonneg Qxu, InfoTheory.Bridge.shannonEntropy_nonneg Qxu.snd]
    have h2 : shannonEntropy Qxu.snd ≤ Hscale := by
      dsimp only [Hscale]
      linarith [InfoTheory.Bridge.shannonEntropy_nonneg Qxu, InfoTheory.Bridge.shannonEntropy_nonneg Qxu.fst]
    have h3 : shannonEntropy Qxu ≤ Hscale := by
      dsimp only [Hscale]
      linarith [InfoTheory.Bridge.shannonEntropy_nonneg Qxu.fst, InfoTheory.Bridge.shannonEntropy_nonneg Qxu.snd]
    refine InfoTheory.Bridge.strongTypicalSet_mem_jointTypicalSet Qxu hN1 hη_pos.le ?_ ?_ ?_ hmem
    · dsimp only [ε']; nlinarith
    · dsimp only [ε']; nlinarith
    · dsimp only [ε']; nlinarith
  -- Apply covering_lemma_subset to Qxu, N, M, S
  let M : ℕ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((N : ℝ) * R)))
  have hM_ge1 : 1 ≤ M := Nat.le_max_left _ _
  have hcov := InfoTheory.Bridge.covering_lemma_subset Qxu N M hε'_pos.le S hS_sub
  -- Bound the two RHS terms of hcov by δ/2 each
  have hterm1 : 1 - ∑ xy ∈ S, (jointIidDist Qxu N).pmf xy ≤ δ / 2 := by
    have hprob := hN₁ N hN_ge_N1
    have hsum_eq : ∑ xy ∈ S, (jointIidDist Qxu N).pmf xy =
        ∑ z ∈ strongTypicalSet Qxu N η, (iidDist Qxu N).pmf z := by
      refine Finset.sum_bij (fun xy _ => zipEquiv X U N xy) ?_ ?_ ?_ ?_
      · intro xy hxy; exact (Finset.mem_filter.mp hxy).2
      · intro a₁ _ a₂ _ h; exact (zipEquiv X U N).injective h
      · intro z hz
        refine ⟨(zipEquiv X U N).symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa using hz
        · simp
      · intro xy _; rfl
    rw [hsum_eq]
    linarith [hprob]
  have hpow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * R) := by
    have hNR : 1 ≤ (N : ℝ) * R := by
      have hmi : 0 ≤ mutualInfo Qxu := InfoTheory.Bridge.mutualInfo_nonneg Qxu
      have hNε : 2 / (ε' * Real.log 2) < (N : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN_gt
      have h1 : 2 < (N : ℝ) * (ε' * Real.log 2) := (div_lt_iff₀ (by positivity)).mp hNε
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have hNe : 2 < (N : ℝ) * ε' := by nlinarith
      dsimp only [R]; nlinarith
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((N : ℝ) * R) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hNR
  have hM_ge_half : (2 : ℝ) ^ ((N : ℝ) * R) / 2 ≤ (M : ℝ) := by
    have hfl : (2 : ℝ) ^ ((N : ℝ) * R) - 1 < (Nat.floor ((2 : ℝ) ^ ((N : ℝ) * R)) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hMge : (Nat.floor ((2 : ℝ) ^ ((N : ℝ) * R)) : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr (Nat.le_max_right _ _)
    linarith
  have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * R) := by
    have hfl : (Nat.floor ((2 : ℝ) ^ ((N : ℝ) * R)) : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * R) :=
      Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
    dsimp only [M]
    change ((max 1 (Nat.floor ((2 : ℝ) ^ ((N : ℝ) * R))) : ℕ) : ℝ) ≤ _
    rcases le_total 1 (Nat.floor ((2 : ℝ) ^ ((N : ℝ) * R))) with h | h
    · rw [max_eq_right h]; exact hfl
    · rw [max_eq_left h]; norm_num; linarith
  have hterm2 : Real.exp (-((M : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * (mutualInfo Qxu + 3 * ε'))))) ≤ δ / 2 := by
    have hexp_ge : Real.log (2 / δ) ≤ (M : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * (mutualInfo Qxu + 3 * ε'))) := by
      have hprod_ge : (2 : ℝ) ^ ((N : ℝ) * ε') / 2 ≤
          (M : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * (mutualInfo Qxu + 3 * ε'))) := by
        have hpos2 : 0 < (2 : ℝ) ^ (-((N : ℝ) * (mutualInfo Qxu + 3 * ε'))) :=
          Real.rpow_pos_of_pos (by norm_num) _
        calc (2 : ℝ) ^ ((N : ℝ) * ε') / 2
            = ((2 : ℝ) ^ ((N : ℝ) * R) / 2) * (2 : ℝ) ^ (-((N : ℝ) * (mutualInfo Qxu + 3 * ε'))) := by
              rw [div_mul_eq_mul_div, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 2; dsimp only [R]; ring
          _ ≤ (M : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * (mutualInfo Qxu + 3 * ε'))) :=
              mul_le_mul_of_nonneg_right hM_ge_half hpos2.le
      have h2pow : 1 + (N : ℝ) * ε' * Real.log 2 ≤ (2 : ℝ) ^ ((N : ℝ) * ε') := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
        have := Real.add_one_le_exp ((N : ℝ) * ε' * Real.log 2)
        linarith
      have hNbig : (2 * Real.log (2 / δ) + 4) / (ε' * Real.log 2) < (N : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN_gt
      have hmul := (div_lt_iff₀ (by positivity : 0 < ε' * Real.log 2)).mp hNbig
      linarith
    have hδ2_pos : 0 < δ / 2 := half_pos hδ_pos
    rw [Real.exp_neg]
    calc (Real.exp ((M : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * (mutualInfo Qxu + 3 * ε')))))⁻¹
        ≤ (Real.exp (Real.log (2 / δ)))⁻¹ :=
          inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hexp_ge)
      _ = (2 / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = δ / 2 := by rw [inv_div]
  have hcov_le : ∑ C : Fin M → Fin N → U, (codebookDist Qxu.snd N M).pmf C *
      (∑ x : Fin N → X, (iidDist Qxu.fst N).pmf x *
        (if ∀ m : Fin M, (x, C m) ∉ S then (1 : ℝ) else 0)) ≤ δ := by
    linarith
  -- Step 2: By averaging, extract a deterministic codebook C* with uncovered probability ≤ δ.
  have hC_exists : ∃ C : Fin M → Fin N → U,
      (∑ x : Fin N → X, (iidDist Qxu.fst N).pmf x *
        (if ∀ m : Fin M, (x, C m) ∉ S then (1 : ℝ) else 0)) ≤ δ := by
    by_contra hall
    push Not at hall
    have hstrict : δ < ∑ C : Fin M → Fin N → U, (codebookDist Qxu.snd N M).pmf C *
        (∑ x : Fin N → X, (iidDist Qxu.fst N).pmf x *
          (if ∀ m : Fin M, (x, C m) ∉ S then (1 : ℝ) else 0)) := by
      have h1 : δ = ∑ C : Fin M → Fin N → U, (codebookDist Qxu.snd N M).pmf C * δ := by
        rw [← Finset.sum_mul, (codebookDist Qxu.snd N M).sum_one, one_mul]
      rw [h1]
      -- There exists at least one C with positive pmf
      obtain ⟨C₀, hC₀⟩ : ∃ C₀, 0 < (codebookDist Qxu.snd N M).pmf C₀ := by
        by_contra h0
        push Not at h0
        have hsum0 : ∑ C : Fin M → Fin N → U, (codebookDist Qxu.snd N M).pmf C = 0 :=
          Finset.sum_eq_zero fun C _ => le_antisymm (h0 C) ((codebookDist Qxu.snd N M).nonneg C)
        linarith [(codebookDist Qxu.snd N M).sum_one]
      exact Finset.sum_lt_sum
        (fun C _ => mul_le_mul_of_nonneg_left (hall C).le ((codebookDist Qxu.snd N M).nonneg C))
        ⟨C₀, Finset.mem_univ C₀, mul_lt_mul_of_pos_left (hall C₀) hC₀⟩
    linarith
  obtain ⟨C, hC_fail⟩ := hC_exists
  -- Step 3: Define the deterministic encoder f : (Fin N → X) → Fin (M + 1)
  let f : (Fin N → X) → Fin (M + 1) := fun x =>
    if h : ∃ m : Fin M, (x, C m) ∈ S then (Classical.choose h).castSucc else Fin.last M
  have hf_spec : ∀ x : Fin N → X,
      (∃ m : Fin M, (x, C m) ∈ S) →
      ∃ m : Fin M, f x = m.castSucc ∧ (x, C m) ∈ S := fun x h => by
    refine ⟨Classical.choose h, ?_, Classical.choose_spec h⟩
    simp [f, h]
  -- Marginal of Qxu.fst is P.fst
  have hQxu_fst : Qxu.fst = P.fst := by
    rw [map_pair_fst]
    have hc : J.map (fun t => t.2.1) = (J.map (fun t => (t.2.1, t.2.2))).fst := by
      rw [map_pair_fst]
    rw [hc, coupleAux_marg]
  have hPn_X : (prodDist P N).map (fun z i => (z i).1) = iidDist Qxu.fst N := by
    rw [prodDist_map_coord, ← fst_eq_map, ← hQxu_fst]; rfl
  -- Witness `kSourceTuple P N (M + 1) f ∈ kSourceSet P` and bound distance to `singleAuxPoint P Q`
  refine ⟨kSourceTuple P N (M + 1) f, ⟨N, M + 1, f, hN1, Nat.succ_pos M, rfl⟩, ?_⟩
  rw [dist_pi_lt_iff hε]
  -- Helper: upper bound on H(X^N | F) / N
  let Pn := prodDist P N
  have hHX_upper : condEntropy (Pn.map (fun z => (fun i => (z i).1, f (fun i => (z i).1)))) ≤
      (N : ℝ) * (condEntropy Qxu + 2 * ε') + 1 + δ * ((N : ℝ) * log2 (Fintype.card X : ℝ)) := by
    let PX := Pn.map (fun z => (fun i => (z i).1, f (fun i => (z i).1)))
    let EX : (Fin N → X) × Fin (M + 1) → Prop := fun xk =>
      ∃ m : Fin M, xk.2 = m.castSucc ∧ (xk.1, C m) ∈ S
    have hcardX : ∀ k : Fin (M + 1),
        ((Finset.univ.filter fun x : Fin N → X => EX (x, k)).card : ℝ) ≤
        (2 : ℝ) ^ ((N : ℝ) * (condEntropy Qxu + 2 * ε')) := by
      intro k
      by_cases hk : ∃ m : Fin M, k = m.castSucc
      · rcases hk with ⟨idx, rfl⟩
        refine jointTypical_fiber_card_le Qxu N hε'_pos.le (C idx) _ ?_
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, EX] at hx
        rcases hx with ⟨idx', hidx', hmem⟩
        have : idx' = idx := Fin.castSucc_injective M hidx'.symm
        subst this
        exact hS_sub hmem
      · have hempty : (Finset.univ.filter fun x : Fin N → X => EX (x, k)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x _ ⟨m, hm, _⟩; exact hk ⟨m, hm⟩
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        exact le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
    have hCge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * (condEntropy Qxu + 2 * ε')) := by
      have hexp : 0 ≤ (N : ℝ) * (condEntropy Qxu + 2 * ε') :=
        mul_nonneg hNpos.le (by linarith [InfoTheory.Bridge.condEntropy_nonneg Qxu])
      exact Real.one_le_rpow (by norm_num) hexp
    have hsplit := condEntropy_indicator_split PX EX hCge1 hcardX
    have hlogC : log2 ((2 : ℝ) ^ ((N : ℝ) * (condEntropy Qxu + 2 * ε'))) =
        (N : ℝ) * (condEntropy Qxu + 2 * ε') := by
      unfold log2
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), mul_div_cancel_right₀ _ hlog2_pos.ne']
    have hlogX : log2 (Fintype.card (Fin N → X) : ℝ) = (N : ℝ) * log2 (Fintype.card X : ℝ) := by
      have hcard : (Fintype.card (Fin N → X) : ℝ) = (Fintype.card X : ℝ) ^ N := by simp
      rw [hcard]; unfold log2; rw [Real.log_pow, mul_div_assoc]
    have hfailX : (∑ xk : (Fin N → X) × Fin (M + 1), if ¬ EX xk then PX.pmf xk else 0) ≤ δ := by
      have hPX_eq : PX = (iidDist Qxu.fst N).map (fun x => (x, f x)) := by
        dsimp only [PX]; rw [← hPn_X, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hPX_eq]
      have hsum_push : (∑ xk : (Fin N → X) × Fin (M + 1),
            if ¬ EX xk then ((iidDist Qxu.fst N).map (fun x => (x, f x))).pmf xk else 0) =
          ∑ x : Fin N → X, (iidDist Qxu.fst N).pmf x * (if ¬ EX (x, f x) then (1 : ℝ) else 0) := by
        rw [sum_ite_not_map]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [hsum_push]
      refine le_trans (Finset.sum_le_sum fun x _ => ?_) hC_fail
      refine mul_le_mul_of_nonneg_left ?_ ((iidDist Qxu.fst N).nonneg x)
      by_cases hex : ∃ m : Fin M, (x, C m) ∈ S
      · obtain ⟨m, hfm, hmem⟩ := hf_spec x hex
        have hEX : EX (x, f x) := ⟨m, hfm, hmem⟩
        rw [if_neg (not_not.mpr hEX)]
        split_ifs <;> norm_num
      · have hall : ∀ m : Fin M, (x, C m) ∉ S := fun m hm => hex ⟨m, hm⟩
        rw [if_pos hall]
        split_ifs <;> norm_num
    have hlogX_nn : 0 ≤ (N : ℝ) * log2 (Fintype.card X : ℝ) := by
      have : 0 ≤ log2 (Fintype.card X : ℝ) :=
        div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) hlog2_pos.le
      positivity
    rw [hlogC, hlogX] at hsplit
    nlinarith
  -- Helper: lower bound on H(X^N | F)
  have hHX_lower : (N : ℝ) * (condEntropy Qxu - 4 * ε') - 1 ≤
      condEntropy (Pn.map (fun z => (fun i => (z i).1, f (fun i => (z i).1)))) := by
    let PX := Pn.map (fun z => (fun i => (z i).1, f (fun i => (z i).1)))
    have hH_ge : shannonEntropy PX.fst - shannonEntropy PX.snd ≤ condEntropy PX := by
      unfold condEntropy
      have hle : shannonEntropy PX.fst ≤ shannonEntropy PX := by
        rw [fst_eq_map]; exact InfoTheory.Bridge.shannonEntropy_map_le Prod.fst PX
      linarith
    have hfst : shannonEntropy PX.fst = (N : ℝ) * shannonEntropy Qxu.fst := by
      rw [map_pair_fst, hPn_X]
      exact shannonEntropy_prodDist Qxu.fst N
    have hsnd : shannonEntropy PX.snd ≤ (N : ℝ) * R + 1 := by
      have h1 := InfoTheory.Bridge.shannonEntropy_le_log2_card PX.snd
      have hcard : (Fintype.card (Fin (M + 1)) : ℝ) = (M : ℝ) + 1 := by simp
      rw [hcard] at h1
      have hM1 : (M : ℝ) + 1 ≤ (2 : ℝ) ^ ((N : ℝ) * R + 1) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        linarith [hM_le, hpow_ge2]
      have hlog : log2 ((M : ℝ) + 1) ≤ (N : ℝ) * R + 1 := by
        have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        calc log2 ((M : ℝ) + 1) ≤ log2 ((2 : ℝ) ^ ((N : ℝ) * R + 1)) := by
              unfold log2; exact div_le_div_of_nonneg_right (Real.log_le_log hpos hM1) hlog2_pos.le
          _ = (N : ℝ) * R + 1 := by
              unfold log2
              rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), mul_div_cancel_right₀ _ hlog2_pos.ne']
      linarith
    have hmi_eq : shannonEntropy Qxu.fst - mutualInfo Qxu = condEntropy Qxu := by
      rw [mutualInfo_eq_fst_sub_condEntropy]; ring
    dsimp only [R] at hsnd
    nlinarith
  -- Now prove coordinatewise distance < ε for i = 0 and i = j.succ!
  intro i
  refine Fin.cases ?_ ?_ i
  · -- Coordinate 0: |H(X^N | F)/N - H(X | U)| < ε
    simp only [kSourceTuple, singleAuxPoint, Fin.cases_zero, Real.dist_eq]
    have hNbig1 : 16 / ε < (N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN_gt
    have h1N : 1 / (N : ℝ) < ε / 16 := by
      rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 16)]
      have := (div_lt_iff₀ hε).mp hNbig1
      linarith
    have hδL : δ * log2 (Fintype.card X : ℝ) ≤ ε / 8 := by
      have hle : log2 (Fintype.card X : ℝ) ≤ L := by
        have hY : 0 ≤ ∑ j : Fin m, log2 (Fintype.card (Y j) : ℝ) :=
          Finset.sum_nonneg fun j _ =>
            div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) hlog2_pos.le
        dsimp only [L]; linarith
      calc δ * log2 (Fintype.card X : ℝ) ≤ δ * L := mul_le_mul_of_nonneg_left hle hδ_pos.le
        _ = ε / 8 := by dsimp only [δ]; field_simp [(show L ≠ 0 by linarith)]
    have hQxu_eq : condEntropy (J.map (fun t => (t.2.1, t.1))) = condEntropy Qxu := rfl
    rw [hQxu_eq]
    have h1N' : 1 < (N : ℝ) * (ε / 16) := by
      have := (div_lt_iff₀ hNpos).mp h1N; linarith
    have hup_div : condEntropy (Pn.map (fun z => (fun i => (z i).1, f (fun i => (z i).1)))) / (N : ℝ) <
        condEntropy Qxu + ε := by
      rw [div_lt_iff₀ hNpos]; nlinarith [hHX_upper, hε'_eq, hδL]
    have hlo_div : condEntropy Qxu - ε <
        condEntropy (Pn.map (fun z => (fun i => (z i).1, f (fun i => (z i).1)))) / (N : ℝ) := by
      rw [lt_div_iff₀ hNpos]; nlinarith [hHX_lower, hε'_eq]
    rw [abs_lt]
    constructor <;> linarith
  · -- Coordinate j.succ: |H(Y_j^N | F)/N - H(Y_j | U)| < ε
    intro j
    simp only [kSourceTuple, singleAuxPoint, Fin.cases_succ, Real.dist_eq]
    -- Use Markov lemma on Qxyu j to show failure prob of strongTypicalSet (Qxyu j) N (2η) is ≤ 2δ!
    have hmarkov_j : condMutualInfo ((Qxyu j).map (fun t => (t.2.2, t.2.1, t.1))) = 0 := by
      rw [InfoTheory.Bridge.condMutualInfo_eq_zero_iff]
      apply ProbDist.ext_pmf
      funext ⟨u, yj, x⟩
      -- Compute pmfs directly from coupleAux P Q
      have hP_xy : (P.map (fun t => (t.1, t.2 j))).fst = P.fst := by
        rw [map_pair_fst, fst_eq_map]
      have hm1 : ((Qxyu j).map (fun t => (t.2.2, t.2.1, t.1))).pmf (u, yj, x) =
          (P.map (fun t => (t.1, t.2 j))).pmf (x, yj) * (Q x).pmf u := by
        dsimp only [Qxyu, J]
        rw [InfoTheory.Bridge.map_comp_eq]
        simp only [ProbDist.map, coupleAux, Function.comp_def]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun xy _ => ?_
          rcases xy with ⟨x', y'⟩
          by_cases h : (x', y' j) = (x, yj)
          · have hx : x' = x := (Prod.mk.inj h).1
            have hy : y' j = yj := (Prod.mk.inj h).2
            simp [hx, hy]
          · have hne : (u, y' j, x') ≠ (u, yj, x) := fun h' => by
              apply h; exact Prod.ext (Prod.mk.inj (Prod.mk.inj h').2).2 (Prod.mk.inj (Prod.mk.inj h').2).1
            simp [h, hne]
        · intro u' _ hne
          exact Finset.sum_eq_zero fun xy _ => by
            have : (u', xy.2 j, xy.1) ≠ (u, yj, x) := fun h => hne (Prod.mk.inj h).1
            simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hm2 : (((Qxyu j).map (fun t => (t.2.2, t.2.1, t.1))).map (fun t => t.2.2)).pmf x =
          P.fst.pmf x := by
        dsimp only [Qxyu]
        rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        have hc : J.map (fun t => t.2.1) = (J.map (fun t => (t.2.1, t.2.2))).fst := by rw [map_pair_fst]
        change (J.map (fun t => t.2.1)).pmf x = P.fst.pmf x
        rw [hc, coupleAux_marg]
      have hm3 : (((Qxyu j).map (fun t => (t.2.2, t.2.1, t.1))).map (fun t => (t.1, t.2.2))).pmf (u, x) =
          P.fst.pmf x * (Q x).pmf u := by
        dsimp only [Qxyu, J]
        rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        simp only [ProbDist.map, coupleAux, ProbDist.fst, Function.comp_def]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · simp only [↓reduceIte, ← Finset.sum_mul]
          · intro x' _ hne; exact Finset.sum_eq_zero fun y' _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u' _ hne; exact Finset.sum_eq_zero fun xy _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hm4 : (((Qxyu j).map (fun t => (t.2.2, t.2.1, t.1))).map (fun t => (t.2.1, t.2.2))).pmf (yj, x) =
          (P.map (fun t => (t.1, t.2 j))).pmf (x, yj) := by
        dsimp only [Qxyu]
        rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        have hc : J.map (fun t => (t.2.2 j, t.2.1)) =
            (J.map (fun t => (t.2.1, t.2.2))).map (fun xy => (xy.2 j, xy.1)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; rfl
        change (J.map (fun t => (t.2.2 j, t.2.1))).pmf (yj, x) = _
        rw [hc, coupleAux_marg]
        simp only [ProbDist.map]
        refine Finset.sum_congr rfl fun xy _ => ?_
        by_cases h : (xy.1, xy.2 j) = (x, yj)
        · have hx : xy.1 = x := (Prod.mk.inj h).1
          have hy : xy.2 j = yj := (Prod.mk.inj h).2
          simp [h, hx, hy]
        · have hne : (xy.2 j, xy.1) ≠ (yj, x) := fun h' =>
            h (Prod.ext (Prod.mk.inj h').2 (Prod.mk.inj h').1)
          simp [h, hne]
      unfold condIndepDist
      dsimp only
      rw [hm1, hm2, hm3, hm4]
      by_cases hx : P.fst.pmf x = 0
      · have hP0 : (P.map (fun t => (t.1, t.2 j))).pmf (x, yj) = 0 := by
          have hle : (P.map (fun t => (t.1, t.2 j))).pmf (x, yj) ≤ (P.map (fun t => (t.1, t.2 j))).fst.pmf x :=
            Finset.single_le_sum (fun y' _ => (P.map _).nonneg (x, y')) (Finset.mem_univ yj)
          rw [hP_xy, hx] at hle
          exact le_antisymm hle ((P.map _).nonneg _)
        simp [hx, hP0]
      · have hxpos : 0 < P.fst.pmf x := lt_of_le_of_ne (P.fst.nonneg x) (Ne.symm hx)
        rw [if_neg hx]
        field_simp [hxpos.ne']
    -- Probability that (X^N, Y_j^N, C(f(X^N))) is NOT strongly (2η)-typical is ≤ 2δ!
    let GoodJ : (Fin N → X) × (Fin N → Y j) → Prop := fun xy =>
      ∃ m : Fin M, f xy.1 = m.castSucc ∧
        (fun i => (xy.1 i, xy.2 i, C m i)) ∈ strongTypicalSet (Qxyu j) N (2 * η)
    have hfail_GoodJ : (∑ z : Fin N → X × (∀ k : Fin m, Y k),
        if ¬ GoodJ (fun i => (z i).1, fun i => (z i).2 j) then Pn.pmf z else 0) ≤ 2 * δ := by
      -- Push Pn to (X^N, Y_j^N) = jointIidDist P_xy_j N
      let Pxyj : ProbDist (X × Y j) := P.map (fun t => (t.1, t.2 j))
      have hQxyj_eq : (Qxyu j).map (fun t => (t.1, t.2.1)) = Pxyj := by
        dsimp only [Qxyu, Pxyj]
        rw [InfoTheory.Bridge.map_comp_eq]
        have hc : J.map (fun t => (t.2.1, t.2.2 j)) =
            (J.map (fun t => (t.2.1, t.2.2))).map (fun xy => (xy.1, xy.2 j)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; rfl
        change J.map (fun t => (t.2.1, t.2.2 j)) = _
        rw [hc, coupleAux_marg]
      have hQxu_eq : (Qxyu j).map (fun t => (t.1, t.2.2)) = Qxu := by
        dsimp only [Qxyu, Qxu]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hPxyj_fst : Pxyj.fst = Qxu.fst := by
        rw [hQxu_fst]; dsimp only [Pxyj]; rw [map_pair_fst, fst_eq_map]
      have hpush : (∑ z : Fin N → X × (∀ k : Fin m, Y k),
            if ¬ GoodJ (fun i => (z i).1, fun i => (z i).2 j) then Pn.pmf z else 0) =
          ∑ xy : (Fin N → X) × (Fin N → Y j),
            if ¬ GoodJ xy then (jointIidDist Pxyj N).pmf xy else 0 := by
        have hmap : Pn.map (fun z => (fun i => (z i).1, fun i => (z i).2 j)) = jointIidDist Pxyj N := by
          have hc : Pn.map (fun z => (fun i => (z i).1, fun i => (z i).2 j)) =
              (prodDist Pxyj N).map (fun w => (fun i => (w i).1, fun i => (w i).2)) := by
            dsimp only [Pn, Pxyj]; rw [← prodDist_map_coord, InfoTheory.Bridge.map_comp_eq]; rfl
          rw [hc]
          apply ProbDist.ext_pmf
          funext xy
          simp only [ProbDist.map, jointIidDist, prodDist]
          rw [Finset.sum_eq_single (fun i => (xy.1 i, xy.2 i))]
          · simp
          · intro w _ hne
            have : (fun i => (w i).1, fun i => (w i).2) ≠ xy := fun h => hne (funext fun i =>
              Prod.ext (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.snd h) i))
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← hmap]
        exact (sum_ite_not_map Pn (fun z => (fun i => (z i).1, fun i => (z i).2 j)) GoodJ).symm
      rw [hpush, Fintype.sum_prod_type]
      -- Split over x according to whether ∃ m, (x, C m) ∈ S
      have hterm : ∀ x : Fin N → X,
          (∑ y : Fin N → Y j, if ¬ GoodJ (x, y) then (jointIidDist Pxyj N).pmf (x, y) else 0) ≤
          (iidDist Qxu.fst N).pmf x *
            ((if ∀ m : Fin M, (x, C m) ∉ S then (1 : ℝ) else 0) + δ) := by
        intro x
        by_cases hex : ∃ m : Fin M, (x, C m) ∈ S
        · obtain ⟨idx, hfm, hmem⟩ := hf_spec x hex
          have hnotall : ¬ (∀ idx : Fin M, (x, C idx) ∉ S) := fun h => h idx hmem
          rw [if_neg hnotall, zero_add]
          have hxu_st : (fun i => (x i, C idx i)) ∈ strongTypicalSet ((Qxyu j).map (fun t => (t.1, t.2.2))) N η := by
            rw [hQxu_eq]; exact (Finset.mem_filter.mp hmem).2
          have hml := InfoTheory.Bridge.markov_lemma (Qxyu j) hmarkov_j hN1 hη_pos.le
            (show η < 2 * η by linarith) hxu_st
          rw [hQxyj_eq] at hml
          -- Bound each y term using jointIidDist_eq_fst_mul_condChannelPower
          have hsum_y : (∑ y : Fin N → Y j, if ¬ GoodJ (x, y) then (jointIidDist Pxyj N).pmf (x, y) else 0) ≤
              (iidDist Pxyj.fst N).pmf x *
              (∑ y : Fin N → Y j, ((condChannelOfJoint Pxyj).power N).trans x y *
                (if (fun i => (x i, y i, C idx i)) ∉ strongTypicalSet (Qxyu j) N (2 * η) then (1 : ℝ) else 0)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun y _ => ?_
            rw [InfoTheory.Bridge.jointIidDist_eq_fst_mul_condChannelPower Pxyj N x y]
            by_cases hst : (fun i => (x i, y i, C idx i)) ∈ strongTypicalSet (Qxyu j) N (2 * η)
            · have hG : GoodJ (x, y) := ⟨idx, hfm, hst⟩
              rw [if_neg (not_not.mpr hG), if_neg (not_not.mpr hst), mul_zero, mul_zero]
            · rw [if_pos hst, mul_one]
              by_cases hG : GoodJ (x, y)
              · rw [if_neg (not_not.mpr hG)]
                exact mul_nonneg ((iidDist Pxyj.fst N).nonneg x)
                  (((condChannelOfJoint Pxyj).power N).nonneg x y)
              · rw [if_pos hG]
          have hml_le_δ : (∑ t : X × Y j × U, if 0 < (Qxyu j).pmf t then 1 / (Qxyu j).pmf t ^ 2 else 0) /
              ((N : ℝ) * (2 * η - η) ^ 2) ≤ δ := by
            have hCj : (∑ t : X × Y j × U, if 0 < (Qxyu j).pmf t then 1 / (Qxyu j).pmf t ^ 2 else 0) ≤ Cmarkov :=
              Finset.single_le_sum (f := fun k : Fin m =>
                  ∑ t : X × Y k × U, if 0 < (Qxyu k).pmf t then 1 / (Qxyu k).pmf t ^ 2 else 0)
                (fun k _ => Finset.sum_nonneg fun t _ => by split_ifs <;> positivity)
                (Finset.mem_univ j)
            have hNmk : Cmarkov / (δ * η ^ 2) + 1 < (N : ℝ) :=
              lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN_gt
            have h2η : 2 * η - η = η := by ring
            rw [h2η, div_le_iff₀ (by positivity : 0 < (N : ℝ) * η ^ 2)]
            have hmul := (div_lt_iff₀ (by positivity : 0 < δ * η ^ 2)).mp (by linarith : Cmarkov / (δ * η ^ 2) < (N : ℝ))
            nlinarith
          rw [hPxyj_fst] at hsum_y
          exact le_trans hsum_y (mul_le_mul_of_nonneg_left (le_trans hml hml_le_δ) ((iidDist Qxu.fst N).nonneg x))
        · have hall : ∀ idx : Fin M, (x, C idx) ∉ S := fun idx hm => hex ⟨idx, hm⟩
          rw [if_pos hall]
          have hle1 : (∑ y : Fin N → Y j, if ¬ GoodJ (x, y) then (jointIidDist Pxyj N).pmf (x, y) else 0) ≤
              (iidDist Qxu.fst N).pmf x := by
            have h1 : (∑ y : Fin N → Y j, if ¬ GoodJ (x, y) then (jointIidDist Pxyj N).pmf (x, y) else 0) ≤
                ∑ y : Fin N → Y j, (jointIidDist Pxyj N).pmf (x, y) :=
              Finset.sum_le_sum fun y _ => by
                by_cases hG : ¬ GoodJ (x, y)
                · rw [if_pos hG]
                · rw [if_neg hG]; exact (jointIidDist Pxyj N).nonneg _
            have h2 : ∑ y : Fin N → Y j, (jointIidDist Pxyj N).pmf (x, y) = (iidDist Pxyj.fst N).pmf x := by
              simp only [jointIidDist, iidDist, ProbDist.fst]
              exact (Fintype.prod_sum (fun i y => Pxyj.pmf (x i, y))).symm
            rw [hPxyj_fst] at h2; linarith
          have hδ_nn : 0 ≤ δ := hδ_pos.le
          nlinarith [(iidDist Qxu.fst N).nonneg x]
      calc (∑ x : Fin N → X, ∑ y : Fin N → Y j, if ¬ GoodJ (x, y) then (jointIidDist Pxyj N).pmf (x, y) else (0 : ℝ))
          ≤ ∑ x : Fin N → X, (iidDist Qxu.fst N).pmf x *
              ((if ∀ m : Fin M, (x, C m) ∉ S then (1 : ℝ) else 0) + δ) :=
            Finset.sum_le_sum fun x _ => hterm x
        _ = (∑ x : Fin N → X, (iidDist Qxu.fst N).pmf x * (if ∀ m : Fin M, (x, C m) ∉ S then (1 : ℝ) else 0)) +
            (∑ x : Fin N → X, (iidDist Qxu.fst N).pmf x) * δ := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        _ ≤ δ + 1 * δ := by rw [(iidDist Qxu.fst N).sum_one]; linarith [hC_fail]
        _ = 2 * δ := by ring
    -- Apply condEntropy_indicator_split to (Y_j^N, F) and (X^N, (Y_j^N, F))!
    have hHY_upper : condEntropy (Pn.map (fun z => (fun i => (z i).2 j, f (fun i => (z i).1)))) ≤
        (N : ℝ) * (condEntropy (Qyu j) + 2 * ε') + 1 + (2 * δ) * ((N : ℝ) * log2 (Fintype.card (Y j) : ℝ)) := by
      let PY := Pn.map (fun z => (fun i => (z i).2 j, f (fun i => (z i).1)))
      let EY : (Fin N → Y j) × Fin (M + 1) → Prop := fun yk =>
        ∃ m : Fin M, yk.2 = m.castSucc ∧ (yk.1, C m) ∈ jointTypicalSet (Qyu j) N ε'
      have hcardY : ∀ k : Fin (M + 1),
          ((Finset.univ.filter fun y : Fin N → Y j => EY (y, k)).card : ℝ) ≤
          (2 : ℝ) ^ ((N : ℝ) * (condEntropy (Qyu j) + 2 * ε')) := by
        intro k
        by_cases hk : ∃ m : Fin M, k = m.castSucc
        · rcases hk with ⟨idx, rfl⟩
          refine jointTypical_fiber_card_le (Qyu j) N hε'_pos.le (C idx) _ ?_
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, EY] at hy
          rcases hy with ⟨idx', hidx', hmem⟩
          have : idx' = idx := Fin.castSucc_injective M hidx'.symm
          subst this; exact hmem
        · have hempty : (Finset.univ.filter fun y : Fin N → Y j => EY (y, k)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro y _ ⟨m, hm, _⟩; exact hk ⟨m, hm⟩
          rw [hempty, Finset.card_empty, Nat.cast_zero]
          exact le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
      have hCge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * (condEntropy (Qyu j) + 2 * ε')) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg hNpos.le (by linarith [InfoTheory.Bridge.condEntropy_nonneg (Qyu j)]))
      have hsplit := condEntropy_indicator_split PY EY hCge1 hcardY
      have hlogC : log2 ((2 : ℝ) ^ ((N : ℝ) * (condEntropy (Qyu j) + 2 * ε'))) =
          (N : ℝ) * (condEntropy (Qyu j) + 2 * ε') := by
        unfold log2; rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), mul_div_cancel_right₀ _ hlog2_pos.ne']
      have hlogY : log2 (Fintype.card (Fin N → Y j) : ℝ) = (N : ℝ) * log2 (Fintype.card (Y j) : ℝ) := by
        have hcard : (Fintype.card (Fin N → Y j) : ℝ) = (Fintype.card (Y j) : ℝ) ^ N := by simp
        rw [hcard]; unfold log2; rw [Real.log_pow, mul_div_assoc]
      have hfailY : (∑ yk : (Fin N → Y j) × Fin (M + 1), if ¬ EY yk then PY.pmf yk else 0) ≤ 2 * δ := by
        have hpushY : (∑ yk : (Fin N → Y j) × Fin (M + 1), if ¬ EY yk then PY.pmf yk else 0) =
            ∑ z : Fin N → X × (∀ k : Fin m, Y k),
              if ¬ EY (fun i => (z i).2 j, f (fun i => (z i).1)) then Pn.pmf z else 0 :=
          sum_ite_not_map Pn (fun z => (fun i => (z i).2 j, f (fun i => (z i).1))) EY
        rw [hpushY]
        refine le_trans (Finset.sum_le_sum fun z _ => ?_) hfail_GoodJ
        by_cases hG : GoodJ (fun i => (z i).1, fun i => (z i).2 j)
        · rcases hG with ⟨idx, hfm, hst⟩
          have hst_yu : zipEquiv (Y j) U N (fun i => (z i).2 j, C idx) ∈ strongTypicalSet (Qyu j) N (2 * η) := by
            have hmap := InfoTheory.Bridge.strongTypicalSet_map (Qxyu j) (fun t => (t.2.1, t.2.2)) N (2 * η) hst
            have hQeq : (Qxyu j).map (fun t => (t.2.1, t.2.2)) = Qyu j := by
              dsimp only [Qxyu, Qyu]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
            rw [hQeq] at hmap
            exact hmap
          have hjt : (fun i => (z i).2 j, C idx) ∈ jointTypicalSet (Qyu j) N ε' := by
            refine InfoTheory.Bridge.strongTypicalSet_mem_jointTypicalSet (Qyu j) hN1 (by positivity) ?_ ?_ ?_ hst_yu
            · have hle : shannonEntropy (Qyu j).fst ≤ Hscale := by
                have hsingle := Finset.single_le_sum (f := fun k : Fin m =>
                    shannonEntropy (Qxyu k) + shannonEntropy (Qyu k) +
                    shannonEntropy (Qyu k).fst + shannonEntropy (Qyu k).snd +
                    shannonEntropy (Qx_yu k) + shannonEntropy (Qx_yu k).fst + shannonEntropy (Qx_yu k).snd)
                  (fun k _ => by linarith [InfoTheory.Bridge.shannonEntropy_nonneg (Qxyu k),
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qyu k),
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qyu k).fst,
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qyu k).snd,
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu k),
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu k).fst,
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu k).snd]) (Finset.mem_univ j)
                dsimp only [Hscale]
                linarith [InfoTheory.Bridge.shannonEntropy_nonneg Qxu,
                  InfoTheory.Bridge.shannonEntropy_nonneg Qxu.fst,
                  InfoTheory.Bridge.shannonEntropy_nonneg Qxu.snd,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qxyu j),
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j),
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j).snd,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j),
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j).fst,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j).snd]
              exact mul_le_mul_of_nonneg_left hle (by positivity)
            · have hle : shannonEntropy (Qyu j).snd ≤ Hscale := by
                have hsingle := Finset.single_le_sum (f := fun k : Fin m =>
                    shannonEntropy (Qxyu k) + shannonEntropy (Qyu k) +
                    shannonEntropy (Qyu k).fst + shannonEntropy (Qyu k).snd +
                    shannonEntropy (Qx_yu k) + shannonEntropy (Qx_yu k).fst + shannonEntropy (Qx_yu k).snd)
                  (fun k _ => by linarith [InfoTheory.Bridge.shannonEntropy_nonneg (Qxyu k),
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qyu k),
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qyu k).fst,
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qyu k).snd,
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu k),
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu k).fst,
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu k).snd]) (Finset.mem_univ j)
                dsimp only [Hscale]
                linarith [InfoTheory.Bridge.shannonEntropy_nonneg Qxu,
                  InfoTheory.Bridge.shannonEntropy_nonneg Qxu.fst,
                  InfoTheory.Bridge.shannonEntropy_nonneg Qxu.snd,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qxyu j),
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j),
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j).fst,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j),
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j).fst,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j).snd]
              exact mul_le_mul_of_nonneg_left hle (by positivity)
            · have hle : shannonEntropy (Qyu j) ≤ Hscale := by
                have hsingle := Finset.single_le_sum (f := fun k : Fin m =>
                    shannonEntropy (Qxyu k) + shannonEntropy (Qyu k) +
                    shannonEntropy (Qyu k).fst + shannonEntropy (Qyu k).snd +
                    shannonEntropy (Qx_yu k) + shannonEntropy (Qx_yu k).fst + shannonEntropy (Qx_yu k).snd)
                  (fun k _ => by linarith [InfoTheory.Bridge.shannonEntropy_nonneg (Qxyu k),
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qyu k),
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qyu k).fst,
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qyu k).snd,
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu k),
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu k).fst,
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu k).snd]) (Finset.mem_univ j)
                dsimp only [Hscale]
                linarith [InfoTheory.Bridge.shannonEntropy_nonneg Qxu,
                  InfoTheory.Bridge.shannonEntropy_nonneg Qxu.fst,
                  InfoTheory.Bridge.shannonEntropy_nonneg Qxu.snd,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qxyu j),
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j).fst,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j).snd,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j),
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j).fst,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j).snd]
              exact mul_le_mul_of_nonneg_left hle (by positivity)
          have hEY : EY (fun i => (z i).2 j, f (fun i => (z i).1)) := ⟨idx, hfm, hjt⟩
          rw [if_neg (not_not.mpr hEY)]
          by_cases hG' : GoodJ (fun i => (z i).1, fun i => (z i).2 j)
          · rw [if_neg (not_not.mpr hG')]
          · rw [if_pos hG']; exact Pn.nonneg z
        · rw [if_pos hG]
          by_cases hEY : ¬ EY (fun i => (z i).2 j, f (fun i => (z i).1))
          · rw [if_pos hEY]
          · rw [if_neg hEY]; exact Pn.nonneg z
      have hlogY_nn : 0 ≤ (N : ℝ) * log2 (Fintype.card (Y j) : ℝ) :=
        mul_nonneg hNpos.le (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) hlog2_pos.le)
      rw [hlogC, hlogY] at hsplit
      have hmulY := mul_le_mul_of_nonneg_right hfailY hlogY_nn
      linarith
    -- Upper bound on H(X^N | Y_j^N, F)
    have hHXY_upper : condEntropy (Pn.map (fun z => (fun i => (z i).1, (fun i => (z i).2 j, f (fun i => (z i).1))))) ≤
        (N : ℝ) * (condEntropy (Qx_yu j) + 2 * ε') + 1 + (2 * δ) * ((N : ℝ) * log2 (Fintype.card X : ℝ)) := by
      let PXY := Pn.map (fun z => (fun i => (z i).1, (fun i => (z i).2 j, f (fun i => (z i).1))))
      let EXY : (Fin N → X) × ((Fin N → Y j) × Fin (M + 1)) → Prop := fun xyk =>
        ∃ m : Fin M, xyk.2.2 = m.castSucc ∧
          (xyk.1, fun i => (xyk.2.1 i, C m i)) ∈ jointTypicalSet (Qx_yu j) N ε'
      have hcardXY : ∀ yk : (Fin N → Y j) × Fin (M + 1),
          ((Finset.univ.filter fun x : Fin N → X => EXY (x, yk)).card : ℝ) ≤
          (2 : ℝ) ^ ((N : ℝ) * (condEntropy (Qx_yu j) + 2 * ε')) := by
        intro ⟨y, k⟩
        by_cases hk : ∃ idx : Fin M, k = idx.castSucc
        · rcases hk with ⟨idx, rfl⟩
          refine jointTypical_fiber_card_le (Qx_yu j) N hε'_pos.le (fun i => (y i, C idx i)) _ ?_
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, EXY] at hx
          rcases hx with ⟨idx', hidx', hmem⟩
          have : idx' = idx := Fin.castSucc_injective M hidx'.symm
          subst this; exact hmem
        · have hempty : (Finset.univ.filter fun x : Fin N → X => EXY (x, (y, k))) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro x _ ⟨idx, hidx, _⟩; exact hk ⟨idx, hidx⟩
          rw [hempty, Finset.card_empty, Nat.cast_zero]
          exact le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
      have hCge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * (condEntropy (Qx_yu j) + 2 * ε')) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg hNpos.le (by linarith [InfoTheory.Bridge.condEntropy_nonneg (Qx_yu j)]))
      have hsplit := condEntropy_indicator_split PXY EXY hCge1 hcardXY
      have hlogC : log2 ((2 : ℝ) ^ ((N : ℝ) * (condEntropy (Qx_yu j) + 2 * ε'))) =
          (N : ℝ) * (condEntropy (Qx_yu j) + 2 * ε') := by
        unfold log2; rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), mul_div_cancel_right₀ _ hlog2_pos.ne']
      have hlogX : log2 (Fintype.card (Fin N → X) : ℝ) = (N : ℝ) * log2 (Fintype.card X : ℝ) := by
        have hcard : (Fintype.card (Fin N → X) : ℝ) = (Fintype.card X : ℝ) ^ N := by simp
        rw [hcard]; unfold log2; rw [Real.log_pow, mul_div_assoc]
      have hfailXY : (∑ xyk : (Fin N → X) × ((Fin N → Y j) × Fin (M + 1)),
            if ¬ EXY xyk then PXY.pmf xyk else 0) ≤ 2 * δ := by
        have hpushXY : (∑ xyk : (Fin N → X) × ((Fin N → Y j) × Fin (M + 1)),
              if ¬ EXY xyk then PXY.pmf xyk else 0) =
            ∑ z : Fin N → X × (∀ k : Fin m, Y k),
              if ¬ EXY (fun i => (z i).1, (fun i => (z i).2 j, f (fun i => (z i).1))) then Pn.pmf z else 0 :=
          sum_ite_not_map Pn (fun z => (fun i => (z i).1, (fun i => (z i).2 j, f (fun i => (z i).1)))) EXY
        rw [hpushXY]
        refine le_trans (Finset.sum_le_sum fun z _ => ?_) hfail_GoodJ
        by_cases hG : GoodJ (fun i => (z i).1, fun i => (z i).2 j)
        · rcases hG with ⟨idx, hfm, hst⟩
          have hst_xyu : zipEquiv X (Y j × U) N (fun i => (z i).1, fun i => ((z i).2 j, C idx i)) ∈
              strongTypicalSet (Qx_yu j) N (2 * η) := hst
          have hjt : (fun i => (z i).1, fun i => ((z i).2 j, C idx i)) ∈ jointTypicalSet (Qx_yu j) N ε' := by
            refine InfoTheory.Bridge.strongTypicalSet_mem_jointTypicalSet (Qx_yu j) hN1 (by positivity) ?_ ?_ ?_ hst_xyu
            · have hle : shannonEntropy (Qx_yu j).fst ≤ Hscale := by
                have hsingle := Finset.single_le_sum (f := fun k : Fin m =>
                    shannonEntropy (Qxyu k) + shannonEntropy (Qyu k) +
                    shannonEntropy (Qyu k).fst + shannonEntropy (Qyu k).snd +
                    shannonEntropy (Qx_yu k) + shannonEntropy (Qx_yu k).fst + shannonEntropy (Qx_yu k).snd)
                  (fun k _ => by linarith [InfoTheory.Bridge.shannonEntropy_nonneg (Qxyu k),
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qyu k),
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qyu k).fst,
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qyu k).snd,
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu k),
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu k).fst,
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu k).snd]) (Finset.mem_univ j)
                dsimp only [Hscale]
                linarith [InfoTheory.Bridge.shannonEntropy_nonneg Qxu,
                  InfoTheory.Bridge.shannonEntropy_nonneg Qxu.fst,
                  InfoTheory.Bridge.shannonEntropy_nonneg Qxu.snd,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qxyu j),
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j),
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j).fst,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j).snd,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j),
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j).snd]
              exact mul_le_mul_of_nonneg_left hle (by positivity)
            · have hle : shannonEntropy (Qx_yu j).snd ≤ Hscale := by
                have hsingle := Finset.single_le_sum (f := fun k : Fin m =>
                    shannonEntropy (Qxyu k) + shannonEntropy (Qyu k) +
                    shannonEntropy (Qyu k).fst + shannonEntropy (Qyu k).snd +
                    shannonEntropy (Qx_yu k) + shannonEntropy (Qx_yu k).fst + shannonEntropy (Qx_yu k).snd)
                  (fun k _ => by linarith [InfoTheory.Bridge.shannonEntropy_nonneg (Qxyu k),
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qyu k),
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qyu k).fst,
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qyu k).snd,
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu k),
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu k).fst,
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu k).snd]) (Finset.mem_univ j)
                dsimp only [Hscale]
                linarith [InfoTheory.Bridge.shannonEntropy_nonneg Qxu,
                  InfoTheory.Bridge.shannonEntropy_nonneg Qxu.fst,
                  InfoTheory.Bridge.shannonEntropy_nonneg Qxu.snd,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qxyu j),
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j),
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j).fst,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j).snd,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j),
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j).fst]
              exact mul_le_mul_of_nonneg_left hle (by positivity)
            · have hle : shannonEntropy (Qx_yu j) ≤ Hscale := by
                have hsingle := Finset.single_le_sum (f := fun k : Fin m =>
                    shannonEntropy (Qxyu k) + shannonEntropy (Qyu k) +
                    shannonEntropy (Qyu k).fst + shannonEntropy (Qyu k).snd +
                    shannonEntropy (Qx_yu k) + shannonEntropy (Qx_yu k).fst + shannonEntropy (Qx_yu k).snd)
                  (fun k _ => by linarith [InfoTheory.Bridge.shannonEntropy_nonneg (Qxyu k),
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qyu k),
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qyu k).fst,
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qyu k).snd,
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu k),
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu k).fst,
                    InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu k).snd]) (Finset.mem_univ j)
                dsimp only [Hscale]
                linarith [InfoTheory.Bridge.shannonEntropy_nonneg Qxu,
                  InfoTheory.Bridge.shannonEntropy_nonneg Qxu.fst,
                  InfoTheory.Bridge.shannonEntropy_nonneg Qxu.snd,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qxyu j),
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j),
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j).fst,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qyu j).snd,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j).fst,
                  InfoTheory.Bridge.shannonEntropy_nonneg (Qx_yu j).snd]
              exact mul_le_mul_of_nonneg_left hle (by positivity)
          have hEXY : EXY (fun i => (z i).1, (fun i => (z i).2 j, f (fun i => (z i).1))) := ⟨idx, hfm, hjt⟩
          rw [if_neg (not_not.mpr hEXY)]
          by_cases hG' : GoodJ (fun i => (z i).1, fun i => (z i).2 j)
          · rw [if_neg (not_not.mpr hG')]
          · rw [if_pos hG']; exact Pn.nonneg z
        · rw [if_pos hG]
          by_cases hEXY : ¬ EXY (fun i => (z i).1, (fun i => (z i).2 j, f (fun i => (z i).1)))
          · rw [if_pos hEXY]
          · rw [if_neg hEXY]; exact Pn.nonneg z
      have hlogX_nn : 0 ≤ (N : ℝ) * log2 (Fintype.card X : ℝ) :=
        mul_nonneg hNpos.le (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) hlog2_pos.le)
      rw [hlogC, hlogX] at hsplit
      have hmulX := mul_le_mul_of_nonneg_right hfailXY hlogX_nn
      linarith
    -- Chain-rule identity: H(Y_j^N | F) = N H(Y_j | X) + H(X^N | F) - H(X^N | Y_j^N, F)
    -- and single-letter Markov identity: H(Y_j | U) = H(Y_j | X) + H(X | U) - H(X | Y_j, U)!
    have hchain_N : condEntropy (Pn.map (fun z => (fun i => (z i).2 j, f (fun i => (z i).1)))) +
        condEntropy (Pn.map (fun z => (fun i => (z i).1, (fun i => (z i).2 j, f (fun i => (z i).1))))) =
        condEntropy (Pn.map (fun z => (fun i => (z i).1, f (fun i => (z i).1)))) +
        (N : ℝ) * sourceHYGivenX P j := by
      have hc1 := condEntropy_chain_rule Pn (fun z i => (z i).2 j) (fun z i => (z i).1) (fun z => f (fun i => (z i).1))
      have hc2 := condEntropy_chain_rule Pn (fun z i => (z i).1) (fun z i => (z i).2 j) (fun z => f (fun i => (z i).1))
      have hswap : condEntropy (Pn.map (fun z => ((fun i => (z i).2 j, fun i => (z i).1), f (fun i => (z i).1)))) =
          condEntropy (Pn.map (fun z => ((fun i => (z i).1, fun i => (z i).2 j), f (fun i => (z i).1)))) := by
        have h := condEntropy_map_prodCongr
          (Pn.map (fun z => ((fun i => (z i).2 j, fun i => (z i).1), f (fun i => (z i).1))))
          (Equiv.prodComm _ _) (Equiv.refl _)
        rw [InfoTheory.Bridge.map_comp_eq] at h; exact h.symm
      have hdet : condEntropy (Pn.map (fun z => (fun i => (z i).2 j, (fun i => (z i).1, f (fun i => (z i).1))))) =
          condEntropy (Pn.map (fun z => (fun i => (z i).2 j, fun i => (z i).1))) := by
        let Pyx := Pn.map (fun z => (fun i => (z i).2 j, fun i => (z i).1))
        let Px := Pn.map (fun z i => (z i).1)
        have ha : shannonEntropy (Pn.map (fun z => (fun i => (z i).2 j, (fun i => (z i).1, f (fun i => (z i).1))))) =
            shannonEntropy Pyx := by
          have hc : Pn.map (fun z => (fun i => (z i).2 j, (fun i => (z i).1, f (fun i => (z i).1)))) =
              Pyx.map (fun yx => (yx.1, (yx.2, f yx.2))) := by
            dsimp only [Pyx]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
          rw [hc]
          exact InfoTheory.Bridge.shannonEntropy_map_injective Pyx
            (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
        have hb : shannonEntropy (Pn.map (fun z => (fun i => (z i).2 j, (fun i => (z i).1, f (fun i => (z i).1))))).snd =
            shannonEntropy Pyx.snd := by
          rw [map_pair_snd]
          have hPyxsnd : Pyx.snd = Px := map_pair_snd Pn (fun z i => (z i).2 j) (fun z i => (z i).1)
          rw [hPyxsnd]
          have hc : Pn.map (fun z => (fun i => (z i).1, f (fun i => (z i).1))) =
              Px.map (fun x => (x, f x)) := by
            dsimp only [Px]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
          rw [hc]
          exact InfoTheory.Bridge.shannonEntropy_map_injective Px (fun _ _ h => (Prod.mk.inj h).1)
        unfold condEntropy; rw [ha, hb]
      have hYX_ent : condEntropy (Pn.map (fun z => (fun i => (z i).2 j, fun i => (z i).1))) =
          (N : ℝ) * sourceHYGivenX P j := by
        have hcomp : Pn.map (fun z => (fun i => (z i).2 j, fun i => (z i).1)) =
            (prodDist (P.map (fun t => (t.2 j, t.1))) N).map
              (fun w => (fun i => (w i).1, fun i => (w i).2)) := by
          dsimp only [Pn]; rw [← prodDist_map_coord P (fun t => (t.2 j, t.1)) N, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hcomp, condEntropy_prodDist_pair]; rfl
      rw [hdet, hYX_ent] at hc2
      linarith
    have hchain_1 : condEntropy (Qyu j) + condEntropy (Qx_yu j) =
        condEntropy Qxu + sourceHYGivenX P j := by
      -- H(Y_j, X | U) = H(Y_j | U) + H(X | Y_j, U) = H(X | U) + H(Y_j | X, U) = H(X | U) + H(Y_j | X)
      have hc1 := condEntropy_chain_rule J (fun t => t.2.2 j) (fun t => t.2.1) (fun t => t.1)
      have hc2 := condEntropy_chain_rule J (fun t => t.2.1) (fun t => t.2.2 j) (fun t => t.1)
      have hswap : condEntropy (J.map (fun t => ((t.2.2 j, t.2.1), t.1))) =
          condEntropy (J.map (fun t => ((t.2.1, t.2.2 j), t.1))) := by
        have h := condEntropy_map_prodCongr (J.map (fun t => ((t.2.2 j, t.2.1), t.1)))
          (Equiv.prodComm _ _) (Equiv.refl _)
        rw [InfoTheory.Bridge.map_comp_eq] at h; exact h.symm
      have hmk : condEntropy (J.map (fun t => (t.2.2 j, (t.2.1, t.1)))) = sourceHYGivenX P j := by
        -- From hmarkov_j: I(U; Y_j | X) = 0, so H(Y_j | X, U) = H(Y_j | X)
        have h1 := condMutualInfo_eq_sub_condEntropy J (fun t => t.2.2 j) (fun t => t.1) (fun t => t.2.1)
        have hswap_mi : condMutualInfo (J.map (fun t => (t.2.2 j, t.1, t.2.1))) = 0 := by
          have hsym : condMutualInfo (J.map (fun t => (t.2.2 j, t.1, t.2.1))) =
              condMutualInfo ((Qxyu j).map (fun t => (t.2.2, t.2.1, t.1))) := by
            dsimp only [Qxyu]
            rw [InfoTheory.Bridge.map_comp_eq]
            unfold condMutualInfo
            simp only [InfoTheory.Bridge.map_comp_eq, Function.comp_def]
            have hjoint : shannonEntropy (J.map (fun t => (t.2.2 j, t.1, t.2.1))) =
                shannonEntropy (J.map (fun t => (t.1, t.2.2 j, t.2.1))) := by
              let e : (Y j × U × X) ≃ (U × Y j × X) :=
                { toFun := fun t => (t.2.1, t.1, t.2.2)
                  invFun := fun t => (t.2.1, t.1, t.2.2)
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              have hc : J.map (fun t => (t.1, t.2.2 j, t.2.1)) =
                  (J.map (fun t => (t.2.2 j, t.1, t.2.1))).map e := by
                rw [InfoTheory.Bridge.map_comp_eq]; rfl
              rw [hc, InfoTheory.Bridge.shannonEntropy_map_equiv e]
            rw [hjoint]; ring
          rw [hsym, hmarkov_j]
        rw [hswap_mi] at h1
        have hswap_c : condEntropy (J.map (fun t => (t.2.2 j, (t.2.1, t.1)))) =
            condEntropy (J.map (fun t => (t.2.2 j, (t.1, t.2.1)))) := by
          have h := condEntropy_map_prodCongr (J.map (fun t => (t.2.2 j, (t.2.1, t.1))))
            (Equiv.refl _) (Equiv.prodComm _ _)
          rw [InfoTheory.Bridge.map_comp_eq] at h; exact h.symm
        have hmarg_yx : J.map (fun t => (t.2.2 j, t.2.1)) = P.map (fun t => (t.2 j, t.1)) := by
          have hc : J.map (fun t => (t.2.2 j, t.2.1)) =
              (J.map (fun t => (t.2.1, t.2.2))).map (fun xy => (xy.2 j, xy.1)) := by
            rw [InfoTheory.Bridge.map_comp_eq]; rfl
          rw [hc, coupleAux_marg]
        rw [hswap_c, ← (by linarith : condEntropy (J.map (fun t => (t.2.2 j, t.2.1))) =
            condEntropy (J.map (fun t => (t.2.2 j, (t.1, t.2.1))))), hmarg_yx]
        rfl
      rw [hmk] at hc2
      linarith
    -- Combine upper and lower bounds to conclude |H(Y_j^N | F)/N - H(Y_j | U)| < ε
    have hNbig1 : 16 / ε < (N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN_gt
    have h1N' : 1 < (N : ℝ) * (ε / 16) := by
      have := (div_lt_iff₀ hε).mp hNbig1; linarith
    have hδLX : δ * log2 (Fintype.card X : ℝ) ≤ ε / 8 := by
      have hle : log2 (Fintype.card X : ℝ) ≤ L := by
        have hY : 0 ≤ ∑ k : Fin m, log2 (Fintype.card (Y k) : ℝ) :=
          Finset.sum_nonneg fun k _ =>
            div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) hlog2_pos.le
        dsimp only [L]; linarith
      calc δ * log2 (Fintype.card X : ℝ) ≤ δ * L := mul_le_mul_of_nonneg_left hle hδ_pos.le
        _ = ε / 8 := by dsimp only [δ]; field_simp [(show L ≠ 0 by linarith)]
    have hδLY : δ * log2 (Fintype.card (Y j) : ℝ) ≤ ε / 8 := by
      have hle : log2 (Fintype.card (Y j) : ℝ) ≤ L := by
        have hX : 0 ≤ log2 (Fintype.card X : ℝ) :=
          div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) hlog2_pos.le
        have hY : log2 (Fintype.card (Y j) : ℝ) ≤ ∑ k : Fin m, log2 (Fintype.card (Y k) : ℝ) :=
          Finset.single_le_sum (fun k _ =>
            div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) hlog2_pos.le)
            (Finset.mem_univ j)
        dsimp only [L]; linarith
      calc δ * log2 (Fintype.card (Y j) : ℝ) ≤ δ * L := mul_le_mul_of_nonneg_left hle hδ_pos.le
        _ = ε / 8 := by dsimp only [δ]; field_simp [(show L ≠ 0 by linarith)]
    have hup_div : condEntropy (Pn.map (fun z => (fun i => (z i).2 j, f (fun i => (z i).1)))) / (N : ℝ) <
        condEntropy (Qyu j) + ε := by
      rw [div_lt_iff₀ hNpos]
      have hmul1 : (2 * δ) * ((N : ℝ) * log2 (Fintype.card (Y j) : ℝ)) ≤ (N : ℝ) * (ε / 4) := by
        have := mul_le_mul_of_nonneg_left hδLY hNpos.le
        linarith
      have hmul2 : (N : ℝ) * (2 * ε') = (N : ℝ) * (ε / 16) := by rw [hε'_eq]; ring
      linarith [hHY_upper]
    have hlo_div : condEntropy (Qyu j) - ε <
        condEntropy (Pn.map (fun z => (fun i => (z i).2 j, f (fun i => (z i).1)))) / (N : ℝ) := by
      rw [lt_div_iff₀ hNpos]
      have hmul1 : (2 * δ) * ((N : ℝ) * log2 (Fintype.card X : ℝ)) ≤ (N : ℝ) * (ε / 4) := by
        have := mul_le_mul_of_nonneg_left hδLX hNpos.le
        linarith
      have hmul2 : (N : ℝ) * (6 * ε') = (N : ℝ) * (3 * ε / 16) := by rw [hε'_eq]; ring
      have hmul_chain : (N : ℝ) * condEntropy (Qyu j) + (N : ℝ) * condEntropy (Qx_yu j) =
          (N : ℝ) * condEntropy Qxu + (N : ℝ) * sourceHYGivenX P j := by
        have := congrArg ((N : ℝ) * ·) hchain_1; linarith
      linarith [hchain_N, hHX_lower, hHXY_upper]
    have hQyu_eq : condEntropy (J.map (fun t => (t.2.2 j, t.1))) = condEntropy (Qyu j) := rfl
    rw [hQyu_eq, abs_lt]
    constructor <;> linarith

/-! ### General blocklength `r ≥ 1` stochastic auxiliary realization (Lemma 1) -/

/-- **Lemma 1 (`lem:stoch-realize`)**: For any finite `(m + 1)`-source `P`, any blocklength `r ≥ 1`,
    and any finite stochastic auxiliary `U` coupled to `(X^r, Y^r)` via a reverse channel
    `Q : (Fin r → X) → ProbDist U` (so `U - X^r - Y^r`), the normalized conditional entropy tuple
    `((1 / r) H(X^r | U), (1 / r) H(Y₁^r | U), ..., (1 / r) H(Y_m^r | U))` lies in `kSourceRegion P`. -/
theorem stoch_realize {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    (r : ℕ) (hr : 1 ≤ r)
    {U : Type} [Fintype U] (Q : Channel (Fin r → X) U) :
    let Pr : ProbDist ((Fin r → X) × (∀ j : Fin m, Fin r → Y j)) :=
      (prodDist P r).map (fun z => (fun i => (z i).1, fun j i => (z i).2 j))
    ((1 : ℝ) / (r : ℝ)) • singleAuxPoint Pr Q ∈ kSourceRegion P := by
  intro Pr
  have h1 := stoch_realize_one Pr Q
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  -- Show that scaling `kSourceSet Pr` by `1 / r` lands inside `kSourceSet P`.
  have hsub : (fun v : Fin (m + 1) → ℝ => ((1 : ℝ) / (r : ℝ)) • v) '' kSourceSet Pr ⊆ kSourceSet P := by
    rintro _ ⟨_, ⟨N, K, f, hN, hK, rfl⟩, rfl⟩
    let eNR : (Fin N × Fin r) ≃ Fin (N * r) := finProdFinEquiv
    let f' : (Fin (N * r) → X) → Fin K := fun x => f (fun a b => x (eNR (a, b)))
    refine ⟨N * r, K, f', Nat.mul_pos hN hr, hK, ?_⟩
    have hprod_eq : (prodDist Pr N).map (fun z => fun t : Fin (N * r) =>
          let ab := eNR.symm t; ((z ab.1).1 ab.2, fun j => (z ab.1).2 j ab.2)) = prodDist P (N * r) := by
      have hPr_prod : prodDist Pr N = (prodDist (prodDist P r) N).map
          (fun w a => (fun b => (w a b).1, fun j b => (w a b).2 j)) := by
        exact (prodDist_map_coord (prodDist P r) (fun z => (fun i => (z i).1, fun j i => (z i).2 j)) N).symm
      rw [hPr_prod, InfoTheory.Bridge.map_comp_eq]
      classical
      let eW : (Fin N → Fin r → X × (∀ j : Fin m, Y j)) ≃ (Fin (N * r) → X × (∀ j : Fin m, Y j)) :=
        { toFun := fun w t => w (eNR.symm t).1 (eNR.symm t).2
          invFun := fun z a b => z (eNR (a, b))
          left_inv := fun w => by funext a b; simp
          right_inv := fun z => by funext t; simp }
      apply ProbDist.ext_pmf
      funext z
      simp only [ProbDist.map, Function.comp_def]
      rw [Finset.sum_eq_single (eW.symm z)]
      · have hEq : (fun t => ((eW.symm z (eNR.symm t).1 (eNR.symm t).2).1,
            fun j => (eW.symm z (eNR.symm t).1 (eNR.symm t).2).2 j)) = z := by
          funext t; simp [eW]
        rw [if_pos hEq]
        simp only [prodDist, eW, Equiv.coe_fn_symm_mk]
        rw [← Fintype.prod_prod_type']
        exact Fintype.prod_equiv eNR _ _ (fun _ => rfl)
      · intro w _ hne
        have : (fun t => ((w (eNR.symm t).1 (eNR.symm t).2).1,
            fun j => (w (eNR.symm t).1 (eNR.symm t).2).2 j)) ≠ z := fun h =>
          hne (by
            funext a b
            have ht := congrFun h (eNR (a, b))
            simpa [eW] using ht)
        rw [if_neg this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hce : ∀ {α : Type} [Fintype α] (g : X × (∀ j : Fin m, Y j) → α),
        condEntropy ((prodDist P (N * r)).map (fun z => (fun t => g (z t), f' (fun t => (z t).1)))) =
        condEntropy ((prodDist Pr N).map (fun z =>
          (fun a b => g ((z a).1 b, fun j => (z a).2 j b), f (fun a => (z a).1)))) := by
      intro α _ g
      let eA : (Fin N → Fin r → α) ≃ (Fin (N * r) → α) :=
        { toFun := fun w t => w (eNR.symm t).1 (eNR.symm t).2
          invFun := fun z a b => z (eNR (a, b))
          left_inv := fun w => by funext a b; simp
          right_inv := fun z => by funext t; simp }
      rw [← hprod_eq, InfoTheory.Bridge.map_comp_eq]
      have hcomp : (prodDist Pr N).map ((fun z => (fun t => g (z t), f' (fun t => (z t).1))) ∘
            (fun z t => ((z (eNR.symm t).1).1 (eNR.symm t).2, fun j => (z (eNR.symm t).1).2 j (eNR.symm t).2))) =
          ((prodDist Pr N).map (fun z =>
            (fun a b => g ((z a).1 b, fun j => (z a).2 j b), f (fun a => (z a).1)))).map
            (fun ab => (eA ab.1, ab.2)) := by
        rw [InfoTheory.Bridge.map_comp_eq]
        congr 1; funext z
        refine Prod.ext (funext fun t => rfl) ?_
        simp [f']
      rw [hcomp]
      exact condEntropy_map_prodCongr _ eA (Equiv.refl (Fin K))
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [Pi.smul_apply, smul_eq_mul, kSourceTuple, Fin.cases_zero]
      rw [hce Prod.fst]
      push_cast; field_simp [hNpos.ne', hrpos.ne']
    · intro j
      simp only [Pi.smul_apply, smul_eq_mul, kSourceTuple, Fin.cases_succ]
      rw [hce (fun t => t.2 j)]
      push_cast; field_simp [hNpos.ne', hrpos.ne']
  -- Pass from kSourceSet to closure = kSourceRegion by continuity of scalar multiplication
  have hcont : Continuous (fun v : Fin (m + 1) → ℝ => ((1 : ℝ) / (r : ℝ)) • v) :=
    continuous_const_smul ((1 : ℝ) / (r : ℝ))
  have hcl : (fun v : Fin (m + 1) → ℝ => ((1 : ℝ) / (r : ℝ)) • v) '' closure (kSourceSet Pr) ⊆
      closure ((fun v : Fin (m + 1) → ℝ => ((1 : ℝ) / (r : ℝ)) • v) '' kSourceSet Pr) :=
    image_closure_subset_closure_image hcont
  exact closure_mono hsub (hcl ⟨singleAuxPoint Pr Q, h1, rfl⟩)

/-- Every point of the unbinned single-auxiliary hull `S₁(P)` lies in `kSourceRegion P`. -/
theorem S1_subset_kSourceRegion {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) :
    S1 P ⊆ kSourceRegion P := by
  refine convexHull_min ?_ (kSourceRegion_convex P)
  rintro _ ⟨U, _, Q, rfl⟩
  exact stoch_realize_one P Q

end InfoTheory.PaperProofs.FourSourceEntropyBinning
