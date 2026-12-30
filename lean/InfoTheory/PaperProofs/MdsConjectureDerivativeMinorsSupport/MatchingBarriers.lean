import InfoTheory.PaperProofs.MdsConjectureDerivativeMinorsSupport.Prelims
import InfoTheory.PaperProofs.MdsConjectureDerivativeMinorsSupport.Family

/-!
# One-Point Sharpness and Fixed-Field Obstruction for Fan's Projected Matching System `D_a^{(e)}(H)`
(Theorem 3 and Corollary 2)

This module proves:
- `matchingSystem_derivMinor_mem_ker`: over an infinite field of odd characteristic `p ≥ 3`,
  every derivative-minor function `x^{(H_0)}` lies in `ker D_a^{(e)}(H)` via adjoining `p - 1`
  fresh points, pair-flip cancellation, downward induction dividing by `p - 1 - t ∈ Kˣ`,
  and inclusion-exclusion;
- **Theorem 3** (`matchingSystem_fixed_field_obstruction`, `matchingSystem_one_point_sharpness_arith`):
  `dim_F ker D_a^{(e)}(H) ≥ if J = 1 then N - e - 1 else (N - D).choose a` for every `N`-point
  NRS over `F`, sitting one point below Fan's threshold at `a = e(p - 2) + 1`;
- **Corollary 2** (`matchingSystem_large_field_fullSupport`): full-support solutions over
  sufficiently large finite fields `F_Q`.
-/

namespace InfoTheory.PaperProofs.MdsConjectureDerivativeMinors

open scoped BigOperators

section CoreMatchingProof

variable {K : Type*} [Field K] [DecidableEq K]

/-- Flipping coordinate `i` of `σ : Fin a → Bool` negates `Matching.sign K σ`. -/
lemma matching_sign_flip {a : ℕ} (σ : Fin a → Bool) (i : Fin a) :
    Matching.sign K (Function.update σ i (!σ i)) = -Matching.sign K σ := by
  unfold Matching.sign
  let s := Finset.univ.filter (fun j : Fin a => σ j = true)
  let s' := Finset.univ.filter (fun j : Fin a => Function.update σ i (!σ i) j = true)
  by_cases hi : σ i = true
  · have hs' : s' = s.erase i := by
      ext j
      simp only [s, s', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hji : j = i
      · subst hji; simp [hi]
      · simp [hji, Function.update_of_ne]
    have hi_mem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hcard : s.card = s'.card + 1 := by
      rw [hs', Finset.card_erase_add_one hi_mem]
    rw [hcard, pow_succ]
    ring
  · have hif : σ i = false := Bool.eq_false_iff.mpr hi
    have hs' : s' = insert i s := by
      ext j
      simp only [s, s', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hji : j = i
      · subst hji; simp [hif]
      · simp [hji, Function.update_of_ne]
    have hi_not : i ∉ s := by simp [s, hif]
    have hcard : s'.card = s.card + 1 := by
      rw [hs', Finset.card_insert_of_notMem hi_not]
    rw [hcard, pow_succ]
    ring

/-- Flipping coordinate `i` of `σ` preserves `insert (partner_i(σ)) (M.transversal σ)`. -/
lemma matching_insert_partner_flip {ι : Type*} [DecidableEq ι] {a : ℕ}
    (M : Matching ι a) (σ : Fin a → Bool) (i : Fin a) :
    insert (if Function.update σ i (!σ i) i then M.u i else M.w i)
        (M.transversal (Function.update σ i (!σ i))) =
      insert (if σ i then M.u i else M.w i) (M.transversal σ) := by
  ext y
  simp only [Finset.mem_insert, Matching.transversal, Finset.mem_image, Finset.mem_univ, true_and,
    Function.update_self]
  constructor
  · rintro (rfl | ⟨j, rfl⟩)
    · right; refine ⟨i, ?_⟩; cases σ i <;> rfl
    · by_cases hji : j = i
      · subst hji; left; simp; cases σ j <;> rfl
      · right; exact ⟨j, by simp [Function.update_of_ne hji]⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · right; refine ⟨i, ?_⟩; simp; cases σ i <;> rfl
    · by_cases hji : j = i
      · subst hji; left; cases σ j <;> rfl
      · right; exact ⟨j, by simp [Function.update_of_ne hji]⟩

/-- Alternating sum over powerset of a nonempty finset vanishes: `∑_{A ⊆ S} (-1)^|A| = 0`. -/
lemma sum_neg_one_pow_card_powerset {α : Type*} [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) :
    ∑ A ∈ S.powerset, (-1 : K) ^ A.card = 0 := by
  rcases hS with ⟨a, ha⟩
  let S' := S.erase a
  have hS_eq : S = insert a S' := (Finset.insert_erase ha).symm
  have haS' : a ∉ S' := Finset.notMem_erase a S
  rw [hS_eq, Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun A hA => ?_
      have haA : a ∉ A := fun h => haS' (Finset.mem_powerset.mp hA h)
      rw [Finset.card_insert_of_notMem haA, pow_succ]
      ring
    · intro A₁ hA₁ A₂ hA₂ hEq
      have ha1 : a ∉ A₁ := fun h => haS' (Finset.mem_powerset.mp hA₁ h)
      have ha2 : a ∉ A₂ := fun h => haS' (Finset.mem_powerset.mp hA₂ h)
      rw [← Finset.erase_insert ha1, ← Finset.erase_insert ha2, hEq]
  · rw [Finset.disjoint_left]
    intro A hA1 hA2
    rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
    exact haS' (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self a B))

/-- Core theorem for Theorem 3: over an infinite field `K` of odd characteristic `p ≥ 3`,
every derivative-minor function `x^{(H_0)}` satisfies the projected matching system
`D_a^{(e)}(H)` on an affine `N`-point NRS (`N = 2a + e + p - 2`). -/
theorem matchingSystem_derivMinor_mem_ker [Infinite K]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (hp3 : 3 ≤ p)
    {e a : ℕ} (he1 : 1 ≤ e) (ha : e * (p - 2) + 1 ≤ a)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hN : Fintype.card ι = 2 * a + e + p - 2)
    (x : ι → K) (hx : Function.Injective x)
    (H₀ : Finset ι) (hH₀ : H₀.card = a - 1 - e * (p - 2)) :
    derivMinorFunc (F := K) p e (Nat.Prime.one_le Fact.out) x (r := a) H₀ ∈
      matchingKernel (fun i => affineNrcVec a (x i)) (canonicalAffineAnnihilator x) e := by
  have hp1 : 1 ≤ p := Nat.Prime.one_le Fact.out
  let N := Fintype.card ι
  let D := derivDim p e
  let J := a - 1 - e * (p - 2)
  have hNDJ : N = a + D + J := by
    unfold N D J derivDim
    have hD_exp : (p - 1) * (e + 1) = e * (p - 2) + e + p - 1 := by
      have : p - 1 = (p - 2) + 1 := by omega
      rw [this]; ring_nf; omega
    omega
  intro M U hU hdisjU
  -- Adjoin `p - 1` fresh elements `L : Fin (p - 1) → K` outside `Set.range x`
  have hex_L : ∃ L : Fin (p - 1) → K, Function.Injective L ∧
      ∀ (i : Fin (p - 1)) (u : ι), L i ≠ x u := by
    -- Build inductively by avoiding a finite set of forbidden values
    have haux : ∀ (n : ℕ) (forbid : Finset K),
        ∃ L : Fin n → K, Function.Injective L ∧ ∀ i, L i ∉ forbid := by
      intro n
      induction n with
      | zero => intro _; exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
      | succ n ih =>
        intro forbid
        rcases ih forbid with ⟨L', hL'inj, hL'forb⟩
        rcases Infinite.exists_notMem_finset (forbid ∪ Finset.univ.image L') with ⟨z, hz⟩
        refine ⟨Fin.cons z L', ?_, ?_⟩
        · intro i j
          refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
          · intro _; rfl
          · intro j' h; simp only [Fin.cons_zero, Fin.cons_succ] at h
            exact absurd (Finset.mem_union_right _ (by rw [h]; exact Finset.mem_image_of_mem L' (Finset.mem_univ j'))) hz
          · intro i' h; simp only [Fin.cons_zero, Fin.cons_succ] at h
            exact absurd (Finset.mem_union_right _ (by rw [← h]; exact Finset.mem_image_of_mem L' (Finset.mem_univ i'))) hz
          · intro i' j' h; simp only [Fin.cons_succ] at h
            exact congr_arg Fin.succ (hL'inj h)
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact fun h => hz (Finset.mem_union_left _ h)
          · intro i'; exact hL'forb i'
    rcases haux (p - 1) (Finset.univ.image x) with ⟨L, hLinj, hLforb⟩
    exact ⟨L, hLinj, fun i u h => hLforb i (by rw [h]; exact Finset.mem_image_of_mem x (Finset.mem_univ u))⟩
  rcases hex_L with ⟨L, hLinj, hLdisj⟩
  -- Extended index set `ιExt = ι ⊕ Fin (p - 1)` and `xExt = Sum.elim x L`
  let ιExt := ι ⊕ Fin (p - 1)
  let xExt : ιExt → K := Sum.elim x L
  have hxExt : Function.Injective xExt := by
    intro a₁ a₂ h
    cases a₁ with
    | inl u₁ =>
      cases a₂ with
      | inl u₂ => exact congr_arg Sum.inl (hx h)
      | inr l₂ => exact absurd h.symm (hLdisj l₂ u₁)
    | inr l₁ =>
      cases a₂ with
      | inl u₂ => exact absurd h (hLdisj l₁ u₂)
      | inr l₂ => exact congr_arg Sum.inr (hLinj h)
  let R := a + (p - 1)
  have hcard_ιExt : Fintype.card ιExt = R + D + J := by
    simp only [ιExt, Fintype.card_sum, Fintype.card_fin, R]; omega
  let H0Ext : Finset ιExt := H₀.map Function.Embedding.inl
  have hH0Ext : H0Ext.card = J := by rw [Finset.card_map, hH₀]
  let fExt : RowIdx ιExt R → K := derivMinorFunc (F := K) p e hp1 xExt (r := R) H0Ext
  have hfExt_mom : fExt ∈ momentKernel xExt R e :=
    derivMinorFunc_mem_momentKernel p e xExt hxExt hcard_ιExt H0Ext hH0Ext
  -- Set `UExt`, `Y = univ \ UExt` (card `2R - 1`), and `g(B)`
  let UExt : Finset ιExt := U.map Function.Embedding.inl
  have hUExt_card : UExt.card = e := by rw [Finset.card_map, hU]
  let Y : Finset ιExt := Finset.univ \ UExt
  have hY_card : Y.card = 2 * R - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hUExt_card]
    simp only [ιExt, Fintype.card_sum, Fintype.card_fin, R]; omega
  let g : Finset ιExt → K := fun B =>
    if hB : B.card = R then
      fExt ⟨B, hB⟩ * ∏ u ∈ UExt, ∏ b ∈ B, (xExt u - xExt b)
    else 0
  -- Moment vanishing for `g` on `Y`: `∑_{b ∈ Y \ S} g (insert b S) = 0` for `S ⊆ Y`, `|S| = R - 1`
  have hg_zero : ∀ S : Finset ιExt, S ⊆ Y → S.card = R - 1 →
      ∑ b ∈ Y \ S, g (insert b S) = 0 := by
    intro S hSY hScard
    have hS' : S.card + 1 = R := by omega
    let h : Polynomial K := ∏ u ∈ UExt, (Polynomial.C (xExt u) - Polynomial.X)
    have hh_deg : h.natDegree ≤ e := by
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      have hterm : ∀ u ∈ UExt, (Polynomial.C (xExt u) - Polynomial.X).natDegree ≤ 1 := fun u _ => by
        rw [sub_eq_add_neg]
        exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
      exact le_trans (Finset.sum_le_sum hterm) (by simp [hUExt_card])
    have hmom := hfExt_mom S hS' h hh_deg
    have hsum_eq : ∑ b ∈ Y \ S, g (insert b S) =
        (∏ u ∈ UExt, ∏ s ∈ S, (xExt u - xExt s)) *
          ∑ b : ιExt, if hb : b ∉ S then
            fExt ⟨insert b S, by rw [Finset.card_insert_of_notMem hb, hS']⟩ * h.eval (xExt b)
          else 0 := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.subset_univ (Y \ S))]
      · refine Finset.sum_congr rfl fun b hb => ?_
        have hbS : b ∉ S := (Finset.mem_sdiff.mp hb).2
        have hcard_ins : (insert b S).card = R := by rw [Finset.card_insert_of_notMem hbS, hS']
        simp only [hbS, not_false_eq_true, ↓reduceDIte, g, hcard_ins]
        have heval : h.eval (xExt b) = ∏ u ∈ UExt, (xExt u - xExt b) := by
          simp [h, Polynomial.eval_prod]
        rw [heval]
        have hprod : (∏ u ∈ UExt, ∏ x ∈ insert b S, (xExt u - xExt x)) =
            (∏ u ∈ UExt, (xExt u - xExt b)) * (∏ u ∈ UExt, ∏ s ∈ S, (xExt u - xExt s)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun u _ => Finset.prod_insert hbS
        rw [hprod]; ring
      · intro b _ hb
        by_cases hbS : b ∈ S
        · simp [hbS]
        · have hbUExt : b ∈ UExt := by
            by_contra hbUExt
            exact hb (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbUExt⟩, hbS⟩)
          have heval0 : h.eval (xExt b) = 0 := by
            simp only [h, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
            exact Finset.prod_eq_zero hbUExt (sub_self _)
          simp [hbS, heval0]
    rw [hsum_eq, hmom, mul_zero]
  -- Lifted matching `MExt` in `ιExt`, `Z = Y \ MExt.supp` (card `2p - 3`), `LExt ⊆ Z` (card `p - 1`)
  let MExt : Matching ιExt a :=
    ⟨fun i => Sum.inl (M.u i), fun i => Sum.inl (M.w i), by
      intro x₁ x₂ h
      apply M.disj
      cases x₁ <;> cases x₂ <;> simp only [Sum.elim_inl, Sum.elim_inr] at h ⊢ <;> exact Sum.inl.inj h⟩
  have hMExt_sub_Y : MExt.supp ⊆ Y := by
    intro z hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩
    intro hzUExt
    rcases Finset.mem_map.mp hzUExt with ⟨u, huU, rfl⟩
    apply Finset.disjoint_left.mp hdisjU huU
    simp only [Matching.supp, MExt, Finset.mem_union, Finset.mem_image] at hz ⊢
    rcases hz with ⟨i, _, hi⟩ | ⟨i, _, hi⟩
    · left; exact ⟨i, Finset.mem_univ _, Sum.inl.inj hi⟩
    · right; exact ⟨i, Finset.mem_univ _, Sum.inl.inj hi⟩
  let Z : Finset ιExt := Y \ MExt.supp
  have hZ_card : Z.card = 2 * p - 3 := by
    rw [Finset.card_sdiff_of_subset hMExt_sub_Y, hY_card, MExt.supp_card]; omega
  let LExt : Finset ιExt := Finset.univ.map Function.Embedding.inr
  have hLExt_card : LExt.card = p - 1 := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hLExt_sub_Z : LExt ⊆ Z := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨l, _, rfl⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro h; rcases Finset.mem_map.mp h with ⟨_, _, hEq⟩
      change Sum.inl _ = Sum.inr _ at hEq; cases hEq
    · intro h
      simp only [Matching.supp, MExt, Finset.mem_union, Finset.mem_image] at h
      rcases h with ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩ <;> (change Sum.inl _ = Sum.inr _ at hEq; cases hEq)
  -- Signed transversal sum `β E`
  let β : Finset ιExt → K := fun E =>
    ∑ σ : Fin a → Bool, Matching.sign K σ * g (MExt.transversal σ ∪ E)
  -- Key downward-induction claim (Eq. (16)): for `0 ≤ d ≤ p - 2` (setting `t = p - 2 - d`),
  -- every `A ⊆ Z` with `|A| = p - 2 - d` satisfies `∑_{E ∈ Z.powersetCard (p - 1), A ⊆ E} β E = 0`.
  have hupper : ∀ d : ℕ, d ≤ p - 2 → ∀ A : Finset ιExt, A ⊆ Z → A.card = p - 2 - d →
      ∑ E ∈ (Z.powersetCard (p - 1)).filter (fun E => A ⊆ E), β E = 0 := by
    intro d
    induction d with
    | zero =>
      intro _ A hAZ hAcard
      -- Base case `|A| = p - 2`
      have hsum_step : ∑ E ∈ (Z.powersetCard (p - 1)).filter (fun E => A ⊆ E), β E =
          ∑ b ∈ Z \ A, β (insert b A) := by
        symm
        refine Finset.sum_bij
          (fun b _ => insert b A)
          (fun b hb => by
            have hbZ : b ∈ Z := (Finset.mem_sdiff.mp hb).1
            have hbA : b ∉ A := (Finset.mem_sdiff.mp hb).2
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            exact ⟨⟨Finset.insert_subset_iff.mpr ⟨hbZ, hAZ⟩,
              by rw [Finset.card_insert_of_notMem hbA, hAcard]; omega⟩, Finset.subset_insert b A⟩)
          (fun b₁ hb₁ b₂ hb₂ hEq => by
            have h1 : b₁ ∉ A := (Finset.mem_sdiff.mp hb₁).2
            have h2 : b₂ ∉ A := (Finset.mem_sdiff.mp hb₂).2
            have hb1_in : b₁ ∈ insert b₂ A := hEq ▸ Finset.mem_insert_self b₁ A
            rcases Finset.mem_insert.mp hb1_in with rfl | hmem
            · rfl
            · exact absurd hmem h1)
          (fun E hE => by
            have hEA : A ⊆ E := (Finset.mem_filter.mp hE).2
            rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1 with ⟨hEZ, hEcard⟩
            have hcard1 : (E \ A).card = 1 := by rw [Finset.card_sdiff_of_subset hEA, hEcard, hAcard]; omega
            rcases Finset.card_eq_one.mp hcard1 with ⟨b, hb⟩
            have hb_mem : b ∈ E \ A := hb ▸ Finset.mem_singleton_self b
            refine ⟨b, Finset.mem_sdiff.mpr ⟨hEZ (Finset.mem_sdiff.mp hb_mem).1,
              (Finset.mem_sdiff.mp hb_mem).2⟩, ?_⟩
            ext z
            simp only [Finset.mem_insert]
            constructor
            · rintro (rfl | hz)
              · exact (Finset.mem_sdiff.mp hb_mem).1
              · exact hEA hz
            · intro hz
              by_cases hzA : z ∈ A
              · exact Or.inr hzA
              · left; exact Finset.mem_singleton.mp (hb ▸ Finset.mem_sdiff.mpr ⟨hz, hzA⟩))
          (fun _ _ => rfl)
      rw [hsum_step]
      -- Use `∑_σ sign σ * (∑_{b ∈ Y \ (C_σ ∪ A)} g(insert b (C_σ ∪ A))) = 0`
      have htot : ∑ σ : Fin a → Bool, Matching.sign K σ *
          ∑ b ∈ Y \ (MExt.transversal σ ∪ A), g (insert b (MExt.transversal σ ∪ A)) = 0 := by
        refine Finset.sum_eq_zero fun σ _ => ?_
        have hdisj_CA : Disjoint (MExt.transversal σ) A := by
          rw [Finset.disjoint_left]
          intro z hzC hzA
          exact (Finset.mem_sdiff.mp (hAZ hzA)).2 (MExt.transversal_subset_supp σ hzC)
        have hsubY : MExt.transversal σ ∪ A ⊆ Y :=
          Finset.union_subset (Finset.Subset.trans (MExt.transversal_subset_supp σ) hMExt_sub_Y)
            (Finset.Subset.trans hAZ Finset.sdiff_subset)
        have hcardCA : (MExt.transversal σ ∪ A).card = R - 1 := by
          rw [Finset.card_union_of_disjoint hdisj_CA, MExt.transversal_card, hAcard]; omega
        rw [hg_zero _ hsubY hcardCA, mul_zero]
      -- Split `Y \ (C_σ ∪ A) = (Z \ A) ∪ (MExt.supp \ C_σ)`
      have hsplit : ∀ σ : Fin a → Bool,
          Y \ (MExt.transversal σ ∪ A) = (Z \ A) ∪ (MExt.supp \ MExt.transversal σ) ∧
          Disjoint (Z \ A) (MExt.supp \ MExt.transversal σ) := by
        intro σ
        constructor
        · ext z
          simp only [Finset.mem_sdiff, Finset.mem_union, Z]
          constructor
          · rintro ⟨hzY, hnot⟩
            by_cases hzM : z ∈ MExt.supp
            · exact Or.inr ⟨hzM, fun h => hnot (Or.inl h)⟩
            · exact Or.inl ⟨⟨hzY, hzM⟩, fun h => hnot (Or.inr h)⟩
          · rintro (⟨⟨hzY, hzM⟩, hzA⟩ | ⟨hzM, hzC⟩)
            · exact ⟨hzY, by rintro (hC | hA); exacts [hzM (MExt.transversal_subset_supp σ hC), hzA hA]⟩
            · exact ⟨hMExt_sub_Y hzM, by rintro (hC | hA); exacts [hzC hC, (Finset.mem_sdiff.mp (hAZ hA)).2 hzM]⟩
        · rw [Finset.disjoint_left]
          intro z hz1 hz2
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz1).1).2 (Finset.mem_sdiff.mp hz2).1
      -- The second double sum cancels pairwise via `flip i`
      have hsecond_zero : ∑ σ : Fin a → Bool, Matching.sign K σ *
          ∑ b ∈ MExt.supp \ MExt.transversal σ, g (insert b (MExt.transversal σ ∪ A)) = 0 := by
        -- Reindex `b ∈ MExt.supp \ MExt.transversal σ` by `i : Fin a`
        have hreindex : ∀ σ : Fin a → Bool,
            ∑ b ∈ MExt.supp \ MExt.transversal σ, g (insert b (MExt.transversal σ ∪ A)) =
            ∑ i : Fin a, g (insert (if σ i then MExt.u i else MExt.w i) (MExt.transversal σ ∪ A)) := by
          intro σ
          symm
          refine Finset.sum_bij
            (fun i _ => if σ i then MExt.u i else MExt.w i)
            (fun i _ => by
              rw [Finset.mem_sdiff]
              refine ⟨by cases σ i <;> [exact MExt.mem_supp_w i; exact MExt.mem_supp_u i], ?_⟩
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
              cases h1 : σ i <;> cases h2 : σ j <;> simp [h1, h2] at hj
              · exact MExt.u_ne_w j i hj
              · have hij : j = i := MExt.w_injective hj; rw [hij, h1] at h2; exact Bool.noConfusion h2
              · have hij : j = i := MExt.u_injective hj; rw [hij, h1] at h2; exact Bool.noConfusion h2
              · exact MExt.u_ne_w i j hj.symm)
            (fun i₁ _ i₂ _ hEq => by
              cases h1 : σ i₁ <;> cases h2 : σ i₂ <;> simp [h1, h2] at hEq
              · exact MExt.w_injective hEq
              · exact absurd hEq.symm (MExt.u_ne_w i₂ i₁)
              · exact absurd hEq (MExt.u_ne_w i₁ i₂)
              · exact MExt.u_injective hEq)
            (fun b hb => by
              rcases Finset.mem_sdiff.mp hb with ⟨hbM, hbC⟩
              simp only [Matching.supp, Finset.mem_union, Finset.mem_image] at hbM
              rcases hbM with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
              · refine ⟨i, Finset.mem_univ i, ?_⟩
                cases h1 : σ i
                · exfalso; apply hbC; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [h1]⟩
                · simp
              · refine ⟨i, Finset.mem_univ i, ?_⟩
                cases h1 : σ i
                · simp
                · exfalso; apply hbC; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [h1]⟩)
            (fun _ _ => rfl)
        simp_rw [hreindex, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        -- Partition `Fin a → Bool` into `σ i = false` and `σ i = true`
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun σ : Fin a → Bool => σ i = false)]
        have hbij_flip : ∑ σ ∈ Finset.univ.filter (fun σ : Fin a → Bool => ¬ σ i = false),
            Matching.sign K σ * g (insert (if σ i then MExt.u i else MExt.w i) (MExt.transversal σ ∪ A)) =
            ∑ σ ∈ Finset.univ.filter (fun σ : Fin a → Bool => σ i = false),
              -(Matching.sign K σ * g (insert (if σ i then MExt.u i else MExt.w i) (MExt.transversal σ ∪ A))) := by
          symm
          refine Finset.sum_bij
            (fun σ _ => Function.update σ i (!σ i))
            (fun σ hσ => by
              have h0 : σ i = false := (Finset.mem_filter.mp hσ).2
              simp [h0])
            (fun σ₁ _ σ₂ _ hEq => by
              ext j
              by_cases hji : j = i
              · subst hji
                have h := congr_fun hEq j
                simp only [Function.update_self] at h
                cases h1 : σ₁ j <;> cases h2 : σ₂ j <;> simp_all
              · have h := congr_fun hEq j
                simpa [Function.update_of_ne hji] using h)
            (fun τ hτ => by
              have h1 : τ i = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hτ).2
              refine ⟨Function.update τ i false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
              ext j
              by_cases hji : j = i
              · subst hji; simp [h1]
              · simp [Function.update_of_ne hji])
            (fun σ _ => by
              rw [matching_sign_flip σ i]
              have hins : insert (if Function.update σ i (!σ i) i then MExt.u i else MExt.w i)
                  (MExt.transversal (Function.update σ i (!σ i)) ∪ A) =
                  insert (if σ i then MExt.u i else MExt.w i) (MExt.transversal σ ∪ A) := by
                rw [← Finset.insert_union, ← Finset.insert_union, matching_insert_partner_flip MExt σ i]
              rw [hins, neg_mul])
        rw [hbij_flip, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun _ _ => add_neg_cancel _
      -- Combine: `htot = first + second = first + 0`, and `first = ∑_{b ∈ Z \ A} β (insert b A)`
      have htot_split : ∑ σ : Fin a → Bool, Matching.sign K σ *
          ∑ b ∈ Y \ (MExt.transversal σ ∪ A), g (insert b (MExt.transversal σ ∪ A)) =
          (∑ b ∈ Z \ A, β (insert b A)) +
          ∑ σ : Fin a → Bool, Matching.sign K σ *
            ∑ b ∈ MExt.supp \ MExt.transversal σ, g (insert b (MExt.transversal σ ∪ A)) := by
        have h1 : ∀ σ : Fin a → Bool,
            Matching.sign K σ * ∑ b ∈ Y \ (MExt.transversal σ ∪ A), g (insert b (MExt.transversal σ ∪ A)) =
            (Matching.sign K σ * ∑ b ∈ Z \ A, g (MExt.transversal σ ∪ insert b A)) +
            (Matching.sign K σ * ∑ b ∈ MExt.supp \ MExt.transversal σ, g (insert b (MExt.transversal σ ∪ A))) := by
          intro σ
          rw [(hsplit σ).1, Finset.sum_union (hsplit σ).2, mul_add]
          congr 2
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 1; ext z; simp [Finset.mem_insert, Finset.mem_union]
        simp_rw [h1, Finset.sum_add_distrib]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [htot_split, hsecond_zero, add_zero] at htot
      exact htot
    | succ d ih =>
      intro hd A hAZ hAcard
      -- Downward induction step: sum IH at `insert z A` over `z ∈ Z \ A`
      have hdouble : ∑ z ∈ Z \ A, ∑ E ∈ (Z.powersetCard (p - 1)).filter (fun E => insert z A ⊆ E), β E = 0 := by
        refine Finset.sum_eq_zero fun z hz => ?_
        have hzZ : z ∈ Z := (Finset.mem_sdiff.mp hz).1
        have hzA : z ∉ A := (Finset.mem_sdiff.mp hz).2
        refine ih (by omega) (insert z A) (Finset.insert_subset_iff.mpr ⟨hzZ, hAZ⟩) ?_
        rw [Finset.card_insert_of_notMem hzA, hAcard]; omega
      -- Swap sums: each `E ∈ Z.powersetCard (p - 1)` with `A ⊆ E` is counted `(E \ A).card = d + 2` times
      have hswap : (∑ z ∈ Z \ A, ∑ E ∈ (Z.powersetCard (p - 1)).filter (fun E => insert z A ⊆ E), β E) =
          ((d + 2 : ℕ) : K) * ∑ E ∈ (Z.powersetCard (p - 1)).filter (fun E => A ⊆ E), β E := by
        rw [Finset.mul_sum]
        have hlhs : (∑ z ∈ Z \ A, ∑ E ∈ (Z.powersetCard (p - 1)).filter (fun E => insert z A ⊆ E), β E) =
            ∑ z ∈ Z \ A, ∑ E ∈ (Z.powersetCard (p - 1)).filter (fun E => A ⊆ E),
              if z ∈ E then β E else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.sum_filter]
          congr 1; ext E
          simp only [Finset.mem_filter, Finset.insert_subset_iff]
          tauto
        rw [hlhs, Finset.sum_comm]
        refine Finset.sum_congr rfl fun E hE => ?_
        have hEA : A ⊆ E := (Finset.mem_filter.mp hE).2
        rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1 with ⟨hEZ, hEcard⟩
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hfilt : (Z \ A).filter (fun z => z ∈ E) = E \ A := by
          ext z; simp only [Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨fun ⟨⟨_, hA⟩, hE'⟩ => ⟨hE', hA⟩, fun ⟨hE', hA⟩ => ⟨⟨hEZ hE', hA⟩, hE'⟩⟩
        rw [hfilt, Finset.card_sdiff_of_subset hEA, hEcard, hAcard]
        congr 1; omega
      rw [hswap] at hdouble
      have hcast_ne : ((d + 2 : ℕ) : K) ≠ 0 := by
        intro h0
        have hdvd : p ∣ (d + 2) := (CharP.cast_eq_zero_iff K p (d + 2)).mp h0
        have hle : p ≤ d + 2 := Nat.le_of_dvd (by omega) hdvd
        omega
      exact (mul_eq_zero.mp hdouble).resolve_left hcast_ne
  -- Inclusion-exclusion over `W = Z \ LExt` (card `p - 2`) gives `β LExt = 0`
  let W : Finset ιExt := Z \ LExt
  have hW_card : W.card = p - 2 := by
    rw [Finset.card_sdiff_of_subset hLExt_sub_Z, hZ_card, hLExt_card]; omega
  have hβL : β LExt = 0 := by
    have hie : β LExt = ∑ A ∈ W.powerset, (-1 : K) ^ A.card *
        ∑ E ∈ (Z.powersetCard (p - 1)).filter (fun E => A ⊆ E), β E := by
      have hrhs : (∑ A ∈ W.powerset, (-1 : K) ^ A.card *
          ∑ E ∈ (Z.powersetCard (p - 1)).filter (fun E => A ⊆ E), β E) =
          ∑ E ∈ Z.powersetCard (p - 1), (∑ A ∈ (E ∩ W).powerset, (-1 : K) ^ A.card) * β E := by
        calc
          (∑ A ∈ W.powerset, (-1 : K) ^ A.card *
              ∑ E ∈ (Z.powersetCard (p - 1)).filter (fun E => A ⊆ E), β E)
              = ∑ A ∈ W.powerset, ∑ E ∈ Z.powersetCard (p - 1),
                  if A ⊆ E then (-1 : K) ^ A.card * β E else 0 := by
                refine Finset.sum_congr rfl fun A _ => ?_
                rw [Finset.mul_sum, ← Finset.sum_filter]
          _ = ∑ E ∈ Z.powersetCard (p - 1), ∑ A ∈ W.powerset,
                if A ⊆ E then (-1 : K) ^ A.card * β E else 0 := Finset.sum_comm
          _ = ∑ E ∈ Z.powersetCard (p - 1), (∑ A ∈ (E ∩ W).powerset, (-1 : K) ^ A.card) * β E := by
                refine Finset.sum_congr rfl fun E _ => ?_
                rw [Finset.sum_mul, ← Finset.sum_filter]
                congr 1; ext A
                simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
                tauto
      rw [hrhs, Finset.sum_eq_single LExt]
      · have hinter : LExt ∩ W = ∅ := by
          ext z; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro h1 h2; exact (Finset.mem_sdiff.mp h2).2 h1
        rw [hinter]; simp
      · intro E hE hne
        rcases Finset.mem_powersetCard.mp hE with ⟨hEZ, hEcard⟩
        have hnonempty : (E ∩ W).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply hne
          apply Finset.eq_of_subset_of_card_le _ (by rw [hEcard, hLExt_card])
          intro z hzE
          by_contra hzLExt
          have hzW : z ∈ W := Finset.mem_sdiff.mpr ⟨hEZ hzE, hzLExt⟩
          have : z ∈ E ∩ W := Finset.mem_inter.mpr ⟨hzE, hzW⟩
          rw [hemp] at this; exact Finset.notMem_empty z this
        rw [sum_neg_one_pow_card_powerset (E ∩ W) hnonempty, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_powersetCard.mpr ⟨hLExt_sub_Z, hLExt_card⟩) hnot
    rw [hie]
    refine Finset.sum_eq_zero fun A hA => ?_
    have hAW : A ⊆ W := Finset.mem_powerset.mp hA
    have hA_le : A.card ≤ p - 2 := by rw [← hW_card]; exact Finset.card_le_card hAW
    have h0 := hupper (p - 2 - A.card) (by omega) A (Finset.Subset.trans hAW Finset.sdiff_subset) (by omega)
    rw [h0, mul_zero]
  -- Relate `β LExt` to the matching equation for `derivMinorFunc p e hp1 x H₀`
  let pref : K := ∏ u ∈ U, ∏ l : Fin (p - 1), (x u - L l)
  have hpref_ne : pref ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u _ => Finset.prod_ne_zero_iff.mpr fun l _ =>
      sub_ne_zero.mpr (fun hEq => hLdisj l u hEq.symm)
  have hβL_eq : β LExt = pref * ∑ σ : Fin a → Bool,
      Matching.sign K σ *
        derivMinorFunc (F := K) p e hp1 x (r := a) H₀ ⟨M.transversal σ, M.transversal_card σ⟩ *
        ∏ u ∈ U, (canonicalAffineAnnihilator x).α ⟨M.transversal σ, M.transversal_card σ⟩
          (affineNrcVec a (x u)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hdisj_ML : Disjoint (MExt.transversal σ) LExt := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_map.mp hz2 with ⟨l, _, rfl⟩
      have hmem := MExt.transversal_subset_supp σ hz1
      simp only [Matching.supp, MExt, Finset.mem_union, Finset.mem_image] at hmem
      rcases hmem with ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩ <;> (change Sum.inl _ = Sum.inr _ at hEq; cases hEq)
    have hcard_ML : (MExt.transversal σ ∪ LExt).card = R := by
      rw [Finset.card_union_of_disjoint hdisj_ML, MExt.transversal_card, hLExt_card]
    have hfExt_eq : fExt ⟨MExt.transversal σ ∪ LExt, hcard_ML⟩ =
        derivMinorFunc (F := K) p e hp1 x (r := a) H₀ ⟨M.transversal σ, M.transversal_card σ⟩ := by
      have htr_map : MExt.transversal σ = (M.transversal σ).map Function.Embedding.inl := by
        ext z
        simp only [Matching.transversal, MExt, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_map, Function.Embedding.inl_apply]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨if σ i then M.w i else M.u i, ⟨i, rfl⟩, by cases σ i <;> rfl⟩
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, by cases σ i <;> rfl⟩
      have hdisj_iff : Disjoint (MExt.transversal σ ∪ LExt) H0Ext ↔ Disjoint (M.transversal σ) H₀ := by
        rw [Finset.disjoint_union_left, htr_map, Finset.disjoint_map]
        refine and_iff_left ?_
        rw [Finset.disjoint_left]
        intro z hzL hzH
        rcases Finset.mem_map.mp hzL with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hzH with ⟨_, _, hEq⟩
        change Sum.inl _ = Sum.inr _ at hEq; cases hEq
      simp only [fExt, derivMinorFunc, hdisj_iff]
      split_ifs with hd
      · congr 1
        ext y
        simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          htr_map, H0Ext, LExt, Finset.mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply]
        constructor
        · rintro ⟨z, hz, rfl⟩
          cases z with
          | inl u =>
            refine ⟨u, ?_, rfl⟩
            rintro (hC | hH)
            · exact hz (Or.inl (Or.inl ⟨u, hC, rfl⟩))
            · exact hz (Or.inr ⟨u, hH, rfl⟩)
          | inr l =>
            exact absurd (Or.inl (Or.inr ⟨l, rfl⟩)) hz
        · rintro ⟨u, hu, rfl⟩
          refine ⟨Sum.inl u, ?_, rfl⟩
          rintro ((⟨u', hu', hEq⟩ | ⟨_, hEq⟩) | ⟨u', hu', hEq⟩)
          · dsimp only [Function.Embedding.inl] at hEq
            exact hu (Or.inl (Sum.inl.inj hEq ▸ hu'))
          · change Sum.inr _ = Sum.inl _ at hEq; cases hEq
          · dsimp only [Function.Embedding.inl] at hEq
            exact hu (Or.inr (Sum.inl.inj hEq ▸ hu'))
      · rfl
    have hprod_eq : (∏ u ∈ UExt, ∏ b ∈ MExt.transversal σ ∪ LExt, (xExt u - xExt b)) =
        pref * ∏ u ∈ U, (canonicalAffineAnnihilator x).α ⟨M.transversal σ, M.transversal_card σ⟩
          (affineNrcVec a (x u)) := by
      have htr_map : MExt.transversal σ = (M.transversal σ).map Function.Embedding.inl := by
        ext z
        simp only [Matching.transversal, MExt, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_map, Function.Embedding.inl_apply]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨if σ i then M.w i else M.u i, ⟨i, rfl⟩, by cases σ i <;> rfl⟩
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, by cases σ i <;> rfl⟩
      simp only [UExt, Finset.prod_map]
      have hinner : ∀ u ∈ U,
          (∏ b ∈ MExt.transversal σ ∪ LExt, (xExt (Function.Embedding.inl u) - xExt b)) =
          (∏ l : Fin (p - 1), (x u - L l)) *
            (canonicalAffineAnnihilator x).α ⟨M.transversal σ, M.transversal_card σ⟩ (affineNrcVec a (x u)) := by
        intro u _
        rw [Finset.prod_union hdisj_ML, htr_map, Finset.prod_map,
            show LExt = Finset.univ.map Function.Embedding.inr from rfl, Finset.prod_map,
            canonicalAffineAnnihilator_eval]
        rw [mul_comm]; rfl
      rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib]
    simp only [g, hcard_ML, ↓reduceDIte, hfExt_eq, hprod_eq]
    ring
  rw [hβL_eq] at hβL
  exact (mul_eq_zero.mp hβL).resolve_left hpref_ne

end CoreMatchingProof

section Theorem3AndCor2

variable {F : Type*} [Field F]

/-- **Theorem 3 (Fixed-Field Obstruction for `D_a^{(e)}(H)`):**
For odd prime `p ≥ 3`, `char F = p`, `e ≥ 1`, `a ≥ e(p - 2) + 1`, `N = 2a + e + p - 2`,
`D = (p - 1)(e + 1)`, `J = N - a - D = a - 1 - e(p - 2)`, and every `N`-point NRS
`H ⊂ F^{a+1}` with annihilating functionals `α`:
`dim_F ker D_a^{(e)}(H) ≥ if J = 1 then N - e - 1 else (N - D).choose a`. -/
theorem matchingSystem_fixed_field_obstruction (p : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    (hp3 : 3 ≤ p) {e a : ℕ} (he1 : 1 ≤ e) (ha : e * (p - 2) + 1 ≤ a)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hN : Fintype.card ι = 2 * a + e + p - 2)
    {H : ι → Fin (a + 1) → F} (hNRS : IsNRS a H) (α : AnnihilatingFunctionals H) :
    (if a - 1 - e * (p - 2) = 1 then Fintype.card ι - e - 1
     else (Fintype.card ι - derivDim p e).choose a) ≤
      Module.finrank F (matchingKernel H α e) := by
  classical
  let φ : F →+* RatFunc F := algebraMap F (RatFunc F)
  haveI : CharP (RatFunc F) p := charP_of_injective_ringHom φ.injective p
  haveI : Infinite (RatFunc F) := Infinite.of_injective (algebraMap (Polynomial F) (RatFunc F))
    (IsFractionRing.injective (Polynomial F) (RatFunc F))
  rw [← matchingKernel_finrank_fieldExtension φ H α]
  have hNRS_K : IsNRS a (fun i j => φ (H i j)) := isNRS_map φ hNRS
  have hcard_K : (Fintype.card ι : Cardinal) ≤ Cardinal.mk (RatFunc F) :=
    le_of_lt (lt_of_lt_of_le Cardinal.natCast_lt_aleph0 (Cardinal.aleph0_le_mk (RatFunc F)))
  have haff_K : IsAffineNRS a (fun i j => φ (H i j)) := pgl2_to_affine_nrs hNRS_K (by omega) hcard_K
  rcases haff_K with ⟨x, hx, hlin⟩
  have hN_ge : a + 1 ≤ Fintype.card ι := by omega
  have hArc_aff : IsArc (fun i => affineNrcVec a (x i)) :=
    isArc_of_isNRS (IsAffineNRS.isNRS ⟨x, hx, IsLinearEquiv.refl _⟩)
  rw [← matchingKernel_finrank_eq_of_linearEquiv hN_ge hArc_aff hlin (canonicalAffineAnnihilator x) (α.map φ)]
  let J := a - 1 - e * (p - 2)
  have hNDJ : Fintype.card ι = a + derivDim p e + J := by
    unfold J derivDim
    have hD_exp : (p - 1) * (e + 1) = e * (p - 2) + e + p - 1 := by
      have : p - 1 = (p - 2) + 1 := by omega
      rw [this]; ring_nf; omega
    omega
  have ha_ge : e + 1 ≤ a := by
    have : e * 1 ≤ e * (p - 2) := Nat.mul_le_mul_left e (by omega)
    omega
  split_ifs with hJ1
  · have hN_j1 : Fintype.card ι = a + derivDim p e + 1 := by omega
    have hsub : Submodule.span (RatFunc F) (Set.range
        fun y : ι => derivMinorFunc (F := RatFunc F) p e (Nat.Prime.one_le Fact.out) x (r := a) {y}) ≤
        matchingKernel (fun i => affineNrcVec a (x i)) (canonicalAffineAnnihilator x) e := by
      rw [Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      exact matchingSystem_derivMinor_mem_ker p hp3 he1 ha hN x hx {y} (by rw [Finset.card_singleton]; omega)
    have hfin := Submodule.finrank_mono hsub
    rwa [derivMinorSpan_j1_finrank_eq p e x hx (by omega) hN_j1 (Or.inr ha_ge)] at hfin
  · have hsub : Submodule.span (RatFunc F) (Set.range
        fun H₀ : {H₀ : Finset ι // H₀.card = J} =>
          derivMinorFunc (F := RatFunc F) p e (Nat.Prime.one_le Fact.out) x (r := a) H₀.1) ≤
        matchingKernel (fun i => affineNrcVec a (x i)) (canonicalAffineAnnihilator x) e := by
      rw [Submodule.span_le]
      rintro _ ⟨H₀, rfl⟩
      exact matchingSystem_derivMinor_mem_ker p hp3 he1 ha hN x hx H₀.1 H₀.2
    exact le_trans (derivMinorSpan_finrank_ge p e x hx hNDJ (Or.inr (by omega)))
      (Submodule.finrank_mono hsub)

/-- **Theorem 3 (One-Point Sharpness Arithmetic):**
At `a = e(p - 2) + 1` (`J = 0`), Fan's threshold `2a + e + max(0, a - (e - 1)(p - 2))` equals
`N + 1 = (2a + e + p - 2) + 1`. -/
theorem matchingSystem_one_point_sharpness_arith (p e : ℕ) (hp3 : 3 ≤ p) (he1 : 1 ≤ e) :
    let a := e * (p - 2) + 1
    let N := 2 * a + e + p - 2
    2 * a + e + max 0 (a - (e - 1) * (p - 2)) = N + 1 := by
  dsimp only
  have h1 : e * (p - 2) = (e - 1) * (p - 2) + (p - 2) := by
    have : e = (e - 1) + 1 := by omega
    conv_lhs => rw [this]; ring
  omega

/-- **Corollary 2 (Full-Support Solutions to `D_a^{(e)}(H)` over Large Finite Fields):**
Under the hypotheses of Theorem 3, for every finite field `F` of characteristic `p` with
`|F| > max ((N - 1) + e * (N - 1).choose (D - 1)) (N.choose a)`, there exists an affine
`N`-point NRS `H ⊂ F^{a+1}` for which `D_a^{(e)}(H)` admits a full-support solution over `F`. -/
theorem matchingSystem_large_field_fullSupport [Fintype F] [DecidableEq F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (hp3 : 3 ≤ p)
    {e a : ℕ} (he1 : 1 ≤ e) (ha : e * (p - 2) + 1 ≤ a)
    (hQ1 : (2 * a + e + p - 2 - 1) + e * (2 * a + e + p - 2 - 1).choose (derivDim p e - 1) < Fintype.card F)
    (hQ2 : (2 * a + e + p - 2).choose a < Fintype.card F) :
    ∃ (x : Fin (2 * a + e + p - 2) → F), Function.Injective x ∧
      ∃ sol ∈ matchingKernel (fun i => affineNrcVec a (x i)) (canonicalAffineAnnihilator x) e,
        ∀ C : RowIdx (Fin (2 * a + e + p - 2)) a, sol C ≠ 0 := by
  let N := 2 * a + e + p - 2
  let D := derivDim p e
  let J := a - 1 - e * (p - 2)
  have hNDJ : N = a + D + J := by
    unfold N D J derivDim
    have hD_exp : (p - 1) * (e + 1) = e * (p - 2) + e + p - 1 := by
      have : p - 1 = (p - 2) + 1 := by omega
      rw [this]; ring_nf; omega
    omega
  have hQ1' : (a + D + J - 1) + e * (a + D + J - 1).choose (D - 1) < Fintype.card F := by
    rwa [← hNDJ]
  have hQ2' : (a + D + J).choose a < Fintype.card F := by
    rwa [← hNDJ]
  rcases exists_fullSupport_momentKernel_large_field (F := F) p e a J hQ1' hQ2' with ⟨x', hx', w', hw'⟩
  -- Cast from `Fin (a + D + J)` to `Fin N` via `Fin.cast hNDJ.symm`
  let eFin : Fin N ≃ Fin (a + D + J) := finCongr hNDJ
  let x : Fin N → F := fun i => x' (eFin i)
  have hx : Function.Injective x := hx'.comp eFin.injective
  let mapH : {H : Finset (Fin N) // H.card = J} ≃ {H : Finset (Fin (a + D + J)) // H.card = J} :=
    { toFun := fun H => ⟨H.1.map eFin.toEmbedding, by rw [Finset.card_map, H.2]⟩
      invFun := fun H => ⟨H.1.map eFin.symm.toEmbedding, by rw [Finset.card_map, H.2]⟩
      left_inv := fun H => by ext i; simp
      right_inv := fun H => by ext i; simp }
  let sol : RowIdx (Fin N) a → F := fun C =>
    ∑ H₀ : {H : Finset (Fin N) // H.card = J},
      w' (mapH H₀) * derivMinorFunc (F := F) p e (Nat.Prime.one_le Fact.out) x (r := a) H₀.1 C
  refine ⟨x, hx, sol, ?_, ?_⟩
  · -- Each `derivMinorFunc ... H₀.1` lies in `matchingKernel` over `F` by lifting to `RatFunc F`
    have hmem_each : ∀ H₀ : {H : Finset (Fin N) // H.card = J},
        derivMinorFunc (F := F) p e (Nat.Prime.one_le Fact.out) x (r := a) H₀.1 ∈
          matchingKernel (fun i => affineNrcVec a (x i)) (canonicalAffineAnnihilator x) e := by
      classical
      intro H₀ M U hU hdisj
      let φ : F →+* RatFunc F := algebraMap F (RatFunc F)
      haveI : CharP (RatFunc F) p := charP_of_injective_ringHom φ.injective p
      haveI : Infinite (RatFunc F) := Infinite.of_injective (algebraMap (Polynomial F) (RatFunc F))
        (IsFractionRing.injective (Polynomial F) (RatFunc F))
      apply φ.injective
      rw [map_zero, map_sum]
      have hK := matchingSystem_derivMinor_mem_ker (K := RatFunc F) p hp3 he1 ha (by simp [N])
        (φ ∘ x) (φ.injective.comp hx) H₀.1 H₀.2 M U hU hdisj
      -- Show `φ (derivSchurEval ... (S.image x)) = derivSchurEval ... (S.image (φ ∘ x))`
      have hschur_map : ∀ S : Finset (Fin N),
          φ (derivSchurEval (F := F) p e (Nat.Prime.one_le Fact.out) (S.image x)) =
            derivSchurEval (F := RatFunc F) p e (Nat.Prime.one_le Fact.out) (S.image (φ ∘ x)) := by
        intro S
        by_cases hS : S.card = D
        · have hS1 : (S.image x).card = D := by rw [Finset.card_image_of_injective _ hx, hS]
          have hS2 : (S.image (φ ∘ x)).card = D := by
            rw [Finset.card_image_of_injective _ (φ.injective.comp hx), hS]
          let g : Fin D → F := fun k => x ((S.equivFinOfCardEq hS).symm k).1
          have hg_inj : Function.Injective g := fun k₁ k₂ h =>
            (S.equivFinOfCardEq hS).symm.injective (Subtype.ext (hx h))
          have hg_img : Finset.univ.image g = S.image x := by
            ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, g]
            constructor
            · rintro ⟨k, rfl⟩; exact ⟨((S.equivFinOfCardEq hS).symm k).1, ((S.equivFinOfCardEq hS).symm k).2, rfl⟩
            · rintro ⟨u, hu, rfl⟩; exact ⟨(S.equivFinOfCardEq hS) ⟨u, hu⟩, by simp⟩
          have hφg_img : Finset.univ.image (φ ∘ g) = S.image (φ ∘ x) := by
            ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, g]
            constructor
            · rintro ⟨k, rfl⟩; exact ⟨((S.equivFinOfCardEq hS).symm k).1, ((S.equivFinOfCardEq hS).symm k).2, rfl⟩
            · rintro ⟨u, hu, rfl⟩; exact ⟨(S.equivFinOfCardEq hS) ⟨u, hu⟩, by simp⟩
          have hV_ne : (∏ i : Fin D, ∏ j ∈ Finset.Ioi i, (φ (g j) - φ (g i))) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
              sub_ne_zero.mpr (fun h => ne_of_lt (Finset.mem_Ioi.mp hj) (hg_inj (φ.injective h.symm)))
          apply mul_left_cancel₀ hV_ne
          have h1 := congr_arg φ (derivSchurEval_mul_vandermonde (F := F) p e (Nat.Prime.one_le Fact.out) (S.image x) g hg_inj hg_img)
          have h2 := derivSchurEval_mul_vandermonde (F := RatFunc F) p e (Nat.Prime.one_le Fact.out)
            (S.image (φ ∘ x)) (φ ∘ g) (φ.injective.comp hg_inj) hφg_img
          rw [map_mul, map_prod] at h1
          simp_rw [map_prod, map_sub] at h1
          simp only [Function.comp_apply] at h2
          rw [h1, h2]
          change φ (Matrix.det (Matrix.of _)) = _
          rw [RingHom.map_det]
          congr 1; ext r' c'; simp
        · have hS1 : (S.image x).card ≠ D := by rwa [Finset.card_image_of_injective _ hx]
          have hS2 : (S.image (φ ∘ x)).card ≠ D := by
            rwa [Finset.card_image_of_injective _ (φ.injective.comp hx)]
          simp only [derivSchurEval, show derivDim p e = D from rfl, hS1, hS2, ↓reduceDIte, map_zero]
      convert hK using 2 with σ
      simp only [map_mul, map_prod, canonicalAffineAnnihilator_eval, Matching.sign, map_pow,
        map_neg, map_one, map_sub]
      congr 2
      simp only [derivMinorFunc]
      split_ifs
      · exact hschur_map _
      · simp
    have hsol_vec : sol = ∑ H₀ : {H : Finset (Fin N) // H.card = J},
        w' (mapH H₀) • derivMinorFunc (F := F) p e (Nat.Prime.one_le Fact.out) x (r := a) H₀.1 := by
      ext C; simp [sol]
    rw [hsol_vec]
    exact Submodule.sum_mem _ fun H₀ _ => Submodule.smul_mem _ _ (hmem_each H₀)
  · intro C
    let C' : RowIdx (Fin (a + D + J)) a := ⟨C.1.map eFin.toEmbedding, by rw [Finset.card_map, C.2]⟩
    have hsum : sol C = ∑ H' : {H : Finset (Fin (a + D + J)) // H.card = J},
        w' H' * derivMinorFunc (F := F) p e (Nat.Prime.one_le Fact.out) x' (r := a) H'.1 C' := by
      unfold sol
      rw [← Equiv.sum_comp mapH.symm]
      refine Finset.sum_congr rfl fun H' _ => ?_
      rw [Equiv.apply_symm_apply]
      congr 1
      have hdisj : Disjoint C.1 (mapH.symm H').1 ↔ Disjoint C'.1 H'.1 := by
        simp only [C', mapH, Equiv.coe_fn_symm_mk, Finset.disjoint_left, Finset.mem_map,
          Equiv.coe_toEmbedding]
        constructor
        · rintro h _ ⟨i, hi, rfl⟩ hH'
          exact h hi ⟨eFin i, hH', by simp⟩
        · rintro h i hi ⟨j, hj, hEq⟩
          exact h ⟨i, hi, rfl⟩ (by rw [← hEq, Equiv.apply_symm_apply]; exact hj)
      simp only [derivMinorFunc, hdisj]
      split_ifs
      · congr 1
        ext y
        simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          C', mapH, Equiv.coe_fn_symm_mk, Finset.mem_map, Equiv.coe_toEmbedding, x]
        constructor
        · rintro ⟨i, hi, rfl⟩
          refine ⟨eFin i, ?_, rfl⟩
          rintro (⟨i', hi', hEq⟩ | hi')
          · exact hi (Or.inl (eFin.injective hEq ▸ hi'))
          · exact hi (Or.inr ⟨eFin i, hi', by simp⟩)
        · rintro ⟨j, hj, rfl⟩
          refine ⟨eFin.symm j, ?_, by simp⟩
          rintro (h1 | ⟨j', hj', hEq⟩)
          · exact hj (Or.inl ⟨eFin.symm j, h1, by simp⟩)
          · exact hj (Or.inr (eFin.symm.injective hEq ▸ hj'))
      · rfl
    rw [hsum]
    exact hw' C'

end Theorem3AndCor2

end InfoTheory.PaperProofs.MdsConjectureDerivativeMinors
