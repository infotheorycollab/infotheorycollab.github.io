import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SparseEditMoments

/-!
# Unified Finite-`N` Sparse-Edit Converse (Shared by Theorems 2 and 3)

Proves the parameterized finite-`N` upper bound `condEditEntropy_le_general` on
`H_P(E^N | X^N, Y)` via the side-information decomposition `Z₁, Z₂` (Appendix B of `main.tex`),
with the sharpened boundary-edit bound `8W * (negPLogP a + 3 a)` so that the exact same theorem
yields BOTH:
* Theorem 2 (Step 3, Poisson--Skellam converse) with `W = ⌈6 log₂ n⌉`, and
* Theorem 3 (Part 1, uniform low-noise converse) with `W = ⌈6 log₂(1/a)⌉`.
-/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.InsertionDeletionChannel

private lemma probDist_map_comp_sc {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (R : ProbDist α) (f : α → β) (g : β → γ) : (R.map f).map g = R.map (g ∘ f) := by
  refine probDist_ext fun c => ?_
  unfold ProbDist.map; dsimp only
  have : ∀ b, (if g b = c then ∑ a, if f a = b then R.pmf a else 0 else 0) =
      ∑ a, if g b = c ∧ f a = b then R.pmf a else 0 := by
    intro b; split_ifs with hb
    · refine Finset.sum_congr rfl fun a _ => ?_; simp [hb]
    · symm; refine Finset.sum_eq_zero fun a _ => ?_; simp [hb]
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-! ### Definitions of side-information vectors `Z₁, Z₂, Z_comb` -/

/-- Side-information vector `Z₁`: reveals boundary edits and non-isolated edits (within distance `4W`). -/
noncomputable def revealZ1 {N : ℕ} (W : ℕ) (e : Fin N → Edit) : Fin N → Option Edit :=
  fun j =>
    if e j ≠ Edit.K ∧
        (j.1 < 4 * W ∨ N ≤ j.1 + 4 * W ∨
          ∃ k : Fin N, k ≠ j ∧ e k ≠ Edit.K ∧ k.1 ≤ j.1 + 4 * W ∧ j.1 ≤ k.1 + 4 * W)
    then some (e j)
    else none

/-- Side-information vector `Z₂`: reveals interior isolated edits where `badRun1 ∨ badPeriod2` occurs. -/
noncomputable def revealZ2 {N : ℕ} (W : ℕ) (x : Fin N → Bool) (e : Fin N → Edit)
    (r : Fin N → Bool × Bool) : Fin N → Option Edit :=
  fun j =>
    if e j ≠ Edit.K ∧ revealZ1 W e j = none ∧ (badRun1 W x e r j ∨ badPeriod2 W x j)
    then some (e j)
    else none

/-- Combined revealed-edit vector `Z = Z₁ ∪ Z₂`. -/
def combineReveal {N : ℕ} (z1 z2 : Fin N → Option Edit) : Fin N → Option Edit :=
  fun j => (z1 j).orElse (fun _ => z2 j)

/-- Every realization `(x, e, r)` satisfies `IsGoodUnrevealed` with respect to `combineReveal Z₁ Z₂`. -/
lemma isGoodUnrevealed_combineReveal {N : ℕ} (W : ℕ) (x : Fin N → Bool) (e : Fin N → Edit)
    (r : Fin N → Bool × Bool) :
    IsGoodUnrevealed W x (combineReveal (revealZ1 W e) (revealZ2 W x e r)) e r where
  revealed_eq := by
    intro j T hT
    dsimp only [combineReveal] at hT
    cases h1 : revealZ1 W e j with
    | some T1 =>
      rw [h1] at hT
      simp only [Option.orElse_some, Option.some.injEq] at hT
      subst hT
      dsimp only [revealZ1] at h1
      split_ifs at h1 with hc
      · simp only [Option.some.injEq] at h1
        exact ⟨h1, h1 ▸ hc.1⟩
    | none =>
      rw [h1] at hT
      simp only [Option.orElse_none] at hT
      dsimp only [revealZ2] at hT
      split_ifs at hT with hc
      · simp only [Option.some.injEq] at hT
        exact ⟨hT, hT ▸ hc.1⟩
  unrevealed_interior := by
    intro j hej hnone
    dsimp only [combineReveal] at hnone
    have h1 : revealZ1 W e j = none := by
      cases hz : revealZ1 W e j
      · rfl
      · rw [hz] at hnone; simp at hnone
    dsimp only [revealZ1] at h1
    by_contra hbad
    rw [if_pos] at h1
    · cases h1
    · refine ⟨hej, ?_⟩
      by_cases hlt : j.1 < 4 * W
      · exact Or.inl hlt
      · exact Or.inr (Or.inl (by omega))
  unrevealed_isolated := by
    intro j hej hnone k hkj hek
    dsimp only [combineReveal] at hnone
    have h1 : revealZ1 W e j = none := by
      cases hz : revealZ1 W e j
      · rfl
      · rw [hz] at hnone; simp at hnone
    dsimp only [revealZ1] at h1
    by_contra hclose
    rw [if_pos] at h1
    · cases h1
    · exact ⟨hej, Or.inr (Or.inr ⟨k, hkj, hek, by omega, by omega⟩)⟩
  unrevealed_not_bad1 := by
    intro j hej hnone hbad
    dsimp only [combineReveal] at hnone
    have h1 : revealZ1 W e j = none := by
      cases hz : revealZ1 W e j
      · rfl
      · rw [hz] at hnone; simp at hnone
    rw [h1, Option.orElse_none] at hnone
    dsimp only [revealZ2] at hnone
    rw [if_pos ⟨hej, h1, Or.inl hbad⟩] at hnone
    cases hnone
  unrevealed_not_bad2 := by
    intro j hej hnone hbad
    dsimp only [combineReveal] at hnone
    have h1 : revealZ1 W e j = none := by
      cases hz : revealZ1 W e j
      · rfl
      · rw [hz] at hnone; simp at hnone
    rw [h1, Option.orElse_none] at hnone
    dsimp only [revealZ2] at hnone
    rw [if_pos ⟨hej, h1, Or.inr hbad⟩] at hnone
    cases hnone

/-! ### Helper: KL divergence with an independent uniform factor -/

lemma klDivergence_prod_uniform {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (P : ProbDist α) :
    klDivergence (P.prod (ProbDist.uniform : ProbDist β))
      ((ProbDist.uniform : ProbDist α).prod (ProbDist.uniform : ProbDist β)) =
      klDivergence P ProbDist.uniform := by
  have hQ : ((ProbDist.uniform : ProbDist α).prod (ProbDist.uniform : ProbDist β)) =
      (ProbDist.uniform : ProbDist (α × β)) := probDist_ext fun ⟨a, b⟩ => by
    unfold ProbDist.prod ProbDist.uniform
    simp only [Fintype.card_prod, Nat.cast_mul]
    field_simp
  rw [hQ, klDivergence_uniform, klDivergence_uniform, shannonEntropy_prod_eq]
  have hU : shannonEntropy (ProbDist.uniform : ProbDist β) = log2 (Fintype.card β : ℝ) := by
    have h := klDivergence_uniform (ProbDist.uniform : ProbDist β)
    have h0 : klDivergence (ProbDist.uniform : ProbDist β) ProbDist.uniform = 0 := by
      unfold klDivergence
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hb
      · rfl
      · rw [div_self (ne_of_gt (lt_of_not_ge hb)), log2, Real.log_one, zero_div, mul_zero]
    linarith
  rw [hU, Fintype.card_prod, Nat.cast_mul, log2, log2, log2,
    Real.log_mul (by positivity) (by positivity)]
  ring

/-! ### Helper: marginal probabilities of `editDist` -/

lemma editDist_coord_ne_keep {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    {N : ℕ} (j : Fin N) :
    (∑ e : Fin N → Edit, if e j ≠ Edit.K then (editDist pd pi hpd hpi hp N).pmf e else 0) =
      pd + pi := by
  have hmarg : ∀ T : Edit,
      (∑ e : Fin N → Edit, if e j = T then (editDist pd pi hpd hpi hp N).pmf e else 0) =
        editProb1 pd pi T := by
    intro T
    let e_sub : { e : Fin N → Edit // e j = T } ≃ ({ i : Fin N // i ≠ j } → Edit) :=
      { toFun := fun f i => f.1 i.1
        invFun := fun g => ⟨fun i => if hi : i = j then T else g ⟨i, hi⟩, by simp⟩
        left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun i => by
          by_cases hi : i = j
          · subst hi; simp [hf]
          · simp [hi])
        right_inv := fun g => funext fun ⟨i, hi⟩ => by simp [hi] }
    rw [← Finset.sum_filter]
    rw [← Finset.sum_coe_sort]
    have hsum_sub : (∑ f : { e : Fin N → Edit // e j = T }, (editDist pd pi hpd hpi hp N).pmf f.1) =
        editProb1 pd pi T * ∑ g : { i : Fin N // i ≠ j } → Edit,
          ∏ i : { i : Fin N // i ≠ j }, editProb1 pd pi (g i) := by
      rw [Fintype.sum_equiv e_sub _ (fun g => editProb1 pd pi T * ∏ i : { i : Fin N // i ≠ j }, editProb1 pd pi (g i))]
      · rw [← Finset.mul_sum]
      · intro ⟨f, hf⟩
        unfold editDist iidDist editDist1
        dsimp only [e_sub]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hf]
        congr 1
        rw [← Finset.prod_coe_sort]
        let e_idx : { i : Fin N // i ∈ Finset.univ.erase j } ≃ { i : Fin N // i ≠ j } :=
          { toFun := fun i => ⟨i.1, (Finset.mem_erase.mp i.2).1⟩
            invFun := fun i => ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        exact Fintype.prod_equiv e_idx _ _ (fun _ => rfl)
    have hprod_one : (∑ g : { i : Fin N // i ≠ j } → Edit,
        ∏ i : { i : Fin N // i ≠ j }, editProb1 pd pi (g i)) = 1 := by
      rw [← Fintype.prod_sum]
      refine Finset.prod_eq_one fun _ _ => editProb1_sum_one pd pi
    have hcoe : (∑ f : { x // x ∈ Finset.univ.filter (fun e : Fin N → Edit => e j = T) },
        (editDist pd pi hpd hpi hp N).pmf f.1) =
        ∑ f : { e : Fin N → Edit // e j = T }, (editDist pd pi hpd hpi hp N).pmf f.1 := by
      let e_f : { x // x ∈ Finset.univ.filter (fun e : Fin N → Edit => e j = T) } ≃
          { e : Fin N → Edit // e j = T } :=
        { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      exact Fintype.sum_equiv e_f _ _ (fun _ => rfl)
    rw [hcoe, hsum_sub, hprod_one, mul_one]
  have hsplit : ∀ e : Fin N → Edit,
      (if e j ≠ Edit.K then (editDist pd pi hpd hpi hp N).pmf e else 0) =
      (if e j = Edit.D then (editDist pd pi hpd hpi hp N).pmf e else 0) +
      (if e j = Edit.I then (editDist pd pi hpd hpi hp N).pmf e else 0) := by
    intro e; cases e j <;> simp
  simp_rw [hsplit, Finset.sum_add_distrib, hmarg]
  simp [editProb1]

lemma editDist_two_coords_ne_keep {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    {N : ℕ} {j k : Fin N} (hjk : j ≠ k) :
    (∑ e : Fin N → Edit, if e j ≠ Edit.K ∧ e k ≠ Edit.K then (editDist pd pi hpd hpi hp N).pmf e else 0) =
      (pd + pi) ^ 2 := by
  have h1 : (∑ e : Fin N → Edit, if e j ≠ Edit.K ∧ e k ≠ Edit.K then (editDist pd pi hpd hpi hp N).pmf e else 0) =
      ∑ e : Fin N → Edit, ∏ i : Fin N,
        (if i = j ∨ i = k then (if e i ≠ Edit.K then editProb1 pd pi (e i) else 0) else editProb1 pd pi (e i)) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hc : e j ≠ Edit.K ∧ e k ≠ Edit.K
    · rw [if_pos hc]
      unfold editDist iidDist editDist1; dsimp only
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst hij; simp [hc.1]
      · by_cases hik : i = k
        · subst hik; simp [hc.2]
        · simp [hij, hik]
    · rw [if_neg hc]
      symm
      apply Finset.prod_eq_zero_iff.mpr
      by_cases hj : e j = Edit.K
      · exact ⟨j, Finset.mem_univ j, by simp [hj]⟩
      · have hk : e k = Edit.K := by tauto
        exact ⟨k, Finset.mem_univ k, by simp [hk]⟩
  rw [h1]
  have hps := Fintype.prod_sum (fun (i : Fin N) (T : Edit) =>
    if i = j ∨ i = k then (if T ≠ Edit.K then editProb1 pd pi T else 0) else editProb1 pd pi T)
  rw [← hps]
  have hfactor : ∀ i : Fin N,
      (∑ T : Edit, if i = j ∨ i = k then (if T ≠ Edit.K then editProb1 pd pi T else 0) else editProb1 pd pi T) =
      if i = j ∨ i = k then pd + pi else 1 := by
    intro i
    by_cases h : i = j ∨ i = k
    · simp only [h, ↓reduceIte]
      have huniv : (Finset.univ : Finset Edit) = {Edit.D, Edit.K, Edit.I} := by decide
      rw [huniv]; simp [editProb1]
    · simp only [h, ↓reduceIte]
      exact editProb1_sum_one pd pi
  simp_rw [hfactor]
  rw [← Finset.prod_filter, Finset.prod_const]
  have hcard : (Finset.univ.filter (fun i : Fin N => i = j ∨ i = k)).card = 2 := by
    have heq : Finset.univ.filter (fun i : Fin N => i = j ∨ i = k) = {j, k} := by
      ext i; simp
    rw [heq, Finset.card_pair hjk]
  rw [hcard]

/-! ### Entropy bounds for `Z₁` and `Z₂` -/

lemma shannonEntropy_revealZ1_le {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    {N W : ℕ} (P : ProbDist (Fin N → Bool))
    (ha_quarter : pd + pi ≤ 1 / 4) (ha_small : 8 * (W : ℝ) * (pd + pi) ^ 2 ≤ 1 / 4) :
    shannonEntropy ((idsJointDist pd pi hpd hpi hp N P).map (fun t => revealZ1 W t.2.1)) ≤
      (N : ℝ) * (negPLogP (8 * (W : ℝ) * (pd + pi) ^ 2) + 3 * (8 * (W : ℝ) * (pd + pi) ^ 2)) +
      (8 * (W : ℝ)) * (negPLogP (pd + pi) + 3 * (pd + pi)) := by
  set a := pd + pi
  set J := idsJointDist pd pi hpd hpi hp N P
  have hpi_le := shannonEntropy_pi_le_sum N (J.map (fun t => revealZ1 W t.2.1))
  have hcoord : ∀ j : Fin N,
      shannonEntropy ((J.map (fun t => revealZ1 W t.2.1)).map (fun z => z j)) ≤
        if 4 * W ≤ j.1 ∧ j.1 + 4 * W < N
        then negPLogP (8 * (W : ℝ) * a ^ 2) + 3 * (8 * (W : ℝ) * a ^ 2)
        else negPLogP a + 3 * a := by
    intro j
    let Qj := (J.map (fun t => revealZ1 W t.2.1)).map (fun z => z j)
    have hQj_eq : Qj = J.map (fun t => revealZ1 W t.2.1 j) := by
      dsimp only [Qj]
      rw [probDist_map_comp_sc]; rfl
    have hK0 : Qj.pmf (some Edit.K) = 0 := by
      rw [hQj_eq]; unfold ProbDist.map; dsimp only
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [if_neg]; intro h
      dsimp only [revealZ1] at h
      split_ifs at h with hc
      · simp only [Option.some.injEq] at h; exact hc.1 h
    have htern := ternary_entropy_le_negPLogP_add Qj hK0
    -- Compute `p_j = 1 - Qj.pmf none = Pr(revealZ1 W e j ≠ none)`
    have hpj_eq : 1 - Qj.pmf none =
        ∑ e : Fin N → Edit, if revealZ1 W e j ≠ none then (editDist pd pi hpd hpi hp N).pmf e else 0 := by
      have h1 : 1 - Qj.pmf none = ∑ t, if revealZ1 W t.2.1 j ≠ none then J.pmf t else 0 := by
        rw [hQj_eq, ← J.sum_one]
        unfold ProbDist.map; dsimp only
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h : revealZ1 W t.2.1 j = none <;> simp [h]
      rw [h1]
      dsimp only [J, idsJointDist, ProbDist.prod]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ x : Fin N → Bool,
          (∑ er : (Fin N → Edit) × (Fin N → Bool × Bool),
            if revealZ1 W er.1 j ≠ none then P.pmf x * ((editDist pd pi hpd hpi hp N).pmf er.1 * (replDist N).pmf er.2) else 0) =
          P.pmf x * ∑ e : Fin N → Edit, if revealZ1 W e j ≠ none then (editDist pd pi hpd hpi hp N).pmf e else 0 := by
        intro x
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h : revealZ1 W e j ≠ none
        · simp_rw [if_pos h]
          have h1 : (∑ r : Fin N → Bool × Bool, P.pmf x * ((editDist pd pi hpd hpi hp N).pmf e * (replDist N).pmf r)) =
              P.pmf x * (editDist pd pi hpd hpi hp N).pmf e * ∑ r : Fin N → Bool × Bool, (replDist N).pmf r := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
          rw [h1, (replDist N).sum_one, mul_one]
        · simp_rw [if_neg h]; simp
      simp_rw [hinner, ← Finset.sum_mul, P.sum_one, one_mul]
    have hpj_nn : 0 ≤ 1 - Qj.pmf none := by
      rw [hpj_eq]; exact Finset.sum_nonneg fun e _ => by split_ifs; exact (editDist pd pi hpd hpi hp N).nonneg e; exact le_rfl
    split_ifs with hint
    · -- Interior `j`: `Pr(revealZ1 W e j ≠ none) ≤ 8 * W * a^2`
      have hpj_le : 1 - Qj.pmf none ≤ 8 * (W : ℝ) * a ^ 2 := by
        rw [hpj_eq]
        let S := Finset.univ.filter (fun k : Fin N => k ≠ j ∧ k.1 ≤ j.1 + 4 * W ∧ j.1 ≤ k.1 + 4 * W)
        have hpt : ∀ e : Fin N → Edit,
            (if revealZ1 W e j ≠ none then (editDist pd pi hpd hpi hp N).pmf e else 0) ≤
            ∑ k ∈ S, if e j ≠ Edit.K ∧ e k ≠ Edit.K then (editDist pd pi hpd hpi hp N).pmf e else 0 := by
          intro e
          by_cases hz : revealZ1 W e j ≠ none
          · rw [if_pos hz]
            dsimp only [revealZ1] at hz
            have hc : e j ≠ Edit.K ∧ (j.1 < 4 * W ∨ N ≤ j.1 + 4 * W ∨
                ∃ k : Fin N, k ≠ j ∧ e k ≠ Edit.K ∧ k.1 ≤ j.1 + 4 * W ∧ j.1 ≤ k.1 + 4 * W) := by
              by_contra hnc; rw [if_neg hnc] at hz; exact hz rfl
            rcases hc.2 with h1 | h2 | ⟨k, hkj, hek, hk1, hk2⟩
            · omega
            · omega
            · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkj, hk1, hk2⟩
              have hterm : (editDist pd pi hpd hpi hp N).pmf e =
                  if e j ≠ Edit.K ∧ e k ≠ Edit.K then (editDist pd pi hpd hpi hp N).pmf e else 0 := by
                simp [hc.1, hek]
              have hnn : ∀ k' ∈ S, 0 ≤ if e j ≠ Edit.K ∧ e k' ≠ Edit.K then (editDist pd pi hpd hpi hp N).pmf e else 0 :=
                fun k' _ => by split_ifs; exact (editDist pd pi hpd hpi hp N).nonneg e; exact le_rfl
              have hle : (if e j ≠ Edit.K ∧ e k ≠ Edit.K then (editDist pd pi hpd hpi hp N).pmf e else 0) ≤
                  ∑ k' ∈ S, if e j ≠ Edit.K ∧ e k' ≠ Edit.K then (editDist pd pi hpd hpi hp N).pmf e else 0 :=
                Finset.single_le_sum hnn hkS
              linarith
          · rw [if_neg hz]
            exact Finset.sum_nonneg fun k _ => by split_ifs; exact (editDist pd pi hpd hpi hp N).nonneg e; exact le_rfl
        have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hpt e)
        rw [Finset.sum_comm] at hsum_le
        have heach : ∀ k ∈ S,
            (∑ e : Fin N → Edit, if e j ≠ Edit.K ∧ e k ≠ Edit.K then (editDist pd pi hpd hpi hp N).pmf e else 0) = a ^ 2 := by
          intro k hk
          have hkj : k ≠ j := (Finset.mem_filter.mp hk).2.1
          exact editDist_two_coords_ne_keep hpd hpi hp hkj.symm
        rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul] at hsum_le
        have hScard : S.card ≤ 8 * W := by
          have hsub : S.image Fin.val ⊆ Finset.Icc (j.1 - 4 * W) (j.1 + 4 * W) \ {j.1} := by
            intro x hx
            rw [Finset.mem_image] at hx
            obtain ⟨k, hk, rfl⟩ := hx
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
            exact ⟨⟨by omega, by omega⟩, fun h => hk.1 (Fin.ext h)⟩
          have hcard_eq : (S.image Fin.val).card = S.card :=
            Finset.card_image_of_injective S Fin.val_injective
          have hIcc : (Finset.Icc (j.1 - 4 * W) (j.1 + 4 * W) \ {j.1}).card = 8 * W := by
            rw [Finset.card_sdiff_of_subset (by simp [Finset.mem_Icc]), Finset.card_singleton, Nat.card_Icc]
            omega
          calc S.card = (S.image Fin.val).card := hcard_eq.symm
            _ ≤ (Finset.Icc (j.1 - 4 * W) (j.1 + 4 * W) \ {j.1}).card := Finset.card_le_card hsub
            _ = 8 * W := hIcc
        have hScard' : (S.card : ℝ) ≤ 8 * (W : ℝ) := by exact_mod_cast hScard
        have hmul := mul_le_mul_of_nonneg_right hScard' (sq_nonneg a)
        linarith
      have hmono := negPLogP_mono_on_quarter hpj_nn hpj_le ha_small
      linarith
    · -- Boundary `j`: `Pr(revealZ1 W e j ≠ none) ≤ a`
      have hpj_le : 1 - Qj.pmf none ≤ a := by
        dsimp only [a]
        rw [hpj_eq, ← editDist_coord_ne_keep hpd hpi hp j]
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases hz : revealZ1 W e j ≠ none
        · have hej : e j ≠ Edit.K := by
            dsimp only [revealZ1] at hz
            by_contra hK; rw [if_neg (fun h => h.1 hK)] at hz; exact hz rfl
          simp [hz, hej]
        · rw [if_neg hz]; split_ifs; exact (editDist pd pi hpd hpi hp N).nonneg e; exact le_rfl
      have hmono := negPLogP_mono_on_quarter hpj_nn hpj_le ha_quarter
      linarith
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcoord j)
  have hsplit_sum : (∑ j : Fin N, if 4 * W ≤ j.1 ∧ j.1 + 4 * W < N
      then negPLogP (8 * (W : ℝ) * a ^ 2) + 3 * (8 * (W : ℝ) * a ^ 2)
      else negPLogP a + 3 * a) ≤
      (N : ℝ) * (negPLogP (8 * (W : ℝ) * a ^ 2) + 3 * (8 * (W : ℝ) * a ^ 2)) +
      (8 * (W : ℝ)) * (negPLogP a + 3 * a) := by
    have h1 : ∀ j : Fin N,
        (if 4 * W ≤ j.1 ∧ j.1 + 4 * W < N
          then negPLogP (8 * (W : ℝ) * a ^ 2) + 3 * (8 * (W : ℝ) * a ^ 2)
          else negPLogP a + 3 * a) ≤
        (negPLogP (8 * (W : ℝ) * a ^ 2) + 3 * (8 * (W : ℝ) * a ^ 2)) +
        (if ¬(4 * W ≤ j.1 ∧ j.1 + 4 * W < N) then negPLogP a + 3 * a else 0) := by
      intro j
      have hnn1 : 0 ≤ negPLogP (8 * (W : ℝ) * a ^ 2) + 3 * (8 * (W : ℝ) * a ^ 2) := by
        have h0 : 0 ≤ negPLogP (8 * (W : ℝ) * a ^ 2) := by
          simpa [negPLogP] using negPLogP_mono_on_quarter le_rfl (by positivity : (0 : ℝ) ≤ 8 * (W : ℝ) * a ^ 2) ha_small
        linarith [show (0 : ℝ) ≤ 8 * (W : ℝ) * a ^ 2 by positivity]
      split_ifs with h <;> linarith
    have hsum1 := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h1 j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum1
    have hbd_card : (Finset.univ.filter (fun j : Fin N => ¬(4 * W ≤ j.1 ∧ j.1 + 4 * W < N))).card ≤ 8 * W := by
      have hsub : (Finset.univ.filter (fun j : Fin N => ¬(4 * W ≤ j.1 ∧ j.1 + 4 * W < N))).image Fin.val ⊆
          Finset.range (4 * W) ∪ Finset.Ico (N - 4 * W) N := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        have := j.isLt
        by_cases hlt : j.1 < 4 * W
        · exact Or.inl hlt
        · exact Or.inr ⟨by omega, this⟩
      have hcard_eq : ((Finset.univ.filter (fun j : Fin N => ¬(4 * W ≤ j.1 ∧ j.1 + 4 * W < N))).image Fin.val).card =
          (Finset.univ.filter (fun j : Fin N => ¬(4 * W ≤ j.1 ∧ j.1 + 4 * W < N))).card :=
        Finset.card_image_of_injective _ Fin.val_injective
      calc _ = ((Finset.univ.filter (fun j : Fin N => ¬(4 * W ≤ j.1 ∧ j.1 + 4 * W < N))).image Fin.val).card := hcard_eq.symm
        _ ≤ (Finset.range (4 * W) ∪ Finset.Ico (N - 4 * W) N).card := Finset.card_le_card hsub
        _ ≤ (Finset.range (4 * W)).card + (Finset.Ico (N - 4 * W) N).card := Finset.card_union_le _ _
        _ ≤ 4 * W + 4 * W := by rw [Finset.card_range, Nat.card_Ico]; omega
        _ = 8 * W := by omega
    have hbd_card' : ((Finset.univ.filter (fun j : Fin N => ¬(4 * W ≤ j.1 ∧ j.1 + 4 * W < N))).card : ℝ) ≤ 8 * (W : ℝ) := by
      exact_mod_cast hbd_card
    have hnn2 : 0 ≤ negPLogP a + 3 * a := by
      have h0 : 0 ≤ negPLogP a := by
        simpa [negPLogP] using negPLogP_mono_on_quarter le_rfl (by linarith : (0 : ℝ) ≤ a) ha_quarter
      linarith
    have hmul := mul_le_mul_of_nonneg_right hbd_card' hnn2
    linarith
  exact le_trans hpi_le (le_trans hsum_le hsplit_sum)

lemma shannonEntropy_revealZ2_le {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    {N W : ℕ} (hW : 2 ≤ W) (hNW : 10 * W < N) (P : ProbDist (Fin N → Bool))
    (hp2_quarter : (pd + pi) * (((2 * W + 1 : ℝ) / ((W / 2 : ℕ) : ℝ)) * (((N : ℝ) - shannonEntropy P) / (N : ℝ)) +
        6 * (1 / 2 : ℝ) ^ (W - W / 2) / ((W / 2 : ℕ) : ℝ)) ≤ 1 / 4) :
    shannonEntropy ((idsJointDist pd pi hpd hpi hp N P).map (fun t => revealZ2 W t.1 t.2.1 t.2.2)) ≤
      (N : ℝ) * (negPLogP ((pd + pi) * (((2 * W + 1 : ℝ) / ((W / 2 : ℕ) : ℝ)) * (((N : ℝ) - shannonEntropy P) / (N : ℝ)) +
          6 * (1 / 2 : ℝ) ^ (W - W / 2) / ((W / 2 : ℕ) : ℝ))) +
        3 * ((pd + pi) * (((2 * W + 1 : ℝ) / ((W / 2 : ℕ) : ℝ)) * (((N : ℝ) - shannonEntropy P) / (N : ℝ)) +
          6 * (1 / 2 : ℝ) ^ (W - W / 2) / ((W / 2 : ℕ) : ℝ)))) := by
  set a := pd + pi
  set J := idsJointDist pd pi hpd hpi hp N P
  set t : ℕ := W / 2
  have ht_pos : 0 < t := by dsimp [t]; omega
  have ht_pos' : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hN_pos : 0 < N := by omega
  have hN_pos' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hpi_le := shannonEntropy_pi_le_sum N (J.map (fun s => revealZ2 W s.1 s.2.1 s.2.2))
  -- Define `q j := 1 - Qj.pmf none = Pr(revealZ2 W X E R j ≠ none)`
  let q : Fin N → ℝ := fun j =>
    1 - ((J.map (fun s => revealZ2 W s.1 s.2.1 s.2.2)).map (fun z => z j)).pmf none
  have hq_nn : ∀ j : Fin N, 0 ≤ q j := fun j => by
    dsimp only [q]
    have hle : ((J.map (fun s => revealZ2 W s.1 s.2.1 s.2.2)).map (fun z => z j)).pmf none ≤ 1 := by
      have := ((J.map (fun s => revealZ2 W s.1 s.2.1 s.2.2)).map (fun z => z j)).sum_one
      exact le_trans (Finset.single_le_sum (fun x _ => ((J.map (fun s => revealZ2 W s.1 s.2.1 s.2.2)).map (fun z => z j)).nonneg x) (Finset.mem_univ none)) (le_of_eq this)
    linarith
  have hcoord : ∀ j : Fin N,
      shannonEntropy ((J.map (fun s => revealZ2 W s.1 s.2.1 s.2.2)).map (fun z => z j)) ≤
        negPLogP (q j) + 3 * q j := by
    intro j
    apply ternary_entropy_le_negPLogP_add
    rw [probDist_map_comp_sc]
    unfold ProbDist.map; dsimp only
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [if_neg]; intro h
    simp only [Function.comp_apply, revealZ2] at h
    split_ifs at h with hc
    simp only [Option.some.injEq] at h; exact hc.1 h
  -- Upper bound `q j` via `prob_event_le_of_kl` for each interior `j`
  have hq_le : ∀ j : Fin N,
      q j ≤ if hj : j.1 + (2 * W + 1) ≤ N
        then a * ((windowDeficit P j.1 hj + 6 * (1 / 2 : ℝ) ^ (W - t)) / (t : ℝ))
        else 0 := by
    intro j
    have hq_eq : q j = ∑ s, if revealZ2 W s.1 s.2.1 s.2.2 j ≠ none then J.pmf s else 0 := by
      have h1 : q j = 1 - (J.map (fun s => revealZ2 W s.1 s.2.1 s.2.2 j)).pmf none := by
        dsimp only [q]; rw [probDist_map_comp_sc]; rfl
      rw [h1, ← J.sum_one]
      unfold ProbDist.map; dsimp only
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : revealZ2 W s.1 s.2.1 s.2.2 j = none <;> simp [h]
    by_cases hj : j.1 + (2 * W + 1) ≤ N
    · rw [dif_pos hj, hq_eq]
      -- Note that `revealZ2 W x e r j ≠ none` implies `e j ≠ K` and `(localBadRun1 W (e j) (win j x) (r j) ∨ localBadPeriod2 W (win j x))`
      have hbad_imp : ∀ (x : Fin N → Bool) (e : Fin N → Edit) (r : Fin N → Bool × Bool),
          revealZ2 W x e r j ≠ none →
          e j ≠ Edit.K ∧ (localBadRun1 W (e j) (windowSlice j.1 hj x) (r j) ∨ localBadPeriod2 W (windowSlice j.1 hj x)) := by
        intro x e r hz
        dsimp only [revealZ2] at hz
        have hc : e j ≠ Edit.K ∧ revealZ1 W e j = none ∧ (badRun1 W x e r j ∨ badPeriod2 W x j) := by
          by_contra hnc; rw [if_neg hnc] at hz; exact hz rfl
        refine ⟨hc.1, ?_⟩
        rcases hc.2.2 with h1 | h2
        · left
          dsimp only [badRun1] at h1
          rw [dif_pos ⟨by omega, by omega⟩] at h1
          dsimp only [localBadRun1]
          rw [dif_pos (by omega)]
          cases he : e j with
          | K => exact absurd he hc.1
          | D =>
            rw [he] at h1
            intro s; simpa [windowSlice] using h1 s
          | I =>
            rw [he] at h1
            refine ⟨by simpa [windowSlice] using h1.1, by simpa [windowSlice] using h1.2.1, fun s => ?_⟩
            simpa [windowSlice, show j.1 + (1 + s.1) = j.1 + 1 + s.1 by omega] using h1.2.2 s
        · right
          dsimp only [badPeriod2] at h2
          rw [dif_pos (by omega)] at h2
          intro i hi
          have h2' := h2 ⟨j.1 + i.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          simpa [windowSlice, show j.1 + i.1 - 2 = j.1 + (i.1 - 2) by omega] using h2'
      -- Bound by sum over `T ∈ {D, I}` of `editProb1 pd pi T * Pr_{P^*_{+,j}}(localBad W T)`
      have hprob_T : ∀ T : Edit,
          (∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
            if localBadRun1 W T p.1 p.2 ∨ localBadPeriod2 W p.1
            then ((windowMarginal P j.1 hj).prod ProbDist.uniform).pmf p else 0) ≤
          (windowDeficit P j.1 hj + 6 * (1 / 2 : ℝ) ^ (W - t)) / (t : ℝ) := by
        intro T
        have hdv := prob_event_le_of_kl ((windowMarginal P j.1 hj).prod ProbDist.uniform)
          (ProbDist.uniform.prod ProbDist.uniform)
          (fun p hp => by
            exfalso; unfold ProbDist.prod ProbDist.uniform at hp
            have hpos : (0 : ℝ) < (1 / (Fintype.card (Fin (2 * W + 1) → Bool) : ℝ)) *
                (1 / (Fintype.card (Bool × Bool) : ℝ)) := by positivity
            linarith)
          (fun p => localBadRun1 W T p.1 p.2 ∨ localBadPeriod2 W p.1)
          (t := (t : ℝ)) (q₀ := 3 * (1 / 2 : ℝ) ^ W) ht_pos'
          (by convert localBad_uniform_prob_le W hW T)
        rw [klDivergence_prod_uniform, ← windowDeficit_eq_kl] at hdv
        have hlog_le : log2 (1 + 3 * (1 / 2 : ℝ) ^ W * (2 : ℝ) ^ (t : ℝ)) ≤ 6 * (1 / 2 : ℝ) ^ (W - t) := by
          have hpow : (1 / 2 : ℝ) ^ W * (2 : ℝ) ^ (t : ℝ) = (1 / 2 : ℝ) ^ (W - t) := by
            rw [Real.rpow_natCast]
            have hWsplit : W = (W - t) + t := by dsimp [t]; omega
            conv_lhs => rw [hWsplit, pow_add]
            have h1 : (1 / 2 : ℝ) ^ t * (2 : ℝ) ^ t = 1 := by rw [← mul_pow]; norm_num
            rw [mul_assoc, h1, mul_one]
          rw [show 3 * (1 / 2 : ℝ) ^ W * (2 : ℝ) ^ (t : ℝ) = 3 * ((1 / 2 : ℝ) ^ W * (2 : ℝ) ^ (t : ℝ)) by ring,
            hpow]
          have hlog1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 3 * (1 / 2 : ℝ) ^ (W - t))
          have hlog2 := half_le_log_two
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
          unfold log2
          rw [div_le_iff₀ hlog2_pos]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (W - t)]
        rw [le_div_iff₀ ht_pos', mul_comm]
        have hdv' : (t : ℝ) * (∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
            if localBadRun1 W T p.1 p.2 ∨ localBadPeriod2 W p.1
            then ((windowMarginal P j.1 hj).prod ProbDist.uniform).pmf p else 0) ≤
            windowDeficit P j.1 hj + log2 (1 + 3 * (1 / 2 : ℝ) ^ W * (2 : ℝ) ^ (t : ℝ)) := by
          refine le_trans (le_of_eq ?_) hdv
          congr 1
          exact Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl
        linarith [hdv', hlog_le]
      -- Connect the sum over `s = (x, e, r)` to `pd * Pr(B_D) + pi * Pr(B_I)`
      have hfactor : (∑ s, if revealZ2 W s.1 s.2.1 s.2.2 j ≠ none then J.pmf s else 0) ≤
          pd * (∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
            if localBadRun1 W Edit.D p.1 p.2 ∨ localBadPeriod2 W p.1
            then ((windowMarginal P j.1 hj).prod ProbDist.uniform).pmf p else 0) +
          pi * (∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
            if localBadRun1 W Edit.I p.1 p.2 ∨ localBadPeriod2 W p.1
            then ((windowMarginal P j.1 hj).prod ProbDist.uniform).pmf p else 0) := by
        have hstep1 : (∑ s, if revealZ2 W s.1 s.2.1 s.2.2 j ≠ none then J.pmf s else 0) ≤
            (∑ s, if s.2.1 j = Edit.D ∧ (localBadRun1 W Edit.D (windowSlice j.1 hj s.1) (s.2.2 j) ∨
                localBadPeriod2 W (windowSlice j.1 hj s.1)) then J.pmf s else 0) +
            (∑ s, if s.2.1 j = Edit.I ∧ (localBadRun1 W Edit.I (windowSlice j.1 hj s.1) (s.2.2 j) ∨
                localBadPeriod2 W (windowSlice j.1 hj s.1)) then J.pmf s else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hz : revealZ2 W s.1 s.2.1 s.2.2 j ≠ none
          · obtain ⟨hne, hbad⟩ := hbad_imp s.1 s.2.1 s.2.2 hz
            cases he : s.2.1 j with
            | K => exact absurd he hne
            | D => rw [he] at hbad; simp [hz, he, hbad]
            | I => rw [he] at hbad; simp [hz, he, hbad]
          · rw [if_neg hz]
            have h1 : 0 ≤ if s.2.1 j = Edit.D ∧ (localBadRun1 W Edit.D (windowSlice j.1 hj s.1) (s.2.2 j) ∨
                localBadPeriod2 W (windowSlice j.1 hj s.1)) then J.pmf s else 0 := by
              split_ifs; exact J.nonneg s; exact le_rfl
            have h2 : 0 ≤ if s.2.1 j = Edit.I ∧ (localBadRun1 W Edit.I (windowSlice j.1 hj s.1) (s.2.2 j) ∨
                localBadPeriod2 W (windowSlice j.1 hj s.1)) then J.pmf s else 0 := by
              split_ifs; exact J.nonneg s; exact le_rfl
            linarith
        have hmarg_T : ∀ T : Edit,
            (∑ s, if s.2.1 j = T ∧ (localBadRun1 W T (windowSlice j.1 hj s.1) (s.2.2 j) ∨
                localBadPeriod2 W (windowSlice j.1 hj s.1)) then J.pmf s else 0) =
            editProb1 pd pi T * ∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
              if localBadRun1 W T p.1 p.2 ∨ localBadPeriod2 W p.1
              then ((windowMarginal P j.1 hj).prod ProbDist.uniform).pmf p else 0 := by
          intro T
          -- Factor `J = P × editDist × replDist`
          have hE_T : (∑ e : Fin N → Edit, if e j = T then (editDist pd pi hpd hpi hp N).pmf e else 0) =
              editProb1 pd pi T := by
            let e_sub : { e : Fin N → Edit // e j = T } ≃ ({ i : Fin N // i ≠ j } → Edit) :=
              { toFun := fun f i => f.1 i.1
                invFun := fun g => ⟨fun i => if hi : i = j then T else g ⟨i, hi⟩, by simp⟩
                left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun i => by
                  by_cases hi : i = j
                  · subst hi; simp [hf]
                  · simp [hi])
                right_inv := fun g => funext fun ⟨i, hi⟩ => by simp [hi] }
            rw [← Finset.sum_filter, ← Finset.sum_coe_sort]
            have hcoe : (∑ f : { x // x ∈ Finset.univ.filter (fun e : Fin N → Edit => e j = T) },
                (editDist pd pi hpd hpi hp N).pmf f.1) =
                ∑ f : { e : Fin N → Edit // e j = T }, (editDist pd pi hpd hpi hp N).pmf f.1 := by
              let e_f : { x // x ∈ Finset.univ.filter (fun e : Fin N → Edit => e j = T) } ≃
                  { e : Fin N → Edit // e j = T } :=
                { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
                  invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
                  left_inv := fun ⟨_, _⟩ => rfl
                  right_inv := fun ⟨_, _⟩ => rfl }
              exact Fintype.sum_equiv e_f _ _ (fun _ => rfl)
            rw [hcoe]
            rw [Fintype.sum_equiv e_sub _ (fun g => editProb1 pd pi T * ∏ i : { i : Fin N // i ≠ j }, editProb1 pd pi (g i))]
            · rw [← Finset.mul_sum, ← Fintype.prod_sum]
              rw [Finset.prod_eq_one (fun _ _ => editProb1_sum_one pd pi), mul_one]
            · intro ⟨f, hf⟩
              unfold editDist iidDist editDist1; dsimp only [e_sub]
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hf]
              congr 1; rw [← Finset.prod_coe_sort]
              let e_idx : { i : Fin N // i ∈ Finset.univ.erase j } ≃ { i : Fin N // i ≠ j } :=
                { toFun := fun i => ⟨i.1, (Finset.mem_erase.mp i.2).1⟩
                  invFun := fun i => ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩⟩
                  left_inv := fun ⟨_, _⟩ => rfl
                  right_inv := fun ⟨_, _⟩ => rfl }
              exact Fintype.prod_equiv e_idx _ _ (fun _ => rfl)
          have hR_b : ∀ b : Bool × Bool,
              (∑ r : Fin N → Bool × Bool, if r j = b then (replDist N).pmf r else 0) =
                (ProbDist.uniform : ProbDist (Bool × Bool)).pmf b := by
            intro b
            rw [← Finset.sum_filter]
            simp_rw [replDist_pmf]
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : (Finset.univ.filter (fun r : Fin N → Bool × Bool => r j = b)).card = 4 ^ (N - 1) := by
              let e_sub : { r : Fin N → Bool × Bool // r j = b } ≃ ({ i : Fin N // i ≠ j } → Bool × Bool) :=
                { toFun := fun f i => f.1 i.1
                  invFun := fun g => ⟨fun i => if hi : i = j then b else g ⟨i, hi⟩, by simp⟩
                  left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun i => by
                    by_cases hi : i = j
                    · subst hi; simp [hf]
                    · simp [hi])
                  right_inv := fun g => funext fun ⟨i, hi⟩ => by simp [hi] }
              rw [← Fintype.card_subtype, Fintype.card_congr e_sub, Fintype.card_fun,
                Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype_compl,
                Fintype.card_subtype_eq, Fintype.card_fin]
            rw [hcard]
            unfold ProbDist.uniform
            simp only [Fintype.card_prod, Fintype.card_bool]
            have hN1 : N = (N - 1) + 1 := by omega
            conv_lhs => rw [hN1, pow_succ]
            push_cast; rw [one_div_pow]
            have h4ne : (4 : ℝ) ^ (N - 1) ≠ 0 := by positivity
            field_simp
          -- Rewrite LHS by factoring out `e` first, then projecting `(x, r)` to `(windowSlice j.1 hj x, r j)`
          have hsplit_s : ∀ (x : Fin N → Bool) (e : Fin N → Edit) (r : Fin N → Bool × Bool),
              (if e j = T ∧ (localBadRun1 W T (windowSlice j.1 hj x) (r j) ∨ localBadPeriod2 W (windowSlice j.1 hj x))
                then P.pmf x * ((editDist pd pi hpd hpi hp N).pmf e * (replDist N).pmf r) else 0) =
              (if e j = T then (editDist pd pi hpd hpi hp N).pmf e else 0) *
              (if localBadRun1 W T (windowSlice j.1 hj x) (r j) ∨ localBadPeriod2 W (windowSlice j.1 hj x)
                then P.pmf x * (replDist N).pmf r else 0) := by
            intro x e r
            by_cases h1 : e j = T <;>
            by_cases h2 : localBadRun1 W T (windowSlice j.1 hj x) (r j) ∨ localBadPeriod2 W (windowSlice j.1 hj x) <;>
            simp [h1, h2] <;> ring
          have hfac_lhs : (∑ s : (Fin N → Bool) × (Fin N → Edit) × (Fin N → Bool × Bool),
              if s.2.1 j = T ∧ (localBadRun1 W T (windowSlice j.1 hj s.1) (s.2.2 j) ∨
                localBadPeriod2 W (windowSlice j.1 hj s.1)) then J.pmf s else 0) =
              editProb1 pd pi T * ∑ x : Fin N → Bool, ∑ r : Fin N → Bool × Bool,
                if localBadRun1 W T (windowSlice j.1 hj x) (r j) ∨ localBadPeriod2 W (windowSlice j.1 hj x)
                then P.pmf x * (replDist N).pmf r else 0 := by
            dsimp only [J, idsJointDist, ProbDist.prod]
            rw [Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type, hsplit_s, ← Finset.mul_sum, ← Finset.sum_mul, hE_T, ← Finset.mul_sum]
          rw [hfac_lhs]
          congr 1
          have hfib2 : ∀ (w : Fin (2 * W + 1) → Bool) (b : Bool × Bool),
              (if localBadRun1 W T w b ∨ localBadPeriod2 W w
                then ((windowMarginal P j.1 hj).prod ProbDist.uniform).pmf (w, b) else 0) =
              ∑ x : Fin N → Bool, ∑ r : Fin N → Bool × Bool,
                if (windowSlice j.1 hj x, r j) = (w, b) ∧
                  (localBadRun1 W T (windowSlice j.1 hj x) (r j) ∨ localBadPeriod2 W (windowSlice j.1 hj x))
                then P.pmf x * (replDist N).pmf r else 0 := by
            intro w b
            unfold ProbDist.prod windowMarginal ProbDist.map; dsimp only
            rw [← hR_b b]
            by_cases hb : localBadRun1 W T w b ∨ localBadPeriod2 W w
            · rw [if_pos hb, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hw : windowSlice j.1 hj x = w
              · subst hw
                by_cases hr : r j = b
                · subst hr; simp [hb]
                · simp [hr]
              · simp [hw]
            · rw [if_neg hb]
              symm
              refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun r _ => ?_
              rw [if_neg]
              rintro ⟨hpair, hbad⟩
              have hw : windowSlice j.1 hj x = w := (Prod.mk.inj hpair).1
              have hr : r j = b := (Prod.mk.inj hpair).2
              rw [hw, hr] at hbad
              exact hb hbad
          symm
          have hstep_fib : (∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
              if localBadRun1 W T p.1 p.2 ∨ localBadPeriod2 W p.1
              then ((windowMarginal P j.1 hj).prod ProbDist.uniform).pmf p else 0) =
              ∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
              ∑ x : Fin N → Bool, ∑ r : Fin N → Bool × Bool,
                if (windowSlice j.1 hj x, r j) = p ∧
                  (localBadRun1 W T (windowSlice j.1 hj x) (r j) ∨ localBadPeriod2 W (windowSlice j.1 hj x))
                then P.pmf x * (replDist N).pmf r else 0 :=
            Finset.sum_congr rfl fun p _ => hfib2 p.1 p.2
          rw [hstep_fib, Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single (windowSlice j.1 hj x, r j)]
          · simp
          · intro p _ hp; simp [Ne.symm hp]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hmarg_T Edit.D, hmarg_T Edit.I] at hstep1
        simpa [editProb1] using hstep1
      have hD := mul_le_mul_of_nonneg_left (hprob_T Edit.D) hpd
      have hI := mul_le_mul_of_nonneg_left (hprob_T Edit.I) hpi
      linarith
    · -- `j.1 + (2 * W + 1) > N`: then `revealZ1 W e j ≠ none` whenever `e j ≠ K`, so `revealZ2 W x e r j = none`!
      rw [dif_neg hj, hq_eq]
      have h0 : ∀ s : (Fin N → Bool) × (Fin N → Edit) × (Fin N → Bool × Bool),
          revealZ2 W s.1 s.2.1 s.2.2 j = none := by
        intro s
        dsimp only [revealZ2]
        rw [if_neg]
        rintro ⟨he, hz1, _⟩
        dsimp only [revealZ1] at hz1
        rw [if_pos ⟨he, Or.inr (Or.inl (by omega))⟩] at hz1
        cases hz1
      simp [h0]
  -- Sum `q j` over `j : Fin N` using `sum_windowDeficit_le`!
  set S_int : Finset ℕ := Finset.range (N - 2 * W)
  have hS_int : ∀ s ∈ S_int, s + (2 * W + 1) ≤ N := by
    intro s hs; rw [Finset.mem_range] at hs; omega
  have hsum_q : ∑ j : Fin N, q j ≤
      a * (((2 * W + 1 : ℝ) * ((N : ℝ) - shannonEntropy P) + (N : ℝ) * (6 * (1 / 2 : ℝ) ^ (W - t))) / (t : ℝ)) := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hq_le j)
    have h2 : (∑ j : Fin N, if hj : j.1 + (2 * W + 1) ≤ N
        then a * ((windowDeficit P j.1 hj + 6 * (1 / 2 : ℝ) ^ (W - t)) / (t : ℝ)) else 0) =
        a * ((∑ s ∈ S_int.attach, windowDeficit P s.1 (hS_int s.1 s.2) +
          (S_int.card : ℝ) * (6 * (1 / 2 : ℝ) ^ (W - t))) / (t : ℝ)) := by
      have hsplit : ∀ j : Fin N,
          (if hj : j.1 + (2 * W + 1) ≤ N
            then a * ((windowDeficit P j.1 hj + 6 * (1 / 2 : ℝ) ^ (W - t)) / (t : ℝ)) else 0) =
          (a / (t : ℝ)) * (if hj : j.1 + (2 * W + 1) ≤ N then windowDeficit P j.1 hj else 0) +
          (a / (t : ℝ)) * (if j.1 + (2 * W + 1) ≤ N then 6 * (1 / 2 : ℝ) ^ (W - t) else 0) := by
        intro j; split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hdef_eq : (∑ j : Fin N, if hj : j.1 + (2 * W + 1) ≤ N then windowDeficit P j.1 hj else 0) =
          ∑ s ∈ S_int.attach, windowDeficit P s.1 (hS_int s.1 s.2) := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin N => j.1 + (2 * W + 1) ≤ N) Finset.univ)]
        · refine Finset.sum_bij (fun j hj => ⟨j.1, by
              rw [Finset.mem_filter] at hj; rw [Finset.mem_range]; omega⟩)
            (fun _ _ => Finset.mem_attach _ _)
            (fun j₁ _ j₂ _ h => Fin.ext (congrArg Subtype.val h))
            (fun ⟨s, hs⟩ _ => ⟨⟨s, by rw [Finset.mem_range] at hs; omega⟩,
              by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; rw [Finset.mem_range] at hs; omega⟩,
              rfl⟩)
            (fun j hj => by rw [Finset.mem_filter] at hj; exact dif_pos hj.2)
        · intro j _ hj; rw [Finset.mem_filter] at hj
          exact dif_neg (fun h => hj ⟨Finset.mem_univ j, h⟩)
      have hcnt_eq : (∑ j : Fin N, if j.1 + (2 * W + 1) ≤ N then (6 * (1 / 2 : ℝ) ^ (W - t)) else 0) =
          (S_int.card : ℝ) * (6 * (1 / 2 : ℝ) ^ (W - t)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun j : Fin N => j.1 + (2 * W + 1) ≤ N)).card = S_int.card := by
          have himg : (Finset.univ.filter (fun j : Fin N => j.1 + (2 * W + 1) ≤ N)).image Fin.val = S_int := by
            ext s; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S_int, Finset.mem_range]
            constructor
            · rintro ⟨j, hj, rfl⟩; omega
            · intro hs; exact ⟨⟨s, by omega⟩, by dsimp; omega, rfl⟩
          rw [← himg, Finset.card_image_of_injective _ Fin.val_injective]
        exact_mod_cast hcard
      rw [hdef_eq, hcnt_eq]; ring
    have hdef_le := sum_windowDeficit_le (by omega : 0 < 2 * W + 1) P S_int hS_int
    have hScard_le : (S_int.card : ℝ) ≤ (N : ℝ) := by
      rw [Finset.card_range]; exact_mod_cast Nat.sub_le N (2 * W)
    have hnum_le : ∑ s ∈ S_int.attach, windowDeficit P s.1 (hS_int s.1 s.2) +
        (S_int.card : ℝ) * (6 * (1 / 2 : ℝ) ^ (W - t)) ≤
        (2 * W + 1 : ℝ) * ((N : ℝ) - shannonEntropy P) + (N : ℝ) * (6 * (1 / 2 : ℝ) ^ (W - t)) := by
      have h1' : (S_int.card : ℝ) * (6 * (1 / 2 : ℝ) ^ (W - t)) ≤ (N : ℝ) * (6 * (1 / 2 : ℝ) ^ (W - t)) :=
        mul_le_mul_of_nonneg_right hScard_le (by positivity)
      have hcast : ((2 * W + 1 : ℕ) : ℝ) = (2 * W + 1 : ℝ) := by push_cast; ring
      rw [hcast] at hdef_le
      linarith
    have hdiv_le := div_le_div_of_nonneg_right hnum_le (le_of_lt ht_pos')
    have ha_nn : 0 ≤ a := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv_le ha_nn
    linarith
  have havg_le : (∑ j : Fin N, q j) / (N : ℝ) ≤
      a * (((2 * W + 1 : ℝ) / (t : ℝ)) * (((N : ℝ) - shannonEntropy P) / (N : ℝ)) +
        6 * (1 / 2 : ℝ) ^ (W - t) / (t : ℝ)) := by
    rw [div_le_iff₀ hN_pos']
    have heq : a * (((2 * W + 1 : ℝ) / (t : ℝ)) * (((N : ℝ) - shannonEntropy P) / (N : ℝ)) +
        6 * (1 / 2 : ℝ) ^ (W - t) / (t : ℝ)) * (N : ℝ) =
        a * (((2 * W + 1 : ℝ) * ((N : ℝ) - shannonEntropy P) + (N : ℝ) * (6 * (1 / 2 : ℝ) ^ (W - t))) / (t : ℝ)) := by
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos'
      have htne : (t : ℝ) ≠ 0 := ne_of_gt ht_pos'
      field_simp
    rw [heq]; exact hsum_q
  have havg_nn : 0 ≤ (∑ j : Fin N, q j) / (N : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun j _ => hq_nn j) (le_of_lt hN_pos')
  have hconc := sum_negPLogP_le_mul_avg hN_pos q hq_nn
  have hmono := negPLogP_mono_on_quarter havg_nn havg_le hp2_quarter
  have hsum_coord := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcoord j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_coord
  have hsum_q_mul : ∑ j : Fin N, q j ≤
      (N : ℝ) * (a * (((2 * W + 1 : ℝ) / (t : ℝ)) * (((N : ℝ) - shannonEntropy P) / (N : ℝ)) +
        6 * (1 / 2 : ℝ) ^ (W - t) / (t : ℝ))) := by
    have := (div_le_iff₀ hN_pos').mp havg_le
    linarith
  have hmul_neg := mul_le_mul_of_nonneg_left hmono (le_of_lt hN_pos')
  linarith

/-! ### Conditional edit entropy given `(X^N, Y, Z_comb)` via parser + Gibbs transfer -/

set_option maxHeartbeats 800000 in
lemma condEditEntropy_given_Zcomb_le {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    {N W : ℕ} (hW : 2 ≤ W) (hNW : 10 * W < N) (P : ProbDist (Fin N → Bool))
    (hδ_small : (2 * W + 1 : ℝ) * (((N : ℝ) - shannonEntropy P) / (N : ℝ)) / K0_const ≤ 1 / 4) :
    condEntropy ((idsJointDist pd pi hpd hpi hp N P).map (fun s =>
      (s.2.1, ((s.1, idsOut s.1 s.2.1 s.2.2), combineReveal (revealZ1 W s.2.1) (revealZ2 W s.1 s.2.1 s.2.2))))) ≤
      (N : ℝ) * (pd + pi) * c_const +
      2 * (N : ℝ) * (pd + pi) * Real.sqrt (K0_const * (2 * W + 1 : ℝ) * (((N : ℝ) - shannonEntropy P) / (N : ℝ))) := by
  set a := pd + pi
  set J := idsJointDist pd pi hpd hpi hp N P
  set δ := ((N : ℝ) - shannonEntropy P) / (N : ℝ)
  have hN_pos : 0 < N := by omega
  have hN_pos' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hD_nn : 0 ≤ (N : ℝ) - shannonEntropy P := by
    have := klDivergence_nonneg P ProbDist.uniform (absCont_uniform P)
    rw [klDivergence_uniform_fin_bool] at this; exact this
  have hδ_nn : 0 ≤ δ := div_nonneg hD_nn (le_of_lt hN_pos')
  -- Step 1: Apply `condEntropy_le_expected_of_support` + `card_goodUnrevealed_le_prod_localCompat`!
  let Q := J.map (fun s =>
    (s.2.1, ((s.1, idsOut s.1 s.2.1 s.2.2), combineReveal (revealZ1 W s.2.1) (revealZ2 W s.1 s.2.1 s.2.2))))
  -- Upper bound function `f (e, ((x, y), z))` = sum over interior `j` with `e j ≠ K` of `log₂(localCompat)`
  -- Wait: `f` in `condEntropy_le_expected_of_support` is a function of `(a, b) = (e, ((x, y), z))`.
  -- Notice `localCompatCount` depends on `r j` when `e j = I`, which IS uniquely determined by `y` and `e`!
  -- Even simpler: let `f(e, ((x, y), z)) := Real.logb 2 ((Finset.univ.filter (fun e' => Q.pmf (e', ((x, y), z)) > 0)).card : ℝ)`
  -- and bound that directly at every `s = (x, e, r)` using `card_goodUnrevealed_le_prod_localCompat`!
  have hsupp_bound : condEntropy Q ≤
      ∑ s, J.pmf s *
        (∑ j : Fin N, if hj : W ≤ j.1 ∧ j.1 + W < N then
          if s.2.1 j = Edit.D then log2 (M_D (2 * W + 1) (localWindow W s.1 j hj) ⟨W, by omega⟩ : ℝ)
          else if s.2.1 j = Edit.I then log2 (M_I (2 * W + 1) (localWindow W s.1 j hj) ⟨W, by omega⟩ (s.2.2 j).1 (s.2.2 j).2 : ℝ)
          else 0
        else 0) := by
    let suppCard : ((Fin N → Bool) × OutType N) × (Fin N → Option Edit) → ℕ :=
      fun b => (Finset.univ.filter (fun e' : Fin N → Edit => 0 < Q.pmf (e', b))).card
    have hce := condEntropy_le_expected_of_support Q (fun _ b => Real.logb 2 (suppCard b : ℝ)) (by
      intro e b hpos
      have hsub : Finset.univ.filter (fun e' : Fin N → Edit => Q.pmf (e', b) > 0) ⊆
          Finset.univ.filter (fun e' : Fin N → Edit => 0 < Q.pmf (e', b)) := subset_refl _
      exact le_refl _)
    -- Rewrite `∑ ab, Q.pmf ab * logb 2 (suppCard ab.2)` as `∑ s, J.pmf s * logb 2 (suppCard (b s))`
    have hQ_exp : (∑ ab : (Fin N → Edit) × (((Fin N → Bool) × OutType N) × (Fin N → Option Edit)),
        Q.pmf ab * Real.logb 2 (suppCard ab.2 : ℝ)) =
        ∑ s, J.pmf s * Real.logb 2 (suppCard ((s.1, idsOut s.1 s.2.1 s.2.2),
          combineReveal (revealZ1 W s.2.1) (revealZ2 W s.1 s.2.1 s.2.2)) : ℝ) := by
      unfold Q ProbDist.map; dsimp only
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single (s.2.1, ((s.1, idsOut s.1 s.2.1 s.2.2),
          combineReveal (revealZ1 W s.2.1) (revealZ2 W s.1 s.2.1 s.2.2)))]
      · simp
      · intro ab _ hab; simp [Ne.symm hab]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hQ_exp] at hce
    refine le_trans hce (Finset.sum_le_sum fun s _ => ?_)
    by_cases hJs : J.pmf s = 0
    · simp [hJs]
    · refine mul_le_mul_of_nonneg_left ?_ (J.nonneg s)
      set b := ((s.1, idsOut s.1 s.2.1 s.2.2), combineReveal (revealZ1 W s.2.1) (revealZ2 W s.1 s.2.1 s.2.2))
      set z := combineReveal (revealZ1 W s.2.1) (revealZ2 W s.1 s.2.1 s.2.2)
      set y := idsOutList (List.ofFn s.1) (List.ofFn s.2.1) (List.ofFn s.2.2)
      have hgood := isGoodUnrevealed_combineReveal W s.1 s.2.1 s.2.2
      have hcard_le : suppCard b ≤
          ∏ t : Fin (unrevealedListFrom z s.2.1 0).length,
            localCompatCount W s.1 s.2.2 (s.2.1 (unrevealedListFrom z s.2.1 0)[t])
              (unrevealedListFrom z s.2.1 0)[t] (by
                have hjmem := List.getElem_mem t.isLt
                unfold unrevealedListFrom at hjmem
                simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
                  decide_eq_true_eq] at hjmem
                have hint := hgood.unrevealed_interior (unrevealedListFrom z s.2.1 0)[t] hjmem.2.1 hjmem.2.2
                exact ⟨by omega, by omega⟩) := by
        have hsub : Finset.univ.filter (fun e' : Fin N → Edit => 0 < Q.pmf (e', b)) ⊆
            Finset.univ.filter (fun e' : Fin N → Edit =>
              ∃ r', idsOutList (List.ofFn s.1) (List.ofFn e') (List.ofFn r') = y ∧
                    IsGoodUnrevealed W s.1 z e' r') := by
          intro e' he'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
          have hex : ∃ s' : (Fin N → Bool) × (Fin N → Edit) × (Fin N → Bool × Bool),
              (s'.2.1, ((s'.1, idsOut s'.1 s'.2.1 s'.2.2),
                combineReveal (revealZ1 W s'.2.1) (revealZ2 W s'.1 s'.2.1 s'.2.2))) = (e', b) := by
            by_contra hall
            push_neg at hall
            have h0 : Q.pmf (e', b) = 0 := by
              unfold Q ProbDist.map; dsimp only
              exact Finset.sum_eq_zero fun s' _ => if_neg (hall s')
            linarith
          obtain ⟨⟨x', e'', r'⟩, heq⟩ := hex
          simp only [Prod.mk.injEq, b] at heq
          rcases heq with ⟨rfl, ⟨rfl, hout⟩, hz_eq⟩
          refine ⟨r', ?_, ?_⟩
          · have hlist := congrArg (fun o : OutType N => List.ofFn o.2) hout
            rwa [idsOut_toList, idsOut_toList] at hlist
          · dsimp only [z]; rw [← hz_eq]; exact isGoodUnrevealed_combineReveal W s.1 e'' r'
        exact le_trans (Finset.card_le_card hsub)
          (card_goodUnrevealed_le_prod_localCompat W hW s.1 y z s.2.1 s.2.2 rfl hgood)
      have hsupp_pos : 0 < suppCard b := by
        refine Finset.card_pos.mpr ⟨s.2.1, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold Q ProbDist.map; dsimp only
        have hJs_pos : 0 < J.pmf s := lt_of_le_of_ne (J.nonneg s) (Ne.symm hJs)
        have hterm : J.pmf s = if (s.2.1, ((s.1, idsOut s.1 s.2.1 s.2.2),
            combineReveal (revealZ1 W s.2.1) (revealZ2 W s.1 s.2.1 s.2.2))) = (s.2.1, b) then J.pmf s else 0 := by
          simp [b]
        have hnn : ∀ s' ∈ Finset.univ, 0 ≤ if (s'.2.1, ((s'.1, idsOut s'.1 s'.2.1 s'.2.2),
            combineReveal (revealZ1 W s'.2.1) (revealZ2 W s'.1 s'.2.1 s'.2.2))) = (s.2.1, b) then J.pmf s' else 0 :=
          fun s' _ => by split_ifs; exact J.nonneg s'; exact le_rfl
        have hle : (if (s.2.1, ((s.1, idsOut s.1 s.2.1 s.2.2),
            combineReveal (revealZ1 W s.2.1) (revealZ2 W s.1 s.2.1 s.2.2))) = (s.2.1, b) then J.pmf s else 0) ≤
            ∑ s', if (s'.2.1, ((s'.1, idsOut s'.1 s'.2.1 s'.2.2),
              combineReveal (revealZ1 W s'.2.1) (revealZ2 W s'.1 s'.2.1 s'.2.2))) = (s.2.1, b) then J.pmf s' else 0 :=
          Finset.single_le_sum hnn (Finset.mem_univ s)
        exact lt_of_lt_of_le hJs_pos (by
          rw [hterm]
          refine le_trans hle (le_of_eq ?_)
          exact Finset.sum_congr rfl fun s' _ => by split_ifs <;> rfl)
      have hlog_le : Real.logb 2 (suppCard b : ℝ) ≤
          ∑ t : Fin (unrevealedListFrom z s.2.1 0).length,
            log2 (localCompatCount W s.1 s.2.2 (s.2.1 (unrevealedListFrom z s.2.1 0)[t])
              (unrevealedListFrom z s.2.1 0)[t] (by
                have hjmem := List.getElem_mem t.isLt
                unfold unrevealedListFrom at hjmem
                simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
                  decide_eq_true_eq] at hjmem
                have hint := hgood.unrevealed_interior (unrevealedListFrom z s.2.1 0)[t] hjmem.2.1 hjmem.2.2
                exact ⟨by omega, by omega⟩) : ℝ) := by
        have hle1 : Real.logb 2 (suppCard b : ℝ) ≤
            Real.logb 2 ((∏ t : Fin (unrevealedListFrom z s.2.1 0).length,
              localCompatCount W s.1 s.2.2 (s.2.1 (unrevealedListFrom z s.2.1 0)[t])
                (unrevealedListFrom z s.2.1 0)[t] (by
                  have hjmem := List.getElem_mem t.isLt
                  unfold unrevealedListFrom at hjmem
                  simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
                    decide_eq_true_eq] at hjmem
                  have hint := hgood.unrevealed_interior (unrevealedListFrom z s.2.1 0)[t] hjmem.2.1 hjmem.2.2
                  exact ⟨by omega, by omega⟩) : ℕ) : ℝ) :=
          Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hsupp_pos) (by exact_mod_cast hcard_le)
        refine le_trans hle1 ?_
        push_cast
        rw [Real.logb, Real.log_prod]
        · rw [Finset.sum_div]; rfl
        · intro t _
          exact_mod_cast Nat.ne_of_gt (localCompatCount_pos W s.1 s.2.2 _ _ _)
      refine le_trans hlog_le ?_
      -- Each element of `unrevealedListFrom z s.2.1 0` is distinct and interior, so the sum over `t`
      -- is bounded by the sum over all `j : Fin N`!
      have hnodup : (unrevealedListFrom z s.2.1 0).Nodup :=
        List.Nodup.filter _ (List.nodup_finRange N)
      let f_idx : Fin (unrevealedListFrom z s.2.1 0).length → Fin N :=
        fun t => (unrevealedListFrom z s.2.1 0)[t]
      have hf_inj : Function.Injective f_idx := fun t1 t2 h =>
        Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h)
      have hterm_eq : ∀ t : Fin (unrevealedListFrom z s.2.1 0).length,
          log2 (localCompatCount W s.1 s.2.2 (s.2.1 (f_idx t)) (f_idx t) (by
            have hjmem := List.getElem_mem t.isLt
            unfold unrevealedListFrom at hjmem
            simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
              decide_eq_true_eq] at hjmem
            have hint := hgood.unrevealed_interior (f_idx t) hjmem.2.1 hjmem.2.2
            exact ⟨by omega, by omega⟩) : ℝ) =
          (if hj : W ≤ (f_idx t).1 ∧ (f_idx t).1 + W < N then
            if s.2.1 (f_idx t) = Edit.D then log2 (M_D (2 * W + 1) (localWindow W s.1 (f_idx t) hj) ⟨W, by omega⟩ : ℝ)
            else if s.2.1 (f_idx t) = Edit.I then log2 (M_I (2 * W + 1) (localWindow W s.1 (f_idx t) hj) ⟨W, by omega⟩ (s.2.2 (f_idx t)).1 (s.2.2 (f_idx t)).2 : ℝ)
            else 0
          else 0) := by
        intro t
        have hjmem := List.getElem_mem t.isLt
        unfold unrevealedListFrom at hjmem
        simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
          decide_eq_true_eq] at hjmem
        have hint := hgood.unrevealed_interior (f_idx t) hjmem.2.1 hjmem.2.2
        have hj : W ≤ (f_idx t).1 ∧ (f_idx t).1 + W < N := ⟨by omega, by omega⟩
        rw [dif_pos hj]
        cases he : s.2.1 (f_idx t) with
        | K => exact absurd he hjmem.2.1
        | D => simp [localCompatCount, he]
        | I => simp [localCompatCount, he]
      rw [Finset.sum_congr rfl (fun t _ => hterm_eq t)]
      have himg := Finset.sum_image
        (f := fun j : Fin N => if hj : W ≤ j.1 ∧ j.1 + W < N then
          if s.2.1 j = Edit.D then log2 (M_D (2 * W + 1) (localWindow W s.1 j hj) ⟨W, by omega⟩ : ℝ)
          else if s.2.1 j = Edit.I then log2 (M_I (2 * W + 1) (localWindow W s.1 j hj) ⟨W, by omega⟩ (s.2.2 j).1 (s.2.2 j).2 : ℝ)
          else 0
        else 0) (g := f_idx) (s := Finset.univ) (fun a _ b _ h => hf_inj h)
      rw [← himg]
      refine Finset.sum_le_univ_sum_of_nonneg fun j => ?_
      split_ifs with hj hD hI
      · have hpos : 0 < M_D (2 * W + 1) (localWindow W s.1 j hj) ⟨W, by omega⟩ := by
          unfold M_D delCompat; exact Finset.card_pos.mpr ⟨⟨W, by omega⟩, by simp⟩
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpos)) (le_of_lt (Real.log_pos one_lt_two))
      · have hpos : 0 < M_I (2 * W + 1) (localWindow W s.1 j hj) ⟨W, by omega⟩ (s.2.2 j).1 (s.2.2 j).2 := by
          unfold M_I insCompat
          exact Finset.card_pos.mpr ⟨⟨W, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (s.2.2 j).1, (s.2.2 j).2, rfl⟩⟩
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpos)) (le_of_lt (Real.log_pos one_lt_two))
      · exact le_rfl
      · exact le_rfl
  -- Step 2: Swap sums and marginalize each interior `j` to `P^*_j = windowMarginal P (j - W) _ × uniform`!
  have hswap : (∑ s, J.pmf s *
      (∑ j : Fin N, if hj : W ≤ j.1 ∧ j.1 + W < N then
        if s.2.1 j = Edit.D then log2 (M_D (2 * W + 1) (localWindow W s.1 j hj) ⟨W, by omega⟩ : ℝ)
        else if s.2.1 j = Edit.I then log2 (M_I (2 * W + 1) (localWindow W s.1 j hj) ⟨W, by omega⟩ (s.2.2 j).1 (s.2.2 j).2 : ℝ)
        else 0
      else 0)) =
      ∑ j : Fin N, if hj : W ≤ j.1 ∧ j.1 + W < N then
        pd * (∑ w : Fin (2 * W + 1) → Bool, (windowMarginal P (j.1 - W) (by omega)).pmf w *
          log2 (M_D (2 * W + 1) w ⟨W, by omega⟩ : ℝ)) +
        pi * (∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
          ((windowMarginal P (j.1 - W) (by omega)).prod ProbDist.uniform).pmf p *
          log2 (M_I (2 * W + 1) p.1 ⟨W, by omega⟩ p.2.1 p.2.2 : ℝ))
      else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : W ≤ j.1 ∧ j.1 + W < N
    · rw [dif_pos hj]
      have hwin_eq : ∀ x : Fin N → Bool, localWindow W x j hj = windowSlice (j.1 - W) (by omega) x := by
        intro x; funext i; rfl
      have hE_T : ∀ T : Edit, (∑ e : Fin N → Edit, if e j = T then (editDist pd pi hpd hpi hp N).pmf e else 0) =
          editProb1 pd pi T := by
        intro T
        let e_sub : { e : Fin N → Edit // e j = T } ≃ ({ i : Fin N // i ≠ j } → Edit) :=
          { toFun := fun f i => f.1 i.1
            invFun := fun g => ⟨fun i => if hi : i = j then T else g ⟨i, hi⟩, by simp⟩
            left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun i => by
              by_cases hi : i = j
              · subst hi; simp [hf]
              · simp [hi])
            right_inv := fun g => funext fun ⟨i, hi⟩ => by simp [hi] }
        rw [← Finset.sum_filter, ← Finset.sum_coe_sort]
        have hcoe : (∑ f : { x // x ∈ Finset.univ.filter (fun e : Fin N → Edit => e j = T) },
            (editDist pd pi hpd hpi hp N).pmf f.1) =
            ∑ f : { e : Fin N → Edit // e j = T }, (editDist pd pi hpd hpi hp N).pmf f.1 := by
          let e_f : { x // x ∈ Finset.univ.filter (fun e : Fin N → Edit => e j = T) } ≃
              { e : Fin N → Edit // e j = T } :=
            { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
              invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          exact Fintype.sum_equiv e_f _ _ (fun _ => rfl)
        rw [hcoe]
        rw [Fintype.sum_equiv e_sub _ (fun g => editProb1 pd pi T * ∏ i : { i : Fin N // i ≠ j }, editProb1 pd pi (g i))]
        · rw [← Finset.mul_sum, ← Fintype.prod_sum]
          rw [Finset.prod_eq_one (fun _ _ => editProb1_sum_one pd pi), mul_one]
        · intro ⟨f, hf⟩
          unfold editDist iidDist editDist1; dsimp only [e_sub]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hf]
          congr 1; rw [← Finset.prod_coe_sort]
          let e_idx : { i : Fin N // i ∈ Finset.univ.erase j } ≃ { i : Fin N // i ≠ j } :=
            { toFun := fun i => ⟨i.1, (Finset.mem_erase.mp i.2).1⟩
              invFun := fun i => ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          exact Fintype.prod_equiv e_idx _ _ (fun _ => rfl)
      have hR_b : ∀ b : Bool × Bool,
          (∑ r : Fin N → Bool × Bool, if r j = b then (replDist N).pmf r else 0) =
            (ProbDist.uniform : ProbDist (Bool × Bool)).pmf b := by
        intro b
        rw [← Finset.sum_filter]; simp_rw [replDist_pmf]; rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter (fun r : Fin N → Bool × Bool => r j = b)).card = 4 ^ (N - 1) := by
          let e_sub : { r : Fin N → Bool × Bool // r j = b } ≃ ({ i : Fin N // i ≠ j } → Bool × Bool) :=
            { toFun := fun f i => f.1 i.1
              invFun := fun g => ⟨fun i => if hi : i = j then b else g ⟨i, hi⟩, by simp⟩
              left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun i => by
                by_cases hi : i = j
                · subst hi; simp [hf]
                · simp [hi])
              right_inv := fun g => funext fun ⟨i, hi⟩ => by simp [hi] }
          rw [← Fintype.card_subtype, Fintype.card_congr e_sub, Fintype.card_fun,
            Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype_compl,
            Fintype.card_subtype_eq, Fintype.card_fin]
        rw [hcard]; unfold ProbDist.uniform; simp only [Fintype.card_prod, Fintype.card_bool]
        have hN1 : N = (N - 1) + 1 := by omega
        conv_lhs => rw [hN1, pow_succ]
        push_cast; rw [one_div_pow]
        have h4ne : (4 : ℝ) ^ (N - 1) ≠ 0 := by positivity
        field_simp
      have hsplit_s : ∀ s : (Fin N → Bool) × (Fin N → Edit) × (Fin N → Bool × Bool),
          J.pmf s * (if hj' : W ≤ j.1 ∧ j.1 + W < N then
            if s.2.1 j = Edit.D then log2 (M_D (2 * W + 1) (localWindow W s.1 j hj') ⟨W, by omega⟩ : ℝ)
            else if s.2.1 j = Edit.I then log2 (M_I (2 * W + 1) (localWindow W s.1 j hj') ⟨W, by omega⟩ (s.2.2 j).1 (s.2.2 j).2 : ℝ)
            else 0
          else 0) =
          (if s.2.1 j = Edit.D then (editDist pd pi hpd hpi hp N).pmf s.2.1 else 0) *
            (P.pmf s.1 * (replDist N).pmf s.2.2 * log2 (M_D (2 * W + 1) (windowSlice (j.1 - W) (by omega) s.1) ⟨W, by omega⟩ : ℝ)) +
          (if s.2.1 j = Edit.I then (editDist pd pi hpd hpi hp N).pmf s.2.1 else 0) *
            (P.pmf s.1 * (replDist N).pmf s.2.2 * log2 (M_I (2 * W + 1) (windowSlice (j.1 - W) (by omega) s.1) ⟨W, by omega⟩ (s.2.2 j).1 (s.2.2 j).2 : ℝ)) := by
        intro ⟨x, e, r⟩
        rw [dif_pos hj, hwin_eq x]
        dsimp only [J, idsJointDist, ProbDist.prod]
        by_cases hD : e j = Edit.D
        · simp [hD]; ring
        · by_cases hI : e j = Edit.I
          · simp [hD, hI]; ring
          · simp [hD, hI]
      simp_rw [hsplit_s, Finset.sum_add_distrib]
      congr 1
      · -- D term
        have hfac_D : (∑ s : (Fin N → Bool) × (Fin N → Edit) × (Fin N → Bool × Bool),
            (if s.2.1 j = Edit.D then (editDist pd pi hpd hpi hp N).pmf s.2.1 else 0) *
              (P.pmf s.1 * (replDist N).pmf s.2.2 *
                log2 (M_D (2 * W + 1) (windowSlice (j.1 - W) (by omega) s.1) ⟨W, by omega⟩ : ℝ))) =
            pd * ∑ x : Fin N → Bool, ∑ r : Fin N → Bool × Bool,
              P.pmf x * (replDist N).pmf r *
                log2 (M_D (2 * W + 1) (windowSlice (j.1 - W) (by omega) x) ⟨W, by omega⟩ : ℝ) := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
            hE_T Edit.D, editProb1, ← Finset.mul_sum]
        rw [hfac_D, ← Finset.mul_sum]
        congr 1
        have hr1 : ∀ x : Fin N → Bool,
            (∑ r : Fin N → Bool × Bool, P.pmf x * (replDist N).pmf r *
              log2 (M_D (2 * W + 1) (windowSlice (j.1 - W) (by omega) x) ⟨W, by omega⟩ : ℝ)) =
            P.pmf x * log2 (M_D (2 * W + 1) (windowSlice (j.1 - W) (by omega) x) ⟨W, by omega⟩ : ℝ) := by
          intro x
          have h1 : ∀ r : Fin N → Bool × Bool,
              P.pmf x * (replDist N).pmf r * log2 (M_D (2 * W + 1) (windowSlice (j.1 - W) (by omega) x) ⟨W, by omega⟩ : ℝ) =
              (replDist N).pmf r * (P.pmf x * log2 (M_D (2 * W + 1) (windowSlice (j.1 - W) (by omega) x) ⟨W, by omega⟩ : ℝ)) := by
            intro r; ring
          simp_rw [h1, ← Finset.sum_mul, (replDist N).sum_one, one_mul]
        rw [Finset.sum_congr rfl (fun x _ => hr1 x)]
        symm
        unfold windowMarginal ProbDist.map; dsimp only
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (windowSlice (j.1 - W) (by omega) x)]
        · rw [if_pos rfl]
        · intro w _ hw; rw [if_neg (Ne.symm hw), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · -- I term
        have hfac_I : (∑ s : (Fin N → Bool) × (Fin N → Edit) × (Fin N → Bool × Bool),
            (if s.2.1 j = Edit.I then (editDist pd pi hpd hpi hp N).pmf s.2.1 else 0) *
              (P.pmf s.1 * (replDist N).pmf s.2.2 *
                log2 (M_I (2 * W + 1) (windowSlice (j.1 - W) (by omega) s.1) ⟨W, by omega⟩ (s.2.2 j).1 (s.2.2 j).2 : ℝ))) =
            pi * ∑ x : Fin N → Bool, ∑ r : Fin N → Bool × Bool,
              P.pmf x * (replDist N).pmf r *
                log2 (M_I (2 * W + 1) (windowSlice (j.1 - W) (by omega) x) ⟨W, by omega⟩ (r j).1 (r j).2 : ℝ) := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
            hE_T Edit.I, editProb1, ← Finset.mul_sum]
        rw [hfac_I, ← Finset.mul_sum]
        congr 1
        symm
        have hstep_I : (∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
            ((windowMarginal P (j.1 - W) (by omega)).prod ProbDist.uniform).pmf p *
              log2 (M_I (2 * W + 1) p.1 ⟨W, by omega⟩ p.2.1 p.2.2 : ℝ)) =
            ∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
            ∑ x : Fin N → Bool, ∑ r : Fin N → Bool × Bool,
              if (windowSlice (j.1 - W) (by omega) x, r j) = p
              then P.pmf x * (replDist N).pmf r *
                log2 (M_I (2 * W + 1) (windowSlice (j.1 - W) (by omega) x) ⟨W, by omega⟩ (r j).1 (r j).2 : ℝ)
              else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rcases p with ⟨w, b⟩
          unfold ProbDist.prod windowMarginal ProbDist.map; dsimp only
          rw [← hR_b b, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hw : windowSlice (j.1 - W) (by omega) x = w
          · subst hw
            by_cases hr : r j = b
            · subst hr; simp
            · simp [hr]
          · simp [hw]
        rw [hstep_I, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single (windowSlice (j.1 - W) (by omega) x, r j)]
        · simp
        · intro p _ hp; simp [Ne.symm hp]
        · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hj]
      refine Finset.sum_eq_zero fun s _ => by simp [hj]
  -- Step 3: Transfer each interior window expectation from `P^*_j` to `Q_j` via Gibbs (or directly if `δ = 0`)!
  rw [hswap] at hsupp_bound
  refine le_trans hsupp_bound ?_
  by_cases hδ0 : δ = 0
  · -- `δ = 0`: every `windowDeficit = 0`, so every `windowMarginal = ProbDist.uniform`!
    have hD0 : (N : ℝ) - shannonEntropy P = 0 := by
      have h1 : δ * (N : ℝ) = (N : ℝ) - shannonEntropy P := div_mul_cancel₀ _ (ne_of_gt hN_pos')
      rw [hδ0, zero_mul] at h1
      exact h1.symm
    have hterm : ∀ j : Fin N,
        (if hj : W ≤ j.1 ∧ j.1 + W < N then
          pd * (∑ w : Fin (2 * W + 1) → Bool, (windowMarginal P (j.1 - W) (by omega)).pmf w *
            log2 (M_D (2 * W + 1) w ⟨W, by omega⟩ : ℝ)) +
          pi * (∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
            ((windowMarginal P (j.1 - W) (by omega)).prod ProbDist.uniform).pmf p *
            log2 (M_I (2 * W + 1) p.1 ⟨W, by omega⟩ p.2.1 p.2.2 : ℝ))
        else 0) ≤ a * c_const := by
      intro j
      by_cases hj : W ≤ j.1 ∧ j.1 + W < N
      · rw [dif_pos hj]
        have hdef0 : windowDeficit (m := 2 * W + 1) P (j.1 - W) (by omega) = 0 := by
          have h1 := sum_windowDeficit_le (m := 2 * W + 1) (by omega) P {j.1 - W} (by simp; omega)
          have hsing : ∑ s ∈ ({j.1 - W} : Finset ℕ).attach,
              windowDeficit (m := 2 * W + 1) P s.1 (by have hs := Finset.mem_singleton.mp s.2; omega) =
              windowDeficit (m := 2 * W + 1) P (j.1 - W) (by omega) := by
            rw [Finset.sum_eq_single ⟨j.1 - W, Finset.mem_singleton_self _⟩]
            · intro ⟨s, hs⟩ _ hne; exfalso; apply hne; exact Subtype.ext (Finset.mem_singleton.mp hs)
            · intro h; exact absurd (Finset.mem_attach _ _) h
          rw [hsing, hD0, mul_zero] at h1
          exact le_antisymm h1 (windowDeficit_nonneg (m := 2 * W + 1) P (j.1 - W) (by omega))
        have hkl0 : klDivergence (windowMarginal (m := 2 * W + 1) P (j.1 - W) (by omega)) ProbDist.uniform = 0 := by
          rw [← windowDeficit_eq_kl]; exact hdef0
        have hunif : windowMarginal (m := 2 * W + 1) P (j.1 - W) (by omega) = ProbDist.uniform :=
          (klDivergence_eq_zero_iff _ _ (absCont_uniform _)).mp hkl0
        rw [hunif]
        have hD_le : (∑ w : Fin (2 * W + 1) → Bool, (ProbDist.uniform : ProbDist (Fin (2 * W + 1) → Bool)).pmf w *
            log2 (M_D (2 * W + 1) w ⟨W, by omega⟩ : ℝ)) ≤ c_const := by
          have hpmf : ∀ w : Fin (2 * W + 1) → Bool,
              (ProbDist.uniform : ProbDist (Fin (2 * W + 1) → Bool)).pmf w = (1 / 2 : ℝ) ^ (2 * W + 1) := by
            intro w; unfold ProbDist.uniform; simp [Fintype.card_fin, Fintype.card_bool]
          simp_rw [hpmf]
          exact expectation_log2_M_D_le_c_const (2 * W + 1) ⟨W, by omega⟩
        have hI_le : (∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
            ((ProbDist.uniform : ProbDist (Fin (2 * W + 1) → Bool)).prod ProbDist.uniform).pmf p *
            log2 (M_I (2 * W + 1) p.1 ⟨W, by omega⟩ p.2.1 p.2.2 : ℝ)) ≤ c_const := by
          have hpmf : ∀ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
              ((ProbDist.uniform : ProbDist (Fin (2 * W + 1) → Bool)).prod ProbDist.uniform).pmf p =
              (1 / 2 : ℝ) ^ ((2 * W + 1) + 2) := by
            intro p; unfold ProbDist.prod ProbDist.uniform
            simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod]
            push_cast; rw [pow_add, one_div_pow]; norm_num; ring
          simp_rw [hpmf]
          rw [expectation_M_I_eq_M_D (2 * W + 1) ⟨W, by omega⟩ (fun m => log2 (m : ℝ))]
          exact expectation_log2_M_D_le_c_const (2 * W + 1) ⟨W, by omega⟩
        have h1 := mul_le_mul_of_nonneg_left hD_le hpd
        have h2 := mul_le_mul_of_nonneg_left hI_le hpi
        linarith
      · rw [dif_neg hj]
        have hc_nn : 0 ≤ c_const := tsum_nonneg cTerm_nonneg
        exact mul_nonneg (by linarith) hc_nn
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hrt_nn : 0 ≤ 2 * (N : ℝ) * a * Real.sqrt (K0_const * (2 * W + 1 : ℝ) * δ) := by positivity
    linarith
  · -- `δ > 0`: apply `gibbs_log2_transfer` at `β := √((2W + 1) * δ / K0_const) ∈ (0, 1/2]`!
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
    set β : ℝ := Real.sqrt ((2 * W + 1 : ℝ) * δ / K0_const)
    have hK0_pos : 0 < K0_const := K0_const_pos
    have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by positivity)
    have hβ_le : β ≤ 1 / 2 := by
      have : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← this]; exact Real.sqrt_le_sqrt hδ_small
    have hterm : ∀ j : Fin N,
        (if hj : W ≤ j.1 ∧ j.1 + W < N then
          pd * (∑ w : Fin (2 * W + 1) → Bool, (windowMarginal P (j.1 - W) (by omega)).pmf w *
            log2 (M_D (2 * W + 1) w ⟨W, by omega⟩ : ℝ)) +
          pi * (∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
            ((windowMarginal P (j.1 - W) (by omega)).prod ProbDist.uniform).pmf p *
            log2 (M_I (2 * W + 1) p.1 ⟨W, by omega⟩ p.2.1 p.2.2 : ℝ))
        else 0) ≤
        if hj : W ≤ j.1 ∧ j.1 + W < N then
          a * (windowDeficit (m := 2 * W + 1) P (j.1 - W) (by omega) / β + c_const + K0_const * β)
        else 0 := by
      intro j
      by_cases hj : W ≤ j.1 ∧ j.1 + W < N
      · rw [dif_pos hj, dif_pos hj]
        have hD_pos : ∀ w : Fin (2 * W + 1) → Bool, (0 : ℝ) < (M_D (2 * W + 1) w ⟨W, by omega⟩ : ℝ) := fun w => by
          have : 0 < M_D (2 * W + 1) w ⟨W, by omega⟩ := by
            unfold M_D delCompat; exact Finset.card_pos.mpr ⟨⟨W, by omega⟩, by simp⟩
          exact_mod_cast this
        have hI_pos : ∀ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
            (0 : ℝ) < (M_I (2 * W + 1) p.1 ⟨W, by omega⟩ p.2.1 p.2.2 : ℝ) := fun p => by
          have : 0 < M_I (2 * W + 1) p.1 ⟨W, by omega⟩ p.2.1 p.2.2 := by
            unfold M_I insCompat
            exact Finset.card_pos.mpr ⟨⟨W, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.1, p.2.2, rfl⟩⟩
          exact_mod_cast this
        have hD_gibbs := gibbs_log2_transfer (windowMarginal (m := 2 * W + 1) P (j.1 - W) (by omega))
          (ProbDist.uniform : ProbDist (Fin (2 * W + 1) → Bool))
          (absCont_uniform _) (fun w => (M_D (2 * W + 1) w ⟨W, by omega⟩ : ℝ)) hD_pos hβ_pos
        rw [← windowDeficit_eq_kl] at hD_gibbs
        have hD_mom : log2 (∑ w : Fin (2 * W + 1) → Bool,
            (ProbDist.uniform : ProbDist (Fin (2 * W + 1) → Bool)).pmf w *
            (M_D (2 * W + 1) w ⟨W, by omega⟩ : ℝ) ^ β) / β ≤ c_const + K0_const * β := by
          have hpmf : ∀ w : Fin (2 * W + 1) → Bool,
              (ProbDist.uniform : ProbDist (Fin (2 * W + 1) → Bool)).pmf w = (1 / 2 : ℝ) ^ (2 * W + 1) := by
            intro w; unfold ProbDist.uniform; simp [Fintype.card_fin, Fintype.card_bool]
          simp_rw [hpmf]
          exact log2_expectation_M_D_rpow_le (2 * W + 1) ⟨W, by omega⟩ hβ_pos hβ_le
        have hI_gibbs := gibbs_log2_transfer
          ((windowMarginal (m := 2 * W + 1) P (j.1 - W) (by omega)).prod (ProbDist.uniform : ProbDist (Bool × Bool)))
          ((ProbDist.uniform : ProbDist (Fin (2 * W + 1) → Bool)).prod (ProbDist.uniform : ProbDist (Bool × Bool)))
          (fun p hp => by
            exfalso; unfold ProbDist.prod ProbDist.uniform at hp
            have hpos : (0 : ℝ) < (1 / (Fintype.card (Fin (2 * W + 1) → Bool) : ℝ)) *
                (1 / (Fintype.card (Bool × Bool) : ℝ)) := by positivity
            linarith)
          (fun p => (M_I (2 * W + 1) p.1 ⟨W, by omega⟩ p.2.1 p.2.2 : ℝ)) hI_pos hβ_pos
        rw [klDivergence_prod_uniform, ← windowDeficit_eq_kl] at hI_gibbs
        have hI_mom : log2 (∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
            ((ProbDist.uniform : ProbDist (Fin (2 * W + 1) → Bool)).prod ProbDist.uniform).pmf p *
            (M_I (2 * W + 1) p.1 ⟨W, by omega⟩ p.2.1 p.2.2 : ℝ) ^ β) / β ≤ c_const + K0_const * β := by
          have hpmf : ∀ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
              ((ProbDist.uniform : ProbDist (Fin (2 * W + 1) → Bool)).prod ProbDist.uniform).pmf p =
              (1 / 2 : ℝ) ^ ((2 * W + 1) + 2) := by
            intro p; unfold ProbDist.prod ProbDist.uniform
            simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod]
            push_cast; rw [pow_add, one_div_pow]; norm_num; ring
          simp_rw [hpmf]
          rw [expectation_M_I_eq_M_D (2 * W + 1) ⟨W, by omega⟩ (fun m => (m : ℝ) ^ β)]
          exact log2_expectation_M_D_rpow_le (2 * W + 1) ⟨W, by omega⟩ hβ_pos hβ_le
        have hD_le : (∑ w, (windowMarginal (m := 2 * W + 1) P (j.1 - W) (by omega)).pmf w *
            log2 (M_D (2 * W + 1) w ⟨W, by omega⟩ : ℝ)) ≤
            windowDeficit (m := 2 * W + 1) P (j.1 - W) (by omega) / β + c_const + K0_const * β := by linarith
        have hI_le : (∑ p : (Fin (2 * W + 1) → Bool) × (Bool × Bool),
            ((windowMarginal (m := 2 * W + 1) P (j.1 - W) (by omega)).prod ProbDist.uniform).pmf p *
            log2 (M_I (2 * W + 1) p.1 ⟨W, by omega⟩ p.2.1 p.2.2 : ℝ)) ≤
            windowDeficit (m := 2 * W + 1) P (j.1 - W) (by omega) / β + c_const + K0_const * β := by linarith
        have h1 := mul_le_mul_of_nonneg_left hD_le hpd
        have h2 := mul_le_mul_of_nonneg_left hI_le hpi
        linarith
      · rw [dif_neg hj, dif_neg hj]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
    -- Sum `windowDeficit P (j - W) _` over interior `j` using `sum_windowDeficit_le`!
    set S_mid : Finset ℕ := Finset.range (N - 2 * W)
    have hS_mid : ∀ s ∈ S_mid, s + (2 * W + 1) ≤ N := by
      intro s hs; rw [Finset.mem_range] at hs; omega
    have hsum_rhs : (∑ j : Fin N, if hj : W ≤ j.1 ∧ j.1 + W < N then
        a * (windowDeficit (m := 2 * W + 1) P (j.1 - W) (by omega) / β + c_const + K0_const * β) else 0) ≤
        (a / β) * (∑ s ∈ S_mid.attach, windowDeficit (m := 2 * W + 1) P s.1 (hS_mid s.1 s.2)) +
        (N : ℝ) * a * (c_const + K0_const * β) := by
      have hsplit : ∀ j : Fin N,
          (if hj : W ≤ j.1 ∧ j.1 + W < N then
            a * (windowDeficit (m := 2 * W + 1) P (j.1 - W) (by omega) / β + c_const + K0_const * β) else 0) ≤
          (a / β) * (if hj : W ≤ j.1 ∧ j.1 + W < N then windowDeficit (m := 2 * W + 1) P (j.1 - W) (by omega) else 0) +
          a * (c_const + K0_const * β) := by
        intro j
        have hc_nn : 0 ≤ c_const := tsum_nonneg cTerm_nonneg
        have hnn : 0 ≤ a * (c_const + K0_const * β) := by
          have : 0 ≤ a := by linarith
          positivity
        by_cases hj : W ≤ j.1 ∧ j.1 + W < N
        · rw [dif_pos hj, dif_pos hj]; ring_nf; exact le_rfl
        · rw [dif_neg hj, dif_neg hj]; linarith
      have h1 := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hsplit j)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h1
      have hbij : (∑ j : Fin N, if hj : W ≤ j.1 ∧ j.1 + W < N then windowDeficit (m := 2 * W + 1) P (j.1 - W) (by omega) else 0) =
          ∑ s ∈ S_mid.attach, windowDeficit (m := 2 * W + 1) P s.1 (hS_mid s.1 s.2) := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin N => W ≤ j.1 ∧ j.1 + W < N) Finset.univ)]
        · refine Finset.sum_bij (fun j hj => ⟨j.1 - W, by
              rw [Finset.mem_filter] at hj; rw [Finset.mem_range]; omega⟩)
            (fun _ _ => Finset.mem_attach _ _)
            (fun j₁ h1 j₂ h2 h => by
              rw [Finset.mem_filter] at h1 h2
              have hv := congrArg Subtype.val h; dsimp at hv
              exact Fin.ext (by omega))
            (fun ⟨s, hs⟩ _ => ⟨⟨s + W, by rw [Finset.mem_range] at hs; omega⟩,
              by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; rw [Finset.mem_range] at hs; omega⟩,
              Subtype.ext (by dsimp; omega)⟩)
            (fun j hj => by rw [Finset.mem_filter] at hj; exact dif_pos hj.2)
        · intro j _ hj; rw [Finset.mem_filter] at hj
          exact dif_neg (fun h => hj ⟨Finset.mem_univ j, h⟩)
      rw [hbij] at h1
      linarith
    have hdef_le := sum_windowDeficit_le (by omega : 0 < 2 * W + 1) P S_mid hS_mid
    have hcast : ((2 * W + 1 : ℕ) : ℝ) = (2 * W + 1 : ℝ) := by push_cast; ring
    rw [hcast] at hdef_le
    have hD_eq : (N : ℝ) - shannonEntropy P = (N : ℝ) * δ := by
      dsimp only [δ]; have hNne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos'; field_simp
    rw [hD_eq] at hdef_le
    have hβ_alg : (a / β) * ((2 * W + 1 : ℝ) * ((N : ℝ) * δ)) + (N : ℝ) * a * (K0_const * β) =
        2 * (N : ℝ) * a * Real.sqrt (K0_const * (2 * W + 1 : ℝ) * δ) := by
      have hβ_sq : β ^ 2 = (2 * W + 1 : ℝ) * δ / K0_const :=
        Real.sq_sqrt (by positivity)
      have hrt : K0_const * β = Real.sqrt (K0_const * (2 * W + 1 : ℝ) * δ) := by
        have h1 : K0_const * β = Real.sqrt (K0_const ^ 2 * ((2 * W + 1 : ℝ) * δ / K0_const)) := by
          rw [Real.sqrt_mul (sq_nonneg K0_const), Real.sqrt_sq (le_of_lt hK0_pos)]
        rw [h1]; congr 1
        have hKne : K0_const ≠ 0 := ne_of_gt hK0_pos
        field_simp
      have h1 : (2 * W + 1 : ℝ) * δ / β = K0_const * β := by
        have hβne : β ≠ 0 := ne_of_gt hβ_pos
        have hKne : K0_const ≠ 0 := ne_of_gt hK0_pos
        rw [div_eq_iff hβne]
        calc (2 * W + 1 : ℝ) * δ = K0_const * ((2 * W + 1 : ℝ) * δ / K0_const) := by field_simp
          _ = K0_const * β ^ 2 := by rw [← hβ_sq]
          _ = K0_const * β * β := by ring
      calc (a / β) * ((2 * W + 1 : ℝ) * ((N : ℝ) * δ)) + (N : ℝ) * a * (K0_const * β)
          = (N : ℝ) * a * ((2 * W + 1 : ℝ) * δ / β) + (N : ℝ) * a * (K0_const * β) := by ring
        _ = (N : ℝ) * a * (K0_const * β) + (N : ℝ) * a * (K0_const * β) := by rw [h1]
        _ = 2 * (N : ℝ) * a * (K0_const * β) := by ring
        _ = 2 * (N : ℝ) * a * Real.sqrt (K0_const * (2 * W + 1 : ℝ) * δ) := by rw [hrt]
    have haβ_nn : 0 ≤ a / β := div_nonneg (by linarith) (le_of_lt hβ_pos)
    have hmul := mul_le_mul_of_nonneg_left hdef_le haβ_nn
    have hdist : (N : ℝ) * a * (c_const + K0_const * β) =
        (N : ℝ) * a * c_const + (N : ℝ) * a * (K0_const * β) := by ring
    linarith

/-! ### Main Unified Finite-`N` Converse Theorem -/

/-- **Unified Finite-`N` Sparse-Edit Converse (shared by Theorems 2 and 3):**
For any `(p_d, p_i) ∈ Δ`, `2 ≤ W`, `10 * W < N`, and input law `P` on `Fin N → Bool`
satisfying the small-parameter conditions, `H_P(E^N | X^N, Y)` is bounded by
`N a c + 2 N a √(K₀ (2W + 1) δ) + H(Z₁) + H(Z₂)`. -/
theorem condEditEntropy_le_general {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    {N W : ℕ} (hW : 2 ≤ W) (hNW : 10 * W < N) (P : ProbDist (Fin N → Bool))
    (ha_quarter : pd + pi ≤ 1 / 4)
    (ha_small : 8 * (W : ℝ) * (pd + pi) ^ 2 ≤ 1 / 4)
    (hp2_quarter : (pd + pi) * (((2 * W + 1 : ℝ) / ((W / 2 : ℕ) : ℝ)) * (((N : ℝ) - shannonEntropy P) / (N : ℝ)) +
        6 * (1 / 2 : ℝ) ^ (W - W / 2) / ((W / 2 : ℕ) : ℝ)) ≤ 1 / 4)
    (hδ_small : (2 * W + 1 : ℝ) * (((N : ℝ) - shannonEntropy P) / (N : ℝ)) / K0_const ≤ 1 / 4) :
    condEditEntropy pd pi hpd hpi hp N P ≤
      (N : ℝ) * (pd + pi) * c_const +
      2 * (N : ℝ) * (pd + pi) * Real.sqrt (K0_const * (2 * W + 1 : ℝ) * (((N : ℝ) - shannonEntropy P) / (N : ℝ))) +
      (N : ℝ) * (negPLogP (8 * (W : ℝ) * (pd + pi) ^ 2) + 3 * (8 * (W : ℝ) * (pd + pi) ^ 2)) +
      (8 * (W : ℝ)) * (negPLogP (pd + pi) + 3 * (pd + pi)) +
      (N : ℝ) * (negPLogP ((pd + pi) * (((2 * W + 1 : ℝ) / ((W / 2 : ℕ) : ℝ)) * (((N : ℝ) - shannonEntropy P) / (N : ℝ)) +
          6 * (1 / 2 : ℝ) ^ (W - W / 2) / ((W / 2 : ℕ) : ℝ))) +
        3 * ((pd + pi) * (((2 * W + 1 : ℝ) / ((W / 2 : ℕ) : ℝ)) * (((N : ℝ) - shannonEntropy P) / (N : ℝ)) +
          6 * (1 / 2 : ℝ) ^ (W - W / 2) / ((W / 2 : ℕ) : ℝ)))) := by
  have hchain := condEntropy_le_add_sideInfo (idsJointDist pd pi hpd hpi hp N P)
    (fun s => s.2.1) (fun s => (s.1, idsOut s.1 s.2.1 s.2.2))
    (fun s => revealZ1 W s.2.1) (fun s => revealZ2 W s.1 s.2.1 s.2.2) combineReveal
  have hZ1 := shannonEntropy_revealZ1_le hpd hpi hp P ha_quarter ha_small
  have hZ2 := shannonEntropy_revealZ2_le hpd hpi hp hW hNW P hp2_quarter
  have hZc := condEditEntropy_given_Zcomb_le hpd hpi hp hW hNW P hδ_small
  unfold condEditEntropy
  linarith

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
