import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.Defs

/-!
# Weak Duality for the Relaxed Packet-Evolution LP (Lemma 2)

Formalizes Lemma 2 (`lem:duality`) of
*The Packet-Evolution Inner Bound Is Strictly Inside the Outer Bound for Asymmetric Broadcast
Erasure Channels With Feedback and Four or More Receivers*.
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.ErasureBcPeSuboptimality

section WeakDuality

variable {K : ℕ}

/-- **Lemma 2 (`lem:duality`)**: Any nonnegative dual multipliers `(μ, γ, ν)` satisfying
`(Dx)`, `(Dinit)`, and `(Dw)` certify `∑ k, γ k * R k ≤ 1` for every `R ∈ peRelaxed P`. -/
theorem dual_conditions_valid (P : ReceptionLaw K)
    (μ : Finset (Fin K) → Fin K → ℝ)
    (γ : Fin K → ℝ)
    (ν : Fin K → Finset (Fin K) → ℝ)
    (hμ0 : ∀ T k, 0 ≤ μ T k)
    (hγ0 : ∀ k, 0 ≤ γ k)
    (hν0 : ∀ k S, 0 ≤ ν k S)
    (hDx : ∀ T : Finset (Fin K), T.Nonempty → ∑ k ∈ T, μ T k ≤ 1)
    (hDinit : ∀ k : Fin K,
      pRec P Finset.univ * γ k ≤
        μ {k} k + ∑ S ∈ Finset.univ.filter (fun S => S.Nonempty ∧ k ∉ S), P.pmf S * ν k S)
    (hDw : ∀ k : Fin K, ∀ S' : Finset (Fin K), S'.Nonempty → k ∉ S' → ∀ T' ⊆ S',
      pRec P {k} * ν k S' +
        ∑ S ∈ Finset.univ.filter (fun S => k ∉ S ∧ ¬(S ⊆ S')),
          P.pmf S * (ν k S' - ν k (T' ∪ S)) ≤ μ (insert k T') k)
    {R : Fin K → ℝ} (hR : R ∈ peRelaxed P) :
    ∑ k : Fin K, γ k * R k ≤ 1 := by
  rcases hR with ⟨_, x, w, hx0, hw0, _, hP1, hP2, hP3, hP4⟩
  -- Step 1: Bound `∑ γ_k R_k` by `∑ (p([K]) γ_k) w_{k;∅→∅}`.
  have hstep1 : ∑ k : Fin K, γ k * R k ≤ ∑ k : Fin K, (pRec P Finset.univ * γ k) * w k ∅ ∅ := by
    refine Finset.sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_left (hP3 k) (hγ0 k)
    linarith
  -- Step 2: Weighted sum of (P2) is ≤ 1.
  have hstep2 :
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin K) => T.Nonempty),
        ∑ k ∈ T, μ T k *
          ∑ S ∈ Finset.univ.filter (fun S => T.erase k ⊆ S ∧ k ∉ S), w k S (T.erase k) ≤ 1 := by
    calc
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin K) => T.Nonempty),
          ∑ k ∈ T, μ T k *
            ∑ S ∈ Finset.univ.filter (fun S => T.erase k ⊆ S ∧ k ∉ S), w k S (T.erase k)
        ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin K) => T.Nonempty),
            ∑ k ∈ T, μ T k * x T := by
          refine Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_left (hP2 T (Finset.mem_filter.mp hT).2 k hk) (hμ0 T k)
      _ = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin K) => T.Nonempty),
            (∑ k ∈ T, μ T k) * x T := by
          refine Finset.sum_congr rfl fun T _ => by rw [Finset.sum_mul]
      _ ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin K) => T.Nonempty), x T := by
          refine Finset.sum_le_sum fun T hT => ?_
          have h1 := hDx T (Finset.mem_filter.mp hT).2
          have h2 := hx0 T
          nlinarith
      _ ≤ ∑ T : Finset (Fin K), x T :=
          Finset.sum_le_univ_sum_of_nonneg hx0
      _ ≤ 1 := hP1
  -- Step 3: Re-index the weighted (P2) sum by `(k, S', T')`.
  have hP2_reindex :
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin K) => T.Nonempty),
        ∑ k ∈ T, μ T k *
          ∑ S ∈ Finset.univ.filter (fun S => T.erase k ⊆ S ∧ k ∉ S), w k S (T.erase k) =
      ∑ k : Fin K, ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin K) => k ∉ S'),
        ∑ T' ∈ S'.powerset, μ (insert k T') k * w k S' T' := by
    have hL :
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin K) => T.Nonempty),
          ∑ k ∈ T, μ T k *
            ∑ S ∈ Finset.univ.filter (fun S => T.erase k ⊆ S ∧ k ∉ S), w k S (T.erase k) =
        ∑ T : Finset (Fin K), ∑ k : Fin K, ∑ S' : Finset (Fin K),
          if k ∈ T ∧ T.erase k ⊆ S' ∧ k ∉ S' then μ T k * w k S' (T.erase k) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : T.Nonempty
      · rw [if_pos hT]
        have hsumT : ∀ g : Fin K → ℝ, ∑ k ∈ T, g k = ∑ k : Fin K, if k ∈ T then g k else 0 :=
          fun g => by rw [← Finset.sum_filter]; congr 1; ext k; simp
        rw [hsumT]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ T
        · rw [if_pos hk, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun S' _ => by
            by_cases h : T.erase k ⊆ S' ∧ k ∉ S'
            · rw [if_pos h, if_pos ⟨hk, h⟩]
            · rw [if_neg h, if_neg (fun hc => h hc.2)]
        · rw [if_neg hk]
          symm; exact Finset.sum_eq_zero fun S' _ => by simp [hk]
      · simp only [hT, ite_false]
        symm
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun S' _ => ?_
        have hnot : ¬(k ∈ T ∧ T.erase k ⊆ S' ∧ k ∉ S') := fun h => hT ⟨k, h.1⟩
        simp [hnot]
    rw [hL]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S' _ => ?_
    by_cases hkS' : k ∉ S'
    · rw [if_pos hkS']
      have hcond : ∀ T : Finset (Fin K),
          (if k ∈ T ∧ T.erase k ⊆ S' ∧ k ∉ S' then μ T k * w k S' (T.erase k) else 0) =
          if k ∈ T ∧ T.erase k ⊆ S' then μ T k * w k S' (T.erase k) else 0 := by
        intro T; by_cases h : k ∈ T ∧ T.erase k ⊆ S'
        · rw [if_pos ⟨h.1, h.2, hkS'⟩, if_pos h]
        · rw [if_neg (fun hc => h ⟨hc.1, hc.2.1⟩), if_neg h]
      simp_rw [hcond, ← Finset.sum_filter]
      refine Finset.sum_bij (fun T _ => T.erase k) ?_ ?_ ?_ ?_
      · intro T hT
        have h := (Finset.mem_filter.mp hT).2
        exact Finset.mem_powerset.mpr h.2
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 := (Finset.mem_filter.mp hT₁).2.1
        have h2 := (Finset.mem_filter.mp hT₂).2.1
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      · intro T' hT'
        have hsub : T' ⊆ S' := Finset.mem_powerset.mp hT'
        have hkT' : k ∉ T' := fun h => hkS' (hsub h)
        refine ⟨insert k T', ?_, Finset.erase_insert hkT'⟩
        simp [Finset.erase_insert hkT', hsub]
      · intro T hT
        have h1 := (Finset.mem_filter.mp hT).2.1
        rw [Finset.insert_erase h1]
    · simp only [hkS', ite_false]
      exact Finset.sum_eq_zero fun T _ => by simp [hkS']
  -- Step 4: Per-receiver bound using weighted (P4), `hDinit`, and `hDw`.
  have hper_k : ∀ k : Fin K,
      (pRec P Finset.univ * γ k) * w k ∅ ∅ ≤
      ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin K) => k ∉ S'),
        ∑ T' ∈ S'.powerset, μ (insert k T') k * w k S' T' := by
    intro k
    have hP4k :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => S.Nonempty ∧ k ∉ S),
          ν k S *
            ∑ S1 ∈ Finset.univ.filter (fun S1 => k ∉ S1 ∧ ¬(S ⊆ S1)),
              ∑ T1 ∈ (S1 ∩ S).powerset, fRec P (S \ T1) (Finset.univ \ S) * w k S1 T1 ≤
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => S.Nonempty ∧ k ∉ S),
          ν k S * (pRec P (Finset.univ \ S) * ∑ T1 ∈ S.powerset, w k S T1) := by
      refine Finset.sum_le_sum fun S hS => ?_
      have ⟨hSne, hkS⟩ := (Finset.mem_filter.mp hS).2
      exact mul_le_mul_of_nonneg_left (hP4 k S hSne hkS) (hν0 k S)
    have hP4k_lhs :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => S.Nonempty ∧ k ∉ S),
          ν k S *
            ∑ S1 ∈ Finset.univ.filter (fun S1 => k ∉ S1 ∧ ¬(S ⊆ S1)),
              ∑ T1 ∈ (S1 ∩ S).powerset, fRec P (S \ T1) (Finset.univ \ S) * w k S1 T1 =
        ∑ S1 ∈ Finset.univ.filter (fun S1 : Finset (Fin K) => k ∉ S1),
          ∑ T1 ∈ S1.powerset,
            (∑ S ∈ Finset.univ.filter (fun S => S.Nonempty ∧ k ∉ S ∧ ¬(S ⊆ S1) ∧ T1 ⊆ S),
              ν k S * fRec P (S \ T1) (Finset.univ \ S)) * w k S1 T1 := by
      have h1 :
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => S.Nonempty ∧ k ∉ S),
            ν k S *
              ∑ S1 ∈ Finset.univ.filter (fun S1 => k ∉ S1 ∧ ¬(S ⊆ S1)),
                ∑ T1 ∈ (S1 ∩ S).powerset, fRec P (S \ T1) (Finset.univ \ S) * w k S1 T1 =
          ∑ S : Finset (Fin K), ∑ S1 : Finset (Fin K), ∑ T1 : Finset (Fin K),
            if (S.Nonempty ∧ k ∉ S) ∧ (k ∉ S1 ∧ ¬(S ⊆ S1)) ∧ (T1 ⊆ S1 ∧ T1 ⊆ S)
            then ν k S * fRec P (S \ T1) (Finset.univ \ S) * w k S1 T1 else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : S.Nonempty ∧ k ∉ S
        · rw [if_pos hS, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun S1 _ => ?_
          by_cases hS1 : k ∉ S1 ∧ ¬(S ⊆ S1)
          · rw [if_pos hS1]
            have hpow : (S1 ∩ S).powerset = Finset.univ.filter (fun T1 => T1 ⊆ S1 ∧ T1 ⊆ S) := by
              ext T1; simp [Finset.subset_inter_iff]
            rw [hpow, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun T1 _ => by
              by_cases hT1 : T1 ⊆ S1 ∧ T1 ⊆ S
              · rw [if_pos hT1, if_pos ⟨hS, hS1, hT1⟩]; ring
              · rw [if_neg hT1, if_neg (fun hc => hT1 hc.2.2)]
          · rw [if_neg hS1]
            symm; exact Finset.sum_eq_zero fun T1 _ => by
              rw [if_neg (fun hc => hS1 hc.2.1)]
        · rw [if_neg hS]
          symm; exact Finset.sum_eq_zero fun S1 _ => Finset.sum_eq_zero fun T1 _ => by
            rw [if_neg (fun hc => hS hc.1)]
      rw [h1]
      rw [Finset.sum_comm]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S1 _ => ?_
      by_cases hkS1 : k ∉ S1
      · rw [if_pos hkS1, Finset.sum_comm]
        have hpow : S1.powerset = Finset.univ.filter (fun T1 => T1 ⊆ S1) := by ext T1; simp
        rw [hpow, Finset.sum_filter]
        refine Finset.sum_congr rfl fun T1 _ => ?_
        by_cases hT1 : T1 ⊆ S1
        · rw [if_pos hT1, Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases hcond : S.Nonempty ∧ k ∉ S ∧ ¬(S ⊆ S1) ∧ T1 ⊆ S
          · rw [if_pos hcond, if_pos ⟨⟨hcond.1, hcond.2.1⟩, ⟨hkS1, hcond.2.2.1⟩, ⟨hT1, hcond.2.2.2⟩⟩]
          · rw [if_neg hcond]
            have hnot : ¬((S.Nonempty ∧ k ∉ S) ∧ (k ∉ S1 ∧ ¬S ⊆ S1) ∧ T1 ⊆ S1 ∧ T1 ⊆ S) :=
              fun h => hcond ⟨h.1.1, h.1.2, h.2.1.2, h.2.2.2⟩
            simp [hnot]
        · rw [if_neg hT1]
          exact Finset.sum_eq_zero fun S _ => by rw [if_neg (fun h => hT1 h.2.2.1)]
      · rw [if_neg hkS1]
        exact Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun T1 _ => by
          rw [if_neg (fun h => hkS1 h.2.1.1)]
    have hcoeff_empty :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) =>
            S.Nonempty ∧ k ∉ S ∧ ¬(S ⊆ (∅ : Finset (Fin K))) ∧ (∅ : Finset (Fin K)) ⊆ S),
          ν k S * fRec P (S \ ∅) (Finset.univ \ S) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => S.Nonempty ∧ k ∉ S),
          P.pmf S * ν k S := by
      have hfilt :
          Finset.univ.filter (fun S : Finset (Fin K) =>
            S.Nonempty ∧ k ∉ S ∧ ¬(S ⊆ ∅) ∧ ∅ ⊆ S) =
          Finset.univ.filter (fun S : Finset (Fin K) => S.Nonempty ∧ k ∉ S) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_empty,
          Finset.empty_subset, and_true]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, h1.ne_empty⟩⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sdiff_empty, fRec_empty_sdiff_univ, mul_comm]
    have hcoeff_nonempty : ∀ S' : Finset (Fin K), S'.Nonempty → k ∉ S' → ∀ T' ⊆ S',
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) =>
            S.Nonempty ∧ k ∉ S ∧ ¬(S ⊆ S') ∧ T' ⊆ S),
          ν k S * fRec P (S \ T') (Finset.univ \ S) =
        ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin K) => k ∉ E ∧ ¬(E ⊆ S')),
          P.pmf E * ν k (T' ∪ E) := by
      intro S' _ hkS' T' hT'S'
      have hkT' : k ∉ T' := fun h => hkS' (hT'S' h)
      have h1 :
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) =>
              S.Nonempty ∧ k ∉ S ∧ ¬(S ⊆ S') ∧ T' ⊆ S),
            ν k S * fRec P (S \ T') (Finset.univ \ S) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) =>
              S.Nonempty ∧ k ∉ S ∧ ¬(S ⊆ S') ∧ T' ⊆ S),
            ∑ E : Finset (Fin K), if T' ∪ E = S then P.pmf E * ν k (T' ∪ E) else 0 := by
        refine Finset.sum_congr rfl fun S hS => ?_
        have hT'S : T' ⊆ S := (Finset.mem_filter.mp hS).2.2.2.2
        rw [fRec_sdiff_univ_eq P hT'S, Finset.mul_sum]
        refine Finset.sum_congr rfl fun E _ => ?_
        split_ifs with hEq
        · rw [hEq, mul_comm]
        · ring
      rw [h1, Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun E _ => ?_
      by_cases hE : k ∉ E ∧ ¬(E ⊆ S')
      · simp only [hE, ite_true]
        have hmem : T' ∪ E ∈ Finset.univ.filter (fun S : Finset (Fin K) =>
            S.Nonempty ∧ k ∉ S ∧ ¬(S ⊆ S') ∧ T' ⊆ S) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_or,
            Finset.subset_union_left, and_true]
          refine ⟨?_, ⟨hkT', hE.1⟩, ?_⟩
          · obtain ⟨x, hxE, _⟩ := Finset.not_subset.mp hE.2
            exact ⟨x, Finset.mem_union_right T' hxE⟩
          · intro hsub
            exact hE.2 (Finset.subset_union_right.trans hsub)
        rw [Finset.sum_eq_single (T' ∪ E)]
        · simp
        · intro S _ hne; simp [hne.symm]
        · intro hnot; exact absurd hmem hnot
      · simp only [hE, ite_false]
        refine Finset.sum_eq_zero fun S hS => ?_
        have ⟨_, hkS, hnsubS, _⟩ := (Finset.mem_filter.mp hS).2
        have hne : T' ∪ E ≠ S := by
          intro hEq
          apply hE
          constructor
          · intro hkE; exact hkS (by rw [← hEq]; exact Finset.mem_union_right T' hkE)
          · intro hES'; exact hnsubS (by rw [← hEq]; exact Finset.union_subset hT'S' hES')
        simp [hne]
    rw [hP4k_lhs] at hP4k
    have hsplit :
        ∀ g : Finset (Fin K) → ℝ,
          ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin K) => k ∉ S'), g S' =
          g ∅ + ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin K) => S'.Nonempty ∧ k ∉ S'), g S' := by
      intro g
      have hmem : (∅ : Finset (Fin K)) ∈ Finset.univ.filter (fun S' : Finset (Fin K) => k ∉ S') := by
        simp
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext S'
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.nonempty_iff_ne_empty]
    have hbound_nonempty :
        ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin K) => S'.Nonempty ∧ k ∉ S'),
          (ν k S' * (pRec P (Finset.univ \ S') * ∑ T' ∈ S'.powerset, w k S' T') -
           ∑ T' ∈ S'.powerset,
             (∑ S ∈ Finset.univ.filter (fun S => S.Nonempty ∧ k ∉ S ∧ ¬(S ⊆ S') ∧ T' ⊆ S),
               ν k S * fRec P (S \ T') (Finset.univ \ S)) * w k S' T') ≤
        ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin K) => S'.Nonempty ∧ k ∉ S'),
          ∑ T' ∈ S'.powerset, μ (insert k T') k * w k S' T' := by
      refine Finset.sum_le_sum fun S' hS' => ?_
      have ⟨hS'ne, hkS'⟩ := (Finset.mem_filter.mp hS').2
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun T' hT' => ?_
      have hT'S' : T' ⊆ S' := Finset.mem_powerset.mp hT'
      rw [hcoeff_nonempty S' hS'ne hkS' T' hT'S', pRec_compl_eq_split P k S' hkS', ← Finset.sum_filter]
      have hrew :
          ν k S' * ((pRec P {k} +
            ∑ E ∈ Finset.univ.filter (fun E => k ∉ E ∧ ¬(E ⊆ S')), P.pmf E) * w k S' T') -
          (∑ E ∈ Finset.univ.filter (fun E => k ∉ E ∧ ¬(E ⊆ S')),
            P.pmf E * ν k (T' ∪ E)) * w k S' T' =
          (pRec P {k} * ν k S' +
            ∑ E ∈ Finset.univ.filter (fun E => k ∉ E ∧ ¬(E ⊆ S')),
              P.pmf E * (ν k S' - ν k (T' ∪ E))) * w k S' T' := by
        have hsub :
            ν k S' * (∑ E ∈ Finset.univ.filter (fun E => k ∉ E ∧ ¬(E ⊆ S')), P.pmf E) -
            ∑ E ∈ Finset.univ.filter (fun E => k ∉ E ∧ ¬(E ⊆ S')), P.pmf E * ν k (T' ∪ E) =
            ∑ E ∈ Finset.univ.filter (fun E => k ∉ E ∧ ¬(E ⊆ S')),
              P.pmf E * (ν k S' - ν k (T' ∪ E)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun E _ => by ring
        calc
          ν k S' * ((pRec P {k} +
              ∑ E ∈ Finset.univ.filter (fun E => k ∉ E ∧ ¬(E ⊆ S')), P.pmf E) * w k S' T') -
            (∑ E ∈ Finset.univ.filter (fun E => k ∉ E ∧ ¬(E ⊆ S')),
              P.pmf E * ν k (T' ∪ E)) * w k S' T'
            = (pRec P {k} * ν k S' +
                (ν k S' * (∑ E ∈ Finset.univ.filter (fun E => k ∉ E ∧ ¬(E ⊆ S')), P.pmf E) -
                 ∑ E ∈ Finset.univ.filter (fun E => k ∉ E ∧ ¬(E ⊆ S')),
                   P.pmf E * ν k (T' ∪ E))) * w k S' T' := by ring
          _ = _ := by rw [hsub]
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (hDw k S' hS'ne hkS' T' hT'S') (hw0 k S' T')
    rw [hsplit (fun S1 => ∑ T1 ∈ S1.powerset,
      (∑ S ∈ Finset.univ.filter (fun S => S.Nonempty ∧ k ∉ S ∧ ¬(S ⊆ S1) ∧ T1 ⊆ S),
        ν k S * fRec P (S \ T1) (Finset.univ \ S)) * w k S1 T1)] at hP4k
    simp only [Finset.powerset_empty, Finset.sum_singleton, hcoeff_empty] at hP4k
    rw [hsplit (fun S' => ∑ T' ∈ S'.powerset, μ (insert k T') k * w k S' T')]
    simp only [Finset.powerset_empty, Finset.sum_singleton]
    have hins : insert k (∅ : Finset (Fin K)) = {k} := rfl
    rw [hins]
    have hinit := mul_le_mul_of_nonneg_right (hDinit k) (hw0 k ∅ ∅)
    rw [Finset.sum_sub_distrib] at hbound_nonempty
    linarith
  calc
    ∑ k : Fin K, γ k * R k
      ≤ ∑ k : Fin K, (pRec P Finset.univ * γ k) * w k ∅ ∅ := hstep1
    _ ≤ ∑ k : Fin K, ∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin K) => k ∉ S'),
          ∑ T' ∈ S'.powerset, μ (insert k T') k * w k S' T' :=
        Finset.sum_le_sum fun k _ => hper_k k
    _ = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin K) => T.Nonempty),
          ∑ k ∈ T, μ T k *
            ∑ S ∈ Finset.univ.filter (fun S => T.erase k ⊆ S ∧ k ∉ S), w k S (T.erase k) :=
        hP2_reindex.symm
    _ ≤ 1 := hstep2

/-- **Corollary 1 (`cor:K5`, reverse inclusion `Λ^rel ⊆ 𝒞_out`)**: For any reception law with
`p({k}) > 0` for all `k`, every rate vector in `peRelaxed P` satisfies every permutation
outer-bound inequality, so `peRelaxed P ⊆ outerBound P`. Proved directly from Lemma 2
(`dual_conditions_valid`) via the permutation dual multipliers. -/
theorem peRelaxed_subset_outerBound {K : ℕ} (P : ReceptionLaw K)
    (hpos : ∀ k : Fin K, 0 < pRec P {k}) :
    peRelaxed P ⊆ outerBound P := by
  intro R hR
  refine ⟨hR.1, fun π => ?_⟩
  let B : Fin K → Finset (Fin K) := fun k => (Finset.Iio (π.symm k)).image π
  let d : Fin K → ℝ := fun k => pRec P (insert k (B k))
  have hk_not_B : ∀ k : Fin K, k ∉ B k := by
    intro k hk
    obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hk
    have hlt : j < π.symm k := Finset.mem_Iio.mp hj
    have hjeq : j = π.symm k := by rw [← hEq, Equiv.symm_apply_apply]
    exact lt_irrefl _ (hjeq ▸ hlt)
  have hd_pos : ∀ k : Fin K, 0 < d k := fun k =>
    lt_of_lt_of_le (hpos k) (pRec_mono P (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self k _)))
  have hIic_eq : ∀ j : Fin K, (Finset.Iic j).image π = insert (π j) (B (π j)) := by
    intro j
    ext x
    simp only [B, Finset.mem_image, Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio,
      Equiv.symm_apply_apply]
    constructor
    · rintro ⟨j', hj', rfl⟩
      rcases eq_or_lt_of_le hj' with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨j', hlt, rfl⟩
    · rintro (rfl | ⟨j', hlt, rfl⟩)
      · exact ⟨j, le_rfl, rfl⟩
      · exact ⟨j', le_of_lt hlt, rfl⟩
  let γ : Fin K → ℝ := fun k => 1 / d k
  let ν : Fin K → Finset (Fin K) → ℝ := fun k S => if Disjoint S (B k) then 1 / d k else 0
  let μ : Finset (Fin K) → Fin K → ℝ := fun T k => if Disjoint T (B k) then 1 else 0
  have hμ0 : ∀ T k, 0 ≤ μ T k := fun T k => by dsimp only [μ]; split_ifs <;> norm_num
  have hγ0 : ∀ k, 0 ≤ γ k := fun k => div_nonneg zero_le_one (le_of_lt (hd_pos k))
  have hν0 : ∀ k S, 0 ≤ ν k S := fun k S => by
    dsimp only [ν]; split_ifs
    · exact div_nonneg zero_le_one (le_of_lt (hd_pos k))
    · exact le_rfl
  have hDx : ∀ T : Finset (Fin K), T.Nonempty → ∑ k ∈ T, μ T k ≤ 1 := by
    intro T hT
    let j₀ : Fin K := (T.image π.symm).min' (hT.image π.symm)
    let k₀ : Fin K := π j₀
    have hk₀_mem : k₀ ∈ T := by
      have hj₀ := Finset.min'_mem (T.image π.symm) (hT.image π.symm)
      obtain ⟨k, hkT, hkeq⟩ := Finset.mem_image.mp hj₀
      have hk : k₀ = k := by dsimp only [k₀, j₀]; rw [← hkeq]; exact Equiv.apply_symm_apply π k
      exact hk ▸ hkT
    have hiff : ∀ k ∈ T, Disjoint T (B k) ↔ k = k₀ := by
      intro k hkT
      constructor
      · intro hdisj
        have hle : j₀ ≤ π.symm k :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem π.symm hkT)
        have hge : π.symm k ≤ j₀ := by
          by_contra hlt
          push_neg at hlt
          have hk₀_in_B : k₀ ∈ B k :=
            Finset.mem_image.mpr ⟨j₀, Finset.mem_Iio.mpr hlt, rfl⟩
          exact Finset.disjoint_left.mp hdisj hk₀_mem hk₀_in_B
        have heq : π.symm k = j₀ := le_antisymm hge hle
        simpa [k₀, ← heq]
      · rintro rfl
        rw [Finset.disjoint_left]
        intro x hxT hxB
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxB
        have hlt : j < j₀ := by simpa [k₀] using Finset.mem_Iio.mp hj
        have hle : j₀ ≤ j := by
          have := Finset.min'_le (T.image π.symm) (π.symm (π j))
            (Finset.mem_image_of_mem π.symm hxT)
          simpa using this
        exact not_lt_of_ge hle hlt
    calc ∑ k ∈ T, μ T k
        = ∑ k ∈ T, if k = k₀ then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun k hk => by simp [μ, hiff k hk]
      _ = 1 := by simp [hk₀_mem]
      _ ≤ 1 := le_rfl
  have hDinit : ∀ k : Fin K,
      pRec P Finset.univ * γ k ≤
        μ {k} k + ∑ S ∈ Finset.univ.filter (fun S => S.Nonempty ∧ k ∉ S), P.pmf S * ν k S := by
    intro k
    have hμk : μ {k} k = 1 := if_pos (Finset.disjoint_singleton_left.mpr (hk_not_B k))
    rw [hμk]
    have hsum :
        ∑ S ∈ Finset.univ.filter (fun S => S.Nonempty ∧ k ∉ S), P.pmf S * ν k S =
        (pRec P Finset.univ - d k) * (1 / d k) := by
      rw [pRec_univ_sub_pRec_eq P (insert k (B k)), Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [ν]
      by_cases h1 : S.Nonempty ∧ k ∉ S
      · by_cases h2 : Disjoint S (B k)
        · have h3 : S.Nonempty ∧ Disjoint S (insert k (B k)) :=
            ⟨h1.1, Finset.disjoint_insert_right.mpr ⟨h1.2, h2⟩⟩
          simp [h1, h2, h3]
        · have h3 : ¬(S.Nonempty ∧ Disjoint S (insert k (B k))) := fun hc =>
            h2 (Finset.disjoint_insert_right.mp hc.2).2
          simp [h1, h2, h3]
      · have h3 : ¬(S.Nonempty ∧ Disjoint S (insert k (B k))) := fun hc =>
          h1 ⟨hc.1, (Finset.disjoint_insert_right.mp hc.2).1⟩
        simp only [h1, h3, ite_false, zero_mul]
    rw [hsum]
    have hdne : d k ≠ 0 := ne_of_gt (hd_pos k)
    dsimp only [γ]
    exact le_of_eq (by field_simp [hdne]; ring)
  have hDw : ∀ k : Fin K, ∀ S' : Finset (Fin K), S'.Nonempty → k ∉ S' → ∀ T' ⊆ S',
      pRec P {k} * ν k S' +
        ∑ S ∈ Finset.univ.filter (fun S => k ∉ S ∧ ¬(S ⊆ S')),
          P.pmf S * (ν k S' - ν k (T' ∪ S)) ≤ μ (insert k T') k := by
    intro k S' _ _ T' hT'S'
    by_cases hS'B : Disjoint S' (B k)
    · have hT'B : Disjoint T' (B k) := hS'B.mono_left hT'S'
      have hμ1 : μ (insert k T') k = 1 :=
        if_pos (Finset.disjoint_insert_left.mpr ⟨hk_not_B k, hT'B⟩)
      rw [hμ1]
      have hνS' : ν k S' = 1 / d k := if_pos hS'B
      have hsum :
          ∑ S ∈ Finset.univ.filter (fun S => k ∉ S ∧ ¬(S ⊆ S')),
            P.pmf S * (ν k S' - ν k (T' ∪ S)) =
          (∑ S : Finset (Fin K), if k ∉ S ∧ ¬Disjoint S (B k) then P.pmf S else 0) * (1 / d k) := by
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hdisj_iff : Disjoint (T' ∪ S) (B k) ↔ Disjoint S (B k) := by
          rw [Finset.disjoint_union_left]; exact and_iff_right hT'B
        by_cases hcond : k ∉ S ∧ ¬Disjoint S (B k)
        · have hnsub : ¬(S ⊆ S') := fun hsub => hcond.2 (hS'B.mono_left hsub)
          have hνTS : ν k (T' ∪ S) = 0 := if_neg (fun hc => hcond.2 (hdisj_iff.mp hc))
          simp [hcond, hnsub, hνS', hνTS]
        · rw [if_neg hcond, zero_mul]
          by_cases hkS : k ∉ S
          · have hSB : Disjoint S (B k) := by tauto
            have hνTS : ν k (T' ∪ S) = 1 / d k := if_pos (hdisj_iff.mpr hSB)
            by_cases hnsub : ¬(S ⊆ S') <;> simp [hkS, hnsub, hνS', hνTS]
          · simp [hkS]
      have hd_split :
          pRec P {k} + ∑ S : Finset (Fin K), (if k ∉ S ∧ ¬Disjoint S (B k) then P.pmf S else 0) =
          d k := by
        dsimp only [d, pRec]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun E _ => ?_
        by_cases hkE : k ∈ E
        · have h1 : (E ∩ {k}).Nonempty := ⟨k, Finset.mem_inter.mpr ⟨hkE, Finset.mem_singleton_self k⟩⟩
          have h2 : (E ∩ insert k (B k)).Nonempty :=
            ⟨k, Finset.mem_inter.mpr ⟨hkE, Finset.mem_insert_self k _⟩⟩
          simp [hkE, h1, h2]
        · have h1 : ¬(E ∩ {k}).Nonempty := by
            rw [Finset.not_nonempty_iff_eq_empty]
            ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨hxE, rfl⟩; exact hkE hxE
          have h2 : (E ∩ insert k (B k)).Nonempty ↔ ¬Disjoint E (B k) := by
            rw [Finset.disjoint_iff_inter_eq_empty, ← ne_eq, ← Finset.nonempty_iff_ne_empty]
            constructor
            · rintro ⟨x, hx⟩
              have ⟨hxE, hxins⟩ := Finset.mem_inter.mp hx
              rcases Finset.mem_insert.mp hxins with rfl | hxB
              · exact absurd hxE hkE
              · exact ⟨x, Finset.mem_inter.mpr ⟨hxE, hxB⟩⟩
            · rintro ⟨x, hx⟩
              have ⟨hxE, hxB⟩ := Finset.mem_inter.mp hx
              exact ⟨x, Finset.mem_inter.mpr ⟨hxE, Finset.mem_insert_of_mem hxB⟩⟩
          by_cases hEB : Disjoint E (B k)
          · have h2' : ¬(E ∩ insert k (B k)).Nonempty := by rw [h2]; exact not_not.mpr hEB
            simp only [hkE, h1, hEB, h2', not_true_eq_false, and_false, ite_false, add_zero]
          · have h2' : (E ∩ insert k (B k)).Nonempty := h2.mpr hEB
            simp only [hkE, h1, hEB, h2', not_false_eq_true, and_self, ite_false, ite_true, zero_add]
      rw [hsum, hνS']
      have hdne : d k ≠ 0 := ne_of_gt (hd_pos k)
      calc pRec P {k} * (1 / d k) +
            (∑ S : Finset (Fin K), if k ∉ S ∧ ¬Disjoint S (B k) then P.pmf S else 0) * (1 / d k)
          = (pRec P {k} +
              ∑ S : Finset (Fin K), if k ∉ S ∧ ¬Disjoint S (B k) then P.pmf S else 0) * (1 / d k) := by ring
        _ = d k * (1 / d k) := by rw [hd_split]
        _ = 1 := by field_simp [hdne]
        _ ≤ 1 := le_rfl
    · have hνS' : ν k S' = 0 := if_neg hS'B
      rw [hνS', mul_zero, zero_add]
      have hsum_le :
          ∑ S ∈ Finset.univ.filter (fun S => k ∉ S ∧ ¬(S ⊆ S')),
            P.pmf S * (0 - ν k (T' ∪ S)) ≤ 0 :=
        Finset.sum_nonpos fun S _ =>
          mul_nonpos_of_nonneg_of_nonpos (P.nonneg S) (by linarith [hν0 k (T' ∪ S)])
      exact hsum_le.trans (hμ0 (insert k T') k)
  have hvalid := dual_conditions_valid P μ γ ν hμ0 hγ0 hν0 hDx hDinit hDw hR
  have hperm_eq : permDot P π R = ∑ k : Fin K, γ k * R k := by
    unfold permDot
    refine Fintype.sum_equiv π _ _ fun j => ?_
    rw [hIic_eq j]
    dsimp only [γ, d]
    ring
  rw [hperm_eq]
  exact hvalid

end WeakDuality

end InfoTheory.PaperProofs.ErasureBcPeSuboptimality
