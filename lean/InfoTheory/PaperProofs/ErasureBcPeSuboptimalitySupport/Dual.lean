import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.DualWeak

/-!
# Universal Valid Inequality for Packet Evolution (Theorem 1 & Appendix A)

Formalizes Theorem 1 (`thm:dual`) and Appendix A of
*The Packet-Evolution Inner Bound Is Strictly Inside the Outer Bound for Asymmetric Broadcast
Erasure Channels With Feedback and Four or More Receivers*:

- Explicit symbolic dual multipliers for `K = 4` (`D4`, `theta4`, `gamma4`, `nu4`, `mu4`)
- Verification of `(Dx)`, `(Dinit)`, `(Dw)`, plus Appendix A monotonicity and `gamma4_ge_nu4`
- Marginalization `marginal4` and lifting to all `K ≥ 4` (`gammaLift`, `nuLift`, `muLift`)
- **Theorem 1** (`theorem_dual_valid`, `theorem_dual_valid_peInnerBound`, `theorem_dual_decomp`)
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.ErasureBcPeSuboptimality

/-! ### Helper Finset Lemmas for `Fin 4` -/

private lemma mem_inter_pair_iff {α : Type*} [DecidableEq α] (E : Finset α) (a b : α) :
    (E ∩ ({a, b} : Finset α)).Nonempty ↔ a ∈ E ∨ b ∈ E := by
  constructor
  · rintro ⟨x, hx⟩
    have ⟨hxE, hxab⟩ := Finset.mem_inter.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxab
    rcases hxab with rfl | rfl
    · exact Or.inl hxE
    · exact Or.inr hxE
  · rintro (h | h)
    · exact ⟨a, Finset.mem_inter.mpr ⟨h, by simp⟩⟩
    · exact ⟨b, Finset.mem_inter.mpr ⟨h, by simp⟩⟩

private lemma mem_inter_triple_iff {α : Type*} [DecidableEq α] (E : Finset α) (a b c : α) :
    (E ∩ ({a, b, c} : Finset α)).Nonempty ↔ a ∈ E ∨ b ∈ E ∨ c ∈ E := by
  constructor
  · rintro ⟨x, hx⟩
    have ⟨hxE, hxabc⟩ := Finset.mem_inter.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxabc
    rcases hxabc with rfl | rfl | rfl
    · exact Or.inl hxE
    · exact Or.inr (Or.inl hxE)
    · exact Or.inr (Or.inr hxE)
  · rintro (h | h | h)
    · exact ⟨a, Finset.mem_inter.mpr ⟨h, by simp⟩⟩
    · exact ⟨b, Finset.mem_inter.mpr ⟨h, by simp⟩⟩
    · exact ⟨c, Finset.mem_inter.mpr ⟨h, by simp⟩⟩

lemma pRec_univ_sub_singleton_4 (P : ReceptionLaw 4) (i : Fin 4) :
    pRec P Finset.univ - P.pmf {i} = pRec P (Finset.univ \ {i}) := by
  have h := pRec_univ_sub_pRec_eq P (Finset.univ \ {i})
  have hsum :
      ∑ E : Finset (Fin 4), (if E.Nonempty ∧ Disjoint E (Finset.univ \ {i}) then P.pmf E else 0) =
      P.pmf {i} := by
    rw [Finset.sum_eq_single {i}]
    · simp
    · intro E _ hne
      have hnot : ¬(E.Nonempty ∧ Disjoint E (Finset.univ \ {i})) := by
        rintro ⟨hEne, hdisj⟩
        apply hne
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hxE
          by_contra hxi
          exact Finset.disjoint_left.mp hdisj hxE
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.notMem_singleton.mpr hxi⟩)
        · intro hxi
          rw [hxi]
          obtain ⟨y, hyE⟩ := hEne
          by_cases hyi : y = i
          · rwa [← hyi]
          · exact absurd
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, Finset.notMem_singleton.mpr hyi⟩)
              (Finset.disjoint_left.mp hdisj hyE)
      simp [hnot]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  linarith

/-! ### Explicit Four-Receiver Multipliers (`K = 4`) -/

section FourReceiverDual

/-- `D = p(2, 3) + p(2, 4)` (0-indexed: `p({1, 2}) + p({1, 3})`). -/
noncomputable def D4 (P : ReceptionLaw 4) : ℝ :=
  pRec P {1, 2} + pRec P {1, 3}

/-- `θ = p(2, 3) / D`. -/
noncomputable def theta4 (P : ReceptionLaw 4) : ℝ :=
  pRec P {1, 2} / D4 P

/-- Four-receiver dual rate weights `γ_1, γ_2, γ_3, γ_4` (0-indexed `0, 1, 2, 3`). -/
noncomputable def gamma4 (P : ReceptionLaw 4) : Fin 4 → ℝ
  | 0 => (1 / pRec P Finset.univ) *
      (1 + P.pmf {1} * (pRec P {1, 2, 3} / (D4 P * pRec P {0, 2, 3})) +
           P.pmf {2} * ((1 - theta4 P) / pRec P {0, 1, 3}) +
           P.pmf {3} * (theta4 P / pRec P {0, 1, 2}))
  | 1 => (1 / D4 P) * (1 + pRec P {1, 2, 3} / pRec P Finset.univ)
  | 2 => theta4 P / pRec P {2} + (1 - theta4 P) / pRec P Finset.univ
  | 3 => (1 - theta4 P) / pRec P {3} + theta4 P / pRec P Finset.univ

/-- Four-receiver dual multipliers `ν^{(4)}_{k, S}`. -/
noncomputable def nu4 (P : ReceptionLaw 4) : Fin 4 → Finset (Fin 4) → ℝ
  | 0, S =>
      if S = {1} then pRec P {1, 2, 3} / (D4 P * pRec P {0, 2, 3})
      else if S = {2} then (1 - theta4 P) / pRec P {0, 1, 3}
      else if S = {3} then theta4 P / pRec P {0, 1, 2}
      else 0
  | 1, S => if ({2, 3} : Finset (Fin 4)) ⊆ S then 0 else 1 / D4 P
  | 2, _ => theta4 P / pRec P {2}
  | 3, _ => (1 - theta4 P) / pRec P {3}

/-- Four-receiver dual multipliers `μ^{(4)}_{T, k}`. -/
noncomputable def mu4 (P : ReceptionLaw 4) (T : Finset (Fin 4)) (k : Fin 4) : ℝ :=
  if T = {k} then 1
  else match k with
  | 0 =>
      if T = {0, 1} then pRec P {1, 2, 3} / D4 P
      else if T = {0, 2} then 1 - theta4 P
      else if T = {0, 3} then theta4 P
      else 0
  | 1 =>
      if ({2, 3} : Finset (Fin 4)) ⊆ T then 0
      else if (2 : Fin 4) ∈ T then 1 - theta4 P
      else if (3 : Fin 4) ∈ T then theta4 P
      else if T = {0, 1} then 1 - pRec P {1, 2, 3} / D4 P
      else 0
  | 2 => theta4 P
  | 3 => 1 - theta4 P

lemma D4_pos (P : ReceptionLaw 4) (hp2 : 0 < pRec P {2}) (hp3 : 0 < pRec P {3}) :
    0 < D4 P := by
  unfold D4
  have h1 : pRec P {2} ≤ pRec P {1, 2} := pRec_mono P (by decide)
  have h2 : pRec P {3} ≤ pRec P {1, 3} := pRec_mono P (by decide)
  linarith

lemma pRec_univ_pos_of_p2 (P : ReceptionLaw 4) (hp2 : 0 < pRec P {2}) :
    0 < pRec P Finset.univ :=
  lt_of_lt_of_le hp2 (pRec_mono P (Finset.subset_univ _))

lemma pRec_023_pos (P : ReceptionLaw 4) (hp2 : 0 < pRec P {2}) : 0 < pRec P {0, 2, 3} :=
  lt_of_lt_of_le hp2 (pRec_mono P (by decide))

lemma pRec_013_pos (P : ReceptionLaw 4) (hp3 : 0 < pRec P {3}) : 0 < pRec P {0, 1, 3} :=
  lt_of_lt_of_le hp3 (pRec_mono P (by decide))

lemma pRec_012_pos (P : ReceptionLaw 4) (hp2 : 0 < pRec P {2}) : 0 < pRec P {0, 1, 2} :=
  lt_of_lt_of_le hp2 (pRec_mono P (by decide))

lemma pRec_123_le_D4 (P : ReceptionLaw 4) : pRec P {1, 2, 3} ≤ D4 P := by
  unfold D4 pRec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun E _ => ?_
  have hP := P.nonneg E
  simp_rw [mem_inter_triple_iff, mem_inter_pair_iff]
  by_cases h1 : (1 : Fin 4) ∈ E <;> by_cases h2 : (2 : Fin 4) ∈ E <;>
    by_cases h3 : (3 : Fin 4) ∈ E <;> simp [h1, h2, h3] <;> linarith

lemma theta4_nonneg (P : ReceptionLaw 4) (hp2 : 0 < pRec P {2}) (hp3 : 0 < pRec P {3}) :
    0 ≤ theta4 P :=
  div_nonneg (pRec_nonneg P _) (le_of_lt (D4_pos P hp2 hp3))

lemma theta4_le_one (P : ReceptionLaw 4) (hp2 : 0 < pRec P {2}) (hp3 : 0 < pRec P {3}) :
    theta4 P ≤ 1 := by
  unfold theta4
  rw [div_le_one (D4_pos P hp2 hp3)]
  unfold D4
  linarith [pRec_nonneg P {1, 3}]

lemma one_sub_theta4 (P : ReceptionLaw 4) (hp2 : 0 < pRec P {2}) (hp3 : 0 < pRec P {3}) :
    1 - theta4 P = pRec P {1, 3} / D4 P := by
  unfold theta4 D4
  have hD : pRec P {1, 2} + pRec P {1, 3} ≠ 0 := ne_of_gt (D4_pos P hp2 hp3)
  field_simp [hD]; ring

lemma nu4_nonneg (P : ReceptionLaw 4) (hp2 : 0 < pRec P {2}) (hp3 : 0 < pRec P {3})
    (k : Fin 4) (S : Finset (Fin 4)) : 0 ≤ nu4 P k S := by
  have hD := D4_pos P hp2 hp3
  have hθ0 := theta4_nonneg P hp2 hp3
  have hθ1 := theta4_le_one P hp2 hp3
  have h023 := pRec_023_pos P hp2
  have h013 := pRec_013_pos P hp3
  have h012 := pRec_012_pos P hp2
  fin_cases k
  · simp only [nu4]; split_ifs
    · exact div_nonneg (pRec_nonneg P _) (mul_nonneg (le_of_lt hD) (le_of_lt h023))
    · exact div_nonneg (by linarith) (le_of_lt h013)
    · exact div_nonneg hθ0 (le_of_lt h012)
    · exact le_rfl
  · simp only [nu4]; split_ifs
    · exact le_rfl
    · exact div_nonneg zero_le_one (le_of_lt hD)
  · simp only [nu4]; exact div_nonneg hθ0 (le_of_lt hp2)
  · simp only [nu4]; exact div_nonneg (by linarith) (le_of_lt hp3)

lemma gamma4_nonneg (P : ReceptionLaw 4) (hp2 : 0 < pRec P {2}) (hp3 : 0 < pRec P {3})
    (k : Fin 4) : 0 ≤ gamma4 P k := by
  have hD := D4_pos P hp2 hp3
  have hU := pRec_univ_pos_of_p2 P hp2
  have hθ0 := theta4_nonneg P hp2 hp3
  have hθ1 := theta4_le_one P hp2 hp3
  have h023 := pRec_023_pos P hp2
  have h013 := pRec_013_pos P hp3
  have h012 := pRec_012_pos P hp2
  fin_cases k
  · simp only [gamma4]
    refine mul_nonneg (div_nonneg zero_le_one (le_of_lt hU)) ?_
    have t1 : 0 ≤ P.pmf {1} * (pRec P {1, 2, 3} / (D4 P * pRec P {0, 2, 3})) :=
      mul_nonneg (P.nonneg _) (div_nonneg (pRec_nonneg P _) (mul_nonneg (le_of_lt hD) (le_of_lt h023)))
    have t2 : 0 ≤ P.pmf {2} * ((1 - theta4 P) / pRec P {0, 1, 3}) :=
      mul_nonneg (P.nonneg _) (div_nonneg (by linarith) (le_of_lt h013))
    have t3 : 0 ≤ P.pmf {3} * (theta4 P / pRec P {0, 1, 2}) :=
      mul_nonneg (P.nonneg _) (div_nonneg hθ0 (le_of_lt h012))
    linarith
  · simp only [gamma4]
    exact mul_nonneg (div_nonneg zero_le_one (le_of_lt hD))
      (add_nonneg zero_le_one (div_nonneg (pRec_nonneg P _) (le_of_lt hU)))
  · simp only [gamma4]
    exact add_nonneg (div_nonneg hθ0 (le_of_lt hp2)) (div_nonneg (by linarith) (le_of_lt hU))
  · simp only [gamma4]
    exact add_nonneg (div_nonneg (by linarith) (le_of_lt hp3)) (div_nonneg hθ0 (le_of_lt hU))

lemma mu4_nonneg (P : ReceptionLaw 4) (hp2 : 0 < pRec P {2}) (hp3 : 0 < pRec P {3})
    (T : Finset (Fin 4)) (k : Fin 4) : 0 ≤ mu4 P T k := by
  have hD := D4_pos P hp2 hp3
  have hθ0 := theta4_nonneg P hp2 hp3
  have hθ1 := theta4_le_one P hp2 hp3
  have hrat : pRec P {1, 2, 3} / D4 P ≤ 1 := (div_le_one hD).mpr (pRec_123_le_D4 P)
  have hrat0 : 0 ≤ pRec P {1, 2, 3} / D4 P := div_nonneg (pRec_nonneg P _) (le_of_lt hD)
  unfold mu4
  by_cases hT : T = {k}
  · simp [hT]
  · simp only [hT, ite_false]
    fin_cases k
    · dsimp only; split_ifs <;> linarith
    · dsimp only; split_ifs <;> linarith
    · dsimp only; exact hθ0
    · dsimp only; linarith

/-- `(Dx)` for `K = 4`: `∑ k ∈ T, μ^{(4)}_{T, k} ≤ 1` for every nonempty `T ⊆ Fin 4`. -/
lemma mu4_Dx (P : ReceptionLaw 4) (T : Finset (Fin 4)) (hT : T.Nonempty) :
    ∑ k ∈ T, mu4 P T k ≤ 1 := by
  -- Expand the sum over `Fin 4` with indicator `k ∈ T`.
  have hsum4 : ∑ k ∈ T, mu4 P T k =
      (if (0 : Fin 4) ∈ T then mu4 P T 0 else 0) +
      (if (1 : Fin 4) ∈ T then mu4 P T 1 else 0) +
      (if (2 : Fin 4) ∈ T then mu4 P T 2 else 0) +
      (if (3 : Fin 4) ∈ T then mu4 P T 3 else 0) := by
    have hsumT : ∀ g : Fin 4 → ℝ, ∑ k ∈ T, g k = ∑ k : Fin 4, if k ∈ T then g k else 0 :=
      fun g => by rw [← Finset.sum_filter]; congr 1; ext k; simp
    rw [hsumT, Fin.sum_univ_four]
  rw [hsum4]
  by_cases hsing : ∃ k, T = {k}
  · rcases hsing with ⟨k, rfl⟩
    fin_cases k <;> simp [mu4]
  · have hne0 : T ≠ {0} := fun h => hsing ⟨0, h⟩
    have hne1 : T ≠ {1} := fun h => hsing ⟨1, h⟩
    have hne2 : T ≠ {2} := fun h => hsing ⟨2, h⟩
    have hne3 : T ≠ {3} := fun h => hsing ⟨3, h⟩
    by_cases h2 : (2 : Fin 4) ∈ T <;> by_cases h3 : (3 : Fin 4) ∈ T
    · -- Both 2 and 3 in `T`: `mu4 T 0 = 0`, `mu4 T 1 = 0`, `mu4 T 2 = θ`, `mu4 T 3 = 1 - θ`.
      have h23 : ({2, 3} : Finset (Fin 4)) ⊆ T := by
        simp [Finset.insert_subset_iff, h2, h3]
      have hne01 : T ≠ {0, 1} := fun h => by rw [h] at h2; exact absurd h2 (by decide)
      have hne02 : T ≠ {0, 2} := fun h => by rw [h] at h3; exact absurd h3 (by decide)
      have hne03 : T ≠ {0, 3} := fun h => by rw [h] at h2; exact absurd h2 (by decide)
      simp only [h2, h3, ite_true, mu4, hne0, hne1, hne2, hne3, hne01, hne02, hne03, h23,
        ite_false]
      split_ifs <;> linarith
    · -- `2 ∈ T`, `3 ∉ T`: since `T ≠ {2}`, at least one of `0, 1` is in `T`.
      have hnot23 : ¬({2, 3} : Finset (Fin 4)) ⊆ T := fun h => h3 (h (by decide))
      have hne01 : T ≠ {0, 1} := fun h => by rw [h] at h2; exact absurd h2 (by decide)
      have hne03 : T ≠ {0, 3} := fun h => by rw [h] at h2; exact absurd h2 (by decide)
      by_cases h1 : (1 : Fin 4) ∈ T
      · have hne02 : T ≠ {0, 2} := fun h => by rw [h] at h1; exact absurd h1 (by decide)
        simp only [h1, h2, h3, ite_true, ite_false, mu4, hne0, hne1, hne2, hne3, hne01, hne02,
          hne03, hnot23]
        split_ifs <;> linarith
      · have h0 : (0 : Fin 4) ∈ T := by
          by_contra h0
          apply hne2
          ext x; fin_cases x <;> simp [h0, h1, h2, h3]
        have hEq02 : T = {0, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
        subst hEq02
        simp [mu4, show ({0, 2} : Finset (Fin 4)) ≠ {0} by decide,
          show ({0, 2} : Finset (Fin 4)) ≠ {2} by decide,
          show ({0, 2} : Finset (Fin 4)) ≠ {0, 1} by decide]
    · -- `3 ∈ T`, `2 ∉ T`: symmetric.
      have hnot23 : ¬({2, 3} : Finset (Fin 4)) ⊆ T := fun h => h2 (h (by decide))
      have hne01 : T ≠ {0, 1} := fun h => by rw [h] at h3; exact absurd h3 (by decide)
      have hne02 : T ≠ {0, 2} := fun h => by rw [h] at h3; exact absurd h3 (by decide)
      by_cases h1 : (1 : Fin 4) ∈ T
      · have hne03 : T ≠ {0, 3} := fun h => by rw [h] at h1; exact absurd h1 (by decide)
        simp only [h1, h2, h3, ite_true, ite_false, mu4, hne0, hne1, hne2, hne3, hne01, hne02,
          hne03, hnot23]
        split_ifs <;> linarith
      · have h0 : (0 : Fin 4) ∈ T := by
          by_contra h0
          apply hne3
          ext x; fin_cases x <;> simp [h0, h1, h2, h3]
        have hEq03 : T = {0, 3} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
        subst hEq03
        simp [mu4, show ({0, 3} : Finset (Fin 4)) ≠ {0} by decide,
          show ({0, 3} : Finset (Fin 4)) ≠ {3} by decide,
          show ({0, 3} : Finset (Fin 4)) ≠ {0, 1} by decide,
          show ({0, 3} : Finset (Fin 4)) ≠ {0, 2} by decide]
    · -- `2 ∉ T`, `3 ∉ T`: since `T` is nonempty and not a singleton, `T = {0, 1}`.
      have h0 : (0 : Fin 4) ∈ T := by
        by_contra h0
        have h1 : (1 : Fin 4) ∈ T := by
          obtain ⟨x, hx⟩ := hT; fin_cases x <;> tauto
        apply hne1; ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      have h1 : (1 : Fin 4) ∈ T := by
        by_contra h1
        apply hne0; ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      have hEq01 : T = {0, 1} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      subst hEq01
      simp [mu4, show ({0, 1} : Finset (Fin 4)) ≠ {0} by decide,
        show ({0, 1} : Finset (Fin 4)) ≠ {1} by decide,
        show ¬({2, 3} : Finset (Fin 4)) ⊆ {0, 1} by decide]

lemma pRec_univ_sub_union_1_23 (P : ReceptionLaw 4) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty ∧ (1 : Fin 4) ∉ S ∧ ¬({2, 3} ⊆ S)),
      P.pmf S = pRec P Finset.univ - (D4 P - pRec P {1, 2, 3}) := by
  unfold D4 pRec
  rw [Finset.sum_filter]
  have h1 :
      ∑ E : Finset (Fin 4),
          (if (E ∩ Finset.univ).Nonempty then P.pmf E else 0) -
        ((∑ E : Finset (Fin 4), if (E ∩ {1, 2}).Nonempty then P.pmf E else 0) +
         (∑ E : Finset (Fin 4), if (E ∩ {1, 3}).Nonempty then P.pmf E else 0) -
         (∑ E : Finset (Fin 4), if (E ∩ {1, 2, 3}).Nonempty then P.pmf E else 0)) =
      ∑ E : Finset (Fin 4),
        ((if (E ∩ Finset.univ).Nonempty then P.pmf E else 0) -
         ((if (E ∩ {1, 2}).Nonempty then P.pmf E else 0) +
          (if (E ∩ {1, 3}).Nonempty then P.pmf E else 0) -
          (if (E ∩ {1, 2, 3}).Nonempty then P.pmf E else 0))) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [h1]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp_rw [Finset.inter_univ, mem_inter_pair_iff, mem_inter_triple_iff]
  have hEne : E.Nonempty ↔ (0 : Fin 4) ∈ E ∨ (1 : Fin 4) ∈ E ∨ (2 : Fin 4) ∈ E ∨ (3 : Fin 4) ∈ E := by
    constructor
    · rintro ⟨x, hx⟩; fin_cases x <;> tauto
    · rintro (h | h | h | h) <;> exact ⟨_, h⟩
  have h23 : ({2, 3} : Finset (Fin 4)) ⊆ E ↔ (2 : Fin 4) ∈ E ∧ (3 : Fin 4) ∈ E := by
    simp [Finset.insert_subset_iff]
  by_cases h0 : (0 : Fin 4) ∈ E <;> by_cases h1 : (1 : Fin 4) ∈ E <;>
    by_cases h2 : (2 : Fin 4) ∈ E <;> by_cases h3 : (3 : Fin 4) ∈ E <;>
    simp [hEne, h23, h0, h1, h2, h3] <;> ring

/-- `(Dinit)` holds with equality for `K = 4`. -/
lemma mu4_Dinit_eq (P : ReceptionLaw 4) (hp2 : 0 < pRec P {2}) (hp3 : 0 < pRec P {3}) (k : Fin 4) :
    pRec P Finset.univ * gamma4 P k =
      mu4 P {k} k + ∑ S ∈ Finset.univ.filter (fun S => S.Nonempty ∧ k ∉ S), P.pmf S * nu4 P k S := by
  have hU : pRec P Finset.univ ≠ 0 := ne_of_gt (pRec_univ_pos_of_p2 P hp2)
  have hD : D4 P ≠ 0 := ne_of_gt (D4_pos P hp2 hp3)
  have hp2ne : pRec P {2} ≠ 0 := ne_of_gt hp2
  have hp3ne : pRec P {3} ≠ 0 := ne_of_gt hp3
  have hmu : mu4 P {k} k = 1 := by simp [mu4]
  rw [hmu]
  fin_cases k
  · change pRec P Finset.univ * gamma4 P 0 =
      1 + ∑ S ∈ Finset.univ.filter (fun S => S.Nonempty ∧ (0 : Fin 4) ∉ S), P.pmf S * nu4 P 0 S
    simp only [gamma4]
    have hmul : pRec P Finset.univ * (1 / pRec P Finset.univ *
        (1 + P.pmf {1} * (pRec P {1, 2, 3} / (D4 P * pRec P {0, 2, 3})) +
             P.pmf {2} * ((1 - theta4 P) / pRec P {0, 1, 3}) +
             P.pmf {3} * (theta4 P / pRec P {0, 1, 2}))) =
        1 + P.pmf {1} * (pRec P {1, 2, 3} / (D4 P * pRec P {0, 2, 3})) +
            P.pmf {2} * ((1 - theta4 P) / pRec P {0, 1, 3}) +
            P.pmf {3} * (theta4 P / pRec P {0, 1, 2}) := by
      field_simp [hU]
    rw [hmul]
    have hsum :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty ∧ (0 : Fin 4) ∉ S),
          P.pmf S * nu4 P 0 S =
        P.pmf {1} * (pRec P {1, 2, 3} / (D4 P * pRec P {0, 2, 3})) +
        P.pmf {2} * ((1 - theta4 P) / pRec P {0, 1, 3}) +
        P.pmf {3} * (theta4 P / pRec P {0, 1, 2}) := by
      have hsub : ({({1} : Finset (Fin 4)), {2}, {3}} : Finset (Finset (Fin 4))) ⊆
          Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty ∧ (0 : Fin 4) ∉ S) := by
        decide
      rw [← Finset.sum_subset hsub]
      · simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, nu4]
        norm_num; ring
      · intro S _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [nu4, hnot.1, hnot.2.1, hnot.2.2]
    rw [hsum]; ring
  · change pRec P Finset.univ * gamma4 P 1 =
      1 + ∑ S ∈ Finset.univ.filter (fun S => S.Nonempty ∧ (1 : Fin 4) ∉ S), P.pmf S * nu4 P 1 S
    simp only [gamma4]
    have hsum :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty ∧ (1 : Fin 4) ∉ S),
          P.pmf S * nu4 P 1 S =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) =>
            S.Nonempty ∧ (1 : Fin 4) ∉ S ∧ ¬({2, 3} ⊆ S)), P.pmf S) * (1 / D4 P) := by
      rw [Finset.sum_mul, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [nu4]
      by_cases h1 : S.Nonempty ∧ (1 : Fin 4) ∉ S <;> by_cases h2 : ({2, 3} : Finset (Fin 4)) ⊆ S <;>
        simp [h1, h2]
    rw [hsum, pRec_univ_sub_union_1_23]
    field_simp [hU, hD]; ring
  · change pRec P Finset.univ * gamma4 P 2 =
      1 + ∑ S ∈ Finset.univ.filter (fun S => S.Nonempty ∧ (2 : Fin 4) ∉ S), P.pmf S * nu4 P 2 S
    simp only [gamma4, nu4]
    rw [← Finset.sum_mul]
    have hsum :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty ∧ (2 : Fin 4) ∉ S), P.pmf S =
        pRec P Finset.univ - pRec P {2} := by
      rw [pRec_univ_sub_pRec_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun E _ => ?_
      have hdisj : Disjoint E ({2} : Finset (Fin 4)) ↔ (2 : Fin 4) ∉ E := by simp
      simp [hdisj]
    rw [hsum]
    field_simp [hU, hp2ne]; ring
  · change pRec P Finset.univ * gamma4 P 3 =
      1 + ∑ S ∈ Finset.univ.filter (fun S => S.Nonempty ∧ (3 : Fin 4) ∉ S), P.pmf S * nu4 P 3 S
    simp only [gamma4, nu4]
    rw [← Finset.sum_mul]
    have hsum :
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.Nonempty ∧ (3 : Fin 4) ∉ S), P.pmf S =
        pRec P Finset.univ - pRec P {3} := by
      rw [pRec_univ_sub_pRec_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun E _ => ?_
      have hdisj : Disjoint E ({3} : Finset (Fin 4)) ↔ (3 : Fin 4) ∉ E := by simp
      simp [hdisj]
    rw [hsum]
    field_simp [hU, hp3ne]; ring

/-- `(Dw)` for `K = 4`. -/
lemma mu4_Dw (P : ReceptionLaw 4) (hp2 : 0 < pRec P {2}) (hp3 : 0 < pRec P {3})
    (k : Fin 4) (S' : Finset (Fin 4)) (hS' : S'.Nonempty) (hkS' : k ∉ S')
    (T' : Finset (Fin 4)) (hT' : T' ⊆ S') :
    pRec P {k} * nu4 P k S' +
      ∑ S ∈ Finset.univ.filter (fun S => k ∉ S ∧ ¬(S ⊆ S')),
        P.pmf S * (nu4 P k S' - nu4 P k (T' ∪ S)) ≤ mu4 P (insert k T') k := by
  have hD := D4_pos P hp2 hp3
  have hθ0 := theta4_nonneg P hp2 hp3
  have hθ1 := theta4_le_one P hp2 hp3
  have h123 := pRec_123_le_D4 P
  fin_cases k
  · -- k = 0
    change pRec P {0} * nu4 P 0 S' +
      ∑ S ∈ Finset.univ.filter (fun S => (0 : Fin 4) ∉ S ∧ ¬(S ⊆ S')),
        P.pmf S * (nu4 P 0 S' - nu4 P 0 (T' ∪ S)) ≤ mu4 P (insert 0 T') 0
    have hkS'0 : (0 : Fin 4) ∉ S' := hkS'
    have h023 : pRec P {0, 2, 3} ≠ 0 := ne_of_gt (pRec_023_pos P hp2)
    have h013 : pRec P {0, 1, 3} ≠ 0 := ne_of_gt (pRec_013_pos P hp3)
    have h012 : pRec P {0, 1, 2} ≠ 0 := ne_of_gt (pRec_012_pos P hp2)
    have hdrop :
        pRec P {0} * nu4 P 0 S' +
          ∑ S ∈ Finset.univ.filter (fun S => (0 : Fin 4) ∉ S ∧ ¬(S ⊆ S')),
            P.pmf S * (nu4 P 0 S' - nu4 P 0 (T' ∪ S)) ≤
        pRec P (Finset.univ \ S') * nu4 P 0 S' := by
      rw [pRec_compl_eq_split P 0 S' hkS'0, ← Finset.sum_filter, add_mul, Finset.sum_mul]
      have hle :
          ∑ S ∈ Finset.univ.filter (fun S => (0 : Fin 4) ∉ S ∧ ¬(S ⊆ S')),
            P.pmf S * (nu4 P 0 S' - nu4 P 0 (T' ∪ S)) ≤
          ∑ S ∈ Finset.univ.filter (fun S => (0 : Fin 4) ∉ S ∧ ¬(S ⊆ S')),
            P.pmf S * nu4 P 0 S' := by
        refine Finset.sum_le_sum fun S _ => ?_
        have := P.nonneg S
        have := nu4_nonneg P hp2 hp3 0 (T' ∪ S)
        nlinarith
      linarith
    by_cases h1 : S' = {1}
    · subst h1
      have hcompl : (Finset.univ \ ({1} : Finset (Fin 4))) = {0, 2, 3} := by decide
      rw [hcompl] at hdrop
      have hval : pRec P {0, 2, 3} * nu4 P 0 {1} = pRec P {1, 2, 3} / D4 P := by
        simp only [nu4, ite_true]; field_simp [h023, ne_of_gt hD]
      rcases Finset.subset_singleton_iff.mp hT' with rfl | rfl
      · have hmu : mu4 P (insert 0 ∅) 0 = 1 := by simp [mu4]
        rw [hmu]
        have : pRec P {1, 2, 3} / D4 P ≤ 1 := (div_le_one hD).mpr h123
        linarith
      · have hmu : mu4 P (insert 0 {1}) 0 = pRec P {1, 2, 3} / D4 P := by
          have hne : insert (0 : Fin 4) ({1} : Finset (Fin 4)) ≠ {0} := by decide
          have heq : insert (0 : Fin 4) ({1} : Finset (Fin 4)) = {0, 1} := rfl
          simp [mu4, hne, heq]
        rw [hmu]; linarith
    · by_cases h2 : S' = {2}
      · subst h2
        have hcompl : (Finset.univ \ ({2} : Finset (Fin 4))) = {0, 1, 3} := by decide
        rw [hcompl] at hdrop
        have hval : pRec P {0, 1, 3} * nu4 P 0 {2} = 1 - theta4 P := by
          simp only [nu4]; norm_num; field_simp [h013]
        rcases Finset.subset_singleton_iff.mp hT' with rfl | rfl
        · have hmu : mu4 P (insert 0 ∅) 0 = 1 := by simp [mu4]
          rw [hmu]; linarith
        · have hmu : mu4 P (insert 0 {2}) 0 = 1 - theta4 P := by
            have hne : insert (0 : Fin 4) ({2} : Finset (Fin 4)) ≠ {0} := by decide
            have hne01 : insert (0 : Fin 4) ({2} : Finset (Fin 4)) ≠ {0, 1} := by decide
            have heq : insert (0 : Fin 4) ({2} : Finset (Fin 4)) = {0, 2} := rfl
            simp [mu4, hne, hne01, heq]
          rw [hmu]; linarith
      · by_cases h3 : S' = {3}
        · subst h3
          have hcompl : (Finset.univ \ ({3} : Finset (Fin 4))) = {0, 1, 2} := by decide
          rw [hcompl] at hdrop
          have hval : pRec P {0, 1, 2} * nu4 P 0 {3} = theta4 P := by
            simp only [nu4]; norm_num; field_simp [h012]
          rcases Finset.subset_singleton_iff.mp hT' with rfl | rfl
          · have hmu : mu4 P (insert 0 ∅) 0 = 1 := by simp [mu4]
            rw [hmu]; linarith
          · have hmu : mu4 P (insert 0 {3}) 0 = theta4 P := by
              have hne : insert (0 : Fin 4) ({3} : Finset (Fin 4)) ≠ {0} := by decide
              have hne01 : insert (0 : Fin 4) ({3} : Finset (Fin 4)) ≠ {0, 1} := by decide
              have hne02 : insert (0 : Fin 4) ({3} : Finset (Fin 4)) ≠ {0, 2} := by decide
              have heq : insert (0 : Fin 4) ({3} : Finset (Fin 4)) = {0, 3} := rfl
              simp [mu4, hne, hne01, hne02, heq]
            rw [hmu]; linarith
        · have hnu0 : nu4 P 0 S' = 0 := by simp [nu4, h1, h2, h3]
          simp only [hnu0, mul_zero] at hdrop ⊢
          exact hdrop.trans (mu4_nonneg P hp2 hp3 (insert 0 T') 0)
  · -- k = 1
    change pRec P {1} * nu4 P 1 S' +
      ∑ S ∈ Finset.univ.filter (fun S => (1 : Fin 4) ∉ S ∧ ¬(S ⊆ S')),
        P.pmf S * (nu4 P 1 S' - nu4 P 1 (T' ∪ S)) ≤ mu4 P (insert 1 T') 1
    have hkS'1 : (1 : Fin 4) ∉ S' := hkS'
    by_cases h23 : ({2, 3} : Finset (Fin 4)) ⊆ S'
    · have hnu : nu4 P 1 S' = 0 := by simp [nu4, h23]
      rw [hnu, mul_zero, zero_add]
      have hle : ∑ S ∈ Finset.univ.filter (fun S => (1 : Fin 4) ∉ S ∧ ¬(S ⊆ S')),
          P.pmf S * (0 - nu4 P 1 (T' ∪ S)) ≤ 0 :=
        Finset.sum_nonpos fun S _ => by
          have := P.nonneg S
          have := nu4_nonneg P hp2 hp3 1 (T' ∪ S)
          nlinarith
      exact hle.trans (mu4_nonneg P hp2 hp3 _ _)
    · have hnu : nu4 P 1 S' = 1 / D4 P := by simp [nu4, h23]
      have hlhs :
          pRec P {1} * nu4 P 1 S' +
            ∑ S ∈ Finset.univ.filter (fun S => (1 : Fin 4) ∉ S ∧ ¬(S ⊆ S')),
              P.pmf S * (nu4 P 1 S' - nu4 P 1 (T' ∪ S)) =
          (∑ E : Finset (Fin 4),
            if (1 : Fin 4) ∈ E ∨ ({2, 3} : Finset (Fin 4)) ⊆ T' ∪ E then P.pmf E else 0) / D4 P := by
        rw [hnu, Finset.sum_filter]
        conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
        unfold pRec
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun E _ => ?_
        have h1E : (E ∩ ({1} : Finset (Fin 4))).Nonempty ↔ (1 : Fin 4) ∈ E := by
          constructor
          · rintro ⟨x, hx⟩
            have ⟨hxE, hx1⟩ := Finset.mem_inter.mp hx
            rw [Finset.mem_singleton] at hx1; exact hx1 ▸ hxE
          · intro h; exact ⟨1, Finset.mem_inter.mpr ⟨h, Finset.mem_singleton_self 1⟩⟩
        by_cases h1 : (1 : Fin 4) ∈ E
        · simp only [h1E, h1, not_true_eq_false, false_and, ite_true, ite_false, true_or,
            mul_zero, add_zero]
          ring
        · by_cases hsub : ({2, 3} : Finset (Fin 4)) ⊆ T' ∪ E
          · have hnsub : ¬(E ⊆ S') := fun hES' => h23 (hsub.trans (Finset.union_subset hT' hES'))
            simp only [h1E, h1, not_false_eq_true, hnsub, and_self, ite_true, ite_false,
              false_or, hsub, nu4, zero_mul, zero_add, sub_zero]
            ring
          · simp only [h1E, h1, not_false_eq_true, hsub, false_or, ite_false, nu4,
              sub_self, mul_zero, zero_mul, add_zero, ite_self]
      rw [hlhs]
      have hnot23T' : ¬({2, 3} : Finset (Fin 4)) ⊆ T' := fun h => h23 (h.trans hT')
      have hkT' : (1 : Fin 4) ∉ T' := fun h => hkS'1 (hT' h)
      by_cases h2T' : (2 : Fin 4) ∈ T'
      · have h3T' : (3 : Fin 4) ∉ T' := fun h3 =>
          hnot23T' (Finset.insert_subset_iff.mpr ⟨h2T', Finset.singleton_subset_iff.mpr h3⟩)
        have hsum_eq :
            ∑ E : Finset (Fin 4),
              (if (1 : Fin 4) ∈ E ∨ ({2, 3} : Finset (Fin 4)) ⊆ T' ∪ E then P.pmf E else 0) =
            pRec P {1, 3} := by
          unfold pRec
          refine Finset.sum_congr rfl fun E _ => ?_
          simp_rw [mem_inter_pair_iff]
          have hiff : ((1 : Fin 4) ∈ E ∨ ({2, 3} : Finset (Fin 4)) ⊆ T' ∪ E) ↔
              (1 : Fin 4) ∈ E ∨ (3 : Fin 4) ∈ E := by
            simp [Finset.insert_subset_iff, h2T', h3T']
          exact if_congr hiff rfl rfl
        rw [hsum_eq, ← one_sub_theta4 P hp2 hp3]
        have hmu : mu4 P (insert 1 T') 1 = 1 - theta4 P := by
          have hne : insert (1 : Fin 4) T' ≠ {1} := by
            intro h; have : (2 : Fin 4) ∈ ({1} : Finset (Fin 4)) := by rw [← h]; simp [h2T']
            exact absurd this (by decide)
          have hnot23ins : ¬({2, 3} : Finset (Fin 4)) ⊆ insert 1 T' := by
            intro h; apply h3T'
            have h3in : (3 : Fin 4) ∈ insert (1 : Fin 4) T' := h (by decide)
            simpa using h3in
          simp [mu4, hne, hnot23ins, h2T']
        rw [hmu]
      · by_cases h3T' : (3 : Fin 4) ∈ T'
        · have hsum_eq :
              ∑ E : Finset (Fin 4),
                (if (1 : Fin 4) ∈ E ∨ ({2, 3} : Finset (Fin 4)) ⊆ T' ∪ E then P.pmf E else 0) =
              pRec P {1, 2} := by
            unfold pRec
            refine Finset.sum_congr rfl fun E _ => ?_
            simp_rw [mem_inter_pair_iff]
            have hiff : ((1 : Fin 4) ∈ E ∨ ({2, 3} : Finset (Fin 4)) ⊆ T' ∪ E) ↔
                (1 : Fin 4) ∈ E ∨ (2 : Fin 4) ∈ E := by
              simp [Finset.insert_subset_iff, h2T', h3T']
            exact if_congr hiff rfl rfl
          rw [hsum_eq]
          have hmu : mu4 P (insert 1 T') 1 = theta4 P := by
            have hne : insert (1 : Fin 4) T' ≠ {1} := by
              intro h; have : (3 : Fin 4) ∈ ({1} : Finset (Fin 4)) := by rw [← h]; simp [h3T']
              exact absurd this (by decide)
            have hnot23ins : ¬({2, 3} : Finset (Fin 4)) ⊆ insert 1 T' := by
              intro h; apply h2T'
              have h2in : (2 : Fin 4) ∈ insert (1 : Fin 4) T' := h (by decide)
              simpa using h2in
            have h2ins : (2 : Fin 4) ∉ insert 1 T' := by simp [h2T']
            simp [mu4, hne, hnot23ins, h2ins, h3T']
          rw [hmu, theta4]
        · have hsum_eq :
              ∑ E : Finset (Fin 4),
                (if (1 : Fin 4) ∈ E ∨ ({2, 3} : Finset (Fin 4)) ⊆ T' ∪ E then P.pmf E else 0) =
              D4 P - pRec P {1, 2, 3} := by
            unfold D4 pRec
            rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun E _ => ?_
            simp_rw [mem_inter_pair_iff, mem_inter_triple_iff]
            have hiff1 : ({2, 3} : Finset (Fin 4)) ⊆ T' ∪ E ↔ (2 : Fin 4) ∈ E ∧ (3 : Fin 4) ∈ E := by
              simp [Finset.insert_subset_iff, h2T', h3T']
            by_cases h1 : (1 : Fin 4) ∈ E <;> by_cases h2 : (2 : Fin 4) ∈ E <;>
              by_cases h3 : (3 : Fin 4) ∈ E <;>
              simp [hiff1, h1, h2, h3] <;> ring
          rw [hsum_eq]
          have hdiv : (D4 P - pRec P {1, 2, 3}) / D4 P = 1 - pRec P {1, 2, 3} / D4 P := by
            field_simp [ne_of_gt hD]
          rw [hdiv]
          have hT'sub0 : T' ⊆ {0} := by
            intro x hx; fin_cases x
            · simp
            · exact absurd hx hkT'
            · exact absurd hx h2T'
            · exact absurd hx h3T'
          rcases Finset.subset_singleton_iff.mp hT'sub0 with rfl | rfl
          · have hmu : mu4 P (insert 1 ∅) 1 = 1 := by simp [mu4]
            rw [hmu]
            have : 0 ≤ pRec P {1, 2, 3} / D4 P := div_nonneg (pRec_nonneg P _) (le_of_lt hD)
            linarith
          · have hmu : mu4 P (insert 1 {0}) 1 = 1 - pRec P {1, 2, 3} / D4 P := by
              have hpair : insert (1 : Fin 4) ({0} : Finset (Fin 4)) = {0, 1} := by decide
              rw [hpair]; simp [mu4]; intro h; exact absurd h (by decide)
            rw [hmu]
  · -- k = 2
    change pRec P {2} * nu4 P 2 S' +
      ∑ S ∈ Finset.univ.filter (fun S => (2 : Fin 4) ∉ S ∧ ¬(S ⊆ S')),
        P.pmf S * (nu4 P 2 S' - nu4 P 2 (T' ∪ S)) ≤ mu4 P (insert 2 T') 2
    simp only [nu4, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
    have hmul : pRec P {2} * (theta4 P / pRec P {2}) = theta4 P := by
      field_simp [ne_of_gt hp2]
    rw [hmul]
    unfold mu4; split_ifs <;> linarith
  · -- k = 3
    change pRec P {3} * nu4 P 3 S' +
      ∑ S ∈ Finset.univ.filter (fun S => (3 : Fin 4) ∉ S ∧ ¬(S ⊆ S')),
        P.pmf S * (nu4 P 3 S' - nu4 P 3 (T' ∪ S)) ≤ mu4 P (insert 3 T') 3
    simp only [nu4, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
    have hmul : pRec P {3} * ((1 - theta4 P) / pRec P {3}) = 1 - theta4 P := by
      field_simp [ne_of_gt hp3]
    rw [hmul]
    unfold mu4; split_ifs <;> linarith

/-! ### Appendix A: Monotonicity of `ν^{(4)}` and `γ_k ≥ ν^{(4)}_{k, S}` -/

lemma nu4_anti (P : ReceptionLaw 4) (hp2 : 0 < pRec P {2}) (hp3 : 0 < pRec P {3})
    (k : Fin 4) {S₁ S₂ : Finset (Fin 4)} (hS₁ : S₁.Nonempty) (hsub : S₁ ⊆ S₂) :
    nu4 P k S₂ ≤ nu4 P k S₁ := by
  have hD := D4_pos P hp2 hp3
  fin_cases k
  · change nu4 P 0 S₂ ≤ nu4 P 0 S₁
    by_cases hEq : S₁ = S₂
    · subst hEq; exact le_rfl
    · have hcard : 2 ≤ S₂.card := by
        have hlt : S₁.card < S₂.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hEq⟩)
        have h1 : 1 ≤ S₁.card := Finset.one_le_card.mpr hS₁
        omega
      have hne1 : S₂ ≠ {1} := fun h => by subst h; simp at hcard
      have hne2 : S₂ ≠ {2} := fun h => by subst h; simp at hcard
      have hne3 : S₂ ≠ {3} := fun h => by subst h; simp at hcard
      have h0 : nu4 P 0 S₂ = 0 := by simp [nu4, hne1, hne2, hne3]
      rw [h0]; exact nu4_nonneg P hp2 hp3 0 S₁
  · simp only [nu4]
    by_cases h1 : ({2, 3} : Finset (Fin 4)) ⊆ S₂ <;> by_cases h2 : ({2, 3} : Finset (Fin 4)) ⊆ S₁
    · simp [h1, h2]
    · simp only [h1, h2, ite_true, ite_false]; exact div_nonneg zero_le_one (le_of_lt hD)
    · exfalso; exact h1 (h2.trans hsub)
    · simp [h1, h2]
  · simp [nu4]
  · simp [nu4]

lemma gamma4_ge_nu4 (P : ReceptionLaw 4) (hp2 : 0 < pRec P {2}) (hp3 : 0 < pRec P {3})
    (k : Fin 4) (S : Finset (Fin 4)) : nu4 P k S ≤ gamma4 P k := by
  have hD := D4_pos P hp2 hp3
  have hU := pRec_univ_pos_of_p2 P hp2
  have hθ0 := theta4_nonneg P hp2 hp3
  have hθ1 := theta4_le_one P hp2 hp3
  have h123 := pRec_123_le_D4 P
  have h023 := pRec_023_pos P hp2
  have h013 := pRec_013_pos P hp3
  have h012 := pRec_012_pos P hp2
  fin_cases k
  · change nu4 P 0 S ≤ gamma4 P 0
    have hbound : ∀ i : Fin 4, P.pmf {i} * nu4 P 0 {i} ≤ pRec P Finset.univ * gamma4 P 0 - 1 := by
      intro i
      have h1 := mu4_Dinit_eq P hp2 hp3 0
      simp only [mu4, ite_true] at h1
      have hle : P.pmf {i} * nu4 P 0 {i} ≤
          ∑ S' ∈ Finset.univ.filter (fun S' => S'.Nonempty ∧ (0 : Fin 4) ∉ S'),
            P.pmf S' * nu4 P 0 S' := by
        by_cases hi0 : i = 0
        · subst hi0
          have h0 : nu4 P 0 {0} = 0 := by simp [nu4]
          rw [h0, mul_zero]
          exact Finset.sum_nonneg fun S' _ => mul_nonneg (P.nonneg S') (nu4_nonneg P hp2 hp3 0 S')
        · refine Finset.single_le_sum (fun S' _ => mul_nonneg (P.nonneg S') (nu4_nonneg P hp2 hp3 0 S')) ?_
          simp [hi0, Ne.symm hi0]
      linarith
    by_cases h1 : S = {1}
    · subst h1
      have hcompl : (Finset.univ \ ({1} : Finset (Fin 4))) = {0, 2, 3} := by decide
      have hsplit := pRec_univ_sub_singleton_4 P 1; rw [hcompl] at hsplit
      have hprod : pRec P {0, 2, 3} * nu4 P 0 {1} ≤ 1 := by
        have hval : pRec P {0, 2, 3} * nu4 P 0 {1} = pRec P {1, 2, 3} / D4 P := by
          simp only [nu4, ite_true]; field_simp [ne_of_gt h023, ne_of_gt hD]
        rw [hval]; exact (div_le_one hD).mpr h123
      have hb := hbound 1
      have hmul : pRec P Finset.univ * nu4 P 0 {1} ≤ pRec P Finset.univ * gamma4 P 0 := by
        have hUeq : pRec P Finset.univ * nu4 P 0 {1} =
            pRec P {0, 2, 3} * nu4 P 0 {1} + P.pmf {1} * nu4 P 0 {1} := by
          have : pRec P Finset.univ = pRec P {0, 2, 3} + P.pmf {1} := by linarith
          rw [this, add_mul]
        linarith
      exact le_of_mul_le_mul_left hmul hU
    · by_cases h2 : S = {2}
      · subst h2
        have hcompl : (Finset.univ \ ({2} : Finset (Fin 4))) = {0, 1, 3} := by decide
        have hsplit := pRec_univ_sub_singleton_4 P 2; rw [hcompl] at hsplit
        have hprod : pRec P {0, 1, 3} * nu4 P 0 {2} ≤ 1 := by
          have hval : pRec P {0, 1, 3} * nu4 P 0 {2} = 1 - theta4 P := by
            simp only [nu4]; norm_num; field_simp [ne_of_gt h013]
          rw [hval]; linarith
        have hb := hbound 2
        have hmul : pRec P Finset.univ * nu4 P 0 {2} ≤ pRec P Finset.univ * gamma4 P 0 := by
          have hUeq : pRec P Finset.univ * nu4 P 0 {2} =
              pRec P {0, 1, 3} * nu4 P 0 {2} + P.pmf {2} * nu4 P 0 {2} := by
            have : pRec P Finset.univ = pRec P {0, 1, 3} + P.pmf {2} := by linarith
            rw [this, add_mul]
          linarith
        exact le_of_mul_le_mul_left hmul hU
      · by_cases h3 : S = {3}
        · subst h3
          have hcompl : (Finset.univ \ ({3} : Finset (Fin 4))) = {0, 1, 2} := by decide
          have hsplit := pRec_univ_sub_singleton_4 P 3; rw [hcompl] at hsplit
          have hprod : pRec P {0, 1, 2} * nu4 P 0 {3} ≤ 1 := by
            have hval : pRec P {0, 1, 2} * nu4 P 0 {3} = theta4 P := by
              simp only [nu4]; norm_num; field_simp [ne_of_gt h012]
            rw [hval]; linarith
          have hb := hbound 3
          have hmul : pRec P Finset.univ * nu4 P 0 {3} ≤ pRec P Finset.univ * gamma4 P 0 := by
            have hUeq : pRec P Finset.univ * nu4 P 0 {3} =
                pRec P {0, 1, 2} * nu4 P 0 {3} + P.pmf {3} * nu4 P 0 {3} := by
              have : pRec P Finset.univ = pRec P {0, 1, 2} + P.pmf {3} := by linarith
              rw [this, add_mul]
            linarith
          exact le_of_mul_le_mul_left hmul hU
        · have h0 : nu4 P 0 S = 0 := by simp [nu4, h1, h2, h3]
          rw [h0]; exact gamma4_nonneg P hp2 hp3 0
  · simp only [gamma4, nu4]
    have hnonneg : 0 ≤ pRec P {1, 2, 3} / pRec P Finset.univ :=
      div_nonneg (pRec_nonneg P _) (le_of_lt hU)
    have h1D : 0 ≤ 1 / D4 P := div_nonneg zero_le_one (le_of_lt hD)
    split_ifs <;> nlinarith
  · simp only [gamma4, nu4]
    have : 0 ≤ (1 - theta4 P) / pRec P Finset.univ := div_nonneg (by linarith) (le_of_lt hU)
    linarith
  · simp only [gamma4, nu4]
    have : 0 ≤ theta4 P / pRec P Finset.univ := div_nonneg hθ0 (le_of_lt hU)
    linarith

end FourReceiverDual

/-! ### Lifting to `K ≥ 4` and Theorem 1 -/

section LiftingAndTheorem1

/-- Canonical embedding `Fin 4 ↪ Fin K` for `4 ≤ K`. -/
def embed4 {K : ℕ} (hK : 4 ≤ K) : Fin 4 → Fin K :=
  fun i => ⟨i.1, Nat.lt_of_lt_of_le i.2 hK⟩

lemma embed4_injective {K : ℕ} (hK : 4 ≤ K) : Function.Injective (embed4 hK) := by
  intro i j h
  exact Fin.ext (by simpa [embed4] using congrArg Fin.val h)

/-- Projection `S ↦ S ∩ C` as a subset of `Fin 4`. -/
def proj4 {K : ℕ} (hK : 4 ≤ K) (S : Finset (Fin K)) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => embed4 hK i ∈ S)

/-- Marginal reception law `P_C` on the first four receivers `C = {0, 1, 2, 3}`. -/
noncomputable def marginal4 {K : ℕ} (hK : 4 ≤ K) (P : ReceptionLaw K) : ReceptionLaw 4 :=
  P.map (proj4 hK)

lemma pRec_marginal4 {K : ℕ} (hK : 4 ≤ K) (P : ReceptionLaw K) (S : Finset (Fin 4)) :
    pRec (marginal4 hK P) S = pRec P (S.image (embed4 hK)) := by
  unfold pRec marginal4 ProbDist.map
  dsimp only
  trans (∑ x : Finset (Fin 4), ∑ E : Finset (Fin K),
    if (x ∩ S).Nonempty ∧ proj4 hK E = x then P.pmf E else 0)
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : (x ∩ S).Nonempty
    · simp only [hx, ite_true, true_and]
      refine Finset.sum_congr rfl fun E _ => by split_ifs <;> rfl
    · simp [hx]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ => ?_
  have hiff : (proj4 hK E ∩ S).Nonempty ↔ (E ∩ S.image (embed4 hK)).Nonempty := by
    constructor
    · rintro ⟨i, hi⟩
      have ⟨hi1, hi2⟩ := Finset.mem_inter.mp hi
      exact ⟨embed4 hK i, Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hi1).2, Finset.mem_image_of_mem _ hi2⟩⟩
    · rintro ⟨y, hy⟩
      have ⟨hyE, hyIm⟩ := Finset.mem_inter.mp hy
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hyIm
      exact ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyE⟩, hiS⟩⟩
  rw [Finset.sum_eq_single (proj4 hK E)]
  · simp [hiff]
  · intro x _ hne; simp [hne.symm]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Lifted dual rate weights `γ_k` for `K ≥ 4`. -/
noncomputable def gammaLift {K : ℕ} (hK : 4 ≤ K) (P : ReceptionLaw K) (k : Fin K) : ℝ :=
  if hk : k.1 < 4 then gamma4 (marginal4 hK P) ⟨k.1, hk⟩ else 1 / pRec P Finset.univ

/-- Lifted dual multipliers `ν_{k, S}` for `K ≥ 4`. -/
noncomputable def nuLift {K : ℕ} (hK : 4 ≤ K) (P : ReceptionLaw K)
    (k : Fin K) (S : Finset (Fin K)) : ℝ :=
  if hk : k.1 < 4 then
    let SC := proj4 hK S
    if SC.Nonempty then nu4 (marginal4 hK P) ⟨k.1, hk⟩ SC
    else gamma4 (marginal4 hK P) ⟨k.1, hk⟩
  else 0

/-- Lifted dual multipliers `μ_{T, k}` for `K ≥ 4`. -/
noncomputable def muLift {K : ℕ} (hK : 4 ≤ K) (P : ReceptionLaw K)
    (T : Finset (Fin K)) (k : Fin K) : ℝ :=
  if hk : k.1 < 4 then
    let TC := proj4 hK T
    if TC = {⟨k.1, hk⟩} then 1 else mu4 (marginal4 hK P) TC ⟨k.1, hk⟩
  else if T = {k} then 1 else 0

/-- **Theorem 1 (`thm:dual`, Part 1)**: For every `K ≥ 4` and every reception law `P` with
`p({2}) > 0` and `p({3}) > 0` (receivers 3 and 4 in 1-based indexing), every `R ∈ Λ^rel`
satisfies `∑ k, γ_k R_k ≤ 1`. -/
theorem theorem_dual_valid {K : ℕ} (hK : 4 ≤ K) (P : ReceptionLaw K)
    (hp2 : 0 < pRec P {embed4 hK 2}) (hp3 : 0 < pRec P {embed4 hK 3})
    {R : Fin K → ℝ} (hR : R ∈ peRelaxed P) :
    ∑ k : Fin K, gammaLift hK P k * R k ≤ 1 := by
  have hp2C : 0 < pRec (marginal4 hK P) {2} := by
    rw [pRec_marginal4]; simpa using hp2
  have hp3C : 0 < pRec (marginal4 hK P) {3} := by
    rw [pRec_marginal4]; simpa using hp3
  have hUpos : 0 < pRec P Finset.univ :=
    lt_of_lt_of_le hp2 (pRec_mono P (Finset.subset_univ _))
  refine dual_conditions_valid P (muLift hK P) (gammaLift hK P) (nuLift hK P)
    ?_ ?_ ?_ ?_ ?_ ?_ hR
  · -- μ ≥ 0
    intro T k
    unfold muLift
    by_cases hk : k.1 < 4
    · simp only [hk, dite_true]
      split_ifs
      · exact zero_le_one
      · exact mu4_nonneg (marginal4 hK P) hp2C hp3C _ _
    · simp only [hk, dite_false]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
  · -- γ ≥ 0
    intro k
    unfold gammaLift
    by_cases hk : k.1 < 4
    · simp only [hk, dite_true]; exact gamma4_nonneg (marginal4 hK P) hp2C hp3C _
    · simp only [hk, dite_false]; exact div_nonneg zero_le_one (le_of_lt hUpos)
  · -- ν ≥ 0
    intro k S
    unfold nuLift
    by_cases hk : k.1 < 4
    · simp only [hk, dite_true]
      split_ifs
      · exact nu4_nonneg (marginal4 hK P) hp2C hp3C _ _
      · exact gamma4_nonneg (marginal4 hK P) hp2C hp3C _
    · simp only [hk, dite_false]; exact le_rfl
  · -- (Dx)
    intro T hT
    by_cases hTC : (proj4 hK T).Nonempty
    · have hsum : ∑ k ∈ T, muLift hK P T k =
          ∑ i ∈ proj4 hK T, mu4 (marginal4 hK P) (proj4 hK T) i := by
        have hsub : (proj4 hK T).image (embed4 hK) ⊆ T := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp hi).2
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun a _ b _ h => embed4_injective hK h)]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi : (embed4 hK i).1 < 4 := i.2
          simp only [muLift, hi, dite_true]
          have hfin : (⟨(embed4 hK i).1, hi⟩ : Fin 4) = i := Fin.ext rfl
          rw [hfin]
          split_ifs with hEq
          · simp [mu4, hEq]
          · rfl
        · intro k hkT hnot
          have hge4 : ¬ k.1 < 4 := by
            intro hlt
            apply hnot
            refine Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, ?_, Fin.ext rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkT⟩
          have hne : T ≠ {k} := by
            intro hEq
            obtain ⟨i, hi⟩ := hTC
            have him : embed4 hK i ∈ T := (Finset.mem_filter.mp hi).2
            rw [hEq, Finset.mem_singleton] at him
            exact hge4 (him ▸ i.2)
          simp [muLift, hge4, hne]
      rw [hsum]
      exact mu4_Dx (marginal4 hK P) (proj4 hK T) hTC
    · by_cases hsing : ∃ k, T = {k}
      · rcases hsing with ⟨k, rfl⟩
        have hge4 : ¬ k.1 < 4 := fun hlt =>
          hTC ⟨⟨k.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _⟩⟩
        simp [muLift, hge4]
      · have hzero : ∀ k ∈ T, muLift hK P T k = 0 := by
          intro k hkT
          have hge4 : ¬ k.1 < 4 := fun hlt =>
            hTC ⟨⟨k.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkT⟩⟩
          have hne : T ≠ {k} := fun hEq => hsing ⟨k, hEq⟩
          simp [muLift, hge4, hne]
        rw [Finset.sum_eq_zero hzero]
        exact zero_le_one
  · -- (Dinit)
    intro k
    by_cases hk : k.1 < 4
    · let k4 : Fin 4 := ⟨k.1, hk⟩
      have hkeq : embed4 hK k4 = k := Fin.ext rfl
      have hmu : muLift hK P {k} k = 1 := by
        have hproj : proj4 hK {k} = {k4} := by
          ext i
          simp only [proj4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => embed4_injective hK (h.trans hkeq.symm), fun h => h ▸ hkeq⟩
        simp [muLift, hk, hproj, k4]
      simp only [gammaLift, hk, dite_true, hmu]
      have hsplit :
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => S.Nonempty ∧ k ∉ S),
            P.pmf S * nuLift hK P k S =
          (pRec P Finset.univ - pRec (marginal4 hK P) Finset.univ) *
            gamma4 (marginal4 hK P) k4 +
          ∑ SC ∈ Finset.univ.filter (fun SC : Finset (Fin 4) => SC.Nonempty ∧ k4 ∉ SC),
            (marginal4 hK P).pmf SC * nu4 (marginal4 hK P) k4 SC := by
        have h1 :
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => S.Nonempty ∧ k ∉ S),
              P.pmf S * nuLift hK P k S =
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => S.Nonempty ∧ proj4 hK S = ∅),
              P.pmf S) * gamma4 (marginal4 hK P) k4 +
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) =>
                (proj4 hK S).Nonempty ∧ k ∉ S),
              P.pmf S * nu4 (marginal4 hK P) k4 (proj4 hK S) := by
          rw [Finset.sum_mul, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases hSC : (proj4 hK S).Nonempty
          · have hSne : S.Nonempty := by
              obtain ⟨i, hi⟩ := hSC; exact ⟨embed4 hK i, (Finset.mem_filter.mp hi).2⟩
            have hSCne : proj4 hK S ≠ ∅ := hSC.ne_empty
            by_cases hkS : k ∉ S
            · simp [hSne, hkS, hSC, hSCne, nuLift, hk, k4]
            · simp [hkS, hSCne]
          · have hSCe : proj4 hK S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSC
            have hkS : k ∉ S := fun hkS => by
              have : k4 ∈ proj4 hK S := by simp [proj4, hkeq, hkS]
              rw [hSCe] at this; exact absurd this (by simp)
            by_cases hSne : S.Nonempty
            · simp [hSne, hkS, hSCe, nuLift, hk, k4]
            · simp [hSne, hSC]
        rw [h1]
        congr 1
        · congr 1
          rw [pRec_marginal4, pRec_univ_sub_pRec_eq, Finset.sum_filter]
          refine Finset.sum_congr rfl fun E _ => ?_
          have hiff : proj4 hK E = ∅ ↔ Disjoint E (Finset.univ.image (embed4 hK)) := by
            rw [Finset.eq_empty_iff_forall_notMem, Finset.disjoint_right]
            constructor
            · intro h y hy
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
              intro hmem; exact h i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)
            · intro h i hi
              exact h (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (Finset.mem_filter.mp hi).2
          exact if_congr (and_congr_right fun _ => hiff) rfl rfl
        · unfold marginal4 ProbDist.map
          dsimp only
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm, Finset.sum_filter]
          refine Finset.sum_congr rfl fun E _ => ?_
          have hkiff : k ∉ E ↔ k4 ∉ proj4 hK E := by simp [proj4, hkeq]
          by_cases hcond : (proj4 hK E).Nonempty ∧ k ∉ E
          · simp only [hcond, ite_true]
            rw [Finset.sum_eq_single (proj4 hK E)]
            · simp
            · intro SC _ hne; simp [hne.symm]
            · intro hnot
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.1, hkiff.mp hcond.2⟩) hnot
          · simp only [hcond, ite_false]
            symm
            refine Finset.sum_eq_zero fun SC hSC => ?_
            have hne : proj4 hK E ≠ SC := by
              intro hEq
              apply hcond
              have h := (Finset.mem_filter.mp hSC).2
              exact ⟨hEq.symm ▸ h.1, hkiff.mpr (hEq.symm ▸ h.2)⟩
            simp [hne]
      rw [hsplit]
      have h4 := mu4_Dinit_eq (marginal4 hK P) hp2C hp3C k4
      simp only [mu4, ite_true] at h4
      linarith
    · have hU : pRec P Finset.univ ≠ 0 := ne_of_gt hUpos
      simp only [gammaLift, muLift, nuLift, hk, dite_false, ite_true, mul_zero,
        Finset.sum_const_zero, add_zero]
      field_simp [hU]
      exact le_rfl
  · -- (Dw)
    intro k S' hS' hkS' T' hT'
    by_cases hk : k.1 < 4
    · let k4 : Fin 4 := ⟨k.1, hk⟩
      have hkeq : embed4 hK k4 = k := Fin.ext rfl
      have hk4S' : k4 ∉ proj4 hK S' := by simp [proj4, hkeq, hkS']
      have hT'C_sub : proj4 hK T' ⊆ proj4 hK S' := fun i hi => by
        simp only [proj4, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hT' hi
      have hproj_ins : proj4 hK (insert k T') = insert k4 (proj4 hK T') := by
        ext i
        simp only [proj4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro (h | h)
          · exact Or.inl (embed4_injective hK (h.trans hkeq.symm))
          · exact Or.inr h
        · rintro (rfl | h)
          · exact Or.inl hkeq
          · exact Or.inr h
      by_cases hS'C : (proj4 hK S').Nonempty
      · have hnuS' : nuLift hK P k S' = nu4 (marginal4 hK P) k4 (proj4 hK S') := by
          simp [nuLift, hk, hS'C, k4]
        have hdrop :
            ∑ S ∈ Finset.univ.filter (fun S => k ∉ S ∧ ¬(S ⊆ S')),
              P.pmf S * (nuLift hK P k S' - nuLift hK P k (T' ∪ S)) ≤
            ∑ S ∈ Finset.univ.filter (fun S => k ∉ S ∧ ¬(proj4 hK S ⊆ proj4 hK S')),
              P.pmf S * (nu4 (marginal4 hK P) k4 (proj4 hK S') -
                nu4 (marginal4 hK P) k4 (proj4 hK T' ∪ proj4 hK S)) := by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_le_sum fun S _ => ?_
          have hproj_union : proj4 hK (T' ∪ S) = proj4 hK T' ∪ proj4 hK S := by
            ext i; simp [proj4]
          by_cases hkS : k ∉ S
          · by_cases hsubC : proj4 hK S ⊆ proj4 hK S'
            · simp only [hkS, hsubC, not_true_eq_false, and_false, ite_false]
              split_ifs
              · have hle : nuLift hK P k S' ≤ nuLift hK P k (T' ∪ S) := by
                  rw [hnuS']
                  by_cases hne' : (proj4 hK (T' ∪ S)).Nonempty
                  · simp only [nuLift, hk, hne', dite_true, ite_true]
                    exact nu4_anti (marginal4 hK P) hp2C hp3C k4 hne'
                      (by rw [hproj_union]; exact Finset.union_subset hT'C_sub hsubC)
                  · simp only [nuLift, hk, hne', dite_true, ite_false]
                    exact gamma4_ge_nu4 (marginal4 hK P) hp2C hp3C k4 _
                exact mul_nonpos_of_nonneg_of_nonpos (P.nonneg S) (by linarith)
              · exact le_rfl
            · have hnsub : ¬(S ⊆ S') := fun hSS' =>
                hsubC (fun i hi => by
                  simp only [proj4, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  exact hSS' hi)
              have hneU : (proj4 hK (T' ∪ S)).Nonempty := by
                obtain ⟨i, hiS, _⟩ := Finset.not_subset.mp hsubC
                exact ⟨i, by rw [hproj_union]; exact Finset.mem_union_right _ hiS⟩
              have hnuU : nuLift hK P k (T' ∪ S) =
                  nu4 (marginal4 hK P) k4 (proj4 hK T' ∪ proj4 hK S) := by
                simp only [nuLift, hk, dite_true, k4]
                rw [if_pos hneU, hproj_union]
              simp only [hkS, hsubC, hnsub, not_false_eq_true, and_self, ite_true, hnuS', hnuU]
              exact le_rfl
          · simp [hkS]
        have hcollapse :
            pRec P {k} * nu4 (marginal4 hK P) k4 (proj4 hK S') +
              ∑ S ∈ Finset.univ.filter (fun S => k ∉ S ∧ ¬(proj4 hK S ⊆ proj4 hK S')),
                P.pmf S * (nu4 (marginal4 hK P) k4 (proj4 hK S') -
                  nu4 (marginal4 hK P) k4 (proj4 hK T' ∪ proj4 hK S)) =
            pRec (marginal4 hK P) {k4} * nu4 (marginal4 hK P) k4 (proj4 hK S') +
              ∑ SC ∈ Finset.univ.filter (fun SC : Finset (Fin 4) => k4 ∉ SC ∧ ¬(SC ⊆ proj4 hK S')),
                (marginal4 hK P).pmf SC * (nu4 (marginal4 hK P) k4 (proj4 hK S') -
                  nu4 (marginal4 hK P) k4 (proj4 hK T' ∪ SC)) := by
          congr 1
          · rw [pRec_marginal4]; simp [hkeq]
          · unfold marginal4 ProbDist.map
            dsimp only
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm, Finset.sum_filter]
            refine Finset.sum_congr rfl fun E _ => ?_
            have hkiff : k ∉ E ↔ k4 ∉ proj4 hK E := by simp [proj4, hkeq]
            by_cases hcond : k ∉ E ∧ ¬(proj4 hK E ⊆ proj4 hK S')
            · simp only [hcond, ite_true]
              rw [Finset.sum_eq_single (proj4 hK E)]
              · simp
              · intro SC _ hne; simp [hne.symm]
              · intro hnot
                exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkiff.mp hcond.1, hcond.2⟩) hnot
            · simp only [hcond, ite_false]
              symm
              refine Finset.sum_eq_zero fun SC hSC => ?_
              have hne : proj4 hK E ≠ SC := by
                intro hEq
                apply hcond
                have h := (Finset.mem_filter.mp hSC).2
                exact ⟨hkiff.mpr (hEq.symm ▸ h.1), hEq.symm ▸ h.2⟩
              simp [hne]
        have hmu_eq : muLift hK P (insert k T') k =
            mu4 (marginal4 hK P) (insert k4 (proj4 hK T')) k4 := by
          simp only [muLift, hk, hproj_ins, dite_true, k4]
          split_ifs with hEq
          · simp [mu4, hEq]
          · rfl
        rw [hnuS', hmu_eq]
        have hstep1 :
            pRec P {k} * nu4 (marginal4 hK P) k4 (proj4 hK S') +
              ∑ S ∈ Finset.univ.filter (fun S => k ∉ S ∧ ¬(S ⊆ S')),
                P.pmf S * (nu4 (marginal4 hK P) k4 (proj4 hK S') - nuLift hK P k (T' ∪ S)) ≤
            pRec P {k} * nu4 (marginal4 hK P) k4 (proj4 hK S') +
              ∑ S ∈ Finset.univ.filter (fun S => k ∉ S ∧ ¬(proj4 hK S ⊆ proj4 hK S')),
                P.pmf S * (nu4 (marginal4 hK P) k4 (proj4 hK S') -
                  nu4 (marginal4 hK P) k4 (proj4 hK T' ∪ proj4 hK S)) := by
          have hdrop' :
              ∑ S ∈ Finset.univ.filter (fun S => k ∉ S ∧ ¬(S ⊆ S')),
                P.pmf S * (nu4 (marginal4 hK P) k4 (proj4 hK S') - nuLift hK P k (T' ∪ S)) ≤
              ∑ S ∈ Finset.univ.filter (fun S => k ∉ S ∧ ¬(proj4 hK S ⊆ proj4 hK S')),
                P.pmf S * (nu4 (marginal4 hK P) k4 (proj4 hK S') -
                  nu4 (marginal4 hK P) k4 (proj4 hK T' ∪ proj4 hK S)) := by
            simpa only [hnuS'] using hdrop
          linarith
        exact (hstep1.trans_eq hcollapse).trans
          (mu4_Dw (marginal4 hK P) hp2C hp3C k4 (proj4 hK S') hS'C hk4S' (proj4 hK T') hT'C_sub)
      · -- Case `S'_C = ∅`
        have hS'e : proj4 hK S' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS'C
        have hT'e : proj4 hK T' = ∅ := Finset.subset_empty.mp (hS'e ▸ hT'C_sub)
        have hnuS' : nuLift hK P k S' = gamma4 (marginal4 hK P) k4 := by
          simp [nuLift, hk, hS'C, k4]
        have hmu1 : muLift hK P (insert k T') k = 1 := by
          have hsing : insert k4 (∅ : Finset (Fin 4)) = {k4} := rfl
          simp [muLift, hk, hproj_ins, hT'e, hsing, k4]
        rw [hnuS', hmu1]
        have hsum_eq :
            pRec P {k} * gamma4 (marginal4 hK P) k4 +
              ∑ S ∈ Finset.univ.filter (fun S => k ∉ S ∧ ¬(S ⊆ S')),
                P.pmf S * (gamma4 (marginal4 hK P) k4 - nuLift hK P k (T' ∪ S)) =
            pRec (marginal4 hK P) Finset.univ * gamma4 (marginal4 hK P) k4 -
              ∑ SC ∈ Finset.univ.filter (fun SC : Finset (Fin 4) => SC.Nonempty ∧ k4 ∉ SC),
                (marginal4 hK P).pmf SC * nu4 (marginal4 hK P) k4 SC := by
          have h1 :
              ∑ S ∈ Finset.univ.filter (fun S => k ∉ S ∧ ¬(S ⊆ S')),
                P.pmf S * (gamma4 (marginal4 hK P) k4 - nuLift hK P k (T' ∪ S)) =
              ∑ S ∈ Finset.univ.filter (fun S => k ∉ S ∧ (proj4 hK S).Nonempty),
                P.pmf S * (gamma4 (marginal4 hK P) k4 - nu4 (marginal4 hK P) k4 (proj4 hK S)) := by
            rw [Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun S _ => ?_
            have hproj_union : proj4 hK (T' ∪ S) = proj4 hK S := by
              ext i
              have hnot : embed4 hK i ∉ T' := fun h => by
                have : i ∈ proj4 hK T' := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
                rw [hT'e] at this; exact absurd this (by simp)
              simp [proj4, hnot]
            by_cases hkS : k ∉ S
            · by_cases hSC : (proj4 hK S).Nonempty
              · have hnsub : ¬(S ⊆ S') := fun hSS' => by
                  obtain ⟨i, hi⟩ := hSC
                  have : i ∈ proj4 hK S' := Finset.mem_filter.mpr
                    ⟨Finset.mem_univ i, hSS' (Finset.mem_filter.mp hi).2⟩
                  rw [hS'e] at this; exact absurd this (by simp)
                simp [hkS, hSC, hnsub, nuLift, hk, hproj_union, k4]
              · simp [hkS, hSC, nuLift, hk, hproj_union, k4]
            · simp [hkS]
          rw [h1]
          have h2 :
              ∑ S ∈ Finset.univ.filter (fun S => k ∉ S ∧ (proj4 hK S).Nonempty),
                P.pmf S * (gamma4 (marginal4 hK P) k4 - nu4 (marginal4 hK P) k4 (proj4 hK S)) =
              ∑ SC ∈ Finset.univ.filter (fun SC : Finset (Fin 4) => SC.Nonempty ∧ k4 ∉ SC),
                (marginal4 hK P).pmf SC * (gamma4 (marginal4 hK P) k4 - nu4 (marginal4 hK P) k4 SC) := by
            unfold marginal4 ProbDist.map
            dsimp only
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm, Finset.sum_filter]
            refine Finset.sum_congr rfl fun E _ => ?_
            have hkiff : k ∉ E ↔ k4 ∉ proj4 hK E := by simp [proj4, hkeq]
            by_cases hcond : k ∉ E ∧ (proj4 hK E).Nonempty
            · simp only [hcond, ite_true]
              rw [Finset.sum_eq_single (proj4 hK E)]
              · simp
              · intro SC _ hne; simp [hne.symm]
              · intro hnot
                exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.2, hkiff.mp hcond.1⟩) hnot
            · simp only [hcond, ite_false]
              symm
              refine Finset.sum_eq_zero fun SC hSC => ?_
              have hne : proj4 hK E ≠ SC := by
                intro hEq
                apply hcond
                have h := (Finset.mem_filter.mp hSC).2
                exact ⟨hkiff.mpr (hEq.symm ▸ h.2), hEq.symm ▸ h.1⟩
              simp [hne]
          rw [h2]
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          have hp_eq : pRec P {k} = pRec (marginal4 hK P) {k4} := by
            rw [pRec_marginal4]; simp [hkeq]
          have hsumC :
              ∑ SC ∈ Finset.univ.filter (fun SC : Finset (Fin 4) => SC.Nonempty ∧ k4 ∉ SC),
                (marginal4 hK P).pmf SC =
              pRec (marginal4 hK P) Finset.univ - pRec (marginal4 hK P) {k4} := by
            rw [pRec_univ_sub_pRec_eq, Finset.sum_filter]
            refine Finset.sum_congr rfl fun E _ => ?_
            have hdisj : Disjoint E ({k4} : Finset (Fin 4)) ↔ k4 ∉ E := by simp
            simp [hdisj]
          rw [hp_eq, hsumC]
          ring
        rw [hsum_eq]
        have h4 := mu4_Dinit_eq (marginal4 hK P) hp2C hp3C k4
        simp only [mu4, ite_true] at h4
        linarith
    · simp only [nuLift, hk, dite_false, mul_zero, sub_self, Finset.sum_const_zero, add_zero]
      unfold muLift
      split_ifs <;> norm_num

/-- **Theorem 1 (`thm:dual`, PE inner bound corollary)**: The universal valid inequality holds
on the entire PE inner bound for every family of ordering-dependent constraints. -/
theorem theorem_dual_valid_peInnerBound {K : ℕ} {ι : Sort*} (hK : 4 ≤ K) (P : ReceptionLaw K)
    (extraFamily : ι → (Finset (Fin K) → ℝ) →
      (Fin K → Finset (Fin K) → Finset (Fin K) → ℝ) → Prop)
    (hp2 : 0 < pRec P {embed4 hK 2}) (hp3 : 0 < pRec P {embed4 hK 3})
    {R : Fin K → ℝ} (hR : R ∈ peInnerBound P extraFamily) :
    ∑ k : Fin K, gammaLift hK P k * R k ≤ 1 :=
  theorem_dual_valid hK P hp2 hp3 (peInnerBound_subset_peRelaxed P extraFamily hR)

/-- The two critical permutations `π_C = (3, 2, 1, 4)` and `π_D = (4, 2, 1, 3)` on `Fin 4`
(0-indexed: `(2, 1, 0, 3)` and `(3, 1, 0, 2)`). -/
def piC4 : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 2

def piD4 : Equiv.Perm (Fin 4) :=
  (Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap (0 : Fin 4) 3)

lemma piC4_vals : piC4 0 = 2 ∧ piC4 1 = 1 ∧ piC4 2 = 0 ∧ piC4 3 = 3 := by decide
lemma piD4_vals : piD4 0 = 3 ∧ piD4 1 = 1 ∧ piD4 2 = 0 ∧ piD4 3 = 2 := by decide

/-- **Theorem 1 (`thm:dual`, Part 2, eq. (6))**: Exact facet decomposition of `γ · R` for any
four-receiver vector `R`. -/
theorem theorem_dual_decomp (P : ReceptionLaw 4)
    (hp2 : 0 < pRec P {2}) (hp3 : 0 < pRec P {3}) (R : Fin 4 → ℝ) :
    ∑ k : Fin 4, gamma4 P k * R k =
      theta4 P * permDot P piC4 R + (1 - theta4 P) * permDot P piD4 R +
      (1 / (pRec P Finset.univ * D4 P)) *
        (P.pmf {1} * (pRec P {1, 2, 3} / pRec P {0, 2, 3}) * R 0 - P.pmf {0} * R 1) := by
  have hU : pRec P Finset.univ ≠ 0 := ne_of_gt (pRec_univ_pos_of_p2 P hp2)
  have hD : D4 P ≠ 0 := ne_of_gt (D4_pos P hp2 hp3)
  have hp12 : pRec P {1, 2} ≠ 0 := ne_of_gt (lt_of_lt_of_le hp2 (pRec_mono P (by decide)))
  have hp13 : pRec P {1, 3} ≠ 0 := ne_of_gt (lt_of_lt_of_le hp3 (pRec_mono P (by decide)))
  have h012 : pRec P {0, 1, 2} ≠ 0 := ne_of_gt (pRec_012_pos P hp2)
  have h013 : pRec P {0, 1, 3} ≠ 0 := ne_of_gt (pRec_013_pos P hp3)
  have h023 : pRec P {0, 2, 3} ≠ 0 := ne_of_gt (pRec_023_pos P hp2)
  have hpiC : permDot P piC4 R =
      R 2 / pRec P {2} + R 1 / pRec P {1, 2} + R 0 / pRec P {0, 1, 2} + R 3 / pRec P Finset.univ := by
    unfold permDot
    rw [Fin.sum_univ_four]
    have s0 : (Finset.Iic (0 : Fin 4)).image piC4 = {2} := by decide
    have s1 : (Finset.Iic (1 : Fin 4)).image piC4 = {1, 2} := by decide
    have s2 : (Finset.Iic (2 : Fin 4)).image piC4 = {0, 1, 2} := by decide
    have s3 : (Finset.Iic (3 : Fin 4)).image piC4 = Finset.univ := by decide
    rcases piC4_vals with ⟨v0, v1, v2, v3⟩
    rw [s0, s1, s2, s3, v0, v1, v2, v3]
  have hpiD : permDot P piD4 R =
      R 3 / pRec P {3} + R 1 / pRec P {1, 3} + R 0 / pRec P {0, 1, 3} + R 2 / pRec P Finset.univ := by
    unfold permDot
    rw [Fin.sum_univ_four]
    have s0 : (Finset.Iic (0 : Fin 4)).image piD4 = {3} := by decide
    have s1 : (Finset.Iic (1 : Fin 4)).image piD4 = {1, 3} := by decide
    have s2 : (Finset.Iic (2 : Fin 4)).image piD4 = {0, 1, 3} := by decide
    have s3 : (Finset.Iic (3 : Fin 4)).image piD4 = Finset.univ := by decide
    rcases piD4_vals with ⟨v0, v1, v2, v3⟩
    rw [s0, s1, s2, s3, v0, v1, v2, v3]
  rw [Fin.sum_univ_four, hpiC, hpiD]
  have hP0 : P.pmf {0} = pRec P Finset.univ - pRec P {1, 2, 3} := by
    have h := pRec_univ_sub_singleton_4 P 0
    have hc : (Finset.univ \ ({0} : Finset (Fin 4))) = {1, 2, 3} := by decide
    rw [hc] at h; linarith
  have hP2 : P.pmf {2} = pRec P Finset.univ - pRec P {0, 1, 3} := by
    have h := pRec_univ_sub_singleton_4 P 2
    have hc : (Finset.univ \ ({2} : Finset (Fin 4))) = {0, 1, 3} := by decide
    rw [hc] at h; linarith
  have hP3 : P.pmf {3} = pRec P Finset.univ - pRec P {0, 1, 2} := by
    have h := pRec_univ_sub_singleton_4 P 3
    have hc : (Finset.univ \ ({3} : Finset (Fin 4))) = {0, 1, 2} := by decide
    rw [hc] at h; linarith
  have h1mθ : 1 - theta4 P = pRec P {1, 3} / D4 P := one_sub_theta4 P hp2 hp3
  simp only [gamma4]
  rw [hP0, hP2, hP3, h1mθ, theta4]
  unfold D4 at *
  field_simp [hU, hD, hp12, hp13, h012, h013, h023]
  ring

end LiftingAndTheorem1

end InfoTheory.PaperProofs.ErasureBcPeSuboptimality
