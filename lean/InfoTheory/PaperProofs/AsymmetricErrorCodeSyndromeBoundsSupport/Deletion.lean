import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Fourier

/-!
# Theorem 4(1): the collision-deletion bound
-/

open Finset

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {a : ι → G} {U : Finset ι}

/-- Largest fiber size `max_s |C_s(a)|`. -/
noncomputable def maxFib (a : ι → G) (U : Finset ι) : ℕ := univ.sup fun s => (fiber a U s).card

/-- Peak density `P_*(a) = max_s μ_a(s)`. -/
noncomputable def Pstar (a : ι → G) (U : Finset ι) : ℝ := maxFib a U / 2 ^ U.card

theorem fiber_card_le_maxFib (s : G) : (fiber a U s).card ≤ maxFib a U :=
  le_sup (f := fun s => (fiber a U s).card) (mem_univ s)

theorem mu_le_Pstar (s : G) : mu a U s ≤ Pstar a U := by
  unfold mu Pstar; gcongr; exact_mod_cast fiber_card_le_maxFib s

theorem exists_mu_eq_Pstar : ∃ s, mu a U s = Pstar a U := by
  obtain ⟨s, -, hs⟩ := exists_mem_eq_sup univ univ_nonempty fun s => (fiber a U s).card
  exact ⟨s, by unfold mu Pstar maxFib; rw [hs]⟩

/-- Union of the supports `A ∪ B` of a list of collisions. -/
def famSupp : List (Finset ι × Finset ι) → Finset ι
  | [] => ∅
  | p :: l => (p.1 ∪ p.2) ∪ famSupp l

/-- A list of disjoint short-sum collisions of `a` on `U` with pairwise disjoint supports. -/
def IsDisjFam (a : ι → G) (U : Finset ι) : List (Finset ι × Finset ι) → Prop
  | [] => True
  | p :: l => IsCollision a U p.1 p.2 ∧ Disjoint (p.1 ∪ p.2) (famSupp l) ∧ IsDisjFam a U l

theorem famSupp_subset : ∀ {l : List (Finset ι × Finset ι)}, IsDisjFam a U l → famSupp l ⊆ U
  | [], _ => empty_subset _
  | p :: l, h => union_subset (union_subset h.1.1 h.1.2.1) (famSupp_subset h.2.2)

theorem subset_famSupp_of_mem : ∀ {l : List (Finset ι × Finset ι)} {p}, p ∈ l →
    p.1 ∪ p.2 ⊆ famSupp l
  | [], _, hp => by simp at hp
  | r :: l, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp'
    · exact subset_union_left
    · exact (subset_famSupp_of_mem hp').trans subset_union_right

theorem IsDisjFam.collision_of_mem : ∀ {l : List (Finset ι × Finset ι)}, IsDisjFam a U l →
    ∀ {p}, p ∈ l → IsCollision a U p.1 p.2
  | [], _, _, hp => by simp at hp
  | r :: l, hl, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp'
    · exact hl.1
    · exact IsDisjFam.collision_of_mem hl.2.2 hp'

/-- Patterns on the deleted support that avoid both sides of every collision. -/
def allowed (l : List (Finset ι × Finset ι)) : Finset (Finset ι) :=
  (famSupp l).powerset.filter (fun y => ∀ p ∈ l, y ∩ (p.1 ∪ p.2) ≠ p.1 ∧ y ∩ (p.1 ∪ p.2) ≠ p.2)

/-- `|allowed| ≤ (7/8)^q 2^{|D|}`. -/
theorem card_allowed_le : ∀ (l : List (Finset ι × Finset ι)), IsDisjFam a U l →
    ((allowed l).card : ℝ) ≤ (7 / 8 : ℝ) ^ l.length * 2 ^ (famSupp l).card
  | [], _ => by simp [allowed, famSupp]
  | p :: l, h => by
    obtain ⟨hc, hd, hl⟩ := h
    have ih := card_allowed_le l hl
    set S := p.1 ∪ p.2
    set Q := (S.powerset.erase p.1).erase p.2
    have hsub : allowed (p :: l) ⊆ (Q ×ˢ allowed l).image (fun yz => yz.1 ∪ yz.2) := by
      intro y hy
      simp only [allowed, mem_filter, mem_powerset, famSupp, List.mem_cons,
        forall_eq_or_imp] at hy
      refine mem_image.2 ⟨(y ∩ S, y ∩ famSupp l), ?_, ?_⟩
      · refine mem_product.2 ⟨?_, ?_⟩
        · simp only [Q, mem_erase, mem_powerset]
          exact ⟨hy.2.1.2, hy.2.1.1, inter_subset_right⟩
        · simp only [allowed, mem_filter, mem_powerset]
          refine ⟨inter_subset_right, fun r hr => ?_⟩
          have hrS : r.1 ∪ r.2 ⊆ famSupp l := subset_famSupp_of_mem hr
          rw [inter_assoc, inter_eq_right.2 hrS]
          exact hy.2.2 r hr
      · simp only
        rw [← inter_union_distrib_left, inter_eq_left.2 hy.1]
    have hcardQ : (Q.card : ℝ) ≤ (7 / 8) * 2 ^ S.card := by
      have hA : p.1 ∈ S.powerset := mem_powerset.2 subset_union_left
      have hB : p.2 ∈ S.powerset.erase p.1 := by
        refine mem_erase.2 ⟨?_, mem_powerset.2 subset_union_right⟩
        intro heq
        have hdis := hc.2.2.1; rw [heq, disjoint_self_iff_empty] at hdis
        have hne := hc.2.2.2.1; rw [heq, hdis] at hne; simp at hne
      have hcQ : Q.card = 2 ^ S.card - 2 := by
        rw [card_erase_of_mem hB, card_erase_of_mem hA, card_powerset]; omega
      have hS4 : S.card ≤ 4 := by
        have h1 := hc.2.2.2.2.1
        have h2 := hc.2.2.2.2.2.1
        have h3 : S.card ≤ p.1.card + p.2.card := card_union_le _ _
        omega
      have hS1 : 1 ≤ S.card := card_pos.2 hc.2.2.2.1
      rw [hcQ]
      have h2 : 2 ≤ 2 ^ S.card := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ S.card := Nat.pow_le_pow_right (by norm_num) hS1
      rw [Nat.cast_sub h2]; push_cast
      have : (2 : ℝ) ^ S.card ≤ 16 := by
        calc (2 : ℝ) ^ S.card ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hS4
          _ = 16 := by norm_num
      linarith
    calc ((allowed (p :: l)).card : ℝ) ≤ ((Q ×ˢ allowed l).image (fun yz => yz.1 ∪ yz.2)).card := by
          exact_mod_cast card_le_card hsub
      _ ≤ (Q ×ˢ allowed l).card := by exact_mod_cast card_image_le
      _ = Q.card * (allowed l).card := by rw [card_product]; push_cast; ring
      _ ≤ ((7 / 8) * 2 ^ S.card) * ((7 / 8 : ℝ) ^ l.length * 2 ^ (famSupp l).card) := by
          gcongr
      _ = (7 / 8 : ℝ) ^ (p :: l).length * 2 ^ (famSupp (p :: l)).card := by
          rw [famSupp, card_union_of_disjoint hd, List.length_cons]; ring

/-- **Theorem 4(1) (collision deletion).** For a valid class `C_s(a)` and any list of collisions
with pairwise disjoint supports, union `D`, `J = U \ D`:
`|C_s(a)|/2^n ≤ (7/8)^q P_*(a_J)`. -/
theorem thm4_deletion (l : List (Finset ι × Finset ι)) (hl : IsDisjFam a U l) (s : G)
    (hV : IsTwoAEC (fiber a U s)) :
    mu a U s ≤ (7 / 8 : ℝ) ^ l.length * Pstar a (U \ famSupp l) := by
  set D := famSupp l
  set J := U \ D
  have hDU : D ⊆ U := famSupp_subset hl
  have hV' := (lemma1_valid_iff a U s).1 hV
  -- `C_s ⊆ ⋃_{y allowed} (y ∪ fiber_J(s - syn y))`
  have hsub : fiber a U s ⊆ (allowed l).biUnion
      (fun y => (fiber a J (s - syn a y)).image (y ∪ ·)) := by
    intro x hx
    have hx' := mem_fiber.1 hx
    refine mem_biUnion.2 ⟨x ∩ D, ?_, mem_image.2 ⟨x ∩ J, ?_, ?_⟩⟩
    · simp only [allowed, mem_filter, mem_powerset]
      refine ⟨inter_subset_right, fun p hp => ?_⟩
      have hpD : p.1 ∪ p.2 ⊆ D := subset_famSupp_of_mem hp
      have hcol : IsCollision a U p.1 p.2 := hl.collision_of_mem hp
      rw [inter_assoc, inter_eq_right.2 hpD]
      exact hV' p.1 p.2 hcol x hx
    · rw [mem_fiber]
      refine ⟨inter_subset_right, ?_⟩
      have := syn_split a x J
      have hxd : x \ J = x ∩ D := by
        ext i; simp only [mem_sdiff, mem_inter, J]
        constructor
        · rintro ⟨hix, hiJ⟩; exact ⟨hix, by by_contra h; exact hiJ ⟨hx'.1 hix, h⟩⟩
        · rintro ⟨hix, hiD⟩; exact ⟨hix, fun h => h.2 hiD⟩
      rw [hxd, hx'.2] at this
      rw [this]; abel
    · show x ∩ D ∪ x ∩ J = x
      rw [← inter_union_distrib_left]
      apply inter_eq_left.2
      intro i hi
      by_cases hiD : i ∈ D
      · exact mem_union_left _ hiD
      · exact mem_union_right _ (mem_sdiff.2 ⟨hx'.1 hi, hiD⟩)
  have hcard : ((fiber a U s).card : ℝ) ≤ (allowed l).card * maxFib a J := by
    have := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ y ∈ allowed l, ((fiber a J (s - syn a y)).image (y ∪ ·)).card ≤
        ∑ y ∈ allowed l, maxFib a J :=
      sum_le_sum fun y _ => card_image_le.trans (fiber_card_le_maxFib _)
    rw [sum_const, smul_eq_mul] at h2
    exact_mod_cast this.trans h2
  have hUcard : U.card = D.card + J.card := by
    rw [card_sdiff_of_subset hDU]; have := card_le_card hDU; omega
  unfold mu Pstar
  rw [div_le_iff₀ (by positivity)]
  calc ((fiber a U s).card : ℝ) ≤ (allowed l).card * maxFib a J := hcard
    _ ≤ ((7 / 8 : ℝ) ^ l.length * 2 ^ D.card) * maxFib a J := by
        gcongr; exact card_allowed_le l hl
    _ = (7 / 8 : ℝ) ^ l.length * (maxFib a J / 2 ^ J.card) * 2 ^ U.card := by
        rw [hUcard, pow_add]; field_simp

/-- If no collision lies inside `J = U \ D`, then `a_J` is admissible (maximal families). -/
theorem admissible_of_maximal (l : List (Finset ι × Finset ι))
    (hmax : ∀ A B, ¬ IsCollision a (U \ famSupp l) A B) :
    Admissible a (U \ famSupp l) :=
  (admissible_iff_no_collision a _).2 hmax

/-- Every disjoint family extends to an inclusion-maximal one (with admissible complement). -/
theorem exists_maximal_extension (l : List (Finset ι × Finset ι)) (hl : IsDisjFam a U l) :
    ∃ l' : List (Finset ι × Finset ι), IsDisjFam a U l' ∧ l.length ≤ l'.length ∧
      famSupp l ⊆ famSupp l' ∧ (∀ p ∈ l, p ∈ l') ∧ Admissible a (U \ famSupp l') := by
  induction h : (U \ famSupp l).card using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    by_cases hc : ∃ A B, IsCollision a (U \ famSupp l) A B
    · obtain ⟨A, B, hAB⟩ := hc
      have hAB' : IsCollision a U A B :=
        ⟨hAB.1.trans sdiff_subset, hAB.2.1.trans sdiff_subset, hAB.2.2⟩
      have hdisj : Disjoint (A ∪ B) (famSupp l) := by
        rw [disjoint_left]; intro i hi hil
        have := (union_subset hAB.1 hAB.2.1) hi
        exact (mem_sdiff.1 this).2 hil
      have hl2 : IsDisjFam a U ((A, B) :: l) := ⟨hAB', hdisj, hl⟩
      have hlt : (U \ famSupp ((A, B) :: l)).card < m := by
        rw [← h]
        apply card_lt_card
        refine ⟨sdiff_subset_sdiff le_rfl subset_union_right, fun hsub => ?_⟩
        obtain ⟨i, hi⟩ := hAB.2.2.2.1
        have hiU := (union_subset hAB.1 hAB.2.1) hi
        have := hsub hiU
        exact (mem_sdiff.1 this).2 (mem_union_left _ hi)
      obtain ⟨l', hl', hlen, hsupp, hmem, hadm⟩ := ih _ hlt ((A, B) :: l) hl2 rfl
      refine ⟨l', hl', ?_, subset_union_right.trans hsupp, fun p hp => hmem p
        (List.mem_cons_of_mem _ hp), hadm⟩
      simp at hlen; omega
    · push Not at hc
      exact ⟨l, hl, le_rfl, le_rfl, fun _ hp => hp, admissible_of_maximal l hc⟩

end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds
