import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Lemma1Cases

/-!
# The local inequality of Lemma 1

For every informative pool `T` (of active coordinates) and every valid collection of positive-value
marks, the touched value is paid for (`touched_step`), and hence (`local_step`)
`Val S C ≤ W · L_k(y) + Val S₀ C₀ + Val S₁ C₁` for suitable valid collections `C₀, C₁`.
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset

variable {n : ℕ}

section
variable {p t M N ρ z : ℝ} (h : L1Hyp p t M N ρ z)
include h

lemma drop_finish {S : Finset (Word n)} {T : Finset (Fin n)} {C : Finset (Mark n)} {w m : ℝ}
    (hW : 0 < W p S) (hle : W p (negS S T) ≤ w * W p S) (hw0 : 0 < w) (hw1 : w < 1)
    (hslope : 0 < -(g' w + T.card * t)) (hval : 0 < Lk T.card t w - m)
    (hV : Val (wts p t M N) p S (touched C T) ≤ m * W p S) :
    CaseOK (wts p t M N) p t S T C :=
  caseOK_of_drop (le_trans hV
    (scal_drop h hW (W_nonneg h.p_pos.le h.p_lt.le _) hle hw0 hw1 hslope hval))

/-- The pooled member `c` of a touched positive-value pair and its partner `d`. -/
lemma touched_pair_member {S : Finset (Word n)} {T : Finset (Fin n)} (hT : Informative S T)
    {C : Finset (Mark n)} (hC : Valid S C) (hpos : ∀ m ∈ C, 0 < val (wts p t M N) p S m)
    {i j : Fin n} (hm : Mark.pair i j ∈ touched C T) :
    ∃ c d : Fin n, c ≠ d ∧ c ∈ act S ∧ d ∈ act S ∧ c ∈ T ∧ d ∉ T ∧
      (∀ x ∈ S, x c = true ∨ x d = true) ∧ N * eP p S c d < Dc p t * W p S ∧
      ({c, d} : Finset (Fin n)) = (Mark.pair i j).supp ∧
      val (wts p t M N) p S (.pair i j) = Dc p t * W p S - N * eP p S c d := by
  have hp0 := h.p_pos.le; have hp1 := h.p_lt.le
  obtain ⟨hmC, hmT⟩ := mem_touched.1 hm
  obtain ⟨hij, hposij⟩ := hC.1 _ hmC
  obtain ⟨hN, hi, hj⟩ := pair_pos_facts h.good hp0 hp1 hij (hpos _ hmC)
  simp only [wts] at hN
  have hmeet : i ∈ T ∨ j ∈ T := by
    rw [Finset.not_disjoint_iff] at hmT
    obtain ⟨a, ha, haT⟩ := hmT
    simp only [Mark.supp, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Or.inl haT
    · exact Or.inr haT
  rcases hmeet with hiT | hjT
  · exact ⟨i, j, hij, hi, hj, hiT, fun hjT => not_both_in_pool hT hposij hiT hjT, hposij, hN,
      rfl, rfl⟩
  · refine ⟨j, i, hij.symm, hj, hi, hjT, fun hiT => not_both_in_pool hT hposij hiT hjT,
      fun x hx => (hposij x hx).symm, ?_, ?_, ?_⟩
    · rw [eP_swap hij.symm]; exact hN
    · simp [Mark.supp, Finset.pair_comm]
    · simp only [val, wts]; rw [eP_swap hij]

/-- Touching a pair with a pool of size two or three: drop all touched marks. -/
lemma case_drop_pair {S : Finset (Word n)} (hS : Closed S) {T : Finset (Fin n)}
    (hT : Informative S T) (hTA : T ⊆ act S) {C : Finset (Mark n)} (hC : Valid S C)
    (hpos : ∀ m ∈ C, 0 < val (wts p t M N) p S m) (hk : T.card = 2 ∨ T.card = 3)
    {i j : Fin n} (hm : Mark.pair i j ∈ touched C T) : CaseOK (wts p t M N) p t S T C := by
  have hp0 := h.p_pos.le; have hp1 := h.p_lt.le
  have hW := W_pos_of_informative h hT
  obtain ⟨c, d, hcd, hc, hd, hcT, -, hpcd, hNcd, -, -⟩ := touched_pair_member h hT hC hpos hm
  have hv := pair_zero_mass_le h hS hcd hc hd hpcd hNcd
  have hthrough := pool_mass_through hp0 hp1 hS hTA hcT
  have hV := Val_touched_le_D h (T := T) hC
  have hv0 := vc_pos h
  have hvq := vc_lt_q h
  have hq := h.q_pos
  rcases hk with hk | hk
  · rw [hk] at hthrough hV
    have hle : W p (negS S T) ≤ ((1 - p) * vc p t N) * W p S := by
      calc _ ≤ (1 - p) ^ (2 - 1) * W p (S.filter fun x => x c = false) := hthrough
        _ ≤ (1 - p) * (vc p t N * W p S) := by simpa using mul_le_mul_of_nonneg_left hv hq.le
        _ = _ := by ring
    refine drop_finish h hW hle (by positivity) (by nlinarith [h.q_lt]) ?_ ?_ (m := 2 * Dc p t) ?_
    · rw [hk]; push_cast; linarith [h.drop1_slope]
    · rw [hk]; unfold Lk; push_cast; linarith [h.drop1_val]
    · push_cast at hV; linarith
  · rw [hk] at hthrough hV
    have hle : W p (negS S T) ≤ ((1 - p) ^ 2 * vc p t N) * W p S := by
      calc _ ≤ (1 - p) ^ (3 - 1) * W p (S.filter fun x => x c = false) := hthrough
        _ ≤ (1 - p) ^ 2 * (vc p t N * W p S) := by
            simpa using mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ (1 - p) ^ 2)
        _ = _ := by ring
    have hq2 : (1 - p) ^ 2 < 1 := by nlinarith [h.q_lt]
    refine drop_finish h hW hle (by positivity) (by nlinarith) ?_ ?_ (m := 3 * Dc p t) ?_
    · rw [hk]; push_cast; linarith [h.drop2_slope]
    · rw [hk]; unfold Lk; push_cast; linarith [h.drop2_val]
    · push_cast at hV; linarith

/-- Pools of size at least `11`: retain the touched marks on the positive branch. -/
lemma case_tail_slack {S : Finset (Word n)} (hS : Closed S) {T : Finset (Fin n)}
    (hT : Informative S T) (hTA : T ⊆ act S) {C : Finset (Mark n)} (hC : Valid S C)
    (hpos : ∀ m ∈ C, 0 < val (wts p t M N) p S m) (hk : 11 ≤ T.card) {σ : ℝ}
    (hσ : 11 * (7 / 100 * Qc ^ 11 + 46 / 100 * Qc ^ 10) + σ ≤ g (Qc ^ 11)) :
    ∃ C0 C1 : Finset (Mark n), Valid (negS S T) C0 ∧ Valid (posS S T) C1 ∧
      (∀ m' ∈ C0, m'.supp ⊆ T ∪ (touched C T).biUnion Mark.supp) ∧
      (∀ m' ∈ C1, m'.supp ⊆ T ∪ (touched C T).biUnion Mark.supp) ∧
      Val (wts p t M N) p S (touched C T) + σ * W p S
        ≤ W p S * Lk T.card t (W p (negS S T) / W p S)
          + Val (wts p t M N) p (negS S T) C0 + Val (wts p t M N) p (posS S T) C1 := by
  have hp0 := h.p_pos.le; have hp1 := h.p_lt.le
  have hW := W_pos_of_informative h hT
  have hq := h.q_pos
  set k := T.card
  set W0 := W p (negS S T)
  have hW0 : 0 ≤ W0 := W_nonneg hp0 hp1 _
  have hW1 : W p (posS S T) = W p S - W0 := by have := W_split p S T; linarith
  have hqk : 0 ≤ (1 - p) ^ (k - 1) * W p S := by positivity
  have hBsmall : Bc p t ≤ 7 / 100 := by linarith [h.D_B, h.D_small]
  have hDsmall : Dc p t ≤ 7 / 100 := by linarith [h.D_small]
  -- per-mark loss
  have hloss : ∀ m ∈ touched C T,
      val (wts p t M N) p S m - val (wts p t M N) p (posS S T) m
        ≤ 7 / 100 * W0 + 46 / 100 * ((1 - p) ^ (k - 1) * W p S) := by
    intro m hm
    obtain ⟨hmC, hmT⟩ := mem_touched.1 hm
    cases m with
    | single i =>
      have hiT : i ∈ T := by
        rw [Finset.not_disjoint_iff] at hmT
        obtain ⟨a, ha, haT⟩ := hmT
        simp only [Mark.supp, mem_singleton] at ha; exact ha ▸ haT
      have hr := eS_retain hp0 hp1 hS hTA hiT
      simp only [val, wts]
      rw [hW1]
      have hM := h.M_le
      have hMp := h.M_pos
      have : M * (eS p (posS S T) i - eS p S i) ≤ M * ((1 - p) ^ (k - 1) * W p S) :=
        mul_le_mul_of_nonneg_left (by linarith) hMp.le
      nlinarith [h.B_pos]
    | pair i j =>
      obtain ⟨c, d, hcd, hc, hd, hcT, hdT, hpcd, hNcd, hsupp, hval⟩ :=
        touched_pair_member h hT hC hpos hm
      have hr := eP_retain hp0 hp1 hS hTA hcT hdT
      have hval1 : val (wts p t M N) p (posS S T) (.pair i j)
          = Dc p t * W p (posS S T) - N * eP p (posS S T) c d := by
        have hij : i ≠ j := (hC.1 _ hmC).1
        have : (c = i ∧ d = j) ∨ (c = j ∧ d = i) := by
          have hc' : c ∈ ({i, j} : Finset (Fin n)) := by
            rw [show ({i, j} : Finset (Fin n)) = (Mark.pair i j).supp from rfl, ← hsupp]; simp
          have hd' : d ∈ ({i, j} : Finset (Fin n)) := by
            rw [show ({i, j} : Finset (Fin n)) = (Mark.pair i j).supp from rfl, ← hsupp]; simp
          simp only [mem_insert, mem_singleton] at hc' hd'
          rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
          · exact absurd rfl hcd
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hcd
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · simp only [val, wts]; rw [eP_swap hij]
      rw [hval, hval1, hW1]
      have hN := h.N_le
      have hNp := h.N_pos
      have : N * (eP p (posS S T) c d - eP p S c d) ≤ N * ((1 - p) ^ (k - 1) * W p S) :=
        mul_le_mul_of_nonneg_left (by linarith) hNp.le
      nlinarith [h.D_pos]
  -- sum over the touched marks
  have hsum : Val (wts p t M N) p S (touched C T) - Val (wts p t M N) p (posS S T) (touched C T)
      ≤ k * (7 / 100 * (1 - p) ^ k + 46 / 100 * (1 - p) ^ (k - 1)) * W p S := by
    unfold Val
    rw [← Finset.sum_sub_distrib]
    have hcard := card_touched_le hC.2 T
    have hW0le : W0 ≤ (1 - p) ^ k * W p S := pool_mass_le hp0 hp1 hS hTA
    calc ∑ m ∈ touched C T, (val (wts p t M N) p S m - val (wts p t M N) p (posS S T) m)
        ≤ ∑ _m ∈ touched C T, (7 / 100 * W0 + 46 / 100 * ((1 - p) ^ (k - 1) * W p S)) :=
          Finset.sum_le_sum hloss
      _ = (touched C T).card * (7 / 100 * W0 + 46 / 100 * ((1 - p) ^ (k - 1) * W p S)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * (7 / 100 * W0 + 46 / 100 * ((1 - p) ^ (k - 1) * W p S)) := by
          gcongr; exact hcard
      _ ≤ k * (7 / 100 * ((1 - p) ^ k * W p S) + 46 / 100 * ((1 - p) ^ (k - 1) * W p S)) := by
          gcongr
      _ = _ := by ring
  have htail := scal_tail_slack h hk hσ hW hW0 (pool_mass_le hp0 hp1 hS hTA)
  refine ⟨∅, touched C T, valid_empty _, (hC.subset_left (touched_subset C T)).mono
    (posS_subset S T), by simp, fun m hm => supp_subset_touched hm, ?_⟩
  have : Val (wts p t M N) p (negS S T) ∅ = 0 := by simp [Val]
  rw [this]
  linarith

lemma case_tail {S : Finset (Word n)} (hS : Closed S) {T : Finset (Fin n)}
    (hT : Informative S T) (hTA : T ⊆ act S) {C : Finset (Mark n)} (hC : Valid S C)
    (hpos : ∀ m ∈ C, 0 < val (wts p t M N) p S m) (hk : 11 ≤ T.card) :
    CaseOK (wts p t M N) p t S T C := by
  obtain ⟨C0, C1, h0, h1, h2, h3, h4⟩ :=
    case_tail_slack h hS hT hTA hC hpos hk (σ := 0) (by linarith [h.tail])
  exact ⟨C0, C1, h0, h1, h2, h3, by linarith⟩

/-- The case analysis of the local inequality. -/
lemma touched_step {S : Finset (Word n)} (hS : Closed S) {T : Finset (Fin n)}
    (hT : Informative S T) (hTA : T ⊆ act S) {C : Finset (Mark n)} (hC : Valid S C)
    (hpos : ∀ m ∈ C, 0 < val (wts p t M N) p S m) :
    CaseOK (wts p t M N) p t S T C := by
  have hp0 := h.p_pos.le; have hp1 := h.p_lt.le
  have hW := W_pos_of_informative h hT
  have hq := h.q_pos
  have hLk_nonneg : 0 ≤ W p S * Lk T.card t (W p (negS S T) / W p S) := by
    refine mul_nonneg hW.le ?_
    unfold Lk
    have := g_nonneg (W p (negS S T) / W p S)
    have : 0 ≤ (T.card : ℝ) * t * (W p (negS S T) / W p S) := by
      have := h.t_nonneg; have := W_nonneg hp0 hp1 (negS S T); positivity
    linarith
  by_cases hempty : touched C T = ∅
  · refine caseOK_of_drop ?_
    rw [hempty]; simpa [Val] using hLk_nonneg
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hT.2
    obtain ⟨_, i, hi, _⟩ := mem_posS.1 hx
    exact ⟨i, hi⟩
  have hsingles : (¬ ∃ i j, Mark.pair i j ∈ touched C T) →
      ∀ m ∈ touched C T, ∃ i, m = .single i := by
    intro hno m hm
    cases m with
    | single i => exact ⟨i, rfl⟩
    | pair i j => exact absurd ⟨i, j, hm⟩ hno
  have hk : 1 ≤ T.card := Finset.card_pos.2 hTne
  rcases Nat.lt_or_ge T.card 5 with hk5 | hk5
  · interval_cases hk' : T.card
    · -- pool of size one
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hk'
      have ha : a ∈ act S := hTA (mem_singleton_self a)
      obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 hempty
      have hone : touched C {a} = {m} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨hm, fun m' hm' => ?_⟩
        by_contra hne
        have hdisj := hC.2 (mem_touched.1 hm').1 (mem_touched.1 hm).1 hne
        have h1 := (mem_touched.1 hm).2; have h2 := (mem_touched.1 hm').2
        rw [Finset.disjoint_singleton_right] at h1 h2
        push_neg at h1 h2
        exact Finset.disjoint_left.1 hdisj h2 h1
      have haM := (mem_touched.1 hm).2
      rw [Finset.disjoint_singleton_right] at haM
      push_neg at haM
      cases m with
      | single i =>
        have : a = i := by simpa [Mark.supp] using haM
        subst this
        exact case_single h hS ha hone hW
      | pair i j =>
        obtain ⟨hij, hposij⟩ := hC.1 _ (mem_touched.1 hm).1
        obtain ⟨-, hi, hj⟩ := pair_pos_facts h.good hp0 hp1 hij (hpos _ (mem_touched.1 hm).1)
        simp only [Mark.supp, mem_insert, mem_singleton] at haM
        rcases haM with rfl | rfl
        · exact case_pair_member h hS hij hi hj hposij hone (Or.inl rfl) hW
        · exact case_pair_member h hS hij.symm hj hi (fun x hx => (hposij x hx).symm) hone
            (Or.inr rfl) hW
    · -- pool of size two
      by_cases hp : ∃ i j, Mark.pair i j ∈ touched C T
      · obtain ⟨i, j, hm⟩ := hp
        exact case_drop_pair h hS hT hTA hC hpos (Or.inl hk') hm
      have hs := hsingles hp
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hk'
      have ha : a ∈ act S := hTA (by simp)
      have hb : b ∈ act S := hTA (by simp)
      have hmem : ∀ m ∈ touched C {a, b}, m = .single a ∨ m = .single b := by
        intro m hm
        obtain ⟨i, rfl⟩ := hs m hm
        have := (mem_touched.1 hm).2
        rw [Finset.not_disjoint_iff] at this
        obtain ⟨c, hc, hcT⟩ := this
        simp only [Mark.supp, mem_singleton] at hc; subst hc
        simp only [mem_insert, mem_singleton] at hcT
        rcases hcT with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      by_cases hA : Mark.single a ∈ touched C {a, b} <;>
        by_cases hB : Mark.single b ∈ touched C {a, b}
      · have : touched C {a, b} = {.single a, .single b} := by
          ext m; constructor
          · intro hm; rcases hmem m hm with rfl | rfl <;> simp
          · intro hm; simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact hA
            · exact hB
        exact case_two_both h hS hab ha hb this hW
      · have : touched C {a, b} = {.single a} := by
          ext m; constructor
          · intro hm; rcases hmem m hm with rfl | rfl
            · simp
            · exact absurd hm hB
          · intro hm; rw [mem_singleton] at hm; subst hm; exact hA
        exact case_two_one h hS hab ha hb this hW
      · have : touched C {b, a} = {.single b} := by
          rw [Finset.pair_comm]
          ext m; constructor
          · intro hm; rcases hmem m hm with rfl | rfl
            · exact absurd hm hA
            · simp
          · intro hm; rw [mem_singleton] at hm; subst hm; exact hB
        have := case_two_one h hS hab.symm hb ha this hW
        rwa [Finset.pair_comm] at this
      · exfalso; apply hempty
        ext m; simp only [Finset.notMem_empty, iff_false]
        intro hm; rcases hmem m hm with rfl | rfl
        · exact hA hm
        · exact hB hm
    · -- pool of size three
      by_cases hp : ∃ i j, Mark.pair i j ∈ touched C T
      · obtain ⟨i, j, hm⟩ := hp
        exact case_drop_pair h hS hT hTA hC hpos (Or.inr hk') hm
      have hV := Val_touched_le_B h hC (hsingles hp)
      have hle := pool_mass_le hp0 hp1 hS hTA
      rw [hk'] at hV hle
      refine drop_finish h hW hle (by positivity) (pow_lt_one₀ hq.le h.q_lt (by norm_num)) ?_ ?_ (m := 3 * Bc p t) ?_
      · rw [hk']; push_cast; linarith [h.drop3_slope]
      · rw [hk']; unfold Lk; push_cast; linarith [h.drop3_val]
      · push_cast at hV; linarith
    · -- pool of size four
      have hV := Val_touched_le_D h (T := T) hC
      have hle := pool_mass_le hp0 hp1 hS hTA
      rw [hk'] at hV hle
      refine drop_finish h hW hle (by positivity) (pow_lt_one₀ hq.le h.q_lt (by norm_num)) ?_ ?_ (m := 4 * Dc p t) ?_
      · rw [hk']; push_cast; linarith [h.drop4_slope]
      · rw [hk']; unfold Lk; push_cast; linarith [h.drop4_val]
      · push_cast at hV; linarith
  · rcases Nat.lt_or_ge T.card 11 with hk11 | hk11
    · -- pools of size five to ten
      refine caseOK_of_drop (le_trans (Val_touched_le_D h hC) ?_)
      exact scal_large h hk5 (by omega) hW (W_nonneg hp0 hp1 _) (pool_mass_le hp0 hp1 hS hTA)
    · exact case_tail h hS hT hTA hC hpos hk11

/-- The local inequality of Lemma 1, for an arbitrary valid collection. -/
theorem local_step {S : Finset (Word n)} (hS : Closed S) {T : Finset (Fin n)}
    (hT : Informative S T) (hTA : T ⊆ act S) {C : Finset (Mark n)} (hC : Valid S C) :
    ∃ C0 C1, Valid (negS S T) C0 ∧ Valid (posS S T) C1 ∧
      Val (wts p t M N) p S C ≤ W p S * Lk T.card t (W p (negS S T) / W p S)
        + Val (wts p t M N) p (negS S T) C0 + Val (wts p t M N) p (posS S T) C1 := by
  set w := wts p t M N
  set Cp := C.filter fun m => 0 < val w p S m
  have hCp : Valid S Cp := hC.subset_left (filter_subset _ _)
  have hposp : ∀ m ∈ Cp, 0 < val w p S m := fun m hm => (mem_filter.1 hm).2
  obtain ⟨C0, C1, hv0, hv1, hs0, hs1, hval⟩ := touched_step h hS hT hTA hCp hposp
  have hsep0 : Sep C0 (missed Cp T) := sep_of_subset hCp.2 T hs0
  have hsep1 : Sep C1 (missed Cp T) := sep_of_subset hCp.2 T hs1
  have hsym : ∀ {A B : Finset (Mark n)}, Sep A B → Sep B A :=
    fun hAB b hb a ha => (hAB a ha b hb).symm
  have hmv : Valid S (missed Cp T) := hCp.subset_left (filter_subset _ _)
  refine ⟨missed Cp T ∪ C0, missed Cp T ∪ C1,
    (hmv.mono (negS_subset S T)).union hv0 (hsym hsep0),
    (hmv.mono (posS_subset S T)).union hv1 (hsym hsep1), ?_⟩
  rw [Val_union w p _ (hsym hsep0), Val_union w p _ (hsym hsep1)]
  have hsplitC : Val w p S Cp = Val w p S (missed Cp T) + Val w p S (touched Cp T) := by
    unfold Val missed touched
    exact (Finset.sum_filter_add_sum_filter_not Cp (fun m => Disjoint m.supp T) _).symm
  have hmissed := Val_split w p S (T := T) (C := missed Cp T) fun m hm => (mem_filter.1 hm).2
  have hle := Val_le_Val_pos w p S C
  linarith

end

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
