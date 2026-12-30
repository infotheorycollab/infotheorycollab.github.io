import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.WitnessAsymptotics

/-!
# Section IV (Part 2): Local Lattice-Box Estimate for Finite-Support Sums

Formalizes **Lemma 6 (`lem:local-box`)**:
For i.i.d. random variables `V₁, ..., V_m ~ Q` on a finite alphabet `D` and `φ : D → ℤ^s` (`s ≥ 1`)
with `s + 1` distinct positive-probability letters `v₀, v₁, ..., v_s` satisfying `φ(v₀) = 0` and
`φ(v_i) = h e_i` (`h ≥ 1`):
1. `∃ C₁ > 0, ∀ m ≥ 1, ∀ x ∈ ℤ^s, Pr[S_m = x] ≤ C₁ m^{-s/2}`.
2. `∀ B ≥ 0, ∀ δ > 0, ∃ C₂ > 0, ∃ m₀ ≥ 1, ∀ m ≥ m₀, ∀ y ∈ ℝ^s` with `‖y - m μ‖_∞ ≤ B`,
   `Pr[S_m ∈ ∏ [y_i - h, y_i) ∧ d_TV(P̂_m, Q) ≤ δ] ≥ C₂ m^{-s/2}`.
-/

open scoped BigOperators Classical
open Finset

namespace InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

noncomputable section

section LocalBox

private lemma card_functions_with_counts_nat : ∀ (k : ℕ) {β : Type*} [Fintype β] [DecidableEq β]
    (c : Fin (k + 1) → ℕ),
    ∑ i : Fin (k + 1), c i = Fintype.card β →
    (univ.filter fun f : β → Fin (k + 1) =>
      ∀ i : Fin (k + 1), (univ.filter fun a : β => f a = i).card = c i).card *
      ∏ i : Fin (k + 1), (c i).factorial = (Fintype.card β).factorial := by
  intro k
  induction k with
  | zero =>
    intro β _ _ c hsum
    change ∑ i : Fin 1, c i = Fintype.card β at hsum
    rw [Fin.sum_univ_one] at hsum
    have hcard1 : (univ.filter fun f : β → Fin 1 =>
        ∀ i : Fin 1, (univ.filter fun a : β => f a = i).card = c i).card = 1 := by
      have huniq : univ.filter (fun f : β → Fin 1 =>
          ∀ i : Fin 1, (univ.filter fun a : β => f a = i).card = c i) = {fun _ => 0} := by
        ext f
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro _; funext a; exact Subsingleton.elim _ _
        · rintro rfl i
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi; simpa using hsum.symm
      rw [huniq, Finset.card_singleton]
    change (univ.filter fun f : β → Fin 1 =>
        ∀ i : Fin 1, (univ.filter fun a : β => f a = i).card = c i).card *
        (∏ i : Fin 1, (c i).factorial) = (Fintype.card β).factorial
    rw [hcard1, Fin.prod_univ_one, hsum, one_mul]
  | succ k ih =>
    intro β _ _ c hsum
    let m_last := c (Fin.last (k + 1))
    let c_init : Fin (k + 1) → ℕ := fun i => c i.castSucc
    have hsum_split : (∑ i : Fin (k + 1), c_init i) + m_last = Fintype.card β := by
      simpa [c_init, m_last, Fin.sum_univ_castSucc] using hsum
    let F_all := univ.filter fun f : β → Fin (k + 2) =>
      ∀ i : Fin (k + 2), (univ.filter fun a : β => f a = i).card = c i
    have hfib : F_all.card = ∑ S ∈ (univ : Finset β).powersetCard m_last,
        (F_all.filter fun f => univ.filter (fun a : β => f a = Fin.last (k + 1)) = S).card := by
      refine Finset.card_eq_sum_card_fiberwise (f := fun f : β → Fin (k + 2) =>
          univ.filter (fun a : β => f a = Fin.last (k + 1)))
        (s := F_all) (t := (univ : Finset β).powersetCard m_last) ?_
      intro f hf
      simp only [Finset.mem_coe, mem_powersetCard, F_all, mem_filter, mem_univ, true_and] at hf ⊢
      exact ⟨subset_univ _, hf (Fin.last (k + 1))⟩
    have hper_S : ∀ S ∈ (univ : Finset β).powersetCard m_last,
        (F_all.filter fun f => univ.filter (fun a : β => f a = Fin.last (k + 1)) = S).card *
          ∏ i : Fin (k + 1), (c_init i).factorial = (Fintype.card β - m_last).factorial := by
      intro S hS
      have hScard : S.card = m_last := (mem_powersetCard.mp hS).2
      let β' := {a : β // a ∉ S}
      have hcard_β' : Fintype.card β' = Fintype.card β - m_last := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hScard]
      have hbij : (F_all.filter fun f => univ.filter (fun a : β => f a = Fin.last (k + 1)) = S).card =
          (univ.filter fun g : β' → Fin (k + 1) =>
            ∀ i : Fin (k + 1), (univ.filter fun a : β' => g a = i).card = c_init i).card := by
        refine Finset.card_nbij
          (fun f (a : β') => if hlt : (f a.1).val < k + 1 then ⟨(f a.1).val, hlt⟩ else 0) ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_coe, F_all, mem_filter, mem_univ, true_and] at hf ⊢
          intro i
          have hne_last : ∀ a : β', f a.1 ≠ Fin.last (k + 1) := by
            intro a heq
            have hm : a.1 ∈ univ.filter (fun x : β => f x = Fin.last (k + 1)) :=
              mem_filter.mpr ⟨mem_univ _, heq⟩
            rw [hf.2] at hm
            exact a.2 hm
          have hlt_a : ∀ a : β', (f a.1).val < k + 1 := fun a => by
            have hne := hne_last a
            have hlt := (f a.1).isLt
            have hne_val : (f a.1).val ≠ k + 1 := fun hv => hne (Fin.ext hv)
            omega
          change (univ.filter _).card = c i.castSucc
          rw [← hf.1 i.castSucc]
          refine Finset.card_nbij (fun a : β' => a.1) ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, hlt_a a, ↓reduceDIte] at ha ⊢
            have hval := congr_arg Fin.val ha
            exact Fin.ext hval
          · intro a₁ _ a₂ _ h; exact Subtype.ext h
          · intro b hb
            simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hb
            have hb_notS : b ∉ S := by
              rw [← hf.2, mem_filter]; push Not; intro _; rw [hb]; exact Fin.castSucc_ne_last i
            refine ⟨⟨b, hb_notS⟩, ?_, rfl⟩
            simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, hlt_a ⟨b, hb_notS⟩, ↓reduceDIte]
            have hval := congr_arg Fin.val hb
            exact Fin.ext hval
        · intro f₁ hf₁ f₂ hf₂ heq
          simp only [Finset.mem_coe, F_all, mem_filter, mem_univ, true_and] at hf₁ hf₂
          funext a
          by_cases ha : a ∈ S
          · have h1m : a ∈ univ.filter (fun x : β => f₁ x = Fin.last (k + 1)) := by rw [hf₁.2]; exact ha
            have h2m : a ∈ univ.filter (fun x : β => f₂ x = Fin.last (k + 1)) := by rw [hf₂.2]; exact ha
            exact (mem_filter.mp h1m).2.trans (mem_filter.mp h2m).2.symm
          · have hne1 : f₁ a ≠ Fin.last (k + 1) := fun h => ha (by rw [← hf₁.2]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
            have hne2 : f₂ a ≠ Fin.last (k + 1) := fun h => ha (by rw [← hf₂.2]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
            have hlt1 : (f₁ a).val < k + 1 := by
              have := (f₁ a).isLt; have : (f₁ a).val ≠ k + 1 := fun hv => hne1 (Fin.ext hv); omega
            have hlt2 : (f₂ a).val < k + 1 := by
              have := (f₂ a).isLt; have : (f₂ a).val ≠ k + 1 := fun hv => hne2 (Fin.ext hv); omega
            have hval := congr_fun heq ⟨a, ha⟩
            dsimp only at hval
            simp only [hlt1, hlt2, ↓reduceDIte] at hval
            have hval' := congr_arg Fin.val hval
            exact Fin.ext hval'
        · intro g hg
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hg
          let f : β → Fin (k + 2) := fun a =>
            if ha : a ∈ S then Fin.last (k + 1) else (g ⟨a, ha⟩).castSucc
          refine ⟨f, ?_, ?_⟩
          · simp only [Finset.mem_coe, F_all, mem_filter, mem_univ, true_and]
            have hS_eq : univ.filter (fun a : β => f a = Fin.last (k + 1)) = S := by
              ext a; simp only [mem_filter, mem_univ, true_and, f]
              by_cases ha : a ∈ S
              · simp [ha]
              · simp [ha, Fin.castSucc_ne_last]
            refine ⟨?_, hS_eq⟩
            intro i
            rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
            · change (univ.filter _).card = c_init j
              rw [← hg j]
              symm
              refine Finset.card_nbij (fun a : β' => a.1) ?_ ?_ ?_
              · intro a ha
                simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at ha ⊢
                simp [f, a.2, ha]
              · intro a₁ _ a₂ _ h; exact Subtype.ext h
              · intro b hb
                simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, f] at hb
                by_cases hbS : b ∈ S
                · simp only [hbS, ↓reduceDIte] at hb
                  exact absurd hb.symm (Fin.castSucc_ne_last j)
                · simp only [hbS, ↓reduceDIte] at hb
                  exact ⟨⟨b, hbS⟩, mem_filter.mpr ⟨mem_univ _, Fin.castSucc_injective _ hb⟩, rfl⟩
            · rw [hS_eq, hScard]
          · funext ⟨a, ha⟩
            ext
            simp [f, ha, (g ⟨a, ha⟩).isLt]
      rw [hbij, ← hcard_β']
      exact ih c_init (by omega)
    rw [hfib, Fin.prod_univ_castSucc, ← mul_assoc, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun S hS => hper_S S hS), Finset.sum_const,
        Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
    have hchoose := Nat.choose_mul_factorial_mul_factorial (by omega : m_last ≤ Fintype.card β)
    have : (Fintype.card β).choose m_last * (Fintype.card β - m_last).factorial * m_last.factorial =
        (Fintype.card β).choose m_last * m_last.factorial * (Fintype.card β - m_last).factorial := by ring
    rw [this, hchoose]

/-- Multinomial count of functions `f : α → Fin (s + 1)` with exact fiber counts `n : Fin (s + 1) → ℕ`:
`M! = |{f : α → Fin (s+1) | ∀ i, |f⁻¹(i)| = n i}| * ∏ i, (n i)!`. -/
lemma card_functions_with_counts {α : Type*} [Fintype α] [DecidableEq α]
    {s : ℕ} (n : Fin (s + 1) → ℕ) (hsum : ∑ i : Fin (s + 1), n i = Fintype.card α) :
    ((univ.filter fun f : α → Fin (s + 1) =>
        ∀ i : Fin (s + 1), (univ.filter fun a : α => f a = i).card = n i).card : ℝ) =
      ((Fintype.card α).factorial : ℝ) / ∏ i : Fin (s + 1), ((n i).factorial : ℝ) := by
  have hprod_pos : (0 : ℝ) < ∏ i : Fin (s + 1), ((n i).factorial : ℝ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (n i)
  rw [eq_div_iff hprod_pos.ne', ← Nat.cast_prod, ← Nat.cast_mul]
  exact_mod_cast card_functions_with_counts_nat s n hsum

/-- Exact multinomial mass of a single count vector `n : Fin (s + 1) → ℕ` summing to `M` under
i.i.d. draws from `q : Fin (s + 1) → ℝ`. -/
lemma multinomial_prob_eq {α : Type*} [Fintype α] [DecidableEq α]
    {s : ℕ} (q : Fin (s + 1) → ℝ) (n : Fin (s + 1) → ℕ)
    (hsum : ∑ i : Fin (s + 1), n i = Fintype.card α) :
    (∑ f ∈ univ.filter (fun f : α → Fin (s + 1) =>
        ∀ i : Fin (s + 1), (univ.filter fun a : α => f a = i).card = n i),
      ∏ a : α, q (f a)) =
      (((Fintype.card α).factorial : ℝ) / ∏ i : Fin (s + 1), ((n i).factorial : ℝ)) *
        ∏ i : Fin (s + 1), q i ^ n i := by
  have hconst : ∀ f ∈ univ.filter (fun f : α → Fin (s + 1) =>
      ∀ i : Fin (s + 1), (univ.filter fun a : α => f a = i).card = n i),
      ∏ a : α, q (f a) = ∏ i : Fin (s + 1), q i ^ n i := by
    intro f hf
    have hcnt := (mem_filter.mp hf).2
    rw [← Finset.prod_fiberwise_of_maps_to (s := (univ : Finset α))
      (t := (univ : Finset (Fin (s + 1)))) (g := f) (fun _ _ => mem_univ _)]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finset.prod_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2]),
        Finset.prod_const, hcnt i]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_functions_with_counts n hsum]

/-- Mode upper bound for `Multinomial(M; q)` when `M ≥ 2 / min_i q_i`:
for every count vector `n` summing to `M`, the multinomial probability is at most
`(e * 2^{(s+1)/2} / ((2π)^{(s+1)/2} * ∏ √q_i)) * M^{-s/2}`. -/
lemma multinomial_mode_upper {s : ℕ} (hs : 1 ≤ s)
    (q : Fin (s + 1) → ℝ) (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i, q i = 1)
    {M : ℕ} (hM : ∀ i : Fin (s + 1), 2 ≤ (M : ℝ) * q i)
    (n : Fin (s + 1) → ℕ) (hn_sum : ∑ i : Fin (s + 1), n i = M) :
    ((M.factorial : ℝ) / ∏ i : Fin (s + 1), ((n i).factorial : ℝ)) * ∏ i : Fin (s + 1), q i ^ n i ≤
      (Real.exp 1 * (Real.sqrt 2) ^ (s + 1) /
        ((Real.sqrt (2 * Real.pi)) ^ (s + 1) * ∏ i : Fin (s + 1), Real.sqrt (q i))) *
        (M : ℝ) ^ (-(s : ℝ) / 2) := by
  -- Maximize `mass(c) = (M! / ∏ c_i!) * ∏ q_i^{c_i}` over the finite nonempty set of count vectors summing to `M`
  let Cands : Finset (Fin (s + 1) → ℕ) :=
    (Fintype.piFinset fun _ : Fin (s + 1) => Finset.range (M + 1)).filter fun c => ∑ i, c i = M
  have hn_mem : n ∈ Cands := by
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => mem_range.mpr ?_, hn_sum⟩
    have : n i ≤ ∑ j : Fin (s + 1), n j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  let mass : (Fin (s + 1) → ℕ) → ℝ := fun c =>
    ((M.factorial : ℝ) / ∏ i : Fin (s + 1), ((c i).factorial : ℝ)) * ∏ i : Fin (s + 1), q i ^ c i
  obtain ⟨n_star, hn_star_mem, hn_star_max⟩ := Finset.exists_max_image Cands mass ⟨n, hn_mem⟩
  have hn_star_sum : ∑ i : Fin (s + 1), n_star i = M := (mem_filter.mp hn_star_mem).2
  -- Mode transfer inequality: `n_star i * q j ≤ (n_star j + 1) * q i` for all `i, j`
  have htransfer : ∀ i j : Fin (s + 1), (n_star i : ℝ) * q j ≤ ((n_star j : ℝ) + 1) * q i := by
    intro i j
    by_cases hij : i = j
    · subst hij; nlinarith [hq_pos i]
    · by_cases hi0 : n_star i = 0
      · rw [hi0]; simp; exact mul_nonneg (by positivity) (hq_pos i).le
      · let c' : Fin (s + 1) → ℕ := fun k =>
          if k = i then n_star i - 1 else if k = j then n_star j + 1 else n_star k
        have hc'_sum : ∑ k : Fin (s + 1), c' k = M := by
          have h1 := Finset.add_sum_erase (univ : Finset (Fin (s + 1))) c' (mem_univ i)
          have h2 := Finset.add_sum_erase (univ.erase i) c' (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)
          have h3 := Finset.add_sum_erase (univ : Finset (Fin (s + 1))) n_star (mem_univ i)
          have h4 := Finset.add_sum_erase (univ.erase i) n_star (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)
          have hrest : ∑ k ∈ (univ.erase i).erase j, c' k = ∑ k ∈ (univ.erase i).erase j, n_star k := by
            apply Finset.sum_congr rfl; intro k hk
            have hkj : k ≠ j := (mem_erase.mp hk).1
            have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
            simp [c', hki, hkj]
          have hci : c' i = n_star i - 1 := by simp [c']
          have hcj : c' j = n_star j + 1 := by simp [c', Ne.symm hij]
          omega
        have hc'_mem : c' ∈ Cands := by
          rw [mem_filter, Fintype.mem_piFinset]
          refine ⟨fun k => mem_range.mpr ?_, hc'_sum⟩
          have : c' k ≤ ∑ l, c' l := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ k)
          omega
        have hle := hn_star_max c' hc'_mem
        -- Ratio `mass c' / mass n_star = (n_star i * q j) / ((n_star j + 1) * q i) ≤ 1`
        have hratio : mass c' * (((n_star j : ℝ) + 1) * q i) = mass n_star * ((n_star i : ℝ) * q j) := by
          dsimp only [mass]
          have hfac_rel : (∏ k : Fin (s + 1), ((c' k).factorial : ℝ)) * (n_star i : ℝ) =
              (∏ k : Fin (s + 1), ((n_star k).factorial : ℝ)) * ((n_star j : ℝ) + 1) := by
            have h1 := Finset.mul_prod_erase (univ : Finset (Fin (s + 1))) (fun k => ((c' k).factorial : ℝ)) (mem_univ i)
            have h2 := Finset.mul_prod_erase (univ.erase i) (fun k => ((c' k).factorial : ℝ)) (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)
            have h3 := Finset.mul_prod_erase (univ : Finset (Fin (s + 1))) (fun k => ((n_star k).factorial : ℝ)) (mem_univ i)
            have h4 := Finset.mul_prod_erase (univ.erase i) (fun k => ((n_star k).factorial : ℝ)) (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)
            have hrest : ∏ k ∈ (univ.erase i).erase j, ((c' k).factorial : ℝ) =
                ∏ k ∈ (univ.erase i).erase j, ((n_star k).factorial : ℝ) := by
              apply Finset.prod_congr rfl; intro k hk
              have hkj : k ≠ j := (mem_erase.mp hk).1
              have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
              simp [c', hki, hkj]
            rw [← h1, ← h2, ← h3, ← h4, hrest]
            have hci : c' i = n_star i - 1 := by simp [c']
            have hcj : c' j = n_star j + 1 := by simp [c', Ne.symm hij]
            rw [hci, hcj, Nat.factorial_succ]
            have hfi : ((n_star i - 1).factorial : ℝ) * (n_star i : ℝ) = ((n_star i).factorial : ℝ) := by
              have : (n_star i - 1).factorial * n_star i = (n_star i).factorial := by
                cases hv : n_star i with
                | zero => omega
                | succ m => simp [Nat.factorial_succ, mul_comm]
              exact_mod_cast this
            push_cast; linear_combination
              (∏ k ∈ (univ.erase i).erase j, ((n_star k).factorial : ℝ)) * (((n_star j : ℝ) + 1) * ((n_star j).factorial : ℝ)) * hfi
          have hpow_rel : (∏ k : Fin (s + 1), q k ^ c' k) * q i =
              (∏ k : Fin (s + 1), q k ^ n_star k) * q j := by
            have h1 := Finset.mul_prod_erase (univ : Finset (Fin (s + 1))) (fun k => q k ^ c' k) (mem_univ i)
            have h2 := Finset.mul_prod_erase (univ.erase i) (fun k => q k ^ c' k) (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)
            have h3 := Finset.mul_prod_erase (univ : Finset (Fin (s + 1))) (fun k => q k ^ n_star k) (mem_univ i)
            have h4 := Finset.mul_prod_erase (univ.erase i) (fun k => q k ^ n_star k) (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)
            have hrest : ∏ k ∈ (univ.erase i).erase j, q k ^ c' k =
                ∏ k ∈ (univ.erase i).erase j, q k ^ n_star k := by
              apply Finset.prod_congr rfl; intro k hk
              have hkj : k ≠ j := (mem_erase.mp hk).1
              have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
              simp [c', hki, hkj]
            rw [← h1, ← h2, ← h3, ← h4, hrest]
            have hci : c' i = n_star i - 1 := by simp [c']
            have hcj : c' j = n_star j + 1 := by simp [c', Ne.symm hij]
            rw [hci, hcj, pow_succ]
            have hpi : q i ^ (n_star i - 1) * q i = q i ^ n_star i := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            linear_combination (∏ k ∈ (univ.erase i).erase j, q k ^ n_star k) * (q j ^ n_star j * q j) * hpi
          have hden1 : ∏ k : Fin (s + 1), ((c' k).factorial : ℝ) ≠ 0 :=
            (Finset.prod_pos fun k _ => by exact_mod_cast Nat.factorial_pos _).ne'
          have hden2 : ∏ k : Fin (s + 1), ((n_star k).factorial : ℝ) ≠ 0 :=
            (Finset.prod_pos fun k _ => by exact_mod_cast Nat.factorial_pos _).ne'
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
              div_eq_div_iff hden1 hden2]
          linear_combination (M.factorial : ℝ) * (((n_star j : ℝ) + 1) * (∏ k, ((n_star k).factorial : ℝ)) * hpow_rel -
            (∏ k, q k ^ n_star k) * q j * hfac_rel)
        have hmass_pos : 0 < mass n_star := by
          dsimp only [mass]
          exact mul_pos (div_pos (by exact_mod_cast Nat.factorial_pos M)
            (Finset.prod_pos fun k _ => by exact_mod_cast Nat.factorial_pos _))
            (Finset.prod_pos fun k _ => pow_pos (hq_pos k) _)
        nlinarith [mul_le_mul_of_nonneg_right hle (mul_nonneg (by positivity) (hq_pos i).le : 0 ≤ ((n_star j : ℝ) + 1) * q i)]
  -- Summing `htransfer i j` over `i` gives `M * q j ≤ n_star j + 1`, hence `n_star j ≥ M * q j / 2 ≥ 1`
  have hn_star_ge : ∀ j : Fin (s + 1), (M : ℝ) * q j / 2 ≤ (n_star j : ℝ) ∧ 1 ≤ n_star j := by
    intro j
    have hsum_tr := Finset.sum_le_sum (s := (univ : Finset (Fin (s + 1)))) (fun i _ => htransfer i j)
    rw [← Finset.sum_mul, ← Finset.mul_sum, hq_sum, mul_one] at hsum_tr
    have hsumR : (∑ i : Fin (s + 1), (n_star i : ℝ)) = (M : ℝ) := by exact_mod_cast hn_star_sum
    rw [hsumR] at hsum_tr
    have hM2 := hM j
    have hge1 : (1 : ℝ) ≤ (n_star j : ℝ) := by linarith
    exact ⟨by linarith, by exact_mod_cast hge1⟩
  -- Apply `lem_stirling_mult` to `n_star`!
  have hst := lem_stirling_mult n_star (fun i => (hn_star_ge i).2) q hq_pos hq_sum
  have hM_pos : (0 : ℝ) < M := by
    have := hM 0; have := hq_pos 0; nlinarith
  calc mass n ≤ mass n_star := hn_star_max n hn_mem
    _ ≤ (Real.exp 1 * Real.sqrt (M : ℝ) /
          ((Real.sqrt (2 * Real.pi)) ^ (s + 1) * ∏ i : Fin (s + 1), Real.sqrt (n_star i : ℝ))) *
        Real.exp (-(M : ℝ) * natKL (fun i => (n_star i : ℝ) / (M : ℝ)) q) := by
        simpa [mass, hn_star_sum] using hst.2.2
    _ ≤ Real.exp 1 * Real.sqrt (M : ℝ) /
          ((Real.sqrt (2 * Real.pi)) ^ (s + 1) * ∏ i : Fin (s + 1), Real.sqrt (n_star i : ℝ)) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hkl_nn : 0 ≤ natKL (fun i => (n_star i : ℝ) / (M : ℝ)) q := by
          simpa [hn_star_sum] using hst.1
        exact Real.exp_le_one_iff.mpr (by nlinarith)
    _ ≤ (Real.exp 1 * (Real.sqrt 2) ^ (s + 1) /
          ((Real.sqrt (2 * Real.pi)) ^ (s + 1) * ∏ i : Fin (s + 1), Real.sqrt (q i))) *
        (M : ℝ) ^ (-(s : ℝ) / 2) := by
        rw [mul_one]
        have hprod_ge : ((Real.sqrt (M : ℝ)) ^ (s + 1) * ∏ i : Fin (s + 1), Real.sqrt (q i)) /
            (Real.sqrt 2) ^ (s + 1) ≤ ∏ i : Fin (s + 1), Real.sqrt (n_star i : ℝ) := by
          have h1 : ∀ i : Fin (s + 1), Real.sqrt (M : ℝ) * Real.sqrt (q i) / Real.sqrt 2 ≤
              Real.sqrt (n_star i : ℝ) := by
            intro i
            rw [← Real.sqrt_mul hM_pos.le, ← Real.sqrt_div (mul_nonneg hM_pos.le (hq_pos i).le)]
            exact Real.sqrt_le_sqrt (hn_star_ge i).1
          have hprod : ∏ i : Fin (s + 1), (Real.sqrt (M : ℝ) * Real.sqrt (q i) / Real.sqrt 2) ≤
              ∏ i : Fin (s + 1), Real.sqrt (n_star i : ℝ) := by
            gcongr with i _
            exact h1 i
          rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin] at hprod
          exact hprod
        have hden_pos : 0 < (Real.sqrt (2 * Real.pi)) ^ (s + 1) *
            (((Real.sqrt (M : ℝ)) ^ (s + 1) * ∏ i : Fin (s + 1), Real.sqrt (q i)) / (Real.sqrt 2) ^ (s + 1)) := by
          have : 0 < ∏ i : Fin (s + 1), Real.sqrt (q i) :=
            Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hq_pos i)
          positivity
        have hstep := div_le_div_of_nonneg_left (by positivity : 0 ≤ Real.exp 1 * Real.sqrt (M : ℝ)) hden_pos
          (mul_le_mul_of_nonneg_left hprod_ge (by positivity))
        refine hstep.trans (le_of_eq ?_)
        have hpow_M : (Real.sqrt (M : ℝ)) / (Real.sqrt (M : ℝ)) ^ (s + 1) = (M : ℝ) ^ (-(s : ℝ) / 2) := by
          rw [pow_succ', div_mul_eq_div_div, div_self (Real.sqrt_pos.mpr hM_pos).ne', one_div,
              Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, ← Real.rpow_neg hM_pos.le]
          congr 1; ring
        have h2pi_ne : (Real.sqrt (2 * Real.pi)) ^ (s + 1) ≠ 0 := by positivity
        have hq_prod_ne : ∏ i : Fin (s + 1), Real.sqrt (q i) ≠ 0 :=
          (Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hq_pos i)).ne'
        have hM_sq_ne : (Real.sqrt (M : ℝ)) ^ (s + 1) ≠ 0 := by positivity
        have h2_ne : (Real.sqrt 2) ^ (s + 1) ≠ 0 := by positivity
        calc Real.exp 1 * Real.sqrt (M : ℝ) /
              ((Real.sqrt (2 * Real.pi)) ^ (s + 1) *
                ((Real.sqrt (M : ℝ)) ^ (s + 1) * (∏ i, Real.sqrt (q i)) / (Real.sqrt 2) ^ (s + 1)))
            = (Real.exp 1 * (Real.sqrt 2) ^ (s + 1) /
                ((Real.sqrt (2 * Real.pi)) ^ (s + 1) * ∏ i, Real.sqrt (q i))) *
              (Real.sqrt (M : ℝ) / (Real.sqrt (M : ℝ)) ^ (s + 1)) := by
              field_simp [h2pi_ne, hq_prod_ne, hM_sq_ne, h2_ne]
          _ = _ := by rw [hpow_M]

/-- **Lemma 6 (`lem:local-box`, Part 1)**: Uniform `O(m^{-s/2})` point-mass upper bound for
lattice sums `S_m = ∑_{k=1}^m φ(V_k)`. -/
theorem lem_local_box_upper {D : Type*} [Fintype D] [DecidableEq D]
    {Q : D → ℝ} (hQ : IsProbDist Q)
    {s h : ℕ} (hs : 1 ≤ s) (hh : 1 ≤ h)
    (φ : D → Fin s → ℤ)
    (v₀ : D) (v : Fin s → D)
    (hv_inj : Function.Injective v) (hv0_not : ∀ i, v i ≠ v₀)
    (hQv0 : 0 < Q v₀) (hQv : ∀ i, 0 < Q (v i))
    (hφ0 : φ v₀ = 0) (hφv : ∀ i j, φ (v i) j = if j = i then (h : ℤ) else 0) :
    ∃ C₁ > (0 : ℝ), ∀ (m : ℕ), 1 ≤ m → ∀ x : Fin s → ℤ,
      (∑ X : Fin m → D, if (fun i => ∑ k : Fin m, φ (X k) i) = x then ∏ k : Fin m, Q (X k) else 0)
        ≤ C₁ * (m : ℝ) ^ (-(s : ℝ) / 2) := by
  -- Define `v_all : Fin (s + 1) → D`, `A = range v_all`, `p_A = ∑_{a ∈ A} Q a`, `q i = Q(v_all i) / p_A`
  let v_all : Fin (s + 1) → D := Fin.cons v₀ v
  have hv_all_inj : Function.Injective v_all := by
    intro a b
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;> intro hab
    · rfl
    · exact absurd hab.symm (hv0_not j)
    · exact absurd hab (hv0_not i)
    · exact congr_arg Fin.succ (hv_inj hab)
  let A : Finset D := univ.image v_all
  let p_A : ℝ := ∑ a ∈ A, Q a
  have hpA_eq : p_A = ∑ i : Fin (s + 1), Q (v_all i) := Finset.sum_image fun a _ b _ h => hv_all_inj h
  have hpA_pos : 0 < p_A := by
    rw [hpA_eq]
    exact Finset.sum_pos (fun i _ => Fin.cases hQv0 hQv i) ⟨0, mem_univ 0⟩
  have hpA_le1 : p_A ≤ 1 := by
    rw [← hQ.2]; exact Finset.sum_le_univ_sum_of_nonneg hQ.1
  let q : Fin (s + 1) → ℝ := fun i => Q (v_all i) / p_A
  have hq_pos : ∀ i, 0 < q i := fun i => div_pos (Fin.cases hQv0 hQv i) hpA_pos
  have hq_sum : ∑ i : Fin (s + 1), q i = 1 := by
    unfold q; rw [← Finset.sum_div, ← hpA_eq, div_self hpA_pos.ne']
  let q_min : ℝ := univ.inf' univ_nonempty q
  have hq_min_pos : 0 < q_min := by rw [Finset.lt_inf'_iff]; intro i _; exact hq_pos i
  -- Constants for `M ≥ p_A * m / 2` mode bound and Hoeffding tail `exp(-p_A^2 m / 2) ≤ C_tail m^{-s/2}`
  let C_mode : ℝ := (Real.exp 1 * (Real.sqrt 2) ^ (s + 1) /
      ((Real.sqrt (2 * Real.pi)) ^ (s + 1) * ∏ i : Fin (s + 1), Real.sqrt (q i))) *
      (p_A / 2) ^ (-(s : ℝ) / 2)
  have hC_mode_pos : 0 < C_mode := by
    have : 0 < ∏ i : Fin (s + 1), Real.sqrt (q i) := Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hq_pos i)
    positivity
  -- Bound `exp(-p_A^2 m / 2) ≤ C_tail * m^{-s/2}` for all `m ≥ 1` using `u^s / s! ≤ exp u`
  let C_tail : ℝ := ((s.factorial : ℝ) * (2 / p_A ^ 2) ^ s)
  have htail_bound : ∀ m : ℕ, 1 ≤ m → Real.exp (-(p_A ^ 2 / 2) * (m : ℝ)) ≤ C_tail * (m : ℝ) ^ (-(s : ℝ) / 2) := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := by positivity
    have hu_nn : 0 ≤ (p_A ^ 2 / 2) * (m : ℝ) := by positivity
    have hexp_ge : ((p_A ^ 2 / 2) * (m : ℝ)) ^ s / (s.factorial : ℝ) ≤ Real.exp ((p_A ^ 2 / 2) * (m : ℝ)) :=
      Real.pow_div_factorial_le_exp _ hu_nn s
    have hinv : Real.exp (-(p_A ^ 2 / 2) * (m : ℝ)) = (Real.exp ((p_A ^ 2 / 2) * (m : ℝ)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv]
    have hpow_pos : 0 < ((p_A ^ 2 / 2) * (m : ℝ)) ^ s / (s.factorial : ℝ) := by positivity
    have hle1 : (Real.exp ((p_A ^ 2 / 2) * (m : ℝ)))⁻¹ ≤
        (((p_A ^ 2 / 2) * (m : ℝ)) ^ s / (s.factorial : ℝ))⁻¹ :=
      inv_anti₀ hpow_pos hexp_ge
    refine hle1.trans ?_
    have halg : (((p_A ^ 2 / 2) * (m : ℝ)) ^ s / (s.factorial : ℝ))⁻¹ = C_tail * (m : ℝ) ^ (-(s : ℝ)) := by
      dsimp only [C_tail]
      rw [inv_div, mul_pow, Real.rpow_neg hm_pos.le, Real.rpow_natCast, div_pow, div_pow]
      field_simp [hpA_pos.ne', hm_pos.ne']
    rw [halg]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm)
    linarith
  -- Absorb finitely many small `m < ⌈4 / (p_A * q_min)⌉` into `C_small`
  let m_thresh : ℕ := Nat.ceil (4 / (p_A * q_min)) + 1
  let C_small : ℝ := (m_thresh : ℝ) ^ ((s : ℝ) / 2)
  refine ⟨C_mode + C_tail + C_small + 1, by positivity, ?_⟩
  intro m hm x
  have hm_pos : (0 : ℝ) < m := by positivity
  by_cases hsmall : m < m_thresh
  · -- Trivial bound `Pr[S_m = x] ≤ 1 ≤ C_small * m^{-s/2}`
    have hle1 : (∑ X : Fin m → D, if (fun i => ∑ k : Fin m, φ (X k) i) = x then ∏ k : Fin m, Q (X k) else 0) ≤ 1 := by
      calc _ ≤ ∑ X : Fin m → D, ∏ k : Fin m, Q (X k) :=
            Finset.sum_le_sum fun X _ => by split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun k _ => hQ.1 _]
        _ = 1 := by
            have := Fintype.prod_sum (fun (_ : Fin m) (d : D) => Q d)
            rw [← this]; simp [hQ.2]
    have hm_le : (m : ℝ) ≤ (m_thresh : ℝ) := by exact_mod_cast hsmall.le
    have hpow_ge : (1 : ℝ) ≤ C_small * (m : ℝ) ^ (-(s : ℝ) / 2) := by
      dsimp only [C_small]
      have h1 : (m : ℝ) ^ ((s : ℝ) / 2) ≤ (m_thresh : ℝ) ^ ((s : ℝ) / 2) :=
        Real.rpow_le_rpow hm_pos.le hm_le (by positivity)
      have h2 : (m : ℝ) ^ ((s : ℝ) / 2) * (m : ℝ) ^ (-(s : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hm_pos, show (s : ℝ) / 2 + -(s : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      have hnn : 0 ≤ (m : ℝ) ^ (-(s : ℝ) / 2) := (Real.rpow_pos_of_pos hm_pos _).le
      nlinarith
    have hrpow_pos : 0 < (m : ℝ) ^ (-(s : ℝ) / 2) := Real.rpow_pos_of_pos hm_pos _
    have hC_tail_nn : 0 ≤ C_tail := by positivity
    nlinarith [hC_mode_pos, hC_tail_nn]
  · -- Large `m ≥ m_thresh`: split by `I(X) = {k | X k ∈ A}`
    push Not at hsmall
    have hm_ge_4 : 4 / (p_A * q_min) ≤ (m : ℝ) := by
      calc 4 / (p_A * q_min) ≤ (Nat.ceil (4 / (p_A * q_min)) : ℝ) := Nat.le_ceil _
        _ ≤ (m_thresh : ℝ) := by dsimp only [m_thresh]; push_cast; linarith
        _ ≤ (m : ℝ) := by exact_mod_cast hsmall
    -- Split sum into `|I(X)| < p_A * m / 2` (Hoeffding) and `|I(X)| ≥ p_A * m / 2` (mode bound)
    let predLow : (Fin m → D) → Prop := fun X => ((univ.filter fun k : Fin m => X k ∈ A).card : ℝ) < p_A * (m : ℝ) / 2
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin m → D)) predLow]
    -- Part A: Hoeffding bound on `predLow`
    have hpartA : (∑ X ∈ univ.filter predLow,
          if (fun i => ∑ k : Fin m, φ (X k) i) = x then ∏ k : Fin m, Q (X k) else 0) ≤
        C_tail * (m : ℝ) ^ (-(s : ℝ) / 2) := by
      have h1 : (∑ X ∈ univ.filter predLow,
            if (fun i => ∑ k : Fin m, φ (X k) i) = x then ∏ k : Fin m, Q (X k) else 0) ≤
          ∑ X : Fin m → D, if predLow X then ∏ k : Fin m, Q (X k) else 0 := by
        rw [← Finset.sum_filter (p := predLow)]
        apply Finset.sum_le_sum; intro X _
        split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun k _ => hQ.1 _]
      refine h1.trans ?_
      have hhoeff := hoeffding_prod_lower (m := m) (by omega)
        (fun _ : Fin m => Q) (fun _ => hQ)
        (fun (_ : Fin m) (d : D) => if d ∈ A then (1 : ℝ) else 0)
        (a := 0) (b := 1) (by norm_num)
        (fun _ d => by split_ifs <;> norm_num)
        (fun _ d => by split_ifs <;> norm_num)
        (t := p_A * (m : ℝ) / 2) (by positivity)
      have hmu : (∑ _k : Fin m, ∑ d : D, Q d * if d ∈ A then (1 : ℝ) else 0) = (m : ℝ) * p_A := by
        have h0 : ∑ d : D, Q d * (if d ∈ A then (1 : ℝ) else 0) = p_A := by
          dsimp only [p_A]
          simp_rw [mul_ite, mul_one, mul_zero]
          rw [← Finset.sum_filter]
          have : univ.filter (fun d : D => d ∈ A) = A := by ext d; simp
          rw [this]
        simp_rw [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hmu] at hhoeff
      have hexp_eq : -2 * (p_A * (m : ℝ) / 2) ^ 2 / ((m : ℝ) * (1 - 0) ^ 2) = -(p_A ^ 2 / 2) * (m : ℝ) := by
        field_simp [hm_pos.ne']; ring
      rw [hexp_eq] at hhoeff
      refine le_trans ?_ (hhoeff.trans (htail_bound m hm))
      apply Finset.sum_le_sum; intro X _
      have hnn : 0 ≤ ∏ k : Fin m, Q (X k) := Finset.prod_nonneg fun k _ => hQ.1 _
      split_ifs with hL hH
      · exact le_rfl
      · exfalso; apply hH
        have hsum_ind : ∑ k : Fin m, (if X k ∈ A then (1 : ℝ) else 0) =
            ((univ.filter fun k : Fin m => X k ∈ A).card : ℝ) := by
          rw [← Finset.sum_filter]; simp
        rw [hsum_ind]; dsimp only [predLow] at hL; linarith
      · exact hnn
      · exact le_rfl
    -- Part B: Conditional mode bound on `¬ predLow` (`|I(X)| ≥ p_A * m / 2`)
    have hpartB : (∑ X ∈ univ.filter (fun X => ¬ predLow X),
          if (fun i => ∑ k : Fin m, φ (X k) i) = x then ∏ k : Fin m, Q (X k) else 0) ≤
        C_mode * (m : ℝ) ^ (-(s : ℝ) / 2) := by
      -- Group by `I = univ.filter (fun k => X k ∈ A)` and `X_out : {k // k ∉ I} → {d // d ∉ A}`
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := univ.filter (fun X : Fin m → D => ¬ predLow X))
        (t := (univ : Finset (Finset (Fin m))).filter fun I => p_A * (m : ℝ) / 2 ≤ (I.card : ℝ))
        (g := fun X : Fin m → D => univ.filter fun k : Fin m => X k ∈ A)
        (fun X hX => mem_filter.mpr ⟨mem_univ _, not_lt.mp (mem_filter.mp hX).2⟩)]
      have hper_I : ∀ I ∈ (univ : Finset (Finset (Fin m))).filter fun I => p_A * (m : ℝ) / 2 ≤ (I.card : ℝ),
          (∑ X ∈ (univ.filter fun X : Fin m → D => ¬ predLow X).filter
              (fun X => (univ.filter fun k : Fin m => X k ∈ A) = I),
            if (fun i => ∑ k : Fin m, φ (X k) i) = x then ∏ k : Fin m, Q (X k) else 0) ≤
          (C_mode * (m : ℝ) ^ (-(s : ℝ) / 2)) *
            (∑ X ∈ univ.filter (fun X : Fin m → D => (univ.filter fun k : Fin m => X k ∈ A) = I),
              ∏ k : Fin m, Q (X k)) := by
        intro I hI
        have hI_ge : p_A * (m : ℝ) / 2 ≤ (I.card : ℝ) := (mem_filter.mp hI).2
        have hI_pos : (0 : ℝ) < I.card := lt_of_lt_of_le (by positivity) hI_ge
        -- Notice `M = I.card` satisfies `2 ≤ M * q i` for all `i`!
        have hMq : ∀ i : Fin (s + 1), 2 ≤ (I.card : ℝ) * q i := by
          intro i
          have hqi : q_min ≤ q i := Finset.inf'_le q (mem_univ i)
          have h1 : 4 ≤ (m : ℝ) * (p_A * q_min) := (div_le_iff₀ (mul_pos hpA_pos hq_min_pos)).mp hm_ge_4
          have h2 : (p_A * (m : ℝ) / 2) * q_min ≤ (I.card : ℝ) * q i :=
            mul_le_mul hI_ge hqi hq_min_pos.le hI_pos.le
          linarith
        -- Bijection `{X : Fin m → D | {k | X k ∈ A} = I} ≃ ({k // k ∉ I} → {d // d ∉ A}) × ({k // k ∈ I} → Fin (s + 1))`
        let merge : ({k : Fin m // k ∉ I} → {d : D // d ∉ A}) × ({k : Fin m // k ∈ I} → Fin (s + 1)) →
            (Fin m → D) := fun p k =>
          if hk : k ∈ I then v_all (p.2 ⟨k, hk⟩) else (p.1 ⟨k, hk⟩).1
        have hmerge_mem : ∀ p, (univ.filter fun k : Fin m => merge p k ∈ A) = I := by
          intro p; ext k; simp only [mem_filter, mem_univ, true_and, merge]
          by_cases hk : k ∈ I
          · simp [hk, A]
          · simp [hk, (p.1 ⟨k, hk⟩).2]
        have hmerge_inj : Function.Injective merge := by
          intro p₁ p₂ heq
          refine Prod.ext (funext fun ⟨k, hk⟩ => Subtype.ext ?_) (funext fun ⟨k, hk⟩ => hv_all_inj ?_)
          · have := congr_fun heq k; simpa [merge, hk] using this
          · have := congr_fun heq k; simpa [merge, hk] using this
        have hmerge_surj : ∀ X : Fin m → D, (univ.filter fun k : Fin m => X k ∈ A) = I →
            ∃ p, merge p = X := by
          intro X hX
          have hnotI : ∀ k : {k : Fin m // k ∉ I}, X k.1 ∉ A := by
            intro k hA
            have hk_mem : k.1 ∈ univ.filter (fun k : Fin m => X k ∈ A) := mem_filter.mpr ⟨mem_univ _, hA⟩
            rw [hX] at hk_mem
            exact k.2 hk_mem
          have hinI : ∀ k : {k : Fin m // k ∈ I}, ∃ i : Fin (s + 1), v_all i = X k.1 := by
            intro k
            have hk_mem : k.1 ∈ univ.filter (fun k : Fin m => X k ∈ A) := by rw [hX]; exact k.2
            have hA : X k.1 ∈ A := (mem_filter.mp hk_mem).2
            rcases mem_image.mp hA with ⟨i, _, hi⟩
            exact ⟨i, hi⟩
          refine ⟨(fun k => ⟨X k.1, hnotI k⟩, fun k => Classical.choose (hinI k)), ?_⟩
          funext k; dsimp only [merge]
          split_ifs with hk
          · exact Classical.choose_spec (hinI ⟨k, hk⟩)
          · rfl
        have hprod_split : ∀ p, ∏ k : Fin m, Q (merge p k) =
            (∏ k : {k : Fin m // k ∉ I}, Q (p.1 k).1) * p_A ^ I.card *
              (∏ k : {k : Fin m // k ∈ I}, q (p.2 k)) := by
          intro p
          rw [← Finset.prod_filter_mul_prod_filter_not (univ : Finset (Fin m)) (fun k => k ∈ I)]
          have h1 : ∏ k ∈ univ.filter (fun k : Fin m => k ∈ I), Q (merge p k) =
              p_A ^ I.card * ∏ k : {k : Fin m // k ∈ I}, q (p.2 k) := by
            have hbij : ∏ k ∈ univ.filter (fun k : Fin m => k ∈ I), Q (merge p k) =
                ∏ k : {k : Fin m // k ∈ I}, (p_A * q (p.2 k)) := by
              symm
              refine Finset.prod_nbij (fun k : {k : Fin m // k ∈ I} => k.1) ?_ ?_ ?_ ?_
              · intro k _; simp [k.2]
              · intro a _ b _ h; exact Subtype.ext h
              · intro k hk
                simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hk
                exact ⟨⟨k, hk⟩, mem_univ _, rfl⟩
              · intro k _
                simp only [merge, k.2, ↓reduceDIte, q]
                rw [mul_div_cancel₀ _ hpA_pos.ne']
            rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
          have h2 : ∏ k ∈ univ.filter (fun k : Fin m => k ∉ I), Q (merge p k) =
              ∏ k : {k : Fin m // k ∉ I}, Q (p.1 k).1 := by
            symm
            refine Finset.prod_nbij (fun k : {k : Fin m // k ∉ I} => k.1) ?_ ?_ ?_ ?_
            · intro k _; simp [k.2]
            · intro a _ b _ h; exact Subtype.ext h
            · intro k hk
              simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hk
              exact ⟨⟨k, hk⟩, mem_univ _, rfl⟩
            · intro k _; simp [merge, k.2]
          rw [h1, h2]; ring
        -- Rewrite both LHS and RHS via `merge`
        have hlhs_filt : (univ.filter fun X : Fin m → D => ¬ predLow X).filter
            (fun X => (univ.filter fun k : Fin m => X k ∈ A) = I) =
            univ.filter (fun X : Fin m → D => (univ.filter fun k : Fin m => X k ∈ A) = I) := by
          ext X; simp only [mem_filter, mem_univ, true_and, predLow, not_lt]
          exact ⟨fun h => h.2, fun h => ⟨by rwa [h], h⟩⟩
        rw [hlhs_filt]
        have hsum_via_merge : ∀ F : (Fin m → D) → ℝ,
            (∑ X ∈ univ.filter (fun X : Fin m → D => (univ.filter fun k : Fin m => X k ∈ A) = I), F X) =
            ∑ X_out : {k : Fin m // k ∉ I} → {d : D // d ∉ A},
              ∑ X_in : {k : Fin m // k ∈ I} → Fin (s + 1), F (merge (X_out, X_in)) := by
          intro F
          rw [← Fintype.sum_prod_type (f := fun p => F (merge p))]
          symm
          refine Finset.sum_nbij merge ?_ ?_ ?_ ?_
          · intro p _; exact mem_filter.mpr ⟨mem_univ _, hmerge_mem p⟩
          · intro p₁ _ p₂ _ h; exact hmerge_inj h
          · intro X hX
            simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hX
            obtain ⟨p, hp⟩ := hmerge_surj X hX
            exact ⟨p, mem_univ _, hp⟩
          · intro _ _; rfl
        rw [hsum_via_merge, hsum_via_merge, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro X_out _
        simp_rw [hprod_split, Finset.mul_sum]
        -- Factor out `c_out = (∏ Q(X_out)) * p_A^|I| ≥ 0`
        let c_out : ℝ := (∏ k : {k : Fin m // k ∉ I}, Q (X_out k).1) * p_A ^ I.card
        have hc_out_nn : 0 ≤ c_out := mul_nonneg (Finset.prod_nonneg fun k _ => hQ.1 _) (pow_nonneg hpA_pos.le _)
        have hrhs_in : ∑ X_in : {k : Fin m // k ∈ I} → Fin (s + 1),
            C_mode * (m : ℝ) ^ (-(s : ℝ) / 2) * (c_out * ∏ k, q (X_in k)) =
            c_out * (C_mode * (m : ℝ) ^ (-(s : ℝ) / 2)) := by
          have h1 : ∀ X_in : {k : Fin m // k ∈ I} → Fin (s + 1),
              C_mode * (m : ℝ) ^ (-(s : ℝ) / 2) * (c_out * ∏ k, q (X_in k)) =
              (c_out * (C_mode * (m : ℝ) ^ (-(s : ℝ) / 2))) * ∏ k, q (X_in k) := fun _ => by ring
          simp_rw [h1, ← Finset.mul_sum]
          have htot : ∑ X_in : {k : Fin m // k ∈ I} → Fin (s + 1), ∏ k, q (X_in k) = 1 := by
            have := Fintype.prod_sum (fun (_ : {k : Fin m // k ∈ I}) (i : Fin (s + 1)) => q i)
            rw [← this]; simp [hq_sum]
          rw [htot, mul_one]
        rw [hrhs_in]
        have hlhs_in : ∑ X_in : {k : Fin m // k ∈ I} → Fin (s + 1),
            (if (fun i => ∑ k : Fin m, φ (merge (X_out, X_in) k) i) = x then c_out * ∏ k, q (X_in k) else 0) =
            c_out * ∑ X_in : {k : Fin m // k ∈ I} → Fin (s + 1),
              if (fun i => ∑ k : Fin m, φ (merge (X_out, X_in) k) i) = x then ∏ k, q (X_in k) else 0 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; split_ifs <;> ring
        rw [hlhs_in]
        apply mul_le_mul_of_nonneg_left _ hc_out_nn
        -- For fixed `X_out`, `S_m(merge (X_out, X_in)) = x` fixes the count vector `n : Fin (s + 1) → ℕ` UNIQUELY!
        by_cases hex : ∃ X_in : {k : Fin m // k ∈ I} → Fin (s + 1),
            (fun i => ∑ k : Fin m, φ (merge (X_out, X_in) k) i) = x
        · obtain ⟨X_in0, hX_in0⟩ := hex
          let n0 : Fin (s + 1) → ℕ := fun idx => (univ.filter fun k : {k : Fin m // k ∈ I} => X_in0 k = idx).card
          have hn0_sum : ∑ idx : Fin (s + 1), n0 idx = Fintype.card {k : Fin m // k ∈ I} := by
            simpa [n0] using (Finset.card_eq_sum_card_fiberwise (f := X_in0)
              (s := (univ : Finset {k : Fin m // k ∈ I})) (t := (univ : Finset (Fin (s + 1))))
              (fun _ _ => mem_univ _)).symm
          -- Every `X_in` giving `S_m = x` has the EXACT same count vector `n0`!
          have hsame_counts : ∀ X_in : {k : Fin m // k ∈ I} → Fin (s + 1),
              (fun i => ∑ k : Fin m, φ (merge (X_out, X_in) k) i) = x →
              ∀ idx : Fin (s + 1), (univ.filter fun k : {k : Fin m // k ∈ I} => X_in k = idx).card = n0 idx := by
            intro X_in hX_in
            -- Compute `∑ k ∈ I, φ (v_all (X_in k)) i = h * |{k ∈ I | X_in k = i.succ}|`
            have hsum_in : ∀ (f : {k : Fin m // k ∈ I} → Fin (s + 1)) (i : Fin s),
                ∑ k : Fin m, φ (merge (X_out, f) k) i =
                (∑ k : {k : Fin m // k ∉ I}, φ (X_out k).1 i) +
                  (h : ℤ) * ((univ.filter fun k : {k : Fin m // k ∈ I} => f k = i.succ).card : ℤ) := by
              intro f i
              rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin m)) (fun k => k ∈ I)]
              rw [add_comm]
              congr 1
              · symm
                refine Finset.sum_nbij (fun k : {k : Fin m // k ∉ I} => k.1) ?_ ?_ ?_ ?_
                · intro k _; simp [k.2]
                · intro a _ b _ h; exact Subtype.ext h
                · intro k hk
                  simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hk
                  exact ⟨⟨k, hk⟩, mem_univ _, rfl⟩
                · intro k _; simp [merge, k.2]
              · have hbij : ∑ k ∈ univ.filter (fun k : Fin m => k ∈ I), φ (merge (X_out, f) k) i =
                    ∑ k : {k : Fin m // k ∈ I}, if f k = i.succ then (h : ℤ) else 0 := by
                  symm
                  refine Finset.sum_nbij (fun k : {k : Fin m // k ∈ I} => k.1) ?_ ?_ ?_ ?_
                  · intro k _; simp [k.2]
                  · intro a _ b _ h; exact Subtype.ext h
                  · intro k hk
                    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hk
                    exact ⟨⟨k, hk⟩, mem_univ _, rfl⟩
                  · intro k _
                    simp only [merge, k.2, ↓reduceDIte]
                    generalize f k = u
                    refine Fin.cases ?_ (fun j => ?_) u
                    · simp [v_all, hφ0, (Fin.succ_ne_zero i).symm]
                    · simp only [v_all, Fin.cons_succ, hφv j i]
                      by_cases hji : j = i
                      · subst hji; simp
                      · have : j.succ ≠ i.succ := fun heq => hji (Fin.succ_injective _ heq)
                        simp [hji, Ne.symm hji, this]
                rw [hbij, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            have hsucc : ∀ i : Fin s,
                (univ.filter fun k : {k : Fin m // k ∈ I} => X_in k = i.succ).card = n0 i.succ := by
              intro i
              have h1 := congr_fun (hX_in.trans hX_in0.symm) i
              rw [hsum_in X_in i, hsum_in X_in0 i] at h1
              have h2 : (h : ℤ) * ((univ.filter fun k : {k : Fin m // k ∈ I} => X_in k = i.succ).card : ℤ) =
                  (h : ℤ) * (n0 i.succ : ℤ) := add_left_cancel h1
              have hh_ne : (h : ℤ) ≠ 0 := by omega
              exact_mod_cast mul_left_cancel₀ hh_ne h2
            intro idx
            refine Fin.cases ?_ hsucc idx
            have htot1 : ∑ idx : Fin (s + 1), (univ.filter fun k : {k : Fin m // k ∈ I} => X_in k = idx).card =
                Fintype.card {k : Fin m // k ∈ I} := by
              simpa using (Finset.card_eq_sum_card_fiberwise (f := X_in)
                (s := (univ : Finset {k : Fin m // k ∈ I})) (t := (univ : Finset (Fin (s + 1))))
                (fun _ _ => mem_univ _)).symm
            rw [Fin.sum_univ_succ] at htot1 hn0_sum
            simp_rw [hsucc] at htot1
            omega
          -- Bound by `multinomial_prob_eq` + `multinomial_mode_upper`!
          have hle_mult : (∑ X_in : {k : Fin m // k ∈ I} → Fin (s + 1),
                if (fun i => ∑ k : Fin m, φ (merge (X_out, X_in) k) i) = x then ∏ k, q (X_in k) else 0) ≤
              ∑ X_in ∈ univ.filter (fun f : {k : Fin m // k ∈ I} → Fin (s + 1) =>
                ∀ idx : Fin (s + 1), (univ.filter fun k => f k = idx).card = n0 idx), ∏ k, q (X_in k) := by
            rw [← Finset.sum_filter]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro f hf; exact mem_filter.mpr ⟨mem_univ _, hsame_counts f (mem_filter.mp hf).2⟩
            · intro f _ _; exact Finset.prod_nonneg fun k _ => (hq_pos _).le
          refine hle_mult.trans ?_
          rw [multinomial_prob_eq q n0 hn0_sum]
          have hcardI : Fintype.card {k : Fin m // k ∈ I} = I.card := Fintype.card_coe I
          rw [hcardI]
          have hmode := multinomial_mode_upper hs q hq_pos hq_sum hMq n0 (hcardI ▸ hn0_sum)
          refine hmode.trans ?_
          dsimp only [C_mode]
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (by
            have : 0 < ∏ i : Fin (s + 1), Real.sqrt (q i) :=
              Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hq_pos i)
            positivity)
          have hrpow : (p_A / 2) ^ (-(s : ℝ) / 2) * (m : ℝ) ^ (-(s : ℝ) / 2) =
              (p_A * (m : ℝ) / 2) ^ (-(s : ℝ) / 2) := by
            rw [← Real.mul_rpow (by positivity) hm_pos.le]; congr 1; ring
          rw [hrpow]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hI_ge (by have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; linarith)
        · -- No `X_in` hits `x`, so LHS = `0 ≤ C_mode * m^{-s/2}`
          push Not at hex
          have hzero : ∑ X_in : {k : Fin m // k ∈ I} → Fin (s + 1),
              (if (fun i => ∑ k : Fin m, φ (merge (X_out, X_in) k) i) = x then ∏ k, q (X_in k) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro X_in _; simp [hex X_in]
          rw [hzero]; positivity
      calc _ ≤ ∑ I ∈ (univ : Finset (Finset (Fin m))).filter (fun I => p_A * (m : ℝ) / 2 ≤ (I.card : ℝ)),
              (C_mode * (m : ℝ) ^ (-(s : ℝ) / 2)) *
                (∑ X ∈ univ.filter (fun X : Fin m → D => (univ.filter fun k : Fin m => X k ∈ A) = I),
                  ∏ k : Fin m, Q (X k)) := Finset.sum_le_sum hper_I
        _ = (C_mode * (m : ℝ) ^ (-(s : ℝ) / 2)) *
              ∑ I ∈ (univ : Finset (Finset (Fin m))).filter (fun I => p_A * (m : ℝ) / 2 ≤ (I.card : ℝ)),
                ∑ X ∈ univ.filter (fun X : Fin m → D => (univ.filter fun k : Fin m => X k ∈ A) = I),
                  ∏ k : Fin m, Q (X k) := by rw [← Finset.mul_sum]
        _ ≤ (C_mode * (m : ℝ) ^ (-(s : ℝ) / 2)) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hle_all : ∑ I ∈ (univ : Finset (Finset (Fin m))).filter (fun I => p_A * (m : ℝ) / 2 ≤ (I.card : ℝ)),
                  ∑ X ∈ univ.filter (fun X : Fin m → D => (univ.filter fun k : Fin m => X k ∈ A) = I),
                    ∏ k : Fin m, Q (X k) ≤
                ∑ I : Finset (Fin m),
                  ∑ X ∈ univ.filter (fun X : Fin m → D => (univ.filter fun k : Fin m => X k ∈ A) = I),
                    ∏ k : Fin m, Q (X k) :=
              Finset.sum_le_univ_sum_of_nonneg fun I =>
                Finset.sum_nonneg fun X _ => Finset.prod_nonneg fun k _ => hQ.1 _
            refine hle_all.trans (le_of_eq ?_)
            rw [Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin m → D)))
              (t := (univ : Finset (Finset (Fin m))))
              (g := fun X : Fin m → D => univ.filter fun k : Fin m => X k ∈ A) (fun _ _ => mem_univ _)]
            have := Fintype.prod_sum (fun (_ : Fin m) (d : D) => Q d)
            rw [← this]; simp [hQ.2]
        _ = C_mode * (m : ℝ) ^ (-(s : ℝ) / 2) := mul_one _
    have hrpow_pos : 0 < (m : ℝ) ^ (-(s : ℝ) / 2) := Real.rpow_pos_of_pos hm_pos _
    have hC_small_nn : 0 ≤ C_small := by positivity
    nlinarith [hpartA, hpartB, hC_small_nn]

/-- Multinomial lower bound near the mean: if `n : Fin (s + 1) → ℕ` sums to `M`,
`M q_i / 2 ≤ n_i ≤ 2 M q_i`, `1 ≤ n_i`, and `|n_i - M q_i| ≤ K * √M`, then
`(M! / ∏ n_i!) * ∏ q_i^{n_i} ≥ c * M^{-s/2}` for an explicit `c > 0` depending only on `q, K`. -/
lemma multinomial_near_mean_lower {s : ℕ} (hs : 1 ≤ s)
    (q : Fin (s + 1) → ℝ) (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i, q i = 1)
    {K : ℝ} (hK : 0 ≤ K) {M : ℕ} (hM_pos : 1 ≤ M)
    (n : Fin (s + 1) → ℕ) (hn_sum : ∑ i : Fin (s + 1), n i = M)
    (hn_ge1 : ∀ i, 1 ≤ n i)
    (hn_hi : ∀ i, (n i : ℝ) ≤ 2 * (M : ℝ) * q i)
    (hn_dev : ∀ i, |(n i : ℝ) - (M : ℝ) * q i| ≤ K * Real.sqrt (M : ℝ)) :
    (Real.sqrt (2 * Real.pi) /
        (Real.exp 1 ^ (s + 1) * (Real.sqrt 2) ^ (s + 1) * ∏ i : Fin (s + 1), Real.sqrt (q i))) *
      Real.exp (-(∑ i : Fin (s + 1), K ^ 2 / q i)) * (M : ℝ) ^ (-(s : ℝ) / 2)
      ≤ ((M.factorial : ℝ) / ∏ i : Fin (s + 1), ((n i).factorial : ℝ)) * ∏ i : Fin (s + 1), q i ^ n i := by
  have hMR : (0 : ℝ) < M := by positivity
  have hst := (lem_stirling_mult n hn_ge1 q hq_pos hq_sum).2.1
  rw [hn_sum] at hst
  -- Bound `M * natKL qhat q ≤ ∑ i, K^2 / q_i` using `mul_log_div_le_quad`
  have hKL_bound : (M : ℝ) * natKL (fun i => (n i : ℝ) / (M : ℝ)) q ≤ ∑ i : Fin (s + 1), K ^ 2 / q i := by
    unfold natKL
    rw [Finset.mul_sum]
    have hterm : ∀ i : Fin (s + 1),
        (M : ℝ) * ((n i : ℝ) / (M : ℝ) * Real.log ((n i : ℝ) / (M : ℝ) / q i)) ≤
        ((n i : ℝ) - (M : ℝ) * q i) + ((n i : ℝ) - (M : ℝ) * q i) ^ 2 / ((M : ℝ) * q i) := by
      intro i
      have hni : (0 : ℝ) < n i := by have := hn_ge1 i; positivity
      have hMqi : 0 < (M : ℝ) * q i := mul_pos hMR (hq_pos i)
      have hrew : (M : ℝ) * ((n i : ℝ) / (M : ℝ) * Real.log ((n i : ℝ) / (M : ℝ) / q i)) =
          (n i : ℝ) * Real.log ((n i : ℝ) / ((M : ℝ) * q i)) := by
        rw [div_div, ← mul_assoc, mul_div_cancel₀ _ hMR.ne']
      rw [hrew]
      exact mul_log_div_le_quad hni hMqi
    calc ∑ i : Fin (s + 1), (M : ℝ) * ((n i : ℝ) / (M : ℝ) * Real.log ((n i : ℝ) / (M : ℝ) / q i))
        ≤ ∑ i : Fin (s + 1), (((n i : ℝ) - (M : ℝ) * q i) +
            ((n i : ℝ) - (M : ℝ) * q i) ^ 2 / ((M : ℝ) * q i)) := Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i : Fin (s + 1), ((n i : ℝ) - (M : ℝ) * q i)) +
          ∑ i : Fin (s + 1), ((n i : ℝ) - (M : ℝ) * q i) ^ 2 / ((M : ℝ) * q i) := Finset.sum_add_distrib
      _ = ∑ i : Fin (s + 1), ((n i : ℝ) - (M : ℝ) * q i) ^ 2 / ((M : ℝ) * q i) := by
          have h0 : ∑ i : Fin (s + 1), ((n i : ℝ) - (M : ℝ) * q i) = 0 := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq_sum, mul_one]
            have : (∑ i : Fin (s + 1), (n i : ℝ)) = (M : ℝ) := by exact_mod_cast hn_sum
            linarith
          rw [h0, zero_add]
      _ ≤ ∑ i : Fin (s + 1), K ^ 2 / q i := by
          apply Finset.sum_le_sum
          intro i _
          have hsq : ((n i : ℝ) - (M : ℝ) * q i) ^ 2 ≤ K ^ 2 * (M : ℝ) := by
            calc ((n i : ℝ) - (M : ℝ) * q i) ^ 2 = |(n i : ℝ) - (M : ℝ) * q i| ^ 2 := (sq_abs _).symm
              _ ≤ (K * Real.sqrt (M : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hn_dev i) 2
              _ = K ^ 2 * (M : ℝ) := by rw [mul_pow, Real.sq_sqrt hMR.le]
          calc ((n i : ℝ) - (M : ℝ) * q i) ^ 2 / ((M : ℝ) * q i)
              ≤ (K ^ 2 * (M : ℝ)) / ((M : ℝ) * q i) := div_le_div_of_nonneg_right hsq (mul_nonneg hMR.le (hq_pos i).le)
            _ = K ^ 2 / q i := by field_simp [hMR.ne', (hq_pos i).ne']
  -- Bound `∏ √(n_i) ≤ (√2)^{s+1} * (√M)^{s+1} * ∏ √q_i`
  have hprod_le : ∏ i : Fin (s + 1), Real.sqrt (n i : ℝ) ≤
      (Real.sqrt 2) ^ (s + 1) * (Real.sqrt (M : ℝ)) ^ (s + 1) * ∏ i : Fin (s + 1), Real.sqrt (q i) := by
    have h1 : ∀ i : Fin (s + 1), Real.sqrt (n i : ℝ) ≤ Real.sqrt 2 * Real.sqrt (M : ℝ) * Real.sqrt (q i) := by
      intro i
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ))]
      exact Real.sqrt_le_sqrt (hn_hi i)
    calc ∏ i : Fin (s + 1), Real.sqrt (n i : ℝ)
        ≤ ∏ i : Fin (s + 1), (Real.sqrt 2 * Real.sqrt (M : ℝ) * Real.sqrt (q i)) := by
          gcongr with i _; exact h1 i
      _ = (Real.sqrt 2) ^ (s + 1) * (Real.sqrt (M : ℝ)) ^ (s + 1) * ∏ i : Fin (s + 1), Real.sqrt (q i) := by
          simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine le_trans ?_ hst
  have hexp_ge : Real.exp (-(∑ i : Fin (s + 1), K ^ 2 / q i)) ≤
      Real.exp (-(M : ℝ) * natKL (fun i => (n i : ℝ) / (M : ℝ)) q) :=
    Real.exp_le_exp.mpr (by linarith)
  have hq_prod_pos : 0 < ∏ i : Fin (s + 1), Real.sqrt (q i) :=
    Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hq_pos i)
  have hn_prod_pos : 0 < ∏ i : Fin (s + 1), Real.sqrt (n i : ℝ) :=
    Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (by have := hn_ge1 i; positivity)
  have hfrac_ge : Real.sqrt (2 * Real.pi * (M : ℝ)) /
        (Real.exp 1 ^ (s + 1) * ((Real.sqrt 2) ^ (s + 1) * (Real.sqrt (M : ℝ)) ^ (s + 1) *
          ∏ i : Fin (s + 1), Real.sqrt (q i))) ≤
      Real.sqrt (2 * Real.pi * (M : ℝ)) /
        (Real.exp 1 ^ (s + 1) * ∏ i : Fin (s + 1), Real.sqrt (n i : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hprod_le (by positivity))
  have hrew : Real.sqrt (2 * Real.pi * (M : ℝ)) /
      (Real.exp 1 ^ (s + 1) * ((Real.sqrt 2) ^ (s + 1) * (Real.sqrt (M : ℝ)) ^ (s + 1) *
        ∏ i : Fin (s + 1), Real.sqrt (q i))) =
      (Real.sqrt (2 * Real.pi) /
        (Real.exp 1 ^ (s + 1) * (Real.sqrt 2) ^ (s + 1) * ∏ i : Fin (s + 1), Real.sqrt (q i))) *
        (M : ℝ) ^ (-(s : ℝ) / 2) := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hpow_M : Real.sqrt (M : ℝ) / (Real.sqrt (M : ℝ)) ^ (s + 1) = (M : ℝ) ^ (-(s : ℝ) / 2) := by
      rw [pow_succ', div_mul_eq_div_div, div_self (Real.sqrt_pos.mpr hMR).ne', one_div,
          Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hMR.le, ← Real.rpow_neg hMR.le]
      congr 1; ring
    rw [← hpow_M]
    have h1 : Real.exp 1 ^ (s + 1) ≠ 0 := by positivity
    have h2 : (Real.sqrt 2) ^ (s + 1) ≠ 0 := by positivity
    have h3 : (Real.sqrt (M : ℝ)) ^ (s + 1) ≠ 0 := by positivity
    field_simp [h1, h2, h3, hq_prod_pos.ne']
  have hcomm : (Real.sqrt (2 * Real.pi) /
        (Real.exp 1 ^ (s + 1) * (Real.sqrt 2) ^ (s + 1) * ∏ i : Fin (s + 1), Real.sqrt (q i))) *
      Real.exp (-(∑ i : Fin (s + 1), K ^ 2 / q i)) * (M : ℝ) ^ (-(s : ℝ) / 2) =
      ((Real.sqrt (2 * Real.pi) /
        (Real.exp 1 ^ (s + 1) * (Real.sqrt 2) ^ (s + 1) * ∏ i : Fin (s + 1), Real.sqrt (q i))) *
        (M : ℝ) ^ (-(s : ℝ) / 2)) * Real.exp (-(∑ i : Fin (s + 1), K ^ 2 / q i)) := by ring
  rw [hcomm, ← hrew]
  exact mul_le_mul hfrac_ge hexp_ge (Real.exp_pos _).le (by positivity)

set_option maxHeartbeats 1600000 in
/-- **Lemma 6 (`lem:local-box`, Part 2)**: Uniform `Ω(m^{-s/2})` lattice-box lower bound with
typicality constraint `d_TV(P̂_m, Q) ≤ δ`. -/
theorem lem_local_box_lower {D : Type*} [Fintype D] [DecidableEq D]
    {Q : D → ℝ} (hQ : IsProbDist Q)
    {s h : ℕ} (hs : 1 ≤ s) (hh : 1 ≤ h)
    (φ : D → Fin s → ℤ)
    (v₀ : D) (v : Fin s → D)
    (hv_inj : Function.Injective v) (hv0_not : ∀ i, v i ≠ v₀)
    (hQv0 : 0 < Q v₀) (hQv : ∀ i, 0 < Q (v i))
    (hφ0 : φ v₀ = 0) (hφv : ∀ i j, φ (v i) j = if j = i then (h : ℤ) else 0)
    {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    let μ : Fin s → ℝ := fun i => ∑ d : D, Q d * (φ d i : ℝ)
    ∃ C₂ > (0 : ℝ), ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ y : Fin s → ℝ,
      (∀ i : Fin s, |y i - (m : ℝ) * μ i| ≤ B) →
      C₂ * (m : ℝ) ^ (-(s : ℝ) / 2) ≤
        ∑ X : Fin m → D,
          if (∀ i : Fin s, y i - (h : ℝ) ≤ ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) ∧
                ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) < y i) ∧
              tvDist (empDist X) Q ≤ δ
          then ∏ k : Fin m, Q (X k) else 0 := by
  intro μ
  let v_all : Fin (s + 1) → D := Fin.cons v₀ v
  have hv_all_inj : Function.Injective v_all := by
    intro a b
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;> intro hab
    · rfl
    · exact absurd hab.symm (hv0_not j)
    · exact absurd hab (hv0_not i)
    · exact congr_arg Fin.succ (hv_inj hab)
  let A : Finset D := univ.image v_all
  let p_A : ℝ := ∑ a ∈ A, Q a
  have hpA_eq : p_A = ∑ i : Fin (s + 1), Q (v_all i) := Finset.sum_image fun a _ b _ h => hv_all_inj h
  have hpA_pos : 0 < p_A := by
    rw [hpA_eq]; exact Finset.sum_pos (fun i _ => Fin.cases hQv0 hQv i) ⟨0, mem_univ 0⟩
  let q : Fin (s + 1) → ℝ := fun i => Q (v_all i) / p_A
  have hq_pos : ∀ i, 0 < q i := fun i => div_pos (Fin.cases hQv0 hQv i) hpA_pos
  have hq_sum : ∑ i : Fin (s + 1), q i = 1 := by
    unfold q; rw [← Finset.sum_div, ← hpA_eq, div_self hpA_pos.ne']
  let q_min : ℝ := univ.inf' univ_nonempty q
  have hq_min_pos : 0 < q_min := by rw [Finset.lt_inf'_iff]; intro i _; exact hq_pos i
  -- Bound `|φ d i| ≤ Φ_max` for all `d, i`
  let Φ_max : ℝ := 1 + ∑ d : D, ∑ i : Fin s, |(φ d i : ℝ)|
  have hΦ_pos : 0 < Φ_max := by
    have : 0 ≤ ∑ d : D, ∑ i : Fin s, |(φ d i : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hφ_le : ∀ (d : D) (i : Fin s), |(φ d i : ℝ)| ≤ Φ_max := by
    intro d i
    have h1 : |(φ d i : ℝ)| ≤ ∑ j : Fin s, |(φ d j : ℝ)| :=
      Finset.single_le_sum (f := fun j => |(φ d j : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ i)
    have h2 : ∑ j : Fin s, |(φ d j : ℝ)| ≤ ∑ a : D, ∑ j : Fin s, |(φ a j : ℝ)| :=
      Finset.single_le_sum (f := fun a => ∑ j : Fin s, |(φ a j : ℝ)|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ d)
    linarith
  -- Choose `K₁ > 0` so Hoeffding bound `2 * s * exp(-K₁^2 / (2 * Φ_max^2)) < 1/4`
  let K₁ : ℝ := Φ_max * Real.sqrt (2 * Real.log (8 * (s : ℝ) + 1)) + 1
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₁_tail : 2 * (s : ℝ) * Real.exp (- 2 * K₁ ^ 2 / (2 * Φ_max) ^ 2) < 1 / 4 := by
    have hs_pos : (0 : ℝ) < s := by positivity
    have hlog_ge : Real.log (8 * (s : ℝ) + 1) ≤ 2 * K₁ ^ 2 / (2 * Φ_max) ^ 2 := by
      have h1 : Φ_max * Real.sqrt (2 * Real.log (8 * (s : ℝ) + 1)) ≤ K₁ := by dsimp only [K₁]; linarith
      have hsq : (Φ_max * Real.sqrt (2 * Real.log (8 * (s : ℝ) + 1))) ^ 2 ≤ K₁ ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, Real.sq_sqrt (by
        have : (1 : ℝ) ≤ 8 * (s : ℝ) + 1 := by linarith
        exact mul_nonneg (by norm_num) (Real.log_nonneg this))] at hsq
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hexp_le : Real.exp (-2 * K₁ ^ 2 / (2 * Φ_max) ^ 2) ≤ (8 * (s : ℝ) + 1)⁻¹ := by
      have hinv_eq : (8 * (s : ℝ) + 1)⁻¹ = Real.exp (-Real.log (8 * (s : ℝ) + 1)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
      rw [hinv_eq]
      exact Real.exp_le_exp.mpr (by
        have : -2 * K₁ ^ 2 / (2 * Φ_max) ^ 2 = -(2 * K₁ ^ 2 / (2 * Φ_max) ^ 2) := by ring
        rw [this]; linarith)
    have h1 : 2 * (s : ℝ) * (8 * (s : ℝ) + 1)⁻¹ < 1 / 4 := by
      rw [mul_inv_lt_iff₀ (by positivity)]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ 2 * (s : ℝ))]
  -- Also `2 * exp(-8) < 1/4` for `|M - m p_A| ≥ 2 √m`
  have hM_tail : 2 * Real.exp (-8 : ℝ) < 1 / 4 := by
    have h8 : (8 : ℝ) < Real.exp 8 := by
      have := Real.pow_div_factorial_le_exp (8 : ℝ) (by norm_num) 2
      norm_num at this; linarith
    have hinv : Real.exp (-8 : ℝ) = (Real.exp 8)⁻¹ := Real.exp_neg 8
    rw [hinv]
    have : (Real.exp 8)⁻¹ < 1 / 8 := by
      rw [inv_lt_comm₀ (Real.exp_pos 8) (by norm_num : (0 : ℝ) < 1 / 8)]; norm_num; linarith
    linarith
  -- Compute `E[R_out, i] = m * (μ i - p_A * h * q i.succ)`
  let μ_out : Fin s → ℝ := fun i => ∑ d : D, Q d * (if d ∈ A then 0 else (φ d i : ℝ))
  have hμ_split : ∀ i : Fin s, μ i = μ_out i + p_A * (h : ℝ) * q i.succ := by
    intro i
    dsimp only [μ, μ_out]
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset D) (fun d => d ∈ A)]
    have h1 : ∑ d ∈ univ.filter (fun d : D => d ∈ A), Q d * (φ d i : ℝ) = p_A * (h : ℝ) * q i.succ := by
      have hfilt : univ.filter (fun d : D => d ∈ A) = A := by ext d; simp
      rw [hfilt]
      dsimp only [A]
      rw [Finset.sum_image (fun a _ b _ heq => hv_all_inj heq)]
      rw [Fin.sum_univ_succ]
      simp only [v_all, Fin.cons_zero, hφ0, Pi.zero_apply, Int.cast_zero, mul_zero, zero_add]
      rw [Finset.sum_eq_single i]
      · simp only [Fin.cons_succ, hφv i i, ↓reduceIte, Int.cast_natCast, q, v_all]
        field_simp [hpA_pos.ne']
      · intro j _ hji; simp [Fin.cons_succ, hφv j i, Ne.symm hji]
      · intro h0; exact absurd (mem_univ _) h0
    have h2 : ∑ d ∈ univ.filter (fun d : D => d ∉ A), Q d * (φ d i : ℝ) = μ_out i := by
      dsimp only [μ_out]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro d _; split_ifs <;> ring
    rw [h1, h2, add_comm]
  -- Deviation constant `K_mult` for `|n_j - M q_j| ≤ K_mult * √M`
  let K_raw : ℝ := (s : ℝ) * ((h : ℝ) + B + K₁ + 2 * (h : ℝ)) / (h : ℝ)
  let K_mult : ℝ := K_raw / Real.sqrt (p_A / 2) + 1
  have hK_mult_nn : 0 ≤ K_mult := by positivity
  -- Constant `c_mult` from `multinomial_near_mean_lower`
  let c_mult : ℝ := (Real.sqrt (2 * Real.pi) /
      (Real.exp 1 ^ (s + 1) * (Real.sqrt 2) ^ (s + 1) * ∏ i : Fin (s + 1), Real.sqrt (q i))) *
      Real.exp (-(∑ i : Fin (s + 1), K_mult ^ 2 / q i)) * (2 * p_A) ^ (-(s : ℝ) / 2)
  have hc_mult_pos : 0 < c_mult := by
    have : 0 < ∏ i : Fin (s + 1), Real.sqrt (q i) := Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hq_pos i)
    positivity
  -- Pick `m₀` large enough so:
  -- (1) `2 √m ≤ p_A * m / 2` (so `p_A m / 2 ≤ M ≤ 2 p_A m`),
  -- (2) `K_mult * √M ≤ M * q_min / 2` and `2 ≤ M * q_min` (so `1 ≤ n_j ≤ 2 M q_j`),
  -- (3) `2 |D| exp(-8 δ^2 m / |D|^2) ≤ (c_mult / 4) * m^{-s/2}`.
  have hlim_tv : Filter.Tendsto
      (fun m : ℕ => (m : ℝ) ^ ((s : ℝ) / 2) * (2 * (Fintype.card D : ℝ) *
        Real.exp (-8 * δ ^ 2 * (m : ℝ) / ((Fintype.card D : ℝ) ^ 2))))
      Filter.atTop (nhds 0) := by
    -- `m^{s/2} * exp(-c * m) ≤ m^s * exp(-c * m) → 0`
    have hD_pos : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨v₀⟩
    let c_tv : ℝ := 8 * δ ^ 2 / ((Fintype.card D : ℝ) ^ 2)
    have hc_tv : 0 < c_tv := by positivity
    -- Bound by `C * m^{-1}` using `u^{s+1} / (s+1)! ≤ exp u`
    rw [Metric.tendsto_atTop]
    intro ε hε
    let N_tv : ℕ := Nat.ceil (2 * (Fintype.card D : ℝ) * ((s + 1).factorial : ℝ) / (c_tv ^ (s + 1) * ε)) + 1
    refine ⟨max 1 N_tv, ?_⟩
    intro m hm
    have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
    have hm_pos : (0 : ℝ) < m := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hexp_ge : (c_tv * (m : ℝ)) ^ (s + 1) / ((s + 1).factorial : ℝ) ≤ Real.exp (c_tv * (m : ℝ)) :=
      Real.pow_div_factorial_le_exp _ (by positivity) (s + 1)
    have hinv : Real.exp (-8 * δ ^ 2 * (m : ℝ) / ((Fintype.card D : ℝ) ^ 2)) =
        (Real.exp (c_tv * (m : ℝ)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; dsimp only [c_tv]; ring
    rw [hinv]
    have h1 : (Real.exp (c_tv * (m : ℝ)))⁻¹ ≤ ((s + 1).factorial : ℝ) / (c_tv ^ (s + 1) * (m : ℝ) ^ (s + 1)) := by
      have hpos1 : 0 < (c_tv * (m : ℝ)) ^ (s + 1) / ((s + 1).factorial : ℝ) := by positivity
      have := inv_anti₀ hpos1 hexp_ge
      rwa [inv_div, mul_pow] at this
    have h2 : (m : ℝ) ^ ((s : ℝ) / 2) ≤ (m : ℝ) ^ s := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1)
        (by have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; linarith)
    have h3 : (m : ℝ) ^ ((s : ℝ) / 2) * (2 * (Fintype.card D : ℝ) * (Real.exp (c_tv * (m : ℝ)))⁻¹) ≤
        2 * (Fintype.card D : ℝ) * ((s + 1).factorial : ℝ) / (c_tv ^ (s + 1) * (m : ℝ)) := by
      calc _ ≤ (m : ℝ) ^ s * (2 * (Fintype.card D : ℝ) * (((s + 1).factorial : ℝ) / (c_tv ^ (s + 1) * (m : ℝ) ^ (s + 1)))) :=
            mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity) (by positivity)
        _ = 2 * (Fintype.card D : ℝ) * ((s + 1).factorial : ℝ) / (c_tv ^ (s + 1) * (m : ℝ)) := by
            rw [pow_succ (m : ℝ) s]; field_simp [hm_pos.ne', hc_tv.ne']
    refine h3.trans_lt ?_
    have hm_gt : 2 * (Fintype.card D : ℝ) * ((s + 1).factorial : ℝ) / (c_tv ^ (s + 1) * ε) < (m : ℝ) := by
      have h1' := Nat.le_ceil (2 * (Fintype.card D : ℝ) * ((s + 1).factorial : ℝ) / (c_tv ^ (s + 1) * ε))
      have h2' : (N_tv : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hm
      dsimp only [N_tv] at h2'; push_cast at h2'; linarith
    rw [div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ (by positivity : 0 < c_tv ^ (s + 1) * ε)).mp hm_gt
    nlinarith
  rw [Metric.tendsto_atTop] at hlim_tv
  obtain ⟨N_tv, hN_tv⟩ := hlim_tv (c_mult / 4) (by positivity)
  let N_size : ℕ := Nat.ceil ((4 / p_A) ^ 2 + (4 * K_mult / q_min) ^ 2 / p_A + 8 / (p_A * q_min)) + 4
  let m₀ : ℕ := max 1 (max N_tv N_size)
  refine ⟨c_mult / 4, by positivity, m₀, le_max_left _ _, ?_⟩
  intro m hm y hy
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_size : (4 / p_A) ^ 2 + (4 * K_mult / q_min) ^ 2 / p_A + 8 / (p_A * q_min) ≤ (m : ℝ) := by
    have h1 := Nat.le_ceil ((4 / p_A) ^ 2 + (4 * K_mult / q_min) ^ 2 / p_A + 8 / (p_A * q_min))
    have h2 : (N_size : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
    dsimp only [N_size] at h2; push_cast at h2; linarith
  -- Define conditioning event `ℰ` on `(I, X_out)`
  let isGoodOut : ∀ (I : Finset (Fin m)), ({k : Fin m // k ∉ I} → {d : D // d ∉ A}) → Prop :=
    fun I X_out =>
      |(I.card : ℝ) - (m : ℝ) * p_A| < 2 * Real.sqrt (m : ℝ) ∧
      ∀ i : Fin s, |(∑ k : {k : Fin m // k ∉ I}, (φ (X_out k).1 i : ℝ)) - (m : ℝ) * μ_out i| <
        K₁ * Real.sqrt (m : ℝ)
  -- Step 1: Lower bound `Pr[S_m ∈ box] ≥ (c_mult / 2) * m^{-s/2}` by conditioning on `ℰ`
  -- First show `Pr[ℰ] ≥ 1 / 2` via `hoeffding_prod_abs`!
  let isGoodX : (Fin m → D) → Prop := fun X =>
    |((univ.filter fun k : Fin m => X k ∈ A).card : ℝ) - (m : ℝ) * p_A| < 2 * Real.sqrt (m : ℝ) ∧
    ∀ i : Fin s, |(∑ k : Fin m, if X k ∈ A then (0 : ℝ) else (φ (X k) i : ℝ)) - (m : ℝ) * μ_out i| <
      K₁ * Real.sqrt (m : ℝ)
  have hPr_good : (1 / 2 : ℝ) ≤ ∑ X : Fin m → D, if isGoodX X then ∏ k : Fin m, Q (X k) else 0 := by
    have hbad_M : (∑ X : Fin m → D,
          if 2 * Real.sqrt (m : ℝ) ≤ |((univ.filter fun k : Fin m => X k ∈ A).card : ℝ) - (m : ℝ) * p_A|
          then ∏ k : Fin m, Q (X k) else 0) ≤ 2 * Real.exp (-8 : ℝ) := by
      have hhoeff := hoeffding_prod_abs (m := m) (by omega)
        (fun _ : Fin m => Q) (fun _ => hQ)
        (fun (_ : Fin m) (d : D) => if d ∈ A then (1 : ℝ) else 0)
        (a := 0) (b := 1) (by norm_num)
        (fun _ d => by split_ifs <;> norm_num)
        (fun _ d => by split_ifs <;> norm_num)
        (t := 2 * Real.sqrt (m : ℝ)) (by positivity)
      have hmu : (∑ _k : Fin m, ∑ d : D, Q d * if d ∈ A then (1 : ℝ) else 0) = (m : ℝ) * p_A := by
        have h0 : ∑ d : D, Q d * (if d ∈ A then (1 : ℝ) else 0) = p_A := by
          dsimp only [p_A]
          simp_rw [mul_ite, mul_one, mul_zero]
          rw [← Finset.sum_filter]
          have : univ.filter (fun d : D => d ∈ A) = A := by ext d; simp
          rw [this]
        simp_rw [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hexp : -2 * (2 * Real.sqrt (m : ℝ)) ^ 2 / ((m : ℝ) * (1 - 0) ^ 2) = -8 := by
        rw [mul_pow, Real.sq_sqrt hm_pos.le]; field_simp [hm_pos.ne']; ring
      rw [hmu, hexp] at hhoeff
      refine le_trans ?_ hhoeff
      apply Finset.sum_le_sum; intro X _
      have hsum_ind : ∑ k : Fin m, (if X k ∈ A then (1 : ℝ) else 0) =
          ((univ.filter fun k : Fin m => X k ∈ A).card : ℝ) := by
        rw [← Finset.sum_filter]; simp
      rw [hsum_ind]
    have hbad_R : ∀ i : Fin s, (∑ X : Fin m → D,
          if K₁ * Real.sqrt (m : ℝ) ≤ |(∑ k : Fin m, if X k ∈ A then (0 : ℝ) else (φ (X k) i : ℝ)) - (m : ℝ) * μ_out i|
          then ∏ k : Fin m, Q (X k) else 0) ≤ 2 * Real.exp (-2 * K₁ ^ 2 / (2 * Φ_max) ^ 2) := by
      intro i
      have hhoeff := hoeffding_prod_abs (m := m) (by omega)
        (fun _ : Fin m => Q) (fun _ => hQ)
        (fun (_ : Fin m) (d : D) => if d ∈ A then (0 : ℝ) else (φ d i : ℝ))
        (a := -Φ_max) (b := Φ_max) (by linarith)
        (fun _ d => by split_ifs <;> [linarith; exact (abs_le.mp (hφ_le d i)).1])
        (fun _ d => by split_ifs <;> [linarith; exact (abs_le.mp (hφ_le d i)).2])
        (t := K₁ * Real.sqrt (m : ℝ)) (by positivity)
      have hmu : (∑ _k : Fin m, ∑ d : D, Q d * if d ∈ A then (0 : ℝ) else (φ d i : ℝ)) = (m : ℝ) * μ_out i := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
      have hexp : -2 * (K₁ * Real.sqrt (m : ℝ)) ^ 2 / ((m : ℝ) * (Φ_max - -Φ_max) ^ 2) =
          -2 * K₁ ^ 2 / (2 * Φ_max) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hm_pos.le]; field_simp [hm_pos.ne', hΦ_pos.ne']; ring
      rw [hmu, hexp] at hhoeff
      exact hhoeff
    have hbad_tot : (∑ X : Fin m → D, if ¬ isGoodX X then ∏ k : Fin m, Q (X k) else 0) ≤
        2 * Real.exp (-8 : ℝ) + 2 * (s : ℝ) * Real.exp (-2 * K₁ ^ 2 / (2 * Φ_max) ^ 2) := by
      have hunion : (∑ X : Fin m → D, if ¬ isGoodX X then ∏ k : Fin m, Q (X k) else 0) ≤
          (∑ X : Fin m → D, if 2 * Real.sqrt (m : ℝ) ≤ |((univ.filter fun k : Fin m => X k ∈ A).card : ℝ) - (m : ℝ) * p_A|
            then ∏ k : Fin m, Q (X k) else 0) +
          ∑ i : Fin s, ∑ X : Fin m → D,
            if K₁ * Real.sqrt (m : ℝ) ≤ |(∑ k : Fin m, if X k ∈ A then (0 : ℝ) else (φ (X k) i : ℝ)) - (m : ℝ) * μ_out i|
            then ∏ k : Fin m, Q (X k) else 0 := by
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro X _
        have hnn : 0 ≤ ∏ k : Fin m, Q (X k) := Finset.prod_nonneg fun k _ => hQ.1 _
        by_cases hG : isGoodX X
        · simp only [hG, not_true_eq_false, ↓reduceIte]
          exact add_nonneg (by split_ifs <;> linarith) (Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith)
        · simp only [hG, not_false_eq_true, ↓reduceIte]
          dsimp only [isGoodX] at hG; push Not at hG
          by_cases hM : 2 * Real.sqrt (m : ℝ) ≤ |((univ.filter fun k : Fin m => X k ∈ A).card : ℝ) - (m : ℝ) * p_A|
          · simp only [hM, ↓reduceIte]
            have hsum_nn : (0 : ℝ) ≤ ∑ i : Fin s,
                if K₁ * Real.sqrt (m : ℝ) ≤ |(∑ k : Fin m, if X k ∈ A then (0 : ℝ) else (φ (X k) i : ℝ)) - (m : ℝ) * μ_out i|
                then ∏ k : Fin m, Q (X k) else 0 :=
              Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
            linarith
          · obtain ⟨i₀, hi₀⟩ := hG (lt_of_not_ge hM)
            have h1 : ∏ k : Fin m, Q (X k) ≤ ∑ i : Fin s,
                if K₁ * Real.sqrt (m : ℝ) ≤ |(∑ k : Fin m, if X k ∈ A then (0 : ℝ) else (φ (X k) i : ℝ)) - (m : ℝ) * μ_out i|
                then ∏ k : Fin m, Q (X k) else 0 := by
              calc ∏ k : Fin m, Q (X k)
                  = if K₁ * Real.sqrt (m : ℝ) ≤ |(∑ k : Fin m, if X k ∈ A then (0 : ℝ) else (φ (X k) i₀ : ℝ)) - (m : ℝ) * μ_out i₀|
                    then ∏ k : Fin m, Q (X k) else 0 := by simp only [hi₀, ↓reduceIte]
                _ ≤ _ := Finset.single_le_sum (f := fun i =>
                      if K₁ * Real.sqrt (m : ℝ) ≤ |(∑ k : Fin m, if X k ∈ A then (0 : ℝ) else (φ (X k) i : ℝ)) - (m : ℝ) * μ_out i|
                      then ∏ k : Fin m, Q (X k) else 0)
                    (fun _ _ => by split_ifs <;> linarith) (mem_univ i₀)
            have hM_nn : (0 : ℝ) ≤ if 2 * Real.sqrt (m : ℝ) ≤ |((univ.filter fun k : Fin m => X k ∈ A).card : ℝ) - (m : ℝ) * p_A|
                then ∏ k : Fin m, Q (X k) else 0 := by split_ifs <;> linarith
            linarith
      refine hunion.trans (add_le_add hbad_M ?_)
      calc ∑ i : Fin s, _ ≤ ∑ _i : Fin s, 2 * Real.exp (-2 * K₁ ^ 2 / (2 * Φ_max) ^ 2) :=
            Finset.sum_le_sum fun i _ => hbad_R i
        _ = 2 * (s : ℝ) * Real.exp (-2 * K₁ ^ 2 / (2 * Φ_max) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have htot1 : (∑ X : Fin m → D, if isGoodX X then ∏ k : Fin m, Q (X k) else 0) +
        (∑ X : Fin m → D, if ¬ isGoodX X then ∏ k : Fin m, Q (X k) else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ X : Fin m → D, (if isGoodX X then ∏ k : Fin m, Q (X k) else 0) +
          (if ¬ isGoodX X then ∏ k : Fin m, Q (X k) else 0) = ∏ k : Fin m, Q (X k) := fun X => by
        by_cases hG : isGoodX X <;> simp [hG]
      simp_rw [h1]
      have := Fintype.prod_sum (fun (_ : Fin m) (d : D) => Q d)
      rw [← this]; simp [hQ.2]
    linarith [hbad_tot, hM_tail, hK₁_tail]
  -- Step 2: Conditional on any good `(I, X_out)`, `Pr[S_m ∈ box | I, X_out] ≥ c_mult * m^{-s/2}`
  have hbox_ge : c_mult * (m : ℝ) ^ (-(s : ℝ) / 2) *
        (∑ X : Fin m → D, if isGoodX X then ∏ k : Fin m, Q (X k) else 0) ≤
      ∑ X : Fin m → D,
        if ∀ i : Fin s, y i - (h : ℝ) ≤ ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) ∧
            ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) < y i
        then ∏ k : Fin m, Q (X k) else 0 := by
    -- Fiber both sides over `I = {k | X k ∈ A}`
    rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin m → D)))
      (t := (univ : Finset (Finset (Fin m))))
      (g := fun X : Fin m → D => univ.filter fun k : Fin m => X k ∈ A) (fun _ _ => mem_univ _)]
    conv_rhs =>
      rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin m → D)))
        (t := (univ : Finset (Finset (Fin m))))
        (g := fun X : Fin m → D => univ.filter fun k : Fin m => X k ∈ A) (fun _ _ => mem_univ _)]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro I _
    let merge : ({k : Fin m // k ∉ I} → {d : D // d ∉ A}) × ({k : Fin m // k ∈ I} → Fin (s + 1)) →
        (Fin m → D) := fun p k =>
      if hk : k ∈ I then v_all (p.2 ⟨k, hk⟩) else (p.1 ⟨k, hk⟩).1
    have hmerge_mem : ∀ p, (univ.filter fun k : Fin m => merge p k ∈ A) = I := by
      intro p; ext k; simp only [mem_filter, mem_univ, true_and, merge]
      by_cases hk : k ∈ I
      · simp [hk, A]
      · simp [hk, (p.1 ⟨k, hk⟩).2]
    have hmerge_inj : Function.Injective merge := by
      intro p₁ p₂ heq
      refine Prod.ext (funext fun ⟨k, hk⟩ => Subtype.ext ?_) (funext fun ⟨k, hk⟩ => hv_all_inj ?_)
      · have := congr_fun heq k; simpa [merge, hk] using this
      · have := congr_fun heq k; simpa [merge, hk] using this
    have hmerge_surj : ∀ X : Fin m → D, (univ.filter fun k : Fin m => X k ∈ A) = I →
        ∃ p, merge p = X := by
      intro X hX
      have hnotI : ∀ k : {k : Fin m // k ∉ I}, X k.1 ∉ A := by
        intro k hA
        have hk_mem : k.1 ∈ univ.filter (fun k : Fin m => X k ∈ A) := mem_filter.mpr ⟨mem_univ _, hA⟩
        rw [hX] at hk_mem
        exact k.2 hk_mem
      have hinI : ∀ k : {k : Fin m // k ∈ I}, ∃ i : Fin (s + 1), v_all i = X k.1 := by
        intro k
        have hk_mem : k.1 ∈ univ.filter (fun k : Fin m => X k ∈ A) := by rw [hX]; exact k.2
        have hA : X k.1 ∈ A := (mem_filter.mp hk_mem).2
        rcases mem_image.mp hA with ⟨i, _, hi⟩; exact ⟨i, hi⟩
      refine ⟨(fun k => ⟨X k.1, hnotI k⟩, fun k => Classical.choose (hinI k)), ?_⟩
      funext k; dsimp only [merge]; split_ifs with hk
      · exact Classical.choose_spec (hinI ⟨k, hk⟩)
      · rfl
    have hsum_via_merge : ∀ F : (Fin m → D) → ℝ,
        (∑ X ∈ univ.filter (fun X : Fin m → D => (univ.filter fun k : Fin m => X k ∈ A) = I), F X) =
        ∑ X_out : {k : Fin m // k ∉ I} → {d : D // d ∉ A},
          ∑ X_in : {k : Fin m // k ∈ I} → Fin (s + 1), F (merge (X_out, X_in)) := by
      intro F; rw [← Fintype.sum_prod_type (f := fun p => F (merge p))]; symm
      refine Finset.sum_nbij merge ?_ ?_ ?_ ?_
      · intro p _; exact mem_filter.mpr ⟨mem_univ _, hmerge_mem p⟩
      · intro p₁ _ p₂ _ h; exact hmerge_inj h
      · intro X hX
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hX
        obtain ⟨p, hp⟩ := hmerge_surj X hX; exact ⟨p, mem_univ _, hp⟩
      · intro _ _; rfl
    have hprod_split : ∀ p, ∏ k : Fin m, Q (merge p k) =
        (∏ k : {k : Fin m // k ∉ I}, Q (p.1 k).1) * p_A ^ I.card *
          (∏ k : {k : Fin m // k ∈ I}, q (p.2 k)) := by
      intro p
      rw [← Finset.prod_filter_mul_prod_filter_not (univ : Finset (Fin m)) (fun k => k ∈ I)]
      have h1 : ∏ k ∈ univ.filter (fun k : Fin m => k ∈ I), Q (merge p k) =
          p_A ^ I.card * ∏ k : {k : Fin m // k ∈ I}, q (p.2 k) := by
        have hbij : ∏ k ∈ univ.filter (fun k : Fin m => k ∈ I), Q (merge p k) =
            ∏ k : {k : Fin m // k ∈ I}, (p_A * q (p.2 k)) := by
          symm
          refine Finset.prod_nbij (fun k : {k : Fin m // k ∈ I} => k.1) ?_ ?_ ?_ ?_
          · intro k _; simp [k.2]
          · intro a _ b _ h; exact Subtype.ext h
          · intro k hk; simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hk
            exact ⟨⟨k, hk⟩, mem_univ _, rfl⟩
          · intro k _; simp only [merge, k.2, ↓reduceDIte, q]; rw [mul_div_cancel₀ _ hpA_pos.ne']
        rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      have h2 : ∏ k ∈ univ.filter (fun k : Fin m => k ∉ I), Q (merge p k) =
          ∏ k : {k : Fin m // k ∉ I}, Q (p.1 k).1 := by
        symm
        refine Finset.prod_nbij (fun k : {k : Fin m // k ∉ I} => k.1) ?_ ?_ ?_ ?_
        · intro k _; simp [k.2]
        · intro a _ b _ h; exact Subtype.ext h
        · intro k hk; simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hk
          exact ⟨⟨k, hk⟩, mem_univ _, rfl⟩
        · intro k _; simp [merge, k.2]
      rw [h1, h2]; ring
    rw [hsum_via_merge, hsum_via_merge, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro X_out _
    -- Check `isGoodX (merge (X_out, X_in)) ↔ isGoodOut I X_out` (independent of `X_in`!)
    have hgood_iff : ∀ X_in : {k : Fin m // k ∈ I} → Fin (s + 1),
        isGoodX (merge (X_out, X_in)) ↔ isGoodOut I X_out := by
      intro X_in
      dsimp only [isGoodX, isGoodOut]
      rw [hmerge_mem (X_out, X_in)]
      have hR_eq : ∀ i : Fin s,
          (∑ k : Fin m, if merge (X_out, X_in) k ∈ A then (0 : ℝ) else (φ (merge (X_out, X_in) k) i : ℝ)) =
          ∑ k : {k : Fin m // k ∉ I}, (φ (X_out k).1 i : ℝ) := by
        intro i
        rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin m)) (fun k => k ∈ I)]
        have hzero : ∑ k ∈ univ.filter (fun k : Fin m => k ∈ I),
            (if merge (X_out, X_in) k ∈ A then (0 : ℝ) else (φ (merge (X_out, X_in) k) i : ℝ)) = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          have hkI : k ∈ I := (mem_filter.mp hk).2
          have hmemA : merge (X_out, X_in) k ∈ A := by simp [merge, hkI, A]
          simp [hmemA]
        rw [hzero, zero_add]
        symm
        refine Finset.sum_nbij (fun k : {k : Fin m // k ∉ I} => k.1) ?_ ?_ ?_ ?_
        · intro k _; simp [k.2]
        · intro a _ b _ h; exact Subtype.ext h
        · intro k hk; simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hk
          exact ⟨⟨k, hk⟩, mem_univ _, rfl⟩
        · intro k _; simp [merge, k.2, (X_out k).2]
      simp_rw [hR_eq]
    by_cases hG : isGoodOut I X_out
    · -- On good `(I, X_out)`, pick the unique integer lattice target `n_target : Fin (s + 1) → ℕ`!
      simp_rw [hgood_iff, if_pos hG, hprod_split]
      let c_out : ℝ := (∏ k : {k : Fin m // k ∉ I}, Q (X_out k).1) * p_A ^ I.card
      have hc_out_nn : 0 ≤ c_out := mul_nonneg (Finset.prod_nonneg fun k _ => hQ.1 _) (pow_nonneg hpA_pos.le _)
      have hlhs_eq : c_mult * (m : ℝ) ^ (-(s : ℝ) / 2) *
          (∑ X_in : {k : Fin m // k ∈ I} → Fin (s + 1), c_out * ∏ k, q (X_in k)) =
          c_out * (c_mult * (m : ℝ) ^ (-(s : ℝ) / 2)) := by
        rw [← Finset.mul_sum]
        have htot : ∑ X_in : {k : Fin m // k ∈ I} → Fin (s + 1), ∏ k, q (X_in k) = 1 := by
          have := Fintype.prod_sum (fun (_ : {k : Fin m // k ∈ I}) (i : Fin (s + 1)) => q i)
          rw [← this]; simp [hq_sum]
        rw [htot, mul_one]; ring
      rw [hlhs_eq]
      have hrhs_eq : ∑ X_in : {k : Fin m // k ∈ I} → Fin (s + 1),
          (if ∀ i : Fin s, y i - (h : ℝ) ≤ ((∑ k : Fin m, φ (merge (X_out, X_in) k) i : ℤ) : ℝ) ∧
              ((∑ k : Fin m, φ (merge (X_out, X_in) k) i : ℤ) : ℝ) < y i
           then c_out * ∏ k, q (X_in k) else 0) =
          c_out * ∑ X_in : {k : Fin m // k ∈ I} → Fin (s + 1),
            if ∀ i : Fin s, y i - (h : ℝ) ≤ ((∑ k : Fin m, φ (merge (X_out, X_in) k) i : ℤ) : ℝ) ∧
                ((∑ k : Fin m, φ (merge (X_out, X_in) k) i : ℤ) : ℝ) < y i
            then ∏ k, q (X_in k) else 0 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; split_ifs <;> ring
      rw [hrhs_eq]
      apply mul_le_mul_of_nonneg_left _ hc_out_nn
      -- Check `p_A m / 2 ≤ M ≤ 2 p_A m` (where `M = I.card`)
      have h2sqrt : 2 * Real.sqrt (m : ℝ) ≤ p_A * (m : ℝ) / 2 := by
        have hsq : (4 / p_A) ^ 2 ≤ (m : ℝ) := by
          have hnn1 : 0 ≤ (4 * K_mult / q_min) ^ 2 / p_A := by positivity
          have hnn2 : 0 ≤ 8 / (p_A * q_min) := by positivity
          linarith
        have hrt : 4 / p_A ≤ Real.sqrt (m : ℝ) := by
          have := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (by positivity)] at this
        have h1 := (div_le_iff₀ hpA_pos).mp hrt
        have h2 : 2 * Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ)) = 2 * (m : ℝ) := by
          rw [mul_assoc, Real.mul_self_sqrt hm_pos.le]
        have h3 : 4 * Real.sqrt (m : ℝ) ≤ p_A * (m : ℝ) := by
          have := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (m : ℝ))
          nlinarith [Real.mul_self_sqrt hm_pos.le]
        linarith
      have hM_lo : p_A * (m : ℝ) / 2 ≤ (I.card : ℝ) := by
        have := (abs_lt.mp hG.1).1; linarith
      have hM_hi : (I.card : ℝ) ≤ 2 * p_A * (m : ℝ) := by
        have := (abs_lt.mp hG.1).2; linarith
      have hM_pos : (0 : ℝ) < I.card := lt_of_lt_of_le (by positivity) hM_lo
      have hM_ge1 : 1 ≤ I.card := by
        have h1 : 8 / (p_A * q_min) ≤ (m : ℝ) := by
          have hnn1 : 0 ≤ (4 / p_A) ^ 2 := by positivity
          have hnn2 : 0 ≤ (4 * K_mult / q_min) ^ 2 / p_A := by positivity
          linarith
        have h2 : 8 ≤ (m : ℝ) * (p_A * q_min) := (div_le_iff₀ (mul_pos hpA_pos hq_min_pos)).mp h1
        have hqle1 : q_min ≤ 1 := by
          calc q_min ≤ q 0 := Finset.inf'_le q (mem_univ 0)
            _ ≤ ∑ i : Fin (s + 1), q i := Finset.single_le_sum (fun i _ => (hq_pos i).le) (mem_univ 0)
            _ = 1 := hq_sum
        have hge2 : (2 : ℝ) ≤ (I.card : ℝ) := by nlinarith
        exact_mod_cast (by linarith : (1 : ℝ) ≤ (I.card : ℝ))
      -- Construct target counts `n_int : Fin s → ℤ` via `⌈(y i - R_out i) / h⌉ - 1`
      let R_out : Fin s → ℤ := fun i => ∑ k : {k : Fin m // k ∉ I}, φ (X_out k).1 i
      let n_int : Fin s → ℤ := fun i => Int.ceil ((y i - (R_out i : ℝ)) / (h : ℝ)) - 1
      have hh_pos : (0 : ℝ) < h := by positivity
      -- For each `i : Fin s`, `y i - h ≤ R_out i + h * n_int i < y i`
      have hn_box : ∀ i : Fin s,
          y i - (h : ℝ) ≤ (R_out i : ℝ) + (h : ℝ) * (n_int i : ℝ) ∧
          (R_out i : ℝ) + (h : ℝ) * (n_int i : ℝ) < y i := by
        intro i
        dsimp only [n_int]
        push_cast
        have h1 : (y i - (R_out i : ℝ)) / (h : ℝ) ≤ (Int.ceil ((y i - (R_out i : ℝ)) / (h : ℝ)) : ℝ) :=
          Int.le_ceil _
        have h2 : (Int.ceil ((y i - (R_out i : ℝ)) / (h : ℝ)) : ℝ) < (y i - (R_out i : ℝ)) / (h : ℝ) + 1 :=
          Int.ceil_lt_add_one _
        have h1' := mul_le_mul_of_nonneg_left h1 hh_pos.le
        have h2' := mul_lt_mul_of_pos_left h2 hh_pos
        rw [mul_div_cancel₀ _ hh_pos.ne'] at h1'
        rw [mul_add, mul_div_cancel₀ _ hh_pos.ne', mul_one] at h2'
        constructor <;> linarith
      -- Deviation bound `|(n_int i : ℝ) - I.card * q i.succ| ≤ K_mult * √(I.card)`
      have hn_dev_s : ∀ i : Fin s,
          |(n_int i : ℝ) - (I.card : ℝ) * q i.succ| ≤ (K_raw / (s : ℝ)) * Real.sqrt (m : ℝ) := by
        intro i
        have hq_le1 : q i.succ ≤ 1 := by
          calc q i.succ ≤ ∑ j, q j := Finset.single_le_sum (fun j _ => (hq_pos j).le) (mem_univ _)
            _ = 1 := hq_sum
        have hbox := hn_box i
        have hy_dev := hy i
        have hR_dev := hG.2 i
        have hM_dev := hG.1
        have hR_cast : (R_out i : ℝ) = ∑ k : {k : Fin m // k ∉ I}, (φ (X_out k).1 i : ℝ) := by
          dsimp only [R_out]; push_cast; rfl
        rw [← hR_cast] at hR_dev
        have h1 : (h : ℝ) * ((n_int i : ℝ) - (I.card : ℝ) * q i.succ) =
            (((R_out i : ℝ) + (h : ℝ) * (n_int i : ℝ)) - y i) +
            (y i - (m : ℝ) * μ i) -
            ((R_out i : ℝ) - (m : ℝ) * μ_out i) -
            ((I.card : ℝ) - (m : ℝ) * p_A) * ((h : ℝ) * q i.succ) := by
          rw [hμ_split i]; ring
        have habs_h : (h : ℝ) * |(n_int i : ℝ) - (I.card : ℝ) * q i.succ| ≤
            ((h : ℝ) + B + K₁ + 2 * (h : ℝ)) * Real.sqrt (m : ℝ) := by
          conv_lhs => rw [← abs_of_pos hh_pos, ← abs_mul, h1]
          have ha1 : |((R_out i : ℝ) + (h : ℝ) * (n_int i : ℝ)) - y i| ≤ (h : ℝ) := by
            rw [abs_le]; constructor <;> linarith [hbox.1, hbox.2]
          have ha4 : |((I.card : ℝ) - (m : ℝ) * p_A) * ((h : ℝ) * q i.succ)| ≤ 2 * (h : ℝ) * Real.sqrt (m : ℝ) := by
            rw [abs_mul, abs_of_pos (mul_pos hh_pos (hq_pos i.succ))]
            have hstep : |(I.card : ℝ) - (m : ℝ) * p_A| * ((h : ℝ) * q i.succ) ≤
                (2 * Real.sqrt (m : ℝ)) * (h : ℝ) :=
              mul_le_mul hM_dev.le (by nlinarith [hq_pos i.succ]) (mul_nonneg hh_pos.le (hq_pos i.succ).le) (by positivity)
            linarith
          have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
            have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
            simpa using Real.sqrt_le_sqrt this
          have htri_sub : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b => by
            rw [sub_eq_add_neg]; exact (abs_add_le a (-b)).trans (by rw [abs_neg])
          have htri1 := htri_sub (((R_out i : ℝ) + (h : ℝ) * (n_int i : ℝ) - y i) + (y i - (m : ℝ) * μ i) -
            ((R_out i : ℝ) - (m : ℝ) * μ_out i)) (((I.card : ℝ) - (m : ℝ) * p_A) * ((h : ℝ) * q i.succ))
          have htri2 := htri_sub (((R_out i : ℝ) + (h : ℝ) * (n_int i : ℝ) - y i) + (y i - (m : ℝ) * μ i))
            ((R_out i : ℝ) - (m : ℝ) * μ_out i)
          have htri3 := abs_add_le (((R_out i : ℝ) + (h : ℝ) * (n_int i : ℝ)) - y i) (y i - (m : ℝ) * μ i)
          have hhB_le : (h : ℝ) + B ≤ ((h : ℝ) + B) * Real.sqrt (m : ℝ) := by nlinarith [hh_pos, hB, hsqrt1]
          linarith
        have hdiv : |(n_int i : ℝ) - (I.card : ℝ) * q i.succ| ≤
            ((h : ℝ) + B + K₁ + 2 * (h : ℝ)) * Real.sqrt (m : ℝ) / (h : ℝ) :=
          (le_div_iff₀ hh_pos).mpr (by linarith [habs_h])
        have hs_pos : (0 : ℝ) < s := by positivity
        have hKraw : K_raw / (s : ℝ) = ((h : ℝ) + B + K₁ + 2 * (h : ℝ)) / (h : ℝ) := by
          dsimp only [K_raw]; field_simp [hs_pos.ne', hh_pos.ne']
        rw [hKraw, div_mul_eq_mul_div]; exact hdiv
      -- Combine into `n_all : Fin (s + 1) → ℕ` with `n_0 = M - ∑ n_i`
      have hsqrt_rel : Real.sqrt (m : ℝ) ≤ Real.sqrt (I.card : ℝ) / Real.sqrt (p_A / 2) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_mul hm_pos.le]
        have : (m : ℝ) * (p_A / 2) = p_A * (m : ℝ) / 2 := by ring
        rw [this]; exact Real.sqrt_le_sqrt hM_lo
      have hK_step : K_raw * Real.sqrt (m : ℝ) ≤ K_mult * Real.sqrt (I.card : ℝ) := by
        have hKraw_nn : 0 ≤ K_raw := by positivity
        have h1 := mul_le_mul_of_nonneg_left hsqrt_rel hKraw_nn
        have hring : K_raw * (Real.sqrt (I.card : ℝ) / Real.sqrt (p_A / 2)) =
            (K_raw / Real.sqrt (p_A / 2)) * Real.sqrt (I.card : ℝ) := by ring
        dsimp only [K_mult]
        nlinarith [hring, Real.sqrt_nonneg (I.card : ℝ)]
      have hdev_half : ∀ idx : Fin (s + 1), K_mult * Real.sqrt (I.card : ℝ) ≤ (I.card : ℝ) * q idx / 2 := by
        intro idx
        have hq_ge : q_min ≤ q idx := Finset.inf'_le q (mem_univ idx)
        have hm_ge : (4 * K_mult / q_min) ^ 2 / p_A ≤ (m : ℝ) := by
          have h1 : 0 ≤ (4 / p_A) ^ 2 := by positivity
          have h2 : 0 ≤ 8 / (p_A * q_min) := by positivity
          linarith
        have hM_ge : (2 * K_mult / q_min) ^ 2 ≤ (I.card : ℝ) := by
          have h1 : (4 * K_mult / q_min) ^ 2 / 2 ≤ p_A * (m : ℝ) / 2 := by
            have := (div_le_iff₀ hpA_pos).mp hm_ge
            linarith
          have h2 : (2 * K_mult / q_min) ^ 2 ≤ (4 * K_mult / q_min) ^ 2 / 2 := by
            rw [div_pow, div_pow, mul_pow, mul_pow]
            have hq2 : 0 < q_min ^ 2 := by positivity
            rw [div_div, div_le_div_iff₀ hq2 (by positivity)]
            nlinarith [sq_nonneg K_mult]
          linarith
        have hrt : 2 * K_mult / q_min ≤ Real.sqrt (I.card : ℝ) := by
          have := Real.sqrt_le_sqrt hM_ge
          rwa [Real.sqrt_sq (by positivity)] at this
        have h1 := (div_le_iff₀ hq_min_pos).mp hrt
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (I.card : ℝ))
        have h3 : (I.card : ℝ) * q_min ≤ (I.card : ℝ) * q idx := mul_le_mul_of_nonneg_left hq_ge hM_pos.le
        nlinarith [Real.mul_self_sqrt hM_pos.le, h2, h3]
      -- Show `1 ≤ n_int i` for all `i : Fin s` and `1 ≤ M - ∑ n_int i`
      have hMq_ge2 : ∀ idx : Fin (s + 1), 2 ≤ (I.card : ℝ) * q idx := by
        intro idx
        have hq_ge : q_min ≤ q idx := Finset.inf'_le q (mem_univ idx)
        have hm_ge : 8 / (p_A * q_min) ≤ (m : ℝ) := by
          have h1 : 0 ≤ (4 / p_A) ^ 2 := by positivity
          have h2 : 0 ≤ (4 * K_mult / q_min) ^ 2 / p_A := by positivity
          linarith
        have h1 : 8 ≤ (m : ℝ) * (p_A * q_min) := (div_le_iff₀ (mul_pos hpA_pos hq_min_pos)).mp hm_ge
        have h2 : (p_A * (m : ℝ) / 2) * q_min ≤ (I.card : ℝ) * q idx :=
          mul_le_mul hM_lo hq_ge hq_min_pos.le hM_pos.le
        linarith
      have hn_int_pos : ∀ i : Fin s, 1 ≤ n_int i := by
        intro i
        have hdev1 : |(n_int i : ℝ) - (I.card : ℝ) * q i.succ| ≤ K_mult * Real.sqrt (I.card : ℝ) := by
          have h1 := hn_dev_s i
          have h2 : K_raw / (s : ℝ) ≤ K_raw := div_le_self (by positivity) (by exact_mod_cast hs)
          have h3 : (K_raw / (s : ℝ)) * Real.sqrt (m : ℝ) ≤ K_raw * Real.sqrt (m : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
          linarith
        have hlo := (abs_le.mp hdev1).1
        have hge1 : (1 : ℝ) ≤ (n_int i : ℝ) := by linarith [hdev_half i.succ, hMq_ge2 i.succ]
        exact_mod_cast hge1
      have hn_sum_lt : (∑ i : Fin s, (n_int i).toNat) + 1 ≤ I.card := by
        have hdev0 : |(∑ i : Fin s, (n_int i : ℝ)) - (I.card : ℝ) * (1 - q 0)| ≤ K_mult * Real.sqrt (I.card : ℝ) := by
          have hq_rest : ∑ i : Fin s, q i.succ = 1 - q 0 := by
            have := hq_sum; rw [Fin.sum_univ_succ] at this; linarith
          have hrew : (∑ i : Fin s, (n_int i : ℝ)) - (I.card : ℝ) * (1 - q 0) =
              ∑ i : Fin s, ((n_int i : ℝ) - (I.card : ℝ) * q i.succ) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq_rest]
          rw [hrew]
          calc |∑ i : Fin s, ((n_int i : ℝ) - (I.card : ℝ) * q i.succ)|
              ≤ ∑ i : Fin s, |(n_int i : ℝ) - (I.card : ℝ) * q i.succ| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin s, (K_raw / (s : ℝ)) * Real.sqrt (m : ℝ) := Finset.sum_le_sum fun i _ => hn_dev_s i
            _ = K_raw * Real.sqrt (m : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hs_pos : (0 : ℝ) < s := by positivity
                field_simp [hs_pos.ne']
            _ ≤ K_mult * Real.sqrt (I.card : ℝ) := hK_step
        have hhi := (abs_le.mp hdev0).2
        have hcast_sum : ((∑ i : Fin s, (n_int i).toNat : ℕ) : ℝ) = ∑ i : Fin s, (n_int i : ℝ) := by
          push_cast; apply Finset.sum_congr rfl; intro i _
          have hnn : 0 ≤ n_int i := by linarith [hn_int_pos i]
          exact_mod_cast Int.toNat_of_nonneg hnn
        have hleR : ((∑ i : Fin s, (n_int i).toNat : ℕ) : ℝ) + 1 ≤ (I.card : ℝ) := by
          rw [hcast_sum]; linarith [hdev_half 0, hMq_ge2 0]
        exact_mod_cast hleR
      let n_all : Fin (s + 1) → ℕ := Fin.cons (I.card - ∑ i : Fin s, (n_int i).toNat) (fun i => (n_int i).toNat)
      have hn_all_sum : ∑ idx : Fin (s + 1), n_all idx = Fintype.card {k : Fin m // k ∈ I} := by
        rw [Fintype.card_coe, Fin.sum_univ_succ]; dsimp only [n_all]; simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      have hn_all_ge1 : ∀ idx : Fin (s + 1), 1 ≤ n_all idx := by
        intro idx; refine Fin.cases ?_ (fun i => ?_) idx
        · dsimp only [n_all]; simp only [Fin.cons_zero]; omega
        · dsimp only [n_all]; simp only [Fin.cons_succ]; have := hn_int_pos i; omega
      have hn_all_dev : ∀ idx : Fin (s + 1), |(n_all idx : ℝ) - (I.card : ℝ) * q idx| ≤ K_mult * Real.sqrt (I.card : ℝ) := by
        intro idx; refine Fin.cases ?_ (fun i => ?_) idx
        · dsimp only [n_all]; simp only [Fin.cons_zero]
          have hq_rest : ∑ i : Fin s, q i.succ = 1 - q 0 := by
            have := hq_sum; rw [Fin.sum_univ_succ] at this; linarith
          have hsub_cast : ((I.card - ∑ i : Fin s, (n_int i).toNat : ℕ) : ℝ) =
              (I.card : ℝ) - ∑ i : Fin s, (n_int i : ℝ) := by
            rw [Nat.cast_sub (by omega)]
            congr 1; push_cast; apply Finset.sum_congr rfl; intro i _
            exact_mod_cast Int.toNat_of_nonneg (by linarith [hn_int_pos i])
          rw [hsub_cast]
          have hrew : ((I.card : ℝ) - ∑ i : Fin s, (n_int i : ℝ)) - (I.card : ℝ) * q 0 =
              - ∑ i : Fin s, ((n_int i : ℝ) - (I.card : ℝ) * q i.succ) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq_rest]; ring
          rw [hrew, abs_neg]
          calc |∑ i : Fin s, ((n_int i : ℝ) - (I.card : ℝ) * q i.succ)|
              ≤ ∑ i : Fin s, |(n_int i : ℝ) - (I.card : ℝ) * q i.succ| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin s, (K_raw / (s : ℝ)) * Real.sqrt (m : ℝ) := Finset.sum_le_sum fun i _ => hn_dev_s i
            _ = K_raw * Real.sqrt (m : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hs_pos : (0 : ℝ) < s := by positivity
                field_simp [hs_pos.ne']
            _ ≤ K_mult * Real.sqrt (I.card : ℝ) := hK_step
        · dsimp only [n_all]; simp only [Fin.cons_succ]
          have hcast : ((n_int i).toNat : ℝ) = (n_int i : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (by linarith [hn_int_pos i])
          rw [hcast]
          have h1 := hn_dev_s i
          have h2 : K_raw / (s : ℝ) ≤ K_raw := div_le_self (by positivity) (by exact_mod_cast hs)
          have h3 : (K_raw / (s : ℝ)) * Real.sqrt (m : ℝ) ≤ K_raw * Real.sqrt (m : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
          linarith
      have hn_all_hi : ∀ idx : Fin (s + 1), (n_all idx : ℝ) ≤ 2 * (I.card : ℝ) * q idx := by
        intro idx
        have h1 := (abs_le.mp (hn_all_dev idx)).2
        have h2 := hdev_half idx
        linarith
      -- Every `X_in` with counts `n_all` lands in the box `∏ [y_i - h, y_i)`!
      have hsub_box : (univ.filter fun f : {k : Fin m // k ∈ I} → Fin (s + 1) =>
            ∀ idx : Fin (s + 1), (univ.filter fun k => f k = idx).card = n_all idx) ⊆
          (univ.filter fun f : {k : Fin m // k ∈ I} → Fin (s + 1) =>
            ∀ i : Fin s, y i - (h : ℝ) ≤ ((∑ k : Fin m, φ (merge (X_out, f) k) i : ℤ) : ℝ) ∧
              ((∑ k : Fin m, φ (merge (X_out, f) k) i : ℤ) : ℝ) < y i) := by
        intro f hf
        have hcnt := (mem_filter.mp hf).2
        rw [mem_filter]
        refine ⟨mem_univ _, fun i => ?_⟩
        -- Compute `∑ k : Fin m, φ (merge (X_out, f) k) i = R_out i + h * n_int i`
        have hsum_eq : (∑ k : Fin m, φ (merge (X_out, f) k) i : ℤ) = R_out i + (h : ℤ) * n_int i := by
          rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin m)) (fun k => k ∈ I), add_comm]
          congr 1
          · symm
            refine Finset.sum_nbij (fun k : {k : Fin m // k ∉ I} => k.1) ?_ ?_ ?_ ?_
            · intro k _; simp [k.2]
            · intro a _ b _ heq; exact Subtype.ext heq
            · intro k hk; simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hk
              exact ⟨⟨k, hk⟩, mem_univ _, rfl⟩
            · intro k _; simp [merge, k.2]
          · have hbij : ∑ k ∈ univ.filter (fun k : Fin m => k ∈ I), φ (merge (X_out, f) k) i =
                ∑ k : {k : Fin m // k ∈ I}, if f k = i.succ then (h : ℤ) else 0 := by
              symm
              refine Finset.sum_nbij (fun k : {k : Fin m // k ∈ I} => k.1) ?_ ?_ ?_ ?_
              · intro k _; simp [k.2]
              · intro a _ b _ heq; exact Subtype.ext heq
              · intro k hk; simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hk
                exact ⟨⟨k, hk⟩, mem_univ _, rfl⟩
              · intro k _
                simp only [merge, k.2, ↓reduceDIte]
                generalize f k = u
                refine Fin.cases ?_ (fun j => ?_) u
                · simp [v_all, hφ0, (Fin.succ_ne_zero i).symm]
                · simp only [v_all, Fin.cons_succ, hφv j i]
                  by_cases hji : j = i
                  · subst hji; simp
                  · have : j.succ ≠ i.succ := fun heq => hji (Fin.succ_injective _ heq)
                    simp [hji, Ne.symm hji, this]
            rw [hbij, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt i.succ, mul_comm]
            dsimp only [n_all]; simp only [Fin.cons_succ]
            rw [Int.toNat_of_nonneg (by linarith [hn_int_pos i])]
        rw [hsum_eq]; push_cast; exact hn_box i
      calc c_mult * (m : ℝ) ^ (-(s : ℝ) / 2)
          ≤ (Real.sqrt (2 * Real.pi) /
              (Real.exp 1 ^ (s + 1) * (Real.sqrt 2) ^ (s + 1) * ∏ i : Fin (s + 1), Real.sqrt (q i))) *
            Real.exp (-(∑ i : Fin (s + 1), K_mult ^ 2 / q i)) * (I.card : ℝ) ^ (-(s : ℝ) / 2) := by
              dsimp only [c_mult]
              rw [mul_assoc]
              apply mul_le_mul_of_nonneg_left _ (by
                have : 0 < ∏ i : Fin (s + 1), Real.sqrt (q i) :=
                  Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hq_pos i)
                positivity)
              have hrpow : (2 * p_A) ^ (-(s : ℝ) / 2) * (m : ℝ) ^ (-(s : ℝ) / 2) =
                  (2 * p_A * (m : ℝ)) ^ (-(s : ℝ) / 2) := by
                rw [← Real.mul_rpow (by positivity) hm_pos.le]
              rw [hrpow]
              exact Real.rpow_le_rpow_of_nonpos hM_pos hM_hi
                (by have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; linarith)
        _ ≤ ((I.card.factorial : ℝ) / ∏ idx : Fin (s + 1), ((n_all idx).factorial : ℝ)) *
              ∏ idx : Fin (s + 1), q idx ^ n_all idx :=
              multinomial_near_mean_lower hs q hq_pos hq_sum hK_mult_nn hM_ge1 n_all
                (by rwa [Fintype.card_coe] at hn_all_sum) hn_all_ge1 hn_all_hi hn_all_dev
        _ = ∑ f ∈ univ.filter (fun f : {k : Fin m // k ∈ I} → Fin (s + 1) =>
              ∀ idx : Fin (s + 1), (univ.filter fun k => f k = idx).card = n_all idx),
              ∏ k, q (f k) := by
              have := (multinomial_prob_eq q n_all hn_all_sum).symm
              rwa [Fintype.card_coe] at this
        _ ≤ ∑ f : {k : Fin m // k ∈ I} → Fin (s + 1),
              if ∀ i : Fin s, y i - (h : ℝ) ≤ ((∑ k : Fin m, φ (merge (X_out, f) k) i : ℤ) : ℝ) ∧
                  ((∑ k : Fin m, φ (merge (X_out, f) k) i : ℤ) : ℝ) < y i
              then ∏ k, q (f k) else 0 := by
              rw [← Finset.sum_filter]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub_box
                fun f _ _ => Finset.prod_nonneg fun k _ => (hq_pos _).le
    · -- On bad `(I, X_out)`, LHS = `0 ≤ RHS`
      simp_rw [hgood_iff, if_neg hG, Finset.sum_const_zero, mul_zero]
      exact Finset.sum_nonneg fun X_in _ => by
        split_ifs
        · exact Finset.prod_nonneg fun k _ => hQ.1 _
        · exact le_rfl
  -- Step 3: Subtract `Pr[d_TV(P̂_m, Q) > δ] ≤ (c_mult / 4) * m^{-s/2}`
  have hbox_num : (c_mult / 2) * (m : ℝ) ^ (-(s : ℝ) / 2) ≤
      ∑ X : Fin m → D,
        if ∀ i : Fin s, y i - (h : ℝ) ≤ ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) ∧
            ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) < y i
        then ∏ k : Fin m, Q (X k) else 0 := by
    have h1 := mul_le_mul_of_nonneg_left hPr_good (by positivity : 0 ≤ c_mult * (m : ℝ) ^ (-(s : ℝ) / 2))
    linarith
  have htv_small : (∑ X : Fin m → D, if δ < tvDist (empDist X) Q then ∏ k : Fin m, Q (X k) else 0) ≤
      (c_mult / 4) * (m : ℝ) ^ (-(s : ℝ) / 2) := by
    have h1 := tvDist_iid_hoeffding hQ (lt_of_lt_of_le Nat.zero_lt_one hm1) hδ
    have hN_tv_le : N_tv ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    have h2 := hN_tv m hN_tv_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    have h3 : 2 * (Fintype.card D : ℝ) *
        Real.exp (-8 * δ ^ 2 * (m : ℝ) / ((Fintype.card D : ℝ) ^ 2)) ≤
        (c_mult / 4) * (m : ℝ) ^ (-(s : ℝ) / 2) := by
      have hmul := mul_le_mul_of_nonneg_right h2.le (Real.rpow_pos_of_pos hm_pos (-(s : ℝ) / 2)).le
      have hcancel : (m : ℝ) ^ ((s : ℝ) / 2) * (m : ℝ) ^ (-(s : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hm_pos, show (s : ℝ) / 2 + -(s : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      calc 2 * (Fintype.card D : ℝ) * Real.exp (-8 * δ ^ 2 * (m : ℝ) / ((Fintype.card D : ℝ) ^ 2))
          = ((m : ℝ) ^ ((s : ℝ) / 2) * (m : ℝ) ^ (-(s : ℝ) / 2)) *
              (2 * (Fintype.card D : ℝ) * Real.exp (-8 * δ ^ 2 * (m : ℝ) / ((Fintype.card D : ℝ) ^ 2))) := by
            rw [hcancel, one_mul]
        _ = ((m : ℝ) ^ ((s : ℝ) / 2) * (2 * (Fintype.card D : ℝ) *
              Real.exp (-8 * δ ^ 2 * (m : ℝ) / ((Fintype.card D : ℝ) ^ 2)))) * (m : ℝ) ^ (-(s : ℝ) / 2) := by ring
        _ ≤ (c_mult / 4) * (m : ℝ) ^ (-(s : ℝ) / 2) := hmul
    exact h1.trans h3
  have hsplit : (∑ X : Fin m → D,
        if ∀ i : Fin s, y i - (h : ℝ) ≤ ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) ∧
            ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) < y i
        then ∏ k : Fin m, Q (X k) else 0) ≤
      (∑ X : Fin m → D,
        if (∀ i : Fin s, y i - (h : ℝ) ≤ ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) ∧
              ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) < y i) ∧
            tvDist (empDist X) Q ≤ δ
        then ∏ k : Fin m, Q (X k) else 0) +
      (∑ X : Fin m → D, if δ < tvDist (empDist X) Q then ∏ k : Fin m, Q (X k) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro X _
    have hnn : 0 ≤ ∏ k : Fin m, Q (X k) := Finset.prod_nonneg fun k _ => hQ.1 _
    by_cases h1 : ∀ i : Fin s, y i - (h : ℝ) ≤ ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) ∧
        ((∑ k : Fin m, φ (X k) i : ℤ) : ℝ) < y i
    · by_cases h2 : tvDist (empDist X) Q ≤ δ
      · have hnot : ¬ (δ < tvDist (empDist X) Q) := not_lt.mpr h2
        simp only [h1, h2, hnot, and_true, ↓reduceIte, add_zero, le_rfl]
      · have hgt : δ < tvDist (empDist X) Q := lt_of_not_ge h2
        simp only [h1, h2, hgt, and_false, ↓reduceIte, zero_add]
        split_ifs <;> linarith
    · simp only [h1, false_and, ↓reduceIte, zero_add]
      split_ifs <;> linarith
  linarith

end LocalBox

end

end InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve
