import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.Basic

/-!
# Section V (Combinatorial Core): 2-Increasing Chains and Triangular Pivot Extraction

Formalizes:
- **Lemma 7 (`lem:2-chain`)**: Self-contained `q`-ary `2`-increasing chain lemma
  (if `|S| > (1 + C(q, 2) N) q^{2(h-1)}`, then `∃ w ∈ S` such that `S - w` contains a
  `2`-increasing chain of length `h`).
- **Lemma 9(1) (`lem:tri-save` Part 1)**: Triangular pivot extraction from an affine
  coefficient pattern `S ⊆ 𝔽^{ℓ+1}` of size `t = ℓ + 1 + N` (`N ≥ 1`).
-/

open scoped BigOperators Classical
open Finset

namespace InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

noncomputable section

section CombinatorialChains

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]

/-- A sequence `v : Fin h → Fin N → 𝔽` is a `2`-increasing chain if each `v j` has at least `2`
support coordinates disjoint from all previous `v i` (`i < j`). -/
def IsTwoIncreasingChain {N h : ℕ} (v : Fin h → Fin N → 𝔽) : Prop :=
  ∀ j : Fin h, 2 ≤ (univ.filter fun c : Fin N => v j c ≠ 0 ∧ ∀ i : Fin h, i < j → v i c = 0).card

/-- Elementary inequality for `q ≥ 2`: `q ≤ 1 + q.choose 2`. -/
private lemma le_one_add_choose_two {q : ℕ} (hq : 2 ≤ q) : q ≤ 1 + q.choose 2 := by
  have h : 2 * q.choose 2 = q * (q - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel']
    exact Nat.even_mul_pred_self q |>.two_dvd
  have h2 : 2 * q ≤ 2 + q * (q - 1) := by
    cases q with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        nlinarith
  omega

/-- Elementary inequality for any `d ≥ 1`: `d ≤ 1 + d.choose 2`. -/
private lemma nat_le_one_add_choose_two {d : ℕ} (hd : 1 ≤ d) : d ≤ 1 + d.choose 2 := by
  rcases eq_or_lt_of_le hd with rfl | h2
  · simp
  · exact le_one_add_choose_two (by omega)

/-- `2 × 2` box lemma: every `T ⊆ 𝔽^m` (`m ≥ 1`) with `|T| > 1 + C(q, 2) * m` admits two distinct
coordinates `i₁ ≠ i₂` and symbols `a₁ ≠ b₁, a₂ ≠ b₂` with `{a₁, b₁} × {a₂, b₂} ⊆ T|_{{i₁, i₂}}`. -/
lemma box_lemma_2x2 {m : ℕ} (hm : 1 ≤ m) (T : Finset (Fin m → 𝔽))
    (hT : 1 + (Fintype.card 𝔽).choose 2 * m < T.card) :
    ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧
      ∃ a₁ b₁ a₂ b₂ : 𝔽, a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧
        (∃ x ∈ T, x i₁ = a₁ ∧ x i₂ = a₂) ∧
        (∃ x ∈ T, x i₁ = a₁ ∧ x i₂ = b₂) ∧
        (∃ x ∈ T, x i₁ = b₁ ∧ x i₂ = a₂) ∧
        (∃ x ∈ T, x i₁ = b₁ ∧ x i₂ = b₂) := by
  induction m, hm using Nat.le_induction with
  | base =>
    exfalso
    have hq2 : 2 ≤ Fintype.card 𝔽 := by have := Fintype.one_lt_card (α := 𝔽); omega
    have hcard : T.card ≤ Fintype.card 𝔽 := by
      calc T.card ≤ Fintype.card (Fin 1 → 𝔽) := Finset.card_le_univ T
        _ = Fintype.card 𝔽 := by simp
    have hle := le_one_add_choose_two hq2
    omega
  | succ k hk ih =>
    -- Split `T` along the last coordinate `Fin.last k` into fibers `T_a ⊆ 𝔽^k`
    let proj : (Fin (k + 1) → 𝔽) → (Fin k → 𝔽) := fun x i => x i.castSucc
    let fiber : 𝔽 → Finset (Fin k → 𝔽) := fun a =>
      (T.filter fun x => x (Fin.last k) = a).image proj
    let U₀ : Finset (Fin k → 𝔽) := T.image proj
    -- For each `y ∈ U₀`, let `mult y = |{a : y ∈ fiber a}|`
    have hT_eq : T.card = ∑ y ∈ U₀, (univ.filter fun a : 𝔽 => y ∈ fiber a).card := by
      -- Bijection between `T` and `Σ y ∈ U₀, {a : y ∈ fiber a}`
      have h1 : T.card = ∑ y ∈ U₀, (T.filter fun x => proj x = y).card := by
        simpa [U₀] using Finset.card_eq_sum_card_fiberwise (f := proj) (s := T) (t := U₀)
          (fun x hx => Finset.mem_image_of_mem proj hx)
      rw [h1]
      apply Finset.sum_congr rfl
      intro y _
      refine Finset.card_nbij (fun x => x (Fin.last k)) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, fiber, mem_image] at hx ⊢
        exact ⟨x, ⟨hx.1, rfl⟩, hx.2⟩
      · intro x₁ hx₁ x₂ hx₂ hlast
        simp only [Finset.mem_coe, mem_filter] at hx₁ hx₂
        funext i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · exact congr_fun (hx₁.2.trans hx₂.2.symm) j
        · exact hlast
      · intro a ha
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, fiber, mem_image] at ha
        rcases ha with ⟨x, hx, hproj⟩
        exact ⟨x, by simp only [Finset.mem_coe, mem_filter]; exact ⟨hx.1, hproj⟩, hx.2⟩
    -- Bound `mult y ≤ 1 + (mult y).choose 2` and sum over `y ∈ U₀`
    have hsum_bound : T.card ≤ U₀.card +
        ∑ p ∈ (univ : Finset 𝔽).powersetCard 2,
          (U₀.filter fun y => ∀ a ∈ p, y ∈ fiber a).card := by
      rw [hT_eq]
      have hstep1 : ∑ y ∈ U₀, (univ.filter fun a : 𝔽 => y ∈ fiber a).card ≤
          ∑ y ∈ U₀, (1 + ((univ.filter fun a : 𝔽 => y ∈ fiber a).card).choose 2) := by
        apply Finset.sum_le_sum
        intro y hy
        apply nat_le_one_add_choose_two
        rcases mem_image.mp hy with ⟨x, hx, rfl⟩
        exact Finset.card_pos.mpr ⟨x (Fin.last k), mem_filter.mpr
          ⟨mem_univ _, mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩, rfl⟩⟩⟩
      refine hstep1.trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      apply Nat.add_le_add_left
      -- Double-count pairs `(y, p)` with `y ∈ U₀`, `p ∈ powersetCard 2`, `∀ a ∈ p, y ∈ fiber a`
      have hdc : ∑ y ∈ U₀, ((univ.filter fun a : 𝔽 => y ∈ fiber a).card).choose 2 =
          ∑ p ∈ (univ : Finset 𝔽).powersetCard 2,
            (U₀.filter fun y => ∀ a ∈ p, y ∈ fiber a).card := by
        have hlhs : ∀ y ∈ U₀, ((univ.filter fun a : 𝔽 => y ∈ fiber a).card).choose 2 =
            ((univ : Finset 𝔽).powersetCard 2 |>.filter fun p => ∀ a ∈ p, y ∈ fiber a).card := by
          intro y _
          rw [← Finset.card_powersetCard]
          congr 1
          ext p
          simp only [mem_powersetCard, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hsub, hcard⟩
            exact ⟨⟨fun a _ => mem_univ a, hcard⟩, fun a ha => (mem_filter.mp (hsub ha)).2⟩
          · rintro ⟨⟨_, hcard⟩, hall⟩
            exact ⟨fun a ha => mem_filter.mpr ⟨mem_univ a, hall a ha⟩, hcard⟩
        rw [Finset.sum_congr rfl hlhs]
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
      exact le_of_eq hdc
    -- Either `U₀.card > 1 + C(q, 2) * k` (use IH) or some pair `p = {a, b}` has `≥ 2` common elements
    by_cases hU0 : 1 + (Fintype.card 𝔽).choose 2 * k < U₀.card
    · obtain ⟨i₁, i₂, hne, a₁, b₁, a₂, b₂, hab1, hab2, h11, h12, h21, h22⟩ := ih U₀ hU0
      refine ⟨i₁.castSucc, i₂.castSucc, fun h => hne (Fin.castSucc_injective k h),
        a₁, b₁, a₂, b₂, hab1, hab2, ?_, ?_, ?_, ?_⟩
      · rcases h11 with ⟨y, hy, hy1, hy2⟩
        rcases mem_image.mp hy with ⟨x, hx, rfl⟩
        exact ⟨x, hx, hy1, hy2⟩
      · rcases h12 with ⟨y, hy, hy1, hy2⟩
        rcases mem_image.mp hy with ⟨x, hx, rfl⟩
        exact ⟨x, hx, hy1, hy2⟩
      · rcases h21 with ⟨y, hy, hy1, hy2⟩
        rcases mem_image.mp hy with ⟨x, hx, rfl⟩
        exact ⟨x, hx, hy1, hy2⟩
      · rcases h22 with ⟨y, hy, hy1, hy2⟩
        rcases mem_image.mp hy with ⟨x, hx, rfl⟩
        exact ⟨x, hx, hy1, hy2⟩
    · -- Otherwise, the sum over `C(q, 2)` pairs exceeds `C(q, 2)`, so some pair has count `≥ 2`
      have hpair_sum : (Fintype.card 𝔽).choose 2 <
          ∑ p ∈ (univ : Finset 𝔽).powersetCard 2,
            (U₀.filter fun y => ∀ a ∈ p, y ∈ fiber a).card := by
        have hmul : (Fintype.card 𝔽).choose 2 * (k + 1) =
            (Fintype.card 𝔽).choose 2 * k + (Fintype.card 𝔽).choose 2 := by ring
        omega
      have hex_pair : ∃ p ∈ (univ : Finset 𝔽).powersetCard 2,
          2 ≤ (U₀.filter fun y => ∀ a ∈ p, y ∈ fiber a).card := by
        by_contra hall
        push Not at hall
        have hle : ∑ p ∈ (univ : Finset 𝔽).powersetCard 2,
            (U₀.filter fun y => ∀ a ∈ p, y ∈ fiber a).card ≤
            ∑ _p ∈ (univ : Finset 𝔽).powersetCard 2, 1 := by
          apply Finset.sum_le_sum
          intro p hp
          have := hall p hp
          omega
        simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          smul_eq_mul, mul_one] at hle
        omega
      obtain ⟨p, hp, hcard2⟩ := hex_pair
      rcases Finset.card_eq_two.mp (mem_powersetCard.mp hp).2 with ⟨a₂, b₂, hab2, rfl⟩
      have hlt2 : 1 < (U₀.filter fun y => ∀ a ∈ ({a₂, b₂} : Finset 𝔽), y ∈ fiber a).card := by omega
      obtain ⟨y₁, hy₁, y₂, hy₂, hyne⟩ := Finset.one_lt_card.mp hlt2
      have hdiff : ∃ i₁ : Fin k, y₁ i₁ ≠ y₂ i₁ := by
        by_contra h
        push Not at h
        exact hyne (funext h)
      obtain ⟨i₁, hi₁⟩ := hdiff
      have hy1_mem := (mem_filter.mp hy₁).2
      have hy2_mem := (mem_filter.mp hy₂).2
      have h1a : y₁ ∈ fiber a₂ := hy1_mem a₂ (by simp)
      have h1b : y₁ ∈ fiber b₂ := hy1_mem b₂ (by simp)
      have h2a : y₂ ∈ fiber a₂ := hy2_mem a₂ (by simp)
      have h2b : y₂ ∈ fiber b₂ := hy2_mem b₂ (by simp)
      rcases mem_image.mp h1a with ⟨x1a, hx1a, hpx1a⟩
      rcases mem_image.mp h1b with ⟨x1b, hx1b, hpx1b⟩
      rcases mem_image.mp h2a with ⟨x2a, hx2a, hpx2a⟩
      rcases mem_image.mp h2b with ⟨x2b, hx2b, hpx2b⟩
      refine ⟨i₁.castSucc, Fin.last k, Fin.castSucc_ne_last i₁,
        y₁ i₁, y₂ i₁, a₂, b₂, hi₁, hab2, ?_, ?_, ?_, ?_⟩
      · exact ⟨x1a, (mem_filter.mp hx1a).1, congr_fun hpx1a i₁, (mem_filter.mp hx1a).2⟩
      · exact ⟨x1b, (mem_filter.mp hx1b).1, congr_fun hpx1b i₁, (mem_filter.mp hx1b).2⟩
      · exact ⟨x2a, (mem_filter.mp hx2a).1, congr_fun hpx2a i₁, (mem_filter.mp hx2a).2⟩
      · exact ⟨x2b, (mem_filter.mp hx2b).1, congr_fun hpx2b i₁, (mem_filter.mp hx2b).2⟩

/-- **Lemma 7 (`lem:2-chain`)**: Self-contained `q`-ary `2`-increasing chain lemma. -/
theorem lem_two_increasing_chain {N h : ℕ} (hN : 1 ≤ N) (hh : 1 ≤ h)
    (S : Finset (Fin N → 𝔽))
    (hS : (1 + (Fintype.card 𝔽).choose 2 * N) * (Fintype.card 𝔽) ^ (2 * (h - 1)) < S.card) :
    ∃ w ∈ S, ∃ v : Fin h → Fin N → 𝔽,
      (∀ j : Fin h, v j + w ∈ S) ∧ IsTwoIncreasingChain v := by
  induction h, hh using Nat.le_induction generalizing S with
  | base =>
    simp only [Nat.sub_self, mul_zero, pow_zero, mul_one] at hS
    obtain ⟨i₁, i₂, hne, a₁, b₁, a₂, b₂, hab1, hab2, h11, _, _, h22⟩ := box_lemma_2x2 hN S hS
    rcases h11 with ⟨w, hw, hw1, hw2⟩
    rcases h22 with ⟨u, hu, hu1, hu2⟩
    refine ⟨w, hw, fun _ => u - w, fun _ => by simpa [sub_add_cancel] using hu, ?_⟩
    intro j
    have hsub : ({i₁, i₂} : Finset (Fin N)) ⊆
        univ.filter fun c : Fin N => (u - w) c ≠ 0 ∧ ∀ i : Fin 1, i < j → (u - w) c = 0 := by
      intro c hc
      simp only [mem_insert, mem_singleton] at hc
      simp only [mem_filter, mem_univ, true_and, Pi.sub_apply]
      refine ⟨?_, fun i hi => by omega⟩
      rcases hc with rfl | rfl
      · exact sub_ne_zero.mpr (by rw [hu1, hw1]; exact hab1.symm)
      · exact sub_ne_zero.mpr (by rw [hu2, hw2]; exact hab2.symm)
    calc 2 = ({i₁, i₂} : Finset (Fin N)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  | succ k hk ih =>
    have hq_pos : 0 < Fintype.card 𝔽 := Fintype.card_pos
    have hS_box : 1 + (Fintype.card 𝔽).choose 2 * N < S.card := by
      have hpow_ge : 1 ≤ (Fintype.card 𝔽) ^ (2 * k) := Nat.one_le_pow _ _ hq_pos
      have : (1 + (Fintype.card 𝔽).choose 2 * N) * 1 ≤
          (1 + (Fintype.card 𝔽).choose 2 * N) * (Fintype.card 𝔽) ^ (2 * k) :=
        Nat.mul_le_mul_left _ hpow_ge
      simp only [Nat.add_sub_cancel] at hS
      omega
    obtain ⟨i₁, i₂, hne, a₁, b₁, a₂, b₂, hab1, hab2, h11, h12, h21, h22⟩ := box_lemma_2x2 hN S hS_box
    -- Pigeonhole over `(c₁, c₂) ∈ 𝔽 × 𝔽` to get a fiber `T ⊆ S` with `|T| > (1 + C(q,2)N) q^{2(k-1)}`
    have hfib_sum : S.card = ∑ p : 𝔽 × 𝔽, (S.filter fun x => (x i₁, x i₂) = p).card := by
      simpa using Finset.card_eq_sum_card_fiberwise (f := fun x : Fin N → 𝔽 => (x i₁, x i₂))
        (s := S) (t := (univ : Finset (𝔽 × 𝔽))) (fun _ _ => mem_univ _)
    have hex_fib : ∃ p : 𝔽 × 𝔽,
        (1 + (Fintype.card 𝔽).choose 2 * N) * (Fintype.card 𝔽) ^ (2 * (k - 1)) <
          (S.filter fun x => (x i₁, x i₂) = p).card := by
      by_contra hall
      push Not at hall
      have hle : S.card ≤ ∑ _p : 𝔽 × 𝔽,
          (1 + (Fintype.card 𝔽).choose 2 * N) * (Fintype.card 𝔽) ^ (2 * (k - 1)) := by
        rw [hfib_sum]
        exact Finset.sum_le_sum fun p _ => hall p
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul] at hle
      have hpow_eq : (Fintype.card 𝔽 * Fintype.card 𝔽) *
          ((1 + (Fintype.card 𝔽).choose 2 * N) * (Fintype.card 𝔽) ^ (2 * (k - 1))) =
          (1 + (Fintype.card 𝔽).choose 2 * N) * (Fintype.card 𝔽) ^ (2 * k) := by
        have h2k : 2 * k = 2 * (k - 1) + 2 := by omega
        rw [h2k, pow_add, pow_two]
        ring
      simp only [Nat.add_sub_cancel] at hS
      omega
    obtain ⟨⟨c₁, c₂⟩, hT_card⟩ := hex_fib
    let T := S.filter fun x => (x i₁, x i₂) = (c₁, c₂)
    obtain ⟨w, hwT, v', hv'_mem, hv'_chain⟩ := ih T hT_card
    have hwS : w ∈ S := (mem_filter.mp hwT).1
    have hw_coords : w i₁ = c₁ ∧ w i₂ = c₂ := Prod.mk.inj (mem_filter.mp hwT).2
    -- Pick `u ∈ S` differing from `(c₁, c₂)` at both `i₁` and `i₂`
    have hex_u : ∃ u ∈ S, u i₁ ≠ c₁ ∧ u i₂ ≠ c₂ := by
      by_cases h1 : a₁ = c₁
      · by_cases h2 : a₂ = c₂
        · rcases h22 with ⟨u, hu, hu1, hu2⟩
          exact ⟨u, hu, by rw [hu1, ← h1]; exact hab1.symm, by rw [hu2, ← h2]; exact hab2.symm⟩
        · rcases h21 with ⟨u, hu, hu1, hu2⟩
          exact ⟨u, hu, by rw [hu1, ← h1]; exact hab1.symm, by rw [hu2]; exact h2⟩
      · by_cases h2 : a₂ = c₂
        · rcases h12 with ⟨u, hu, hu1, hu2⟩
          exact ⟨u, hu, by rw [hu1]; exact h1, by rw [hu2, ← h2]; exact hab2.symm⟩
        · rcases h11 with ⟨u, hu, hu1, hu2⟩
          exact ⟨u, hu, by rw [hu1]; exact h1, by rw [hu2]; exact h2⟩
    obtain ⟨u, huS, hu1, hu2⟩ := hex_u
    -- Append `u - w` as the last vector of the chain
    refine ⟨w, hwS, Fin.snoc (α := fun _ => Fin N → 𝔽) v' (u - w), ?_, ?_⟩
    · intro j
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc]
        exact (mem_filter.mp (hv'_mem j')).1
      · simp only [Fin.snoc_last, sub_add_cancel]
        exact huS
    · intro j
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · have hprev := hv'_chain j'
        refine hprev.trans (Finset.card_le_card ?_)
        intro c hc
        simp only [mem_filter, mem_univ, true_and, Fin.snoc_castSucc] at hc ⊢
        refine ⟨hc.1, ?_⟩
        intro i hi
        have hik : i.val < k := lt_trans hi j'.isLt
        have hi_eq : i = (⟨i.val, hik⟩ : Fin k).castSucc := by ext; rfl
        rw [hi_eq, Fin.snoc_castSucc]
        exact hc.2 ⟨i.val, hik⟩ hi
      · -- At `j = Fin.last k`, `{i₁, i₂}` are both nonzero in `u - w` and zero in all `v' i`
        have hsub : ({i₁, i₂} : Finset (Fin N)) ⊆
            univ.filter fun c : Fin N =>
              Fin.snoc (α := fun _ => Fin N → 𝔽) v' (u - w) (Fin.last k) c ≠ 0 ∧
              ∀ i : Fin (k + 1), i < Fin.last k →
                Fin.snoc (α := fun _ => Fin N → 𝔽) v' (u - w) i c = 0 := by
          intro c hc
          simp only [mem_insert, mem_singleton] at hc
          simp only [mem_filter, mem_univ, true_and, Fin.snoc_last, Pi.sub_apply]
          refine ⟨?_, ?_⟩
          · rcases hc with rfl | rfl
            · exact sub_ne_zero.mpr (by rw [hw_coords.1]; exact hu1)
            · exact sub_ne_zero.mpr (by rw [hw_coords.2]; exact hu2)
          · intro i hi
            have hik : i.val < k := hi
            have hi_eq : i = (⟨i.val, hik⟩ : Fin k).castSucc := by ext; rfl
            rw [hi_eq, Fin.snoc_castSucc]
            have hmemT := (mem_filter.mp (hv'_mem ⟨i.val, hik⟩)).2
            have hcoords := Prod.mk.inj hmemT
            rcases hc with hc | hc
            · rw [hc]
              have h1 : v' ⟨i.val, hik⟩ i₁ + w i₁ = c₁ := hcoords.1
              rw [hw_coords.1] at h1
              exact add_right_cancel (b := c₁) (by simpa using h1)
            · rw [hc]
              have h2 : v' ⟨i.val, hik⟩ i₂ + w i₂ = c₂ := hcoords.2
              rw [hw_coords.2] at h2
              exact add_right_cancel (b := c₂) (by simpa using h2)
        calc 2 = ({i₁, i₂} : Finset (Fin N)).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card hsub

/-! ### Lemma 9(1) (`lem:tri-save` Part 1): Triangular Pivot Extraction -/

/-- Auxiliary triangular fiber extraction: any `S_ext ⊆ 𝔽^{ℓ+1}` with `|S_ext| ≥ q^h` (`h ≥ 1`)
contains `u₀, u₁, ..., u_h ∈ S_ext` and `h` distinct coordinates `p₁, ..., p_h` such that
`(u_j - u₀)_{p_j} ≠ 0` and `(u_j - u₀)_{p_{j'}} = 0` for all `1 ≤ j < j' ≤ h`. -/
lemma triangular_fiber_extraction {ℓ h : ℕ} (S_ext : Finset (Fin (ℓ + 1) → 𝔽))
    (hcard : (Fintype.card 𝔽) ^ h ≤ S_ext.card) :
    ∃ (u₀ : Fin (ℓ + 1) → 𝔽) (u : Fin h → Fin (ℓ + 1) → 𝔽) (p : Fin h → Fin (ℓ + 1)),
      u₀ ∈ S_ext ∧
      (∀ j, u j ∈ S_ext) ∧
      Function.Injective p ∧
      (∀ j, u j (p j) ≠ u₀ (p j)) ∧
      (∀ j j' : Fin h, j < j' → u j (p j') = u₀ (p j')) := by
  induction h generalizing S_ext with
  | zero =>
    simp only [pow_zero] at hcard
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < S_ext.card)
    exact ⟨u₀, Fin.elim0, Fin.elim0, hu₀, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0⟩
  | succ k ih =>
    have hq2 : 2 ≤ Fintype.card 𝔽 := by have := Fintype.one_lt_card (α := 𝔽); omega
    have h2le : 2 ≤ S_ext.card := by
      have : 2 ≤ (Fintype.card 𝔽) ^ (k + 1) := by
        calc 2 ≤ Fintype.card 𝔽 := hq2
          _ = (Fintype.card 𝔽) ^ 1 := (pow_one _).symm
          _ ≤ (Fintype.card 𝔽) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    -- Pick two distinct elements in `S_ext` to find a nonconstant coordinate `p_last`
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S_ext.card)
    have hdiff : ∃ p_last : Fin (ℓ + 1), x₁ p_last ≠ x₂ p_last := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨p_last, hp_last⟩ := hdiff
    -- Pick a largest fiber `S' = {x ∈ S_ext | x p_last = c}` with `|S'| ≥ q^k`
    have hfib_sum : S_ext.card = ∑ c : 𝔽, (S_ext.filter fun x => x p_last = c).card := by
      simpa using Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (ℓ + 1) → 𝔽 => x p_last)
        (s := S_ext) (t := (univ : Finset 𝔽)) (fun _ _ => mem_univ _)
    have hex_fib : ∃ c : 𝔽, (Fintype.card 𝔽) ^ k ≤ (S_ext.filter fun x => x p_last = c).card := by
      by_contra hall
      push Not at hall
      have hle : S_ext.card < ∑ _c : 𝔽, (Fintype.card 𝔽) ^ k := by
        rw [hfib_sum]
        exact Finset.sum_lt_sum_of_nonempty univ_nonempty (fun c _ => hall c)
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
      rw [pow_succ'] at hcard
      omega
    obtain ⟨c, hS'_card⟩ := hex_fib
    let S' := S_ext.filter fun x => x p_last = c
    obtain ⟨u₀, u', p', hu₀', hu'_mem, hp'_inj, hp'_ne, hp'_eq⟩ := ih S' hS'_card
    -- Since `x₁ p_last ≠ x₂ p_last`, at least one of `x₁, x₂` lies outside `S'`
    have hex_out : ∃ u_last ∈ S_ext, u_last p_last ≠ c := by
      by_cases h1 : x₁ p_last = c
      · exact ⟨x₂, hx₂, fun h2 => hp_last (h1.trans h2.symm)⟩
      · exact ⟨x₁, hx₁, h1⟩
    obtain ⟨u_last, hu_last, hu_last_ne⟩ := hex_out
    have hu0_c : u₀ p_last = c := (mem_filter.mp hu₀').2
    -- Note `p_last ∉ range p'` because every element of `S'` has value `c` at `p_last`
    have hp_last_not : ∀ j : Fin k, p' j ≠ p_last := by
      intro j heq
      have h1 : u' j (p' j) = c := by rw [heq]; exact (mem_filter.mp (hu'_mem j)).2
      have h2 : u₀ (p' j) = c := by rw [heq]; exact hu0_c
      exact hp'_ne j (h1.trans h2.symm)
    refine ⟨u₀, Fin.snoc (α := fun _ => Fin (ℓ + 1) → 𝔽) u' u_last,
      Fin.snoc (α := fun _ => Fin (ℓ + 1)) p' p_last,
      (mem_filter.mp hu₀').1, ?_, ?_, ?_, ?_⟩
    · intro j
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · simpa using (mem_filter.mp (hu'_mem j')).1
      · simpa using hu_last
    · intro j₁ j₂ h
      rcases Fin.eq_castSucc_or_eq_last j₁ with ⟨j₁', rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j₂ with ⟨j₂', rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc] at h
        exact congr_arg Fin.castSucc (hp'_inj h)
      · simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
        exact absurd h (hp_last_not j₁')
      · simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
        exact absurd h.symm (hp_last_not j₂')
      · rfl
    · intro j
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · simpa using hp'_ne j'
      · simpa [hu0_c] using hu_last_ne
    · intro j j' hlt
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j₁, rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last j' with ⟨j₂, rfl⟩ | rfl
        · simp only [Fin.snoc_castSucc]
          exact hp'_eq j₁ j₂ hlt
        · simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [(mem_filter.mp (hu'_mem j₁)).2, hu0_c]
      · exfalso
        exact not_lt_of_ge (Fin.le_last j') hlt

/-- **Lemma 9(1) (`lem:tri-save` Part 1)**: Triangular pivot extraction.
Given an affine pattern `S ⊆ 𝔽^{ℓ+1}` of size `ℓ + 1 + N` (`N ≥ 1`) containing all standard
basis vectors `e_0, ..., e_ℓ` with coordinate sum `1`, let `J = max 1 (Nat.log q N - 1)`.
Then there exists an affine basis `B : Fin (ℓ + 1) → Fin (ℓ + 1) → 𝔽` (obtained from the
standard basis by replacing at most one vector by an element of `S` and permuting) and `J`
distinct extra elements of `S` expressed in the basis `B` as `a_j • B (i_j) + v_j` with
`a_j ≠ 0`, `i_1 < ... < i_J`, `v_j` supported strictly before `i_j` (with sum `1 - a_j`), and
`a_j • B (i_j) + v_j ≠ B (i_j)`. -/
theorem lem_triangular_pivot_extraction {ℓ N : ℕ} (hN : 1 ≤ N)
    (S : Finset (Fin (ℓ + 1) → 𝔽))
    (hsum1 : ∀ u ∈ S, ∑ i : Fin (ℓ + 1), u i = 1)
    (hstd : ∀ i : Fin (ℓ + 1), Pi.single i (1 : 𝔽) ∈ S)
    (hcard : S.card = ℓ + 1 + N) :
    let J := max 1 (Nat.log (Fintype.card 𝔽) N - 1)
    ∃ (B : Fin (ℓ + 1) → Fin (ℓ + 1) → 𝔽)
      (c_mat : Fin J → Fin (ℓ + 1) → 𝔽)
      (piv : Fin J → Fin (ℓ + 1)),
      (∀ i, B i ∈ S) ∧
      LinearIndependent 𝔽 B ∧
      StrictMono piv ∧
      Function.Injective (fun j : Fin J => ∑ i : Fin (ℓ + 1), c_mat j i • B i) ∧
      (∀ j : Fin J, (∑ i : Fin (ℓ + 1), c_mat j i • B i) ∈ S) ∧
      (∀ j : Fin J, ∑ i : Fin (ℓ + 1), c_mat j i = 1) ∧
      (∀ j : Fin J, c_mat j (piv j) ≠ 0) ∧
      (∀ j : Fin J, ∀ i : Fin (ℓ + 1), piv j < i → c_mat j i = 0) ∧
      (∀ j : Fin J, (∑ i : Fin (ℓ + 1), c_mat j i • B i) ≠ B (piv j)) := by
  intro J
  let stdFinset : Finset (Fin (ℓ + 1) → 𝔽) := univ.image (fun i : Fin (ℓ + 1) => Pi.single i (1 : 𝔽))
  have hstd_sub : stdFinset ⊆ S := by
    intro x hx
    rcases mem_image.mp hx with ⟨i, _, rfl⟩
    exact hstd i
  have hstd_card : stdFinset.card = ℓ + 1 := by
    rw [Finset.card_image_of_injective _ (fun i j h => by
      by_contra hne
      have := congr_fun h i
      simp [Pi.single_apply, hne] at this)]
    simp
  let S_ext : Finset (Fin (ℓ + 1) → 𝔽) := S \ stdFinset
  have hSext_card : S_ext.card = N := by
    rw [Finset.card_sdiff_of_subset hstd_sub, hcard, hstd_card]; omega
  -- Case 1: `J = 1` (i.e. `Nat.log q N ≤ 2`)
  by_cases hJ1 : J = 1
  · -- Pick any `u ∈ S_ext`; find a coordinate `i₁` with `u i₁ ≠ 0` and swap `i₁` to `Fin.last ℓ`
    obtain ⟨u, hu_ext⟩ := Finset.card_pos.mp (by omega : 0 < S_ext.card)
    have huS : u ∈ S := (mem_sdiff.mp hu_ext).1
    have hu_not_std : u ∉ stdFinset := (mem_sdiff.mp hu_ext).2
    have hu_sum : ∑ i : Fin (ℓ + 1), u i = 1 := hsum1 u huS
    have hex_nz : ∃ i₁ : Fin (ℓ + 1), u i₁ ≠ 0 := by
      by_contra h; push Not at h
      simp [h] at hu_sum
    obtain ⟨i₁, hi₁⟩ := hex_nz
    let σ : Equiv.Perm (Fin (ℓ + 1)) := Equiv.swap i₁ (Fin.last ℓ)
    let B : Fin (ℓ + 1) → Fin (ℓ + 1) → 𝔽 := fun i => Pi.single (σ i) (1 : 𝔽)
    have hB_li : LinearIndependent 𝔽 B := by
      have hstd_li : LinearIndependent 𝔽 (fun i : Fin (ℓ + 1) => Pi.single (M := fun _ => 𝔽) i (1 : 𝔽)) := by
        rw [Fintype.linearIndependent_iff]; intro g hg i
        have := congr_fun hg i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        rw [Finset.sum_eq_single i] at this
        · simpa using this
        · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
        · intro h; exact absurd (mem_univ _) h
      exact hstd_li.comp σ σ.injective
    have hu_rep : ∑ i : Fin (ℓ + 1), u (σ i) • B i = u := by
      ext k
      simp only [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (σ.symm k)]
      · simp
      · intro i _ hne
        have : σ i ≠ k := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
        simp [Pi.single_eq_of_ne (Ne.symm this)]
      · intro h; exact absurd (mem_univ _) h
    refine ⟨B, fun _ i => u (σ i), fun _ => Fin.last ℓ, fun i => hstd (σ i), hB_li, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j₁ j₂ hlt; omega
    · intro j₁ j₂ _; exact Fin.ext (by omega)
    · intro _; rw [hu_rep]; exact huS
    · intro _; rw [Equiv.sum_comp σ u]; exact hu_sum
    · intro _; simp [σ, hi₁]
    · intro _ i hi; exact absurd hi (not_lt_of_ge (Fin.le_last i))
    · intro _
      rw [hu_rep]
      intro heq
      apply hu_not_std
      rw [heq]
      exact mem_image_of_mem _ (mem_univ _)
  · -- Case 2: `J ≥ 2`, so `h := Nat.log q N ≥ 2` and `q^h ≤ N = |S_ext|`
    have hq2 : 2 ≤ Fintype.card 𝔽 := by have := Fintype.one_lt_card (α := 𝔽); omega
    let h := Nat.log (Fintype.card 𝔽) N
    have hJ_eq : J = h - 1 := by
      dsimp only [J, h] at hJ1 ⊢; omega
    have hh_ge2 : 2 ≤ h := by omega
    have hqh_le : (Fintype.card 𝔽) ^ h ≤ S_ext.card := by
      rw [hSext_card]
      exact Nat.pow_log_le_self (Fintype.card 𝔽) (by omega : N ≠ 0)
    obtain ⟨u₀, u, p, hu₀_ext, hu_ext, hp_inj, hp_ne, hp_eq⟩ :=
      triangular_fiber_extraction S_ext hqh_le
    -- We construct the permutation of `Fin (ℓ+1)` putting non-pivots (and possibly replaced pivot `p_s`)
    -- first, followed by the `J = h - 1` retained pivots in increasing order.
    -- Determine whether `∃ s : Fin h, u₀ (p s) ≠ 0`, and if so pick the largest such `s`.
    have hex_split : (∀ s : Fin h, u₀ (p s) = 0) ∨
        ∃ s : Fin h, u₀ (p s) ≠ 0 ∧ ∀ j : Fin h, s < j → u₀ (p j) = 0 := by
      by_cases hall : ∀ s : Fin h, u₀ (p s) = 0
      · exact Or.inl hall
      · right
        push Not at hall
        let nz := univ.filter fun s : Fin h => u₀ (p s) ≠ 0
        have hnz : nz.Nonempty := by
          rcases hall with ⟨s, hs⟩; exact ⟨s, mem_filter.mpr ⟨mem_univ s, hs⟩⟩
        let s_max := nz.max' hnz
        refine ⟨s_max, (mem_filter.mp (Finset.max'_mem nz hnz)).2, ?_⟩
        intro j hlt
        by_contra hne0
        have hmem : j ∈ nz := mem_filter.mpr ⟨mem_univ j, hne0⟩
        exact not_le_of_gt hlt (Finset.le_max' nz j hmem)
    -- Helper to place `J` distinct indices `q_piv : Fin J → Fin (ℓ + 1)` at the top of `Fin (ℓ + 1)`
    have hplace : ∀ (q_piv : Fin J → Fin (ℓ + 1)), Function.Injective q_piv →
        ∃ σ : Equiv.Perm (Fin (ℓ + 1)), ∃ piv : Fin J → Fin (ℓ + 1),
          StrictMono piv ∧ (∀ j : Fin J, σ (piv j) = q_piv j) ∧
          (∀ j : Fin J, ∀ i : Fin (ℓ + 1), piv j < i → ∃ j' : Fin J, j < j' ∧ σ i = q_piv j') := by
      intro q_piv hq_inj
      have hJ_le : J ≤ ℓ + 1 := by
        have := Fintype.card_le_of_injective q_piv hq_inj
        simpa using this
      -- Map the `J` top positions `Fin (ℓ+1)` (namely `k ≥ ℓ + 1 - J`) to `q_piv` in order,
      -- and map the remaining `ℓ + 1 - J` positions bijectively to `univ \ image q_piv`.
      let topIdx : Fin J → Fin (ℓ + 1) := fun j => ⟨(ℓ + 1 - J) + j.val, by omega⟩
      have htop_strict : StrictMono topIdx := fun a b hab => by
        change (ℓ + 1 - J) + a.val < (ℓ + 1 - J) + b.val; omega
      let topSet : Finset (Fin (ℓ + 1)) := univ.image topIdx
      let imgSet : Finset (Fin (ℓ + 1)) := univ.image q_piv
      have hcard_eq : (univ \ topSet).card = (univ \ imgSet).card := by
        rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_sdiff_of_subset (subset_univ _),
            Finset.card_image_of_injective _ htop_strict.injective,
            Finset.card_image_of_injective _ hq_inj]
      let e_rem := Finset.equivOfCardEq hcard_eq
      -- Build `σ : Fin (ℓ + 1) ≃ Fin (ℓ + 1)`
      let f : Fin (ℓ + 1) → Fin (ℓ + 1) := fun i =>
        if hge : ℓ + 1 - J ≤ i.val then
          q_piv ⟨i.val - (ℓ + 1 - J), by omega⟩
        else
          (e_rem ⟨i, mem_sdiff.mpr ⟨mem_univ _, by
            intro hm; rcases mem_image.mp hm with ⟨j, _, hj⟩
            have : i.val = (ℓ + 1 - J) + j.val := congr_arg Fin.val hj.symm
            omega⟩⟩).1
      have hf_inj : Function.Injective f := by
        intro i₁ i₂ heq
        dsimp only [f] at heq
        split_ifs at heq with h1 h2 h2
        · have hidx := hq_inj heq
          have hv : i₁.val - (ℓ + 1 - J) = i₂.val - (ℓ + 1 - J) := congr_arg Fin.val hidx
          ext; omega
        · exfalso
          have hmem : q_piv ⟨i₁.val - (ℓ + 1 - J), by omega⟩ ∈ univ \ imgSet := by
            rw [heq]; exact (e_rem _).2
          exact (mem_sdiff.mp hmem).2 (mem_image_of_mem q_piv (mem_univ _))
        · exfalso
          have hmem : q_piv ⟨i₂.val - (ℓ + 1 - J), by omega⟩ ∈ univ \ imgSet := by
            rw [← heq]; exact (e_rem _).2
          exact (mem_sdiff.mp hmem).2 (mem_image_of_mem q_piv (mem_univ _))
        · have hsub := e_rem.injective (Subtype.ext heq)
          exact congr_arg Subtype.val hsub
      let σ : Equiv.Perm (Fin (ℓ + 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      refine ⟨σ, topIdx, htop_strict, ?_, ?_⟩
      · intro j
        change f (topIdx j) = q_piv j
        dsimp only [f, topIdx]
        have hge : ℓ + 1 - J ≤ (ℓ + 1 - J) + j.val := Nat.le_add_right _ _
        simp only [hge, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
      · intro j i hi
        have hge : ℓ + 1 - J ≤ i.val := by
          have : (ℓ + 1 - J) + j.val < i.val := hi; omega
        let j' : Fin J := ⟨i.val - (ℓ + 1 - J), by omega⟩
        refine ⟨j', by change j.val < i.val - (ℓ + 1 - J); have : (ℓ + 1 - J) + j.val < i.val := hi; omega, ?_⟩
        change f i = q_piv j'
        dsimp only [f, j']
        simp only [hge, ↓reduceDIte]
    rcases hex_split with hall0 | ⟨s, hs_ne, hs_after⟩
    · -- Subcase A: `u₀ (p j) = 0` for all `j : Fin h`; no basis replacement needed!
      let embed : Fin J → Fin h := fun j => ⟨j.val, by omega⟩
      have hembed_inj : Function.Injective embed := fun a b hab =>
        Fin.ext (congr_arg (fun x : Fin h => x.val) hab)
      obtain ⟨σ, piv, hpiv_strict, hσ_piv, hσ_after⟩ :=
        hplace (fun j => p (embed j)) (hp_inj.comp hembed_inj)
      let B : Fin (ℓ + 1) → Fin (ℓ + 1) → 𝔽 := fun i => Pi.single (σ i) (1 : 𝔽)
      have hB_li : LinearIndependent 𝔽 B := by
        have hstd_li : LinearIndependent 𝔽 (fun i : Fin (ℓ + 1) => Pi.single (M := fun _ => 𝔽) i (1 : 𝔽)) := by
          rw [Fintype.linearIndependent_iff]; intro g hg i
          have := congr_fun hg i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
          rw [Finset.sum_eq_single i] at this
          · simpa using this
          · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
          · intro h; exact absurd (mem_univ _) h
        exact hstd_li.comp σ σ.injective
      let c_mat : Fin J → Fin (ℓ + 1) → 𝔽 := fun j i => u (embed j) (σ i)
      have hrep : ∀ j : Fin J, ∑ i : Fin (ℓ + 1), c_mat j i • B i = u (embed j) := by
        intro j; ext k
        simp only [c_mat, B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single (σ.symm k)]
        · simp
        · intro i _ hne
          have : σ i ≠ k := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
          simp [Pi.single_eq_of_ne (Ne.symm this)]
        · intro h; exact absurd (mem_univ _) h
      refine ⟨B, c_mat, piv, fun i => hstd (σ i), hB_li, hpiv_strict, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- Injectivity of `j ↦ u (embed j)`: if `j₁ < j₂`, they differ at `p (embed j₂)`
        intro j₁ j₂ heq
        dsimp only at heq
        rw [hrep j₁, hrep j₂] at heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := hp_eq (embed j₁) (embed j₂) hlt
          have h2 := hp_ne (embed j₂)
          rw [congr_fun heq (p (embed j₂))] at h1
          exact h2 h1
        · have h1 := hp_eq (embed j₂) (embed j₁) hgt
          have h2 := hp_ne (embed j₁)
          rw [← congr_fun heq (p (embed j₁))] at h1
          exact h2 h1
      · intro j; rw [hrep j]; exact (mem_sdiff.mp (hu_ext (embed j))).1
      · intro j; dsimp only [c_mat]; rw [Equiv.sum_comp σ (u (embed j))]
        exact hsum1 _ (mem_sdiff.mp (hu_ext (embed j))).1
      · intro j; dsimp only [c_mat]; rw [hσ_piv j]
        have := hp_ne (embed j); rwa [hall0 (embed j)] at this
      · intro j i hi
        obtain ⟨j', hjj', hσi⟩ := hσ_after j i hi
        dsimp only [c_mat]; rw [hσi]
        rw [hp_eq (embed j) (embed j') hjj', hall0 (embed j')]
      · intro j; rw [hrep j]
        intro heq
        exact (mem_sdiff.mp (hu_ext (embed j))).2 (heq ▸ mem_image_of_mem _ (mem_univ _))
    · -- Subcase B: `u₀ (p s) ≠ 0` and `u₀ (p j) = 0` for all `j > s`.
      -- Replace `e_{p s}` by `u₀`, omit step `s`, retain the `h - 1 = J` steps `j ≠ s`!
      let skip : Fin J → Fin h := fun j =>
        if j.val < s.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
      have hskip_strict : StrictMono skip := by
        intro a b hab
        have habv : a.val < b.val := hab
        dsimp only [skip]
        split_ifs <;> exact Fin.mk_lt_mk.mpr (by omega)
      have hskip_ne_s : ∀ j : Fin J, skip j ≠ s := by
        intro j; dsimp only [skip]; split_ifs with hlt <;> intro heq
        · have hv : j.val = s.val := congr_arg Fin.val heq; omega
        · have hv : j.val + 1 = s.val := congr_arg Fin.val heq; omega
      obtain ⟨σ, piv, hpiv_strict, hσ_piv, hσ_after⟩ :=
        hplace (fun j => p (skip j)) (hp_inj.comp hskip_strict.injective)
      -- Define basis `B`: `B i = u₀` if `σ i = p s`, else `Pi.single (σ i) 1`
      let B : Fin (ℓ + 1) → Fin (ℓ + 1) → 𝔽 := fun i =>
        if σ i = p s then u₀ else Pi.single (σ i) (1 : 𝔽)
      let i_s : Fin (ℓ + 1) := σ.symm (p s)
      have hσ_is : σ i_s = p s := Equiv.apply_symm_apply σ (p s)
      have hB_li : LinearIndependent 𝔽 B := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        -- Evaluate at coordinate `p s`: only `i_s` contributes `g i_s * u₀ (p s)`!
        have hps_eval : g i_s * u₀ (p s) = 0 := by
          have h := congr_fun hg (p s)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
          rw [← h, Finset.sum_eq_single i_s]
          · simp [B, hσ_is]
          · intro i _ hne
            have hσne : σ i ≠ p s := fun heq => hne (σ.injective (heq.trans hσ_is.symm))
            simp [B, hσne, Pi.single_apply, hσne]
          · intro h0; exact absurd (mem_univ _) h0
        have hgis : g i_s = 0 := (mul_eq_zero.mp hps_eval).resolve_right hs_ne
        intro i
        by_cases hi : i = i_s
        · exact hi ▸ hgis
        · have hσne : σ i ≠ p s := fun heq => hi (σ.injective (heq.trans hσ_is.symm))
          have h := congr_fun hg (σ i)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
          rw [Finset.sum_eq_single i] at h
          · simpa [B, hσne] using h
          · intro k _ hki
            by_cases hks : k = i_s
            · rw [hks, hgis, zero_mul]
            · have hσks : σ k ≠ p s := fun heq => hks (σ.injective (heq.trans hσ_is.symm))
              have hσki : σ k ≠ σ i := fun heq => hki (σ.injective heq)
              simp [B, hσks, Pi.single_apply, hσki.symm]
          · intro h0; exact absurd (mem_univ _) h0
      -- Express any `v : Fin (ℓ+1) → 𝔽` in the basis `B`:
      -- `v = α • u₀ + ∑_{k ≠ p s} (v k - α * u₀ k) • e_k` where `α = v (p s) * (u₀ (p s))⁻¹`.
      let coef : (Fin (ℓ + 1) → 𝔽) → Fin (ℓ + 1) → 𝔽 := fun v i =>
        let α := v (p s) * (u₀ (p s))⁻¹
        if σ i = p s then α else v (σ i) - α * u₀ (σ i)
      have hcoef_rep : ∀ v : Fin (ℓ + 1) → 𝔽, ∑ i : Fin (ℓ + 1), coef v i • B i = v := by
        intro v; ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hk : k = p s
        · subst hk
          rw [Finset.sum_eq_single i_s]
          · simp only [coef, B, hσ_is, ↓reduceIte]
            rw [mul_assoc, inv_mul_cancel₀ hs_ne, mul_one]
          · intro i _ hne
            have hσne : σ i ≠ p s := fun heq => hne (σ.injective (heq.trans hσ_is.symm))
            simp [B, hσne, Pi.single_apply, hσne]
          · intro h0; exact absurd (mem_univ _) h0
        · -- Only `i_s` and `σ.symm k` contribute to coordinate `k`
          have hne_idx : σ.symm k ≠ i_s := fun h => hk (by
            have := congr_arg σ h; simpa [i_s] using this)
          rw [← Finset.add_sum_erase _ _ (mem_univ i_s),
              ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hne_idx, mem_univ _⟩)]
          have hrest : ∑ i ∈ (univ.erase i_s).erase (σ.symm k), coef v i * B i k = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            have h1 : i ≠ σ.symm k := (mem_erase.mp hi).1
            have h2 : i ≠ i_s := (mem_erase.mp (mem_erase.mp hi).2).1
            have hσ1 : σ i ≠ k := fun h => h1 (σ.injective (h.trans (Equiv.apply_symm_apply σ k).symm))
            have hσ2 : σ i ≠ p s := fun h => h2 (σ.injective (h.trans hσ_is.symm))
            simp [B, hσ2, Pi.single_apply, hσ1.symm]
          rw [hrest, add_zero]
          have hσk : σ (σ.symm k) = k := Equiv.apply_symm_apply σ k
          simp only [coef, B, hσ_is, hσk, hk, ↓reduceIte, Pi.single_eq_same, mul_one]
          ring
      have hcoef_sum : ∀ v : Fin (ℓ + 1) → 𝔽, ∑ i, v i = 1 → ∑ i, coef v i = 1 := by
        intro v hv
        have h1 : ∑ i : Fin (ℓ + 1), coef v i =
            v (p s) * (u₀ (p s))⁻¹ * (∑ i : Fin (ℓ + 1), u₀ i) +
            ∑ i : Fin (ℓ + 1), (v i - v (p s) * (u₀ (p s))⁻¹ * u₀ i) := by
          have hrew := Equiv.sum_comp σ.symm (fun i => coef v i)
          rw [← hrew]
          have hterm : ∀ k : Fin (ℓ + 1),
              coef v (σ.symm k) =
                if k = p s then v (p s) * (u₀ (p s))⁻¹ else v k - v (p s) * (u₀ (p s))⁻¹ * u₀ k := by
            intro k; simp [coef]
          simp_rw [hterm]
          rw [← Finset.add_sum_erase _ _ (mem_univ (p s)), if_pos rfl]
          have hu0_sum : ∑ i : Fin (ℓ + 1), u₀ i = 1 := hsum1 u₀ (mem_sdiff.mp hu₀_ext).1
          rw [hu0_sum, mul_one]
          have h2 : ∑ i : Fin (ℓ + 1), (v i - v (p s) * (u₀ (p s))⁻¹ * u₀ i) =
              (v (p s) - v (p s) * (u₀ (p s))⁻¹ * u₀ (p s)) +
              ∑ k ∈ univ.erase (p s), (v k - v (p s) * (u₀ (p s))⁻¹ * u₀ k) :=
            (Finset.add_sum_erase _ _ (mem_univ (p s))).symm
          rw [h2, mul_assoc, inv_mul_cancel₀ hs_ne, mul_one, sub_self, zero_add]
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          simp [(mem_erase.mp hk).1]
        rw [h1, hsum1 u₀ (mem_sdiff.mp hu₀_ext).1, Finset.sum_sub_distrib, ← Finset.mul_sum,
            hsum1 u₀ (mem_sdiff.mp hu₀_ext).1, hv]
        ring
      let c_mat : Fin J → Fin (ℓ + 1) → 𝔽 := fun j => coef (u (skip j))
      refine ⟨B, c_mat, piv, ?_, hB_li, hpiv_strict, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [B]; split_ifs
        · exact (mem_sdiff.mp hu₀_ext).1
        · exact hstd (σ i)
      · intro j₁ j₂ heq
        dsimp only [c_mat] at heq
        rw [hcoef_rep, hcoef_rep] at heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := hp_eq (skip j₁) (skip j₂) (hskip_strict hlt)
          have h2 := hp_ne (skip j₂)
          rw [congr_fun heq (p (skip j₂))] at h1
          exact h2 h1
        · have h1 := hp_eq (skip j₂) (skip j₁) (hskip_strict hgt)
          have h2 := hp_ne (skip j₁)
          rw [← congr_fun heq (p (skip j₁))] at h1
          exact h2 h1
      · intro j; rw [hcoef_rep]; exact (mem_sdiff.mp (hu_ext (skip j))).1
      · intro j; exact hcoef_sum _ (hsum1 _ (mem_sdiff.mp (hu_ext (skip j))).1)
      · -- At pivot `piv j` (`σ (piv j) = p (skip j) ≠ p s`):
        -- `c_mat j (piv j) = u (skip j) (p (skip j)) - (u (skip j) (p s) / u₀ (p s)) * u₀ (p (skip j))`.
        -- If `skip j < s`: `u (skip j) (p s) = u₀ (p s)`, so ratio is `1`, giving `u (skip j) (p (skip j)) - u₀ (p (skip j)) ≠ 0`!
        -- If `s < skip j`: `u₀ (p (skip j)) = 0`, giving `u (skip j) (p (skip j)) ≠ 0 = u₀ (p (skip j))`!
        intro j
        have hne_ps : σ (piv j) ≠ p s := by
          rw [hσ_piv j]; exact fun h => hskip_ne_s j (hp_inj h)
        dsimp only [c_mat, coef]
        rw [if_neg hne_ps, hσ_piv j]
        rcases lt_or_gt_of_ne (hskip_ne_s j) with hlt | hgt
        · rw [hp_eq (skip j) s hlt, mul_inv_cancel₀ hs_ne, one_mul]
          exact sub_ne_zero.mpr (hp_ne (skip j))
        · rw [hs_after (skip j) hgt, mul_zero, sub_zero]
          have := hp_ne (skip j); rwa [hs_after (skip j) hgt] at this
      · -- For `i > piv j`, `σ i = p (skip j')` for some `j' > j`, so `skip j < skip j'`
        intro j i hi
        obtain ⟨j', hjj', hσi⟩ := hσ_after j i hi
        have hne_ps : σ i ≠ p s := by
          rw [hσi]; exact fun h => hskip_ne_s j' (hp_inj h)
        dsimp only [c_mat, coef]
        rw [if_neg hne_ps, hσi]
        have hlt_jj' : skip j < skip j' := hskip_strict hjj'
        rcases lt_or_gt_of_ne (hskip_ne_s j) with hlt_s | hgt_s
        · rw [hp_eq (skip j) s hlt_s, mul_inv_cancel₀ hs_ne, one_mul,
              hp_eq (skip j) (skip j') hlt_jj', sub_self]
        · have hgt_s' : s < skip j' := lt_trans hgt_s hlt_jj'
          rw [hs_after (skip j') hgt_s', mul_zero, sub_zero,
              hp_eq (skip j) (skip j') hlt_jj', hs_after (skip j') hgt_s']
      · -- `u (skip j) ≠ B (piv j) = Pi.single (p (skip j)) 1` since `u (skip j) ∈ S_ext`
        intro j
        rw [hcoef_rep]
        have hne_ps : σ (piv j) ≠ p s := by
          rw [hσ_piv j]; exact fun h => hskip_ne_s j (hp_inj h)
        dsimp only [B]
        rw [if_neg hne_ps]
        intro heq
        exact (mem_sdiff.mp (hu_ext (skip j))).2 (heq ▸ mem_image_of_mem _ (mem_univ _))

end CombinatorialChains

end

end InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve
