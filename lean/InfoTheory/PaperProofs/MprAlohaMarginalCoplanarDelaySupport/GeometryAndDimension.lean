import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.Defs
import Lean.Util.CollectAxioms

/-! Harmonic profiles, block structure, and dimension bounds for coplanar marginals. -/

noncomputable section

open scoped BigOperators Matrix
open Set Finset MeasureTheory

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-! ### 1. Theorem 5, Part 1: Symmetric Channels and Harmonic Progression -/

/-- A marginal profile `P` is symmetric with profile `c : ℕ → ℝ` if `q_{i | S} = c |S|`
    for all `i ∈ S`. -/
def IsSymmetricProfile {N : ℕ} (P : MarginalProfile N) (c : ℕ → ℝ) : Prop :=
  ∀ S : Finset (Fin N), ∀ i ∈ S, P.q S i = c S.card

/-- **Theorem 5, Part 1 (`thm:geometry`, Symmetric `N ≥ 2` channels):**
    A symmetric interference-monotone $N$-user marginal profile satisfies **(A)** and **(B)**
    if and only if `c_k = c_1 / (1 + (k - 1) α)` for some `α ∈ [0, 1]` and all `1 ≤ k ≤ N`. -/
theorem theorem5_part1_symmetric {N : ℕ} (hN : 2 ≤ N) (P : MarginalProfile N)
    (c : ℕ → ℝ) (hsym : IsSymmetricProfile P c) :
    (P.CondA ∧ P.CondB) ↔
    ∃ α ∈ Set.Icc (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k → k ≤ N →
      c k = c 1 / (1 + ((k : ℝ) - 1) * α) := by
  have hi0 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
  have hc1_pos : 0 < c 1 := by
    have := P.pos {⟨0, by omega⟩} ⟨0, by omega⟩ (Finset.mem_singleton_self _)
    rwa [hsym {⟨0, by omega⟩} _ (Finset.mem_singleton_self _), Finset.card_singleton] at this
  have hc2_pos : 0 < c 2 := by
    let S2 : Finset (Fin N) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hcard : S2.card = 2 := Finset.card_pair hi0
    have := P.pos S2 ⟨0, by omega⟩ (by simp [S2])
    rwa [hsym S2 _ (by simp [S2]), hcard] at this
  have hc2_le_c1 : c 2 ≤ c 1 := by
    let S1 : Finset (Fin N) := {⟨0, by omega⟩}
    let S2 : Finset (Fin N) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hle := P.mono (show S1 ⊆ S2 by intro x hx; simp [S1, S2] at hx ⊢; left; exact hx)
      ⟨0, by omega⟩ (by simp [S1])
    rw [hsym S1 _ (by simp [S1]), hsym S2 _ (by simp [S2]), Finset.card_singleton,
      Finset.card_pair hi0] at hle
    exact hle
  -- Compute aMat entries in terms of α := c 1 / c 2 - 1
  set α : ℝ := c 1 / c 2 - 1
  have hα_nn : 0 ≤ α := by
    dsimp [α]; rw [sub_nonneg, one_le_div hc2_pos]; exact hc2_le_c1
  have ha_diag : ∀ i : Fin N, P.aMat i i = 1 / c 1 := by
    intro i; rw [P.aMat_diag, hsym {i} i (Finset.mem_singleton_self i), Finset.card_singleton]
  have ha_off : ∀ i j : Fin N, i ≠ j → P.aMat i j = α / c 1 := by
    intro i j hij
    rw [P.aMat_offdiag hij, hsym {i} i (Finset.mem_singleton_self i), Finset.card_singleton,
      hsym {i, j} i (by simp), hsym {i, j} j (by simp), Finset.card_pair hij]
    dsimp [α]
    field_simp [ne_of_gt hc1_pos, ne_of_gt hc2_pos]
  -- Compute L_i(v(S)) for any S and i
  have hL_in : ∀ S : Finset (Fin N), ∀ i ∈ S,
      P.L i (P.vertex S) = c S.card * (1 + ((S.card : ℝ) - 1) * α) / c 1 := by
    intro S i hiS
    rw [P.L_vertex, ← Finset.add_sum_erase _ _ hiS, ha_diag i, hsym S i hiS]
    have her : ∑ j ∈ S.erase i, P.aMat i j * P.q S j =
        (((S.card : ℕ) - 1 : ℕ) : ℝ) * ((α / c 1) * c S.card) := by
      have hpt : ∀ j ∈ S.erase i, P.aMat i j * P.q S j = (α / c 1) * c S.card := fun j hj => by
        rw [ha_off i j (Ne.symm (Finset.ne_of_mem_erase hj)), hsym S j (Finset.mem_of_mem_erase hj)]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_erase_of_mem hiS, nsmul_eq_mul]
    rw [her]
    have hcard_ge : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i, hiS⟩
    rw [Nat.cast_sub hcard_ge, Nat.cast_one]
    field_simp [ne_of_gt hc1_pos]
  have hL_out : ∀ S : Finset (Fin N), ∀ i, i ∉ S →
      P.L i (P.vertex S) = (S.card : ℝ) * (α / c 1) * c S.card := by
    intro S i hiS
    rw [P.L_vertex]
    have hpt : ∀ j ∈ S, P.aMat i j * P.q S j = (α / c 1) * c S.card := fun j hj => by
      rw [ha_off i j (fun h => hiS (h ▸ hj)), hsym S j hj]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    ring
  constructor
  · rintro ⟨hA, hB⟩
    -- From CondB on S = {⟨1, _⟩}, i = ⟨0, _⟩: α ≤ 1
    have hα_le1 : α ≤ 1 := by
      have h1 := hB {⟨1, by omega⟩} ⟨0, by omega⟩ (by simp [hi0])
      rw [hL_out _ _ (by simp [hi0]), Finset.card_singleton, Nat.cast_one] at h1
      have : 1 * (α / c 1) * c 1 = α := by field_simp [ne_of_gt hc1_pos]
      linarith
    refine ⟨α, ⟨hα_nn, hα_le1⟩, ?_⟩
    intro k hk1 hkN
    -- Pick a subset S of Fin N of cardinality k
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq
      (show k ≤ (Finset.univ : Finset (Fin N)).card by simp [hkN])
    obtain ⟨i, hiS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have h1 := hA S i hiS
    rw [hL_in S i hiS, hScard] at h1
    have hden_pos : 0 < 1 + ((k : ℝ) - 1) * α := by
      have : (0 : ℝ) ≤ ((k : ℝ) - 1) * α := mul_nonneg (by exact_mod_cast (show 0 ≤ (k : ℤ) - 1 by omega)) hα_nn
      linarith
    have h2 : c k * (1 + ((k : ℝ) - 1) * α) = c 1 := by
      have := (div_eq_one_iff_eq (ne_of_gt hc1_pos)).mp h1
      exact this
    exact (eq_div_iff (ne_of_gt hden_pos)).mpr h2
  · rintro ⟨α', ⟨hα'0, hα'1⟩, hform⟩
    have hα_eq : α = α' := by
      have h2 := hform 2 (by norm_num) hN
      have hden : 0 < 1 + ((2 : ℝ) - 1) * α' := by linarith
      dsimp [α]
      rw [h2, div_div_eq_mul_div, mul_div_cancel_left₀ _ (ne_of_gt hc1_pos)]
      ring
    rw [hα_eq] at hL_in hL_out
    refine ⟨?_, ?_⟩
    · intro S i hiS
      rw [hL_in S i hiS]
      have hk1 : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i, hiS⟩
      have hkN : S.card ≤ N := by
        have := Finset.card_le_univ S; simpa using this
      rw [hform S.card hk1 hkN]
      have hden : 0 < 1 + ((S.card : ℝ) - 1) * α' := by
        have : (0 : ℝ) ≤ ((S.card : ℝ) - 1) * α' :=
          mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hk1)) hα'0
        linarith
      field_simp [ne_of_gt hc1_pos, ne_of_gt hden]
    · intro S i hiS
      rw [hL_out S i hiS]
      by_cases hS0 : S.card = 0
      · simp [hS0]
      · have hk1 : 1 ≤ S.card := Nat.pos_of_ne_zero hS0
        have hkN : S.card ≤ N := by
          have := Finset.card_le_univ S; simpa using this
        rw [hform S.card hk1 hkN]
        have hden : 0 < 1 + ((S.card : ℝ) - 1) * α' := by
          have : (0 : ℝ) ≤ ((S.card : ℝ) - 1) * α' :=
            mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hk1)) hα'0
          linarith
        have hrw : (S.card : ℝ) * (α' / c 1) * (c 1 / (1 + ((S.card : ℝ) - 1) * α')) =
            ((S.card : ℝ) * α') / (1 + ((S.card : ℝ) - 1) * α') := by
          field_simp [ne_of_gt hc1_pos, ne_of_gt hden]
        rw [hrw, div_le_one hden]
        linarith

/-- Corollary of Theorem 5(1): for `N = 3`, the perturbed orthogonal channel
    `(c_1, c_2, c_3) = (1, 1 - η, 1 - η)` fails MAC-optimality for every `η ∈ (0, 1)`. -/
theorem theorem5_part1_perturbed_orthogonal_fails {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ¬ ∃ α ∈ Set.Icc (0 : ℝ) 1,
      (1 : ℝ) = 1 / (1 + (1 - 1) * α) ∧
      1 - η = 1 / (1 + (2 - 1) * α) ∧
      1 - η = 1 / (1 + (3 - 1) * α) := by
  rintro ⟨α, ⟨hα0, _⟩, _, h2, h3⟩
  have hd2 : 0 < 1 + (2 - 1 : ℝ) * α := by linarith
  have hd3 : 0 < 1 + (3 - 1 : ℝ) * α := by linarith
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  have heq : (1 : ℝ) / (1 + (2 - 1) * α) = 1 / (1 + (3 - 1) * α) := by linarith
  have hα0' : α = 0 := by
    field_simp [ne_of_gt hd2, ne_of_gt hd3] at heq
    linarith
  rw [hα0'] at h2
  norm_num at h2
  linarith

/-! ### 2. Theorem 5, Part 2: Block-Partition, Proportional Interference, Invertibility, Block-Independence -/

namespace MarginalProfile

variable {N : ℕ} (P : MarginalProfile N)

/-- Block equivalence relation `i ~ j ↔ (i = j ∨ D_{ij} = 1)`. -/
def blockRel (i j : Fin N) : Prop :=
  i = j ∨ P.D_pair i j = 1

/-- **Theorem 5, Part 2(a):** Under **(A)** and **(B)**,
    `(i = j ∨ D_{ij} = 1) ↔ (∀ k, a_{ik} = a_{jk})`, hence `blockRel` is an equivalence relation. -/
theorem theorem5_part2a_block_equiv (hA : P.CondA) (hB : P.CondB) :
    (∀ i j : Fin N, P.blockRel i j ↔ ∀ k : Fin N, P.aMat i k = P.aMat j k) ∧
    Equivalence P.blockRel := by
  have hiff : ∀ i j : Fin N, P.blockRel i j ↔ ∀ k : Fin N, P.aMat i k = P.aMat j k := by
    intro i j
    constructor
    · rintro (rfl | hDij)
      · intro k; rfl
      · by_cases hij : i = j
        · subst hij; intro k; rfl
        · -- D_{ij} = 1 implies a_{ij} = a_{jj} and a_{ji} = a_{ii}
          have haij : P.aMat i j = P.aMat j j := by
            have h1 := (P.L_singleton_other_eq_one_iff hij).mpr hDij
            rw [P.L_vertex, Finset.sum_singleton] at h1
            rw [P.aMat_diag]
            have hqj := ne_of_gt (P.pos {j} j (Finset.mem_singleton_self j))
            exact (eq_div_iff hqj).mpr h1
          have hDji : P.D_pair j i = 1 := by
            unfold D_pair at hDij ⊢
            rw [Finset.pair_comm]
            linarith
          have haji : P.aMat j i = P.aMat i i := by
            have h1 := (P.L_singleton_other_eq_one_iff (Ne.symm hij)).mpr hDji
            rw [P.L_vertex, Finset.sum_singleton] at h1
            rw [P.aMat_diag]
            have hqi := ne_of_gt (P.pos {i} i (Finset.mem_singleton_self i))
            exact (eq_div_iff hqi).mpr h1
          intro k
          by_cases hki : k = i
          · subst hki; exact haji.symm
          · by_cases hkj : k = j
            · subst hkj; exact haij
            · -- k ∉ {i, j}: subtract CondA for j on {j, k} from CondB for i on {j, k}
              have hAjk := hA {j, k} j (by simp)
              have hBik := hB {j, k} i (by simp [hij, Ne.symm hki])
              rw [P.L_vertex, Finset.sum_pair (Ne.symm hkj)] at hAjk hBik
              rw [haij] at hBik
              have hle1 : P.aMat i k ≤ P.aMat j k := by
                have hqk : 0 < P.q {j, k} k := P.pos {j, k} k (by simp)
                nlinarith
              have hAik := hA {i, k} i (by simp)
              have hBjk := hB {i, k} j (by simp [Ne.symm hij, Ne.symm hkj])
              rw [P.L_vertex, Finset.sum_pair (Ne.symm hki)] at hAik hBjk
              rw [haji] at hBjk
              have hle2 : P.aMat j k ≤ P.aMat i k := by
                have hqk : 0 < P.q {i, k} k := P.pos {i, k} k (by simp)
                nlinarith
              exact le_antisymm hle1 hle2
    · intro hall
      by_cases hij : i = j
      · exact Or.inl hij
      · right
        rw [← P.L_singleton_other_eq_one_iff hij, P.L_vertex, Finset.sum_singleton, hall j,
          P.aMat_diag, one_div_mul_cancel (ne_of_gt (P.pos {j} j (Finset.mem_singleton_self j)))]
  refine ⟨hiff, ⟨?_, ?_, ?_⟩⟩
  · intro i; exact Or.inl rfl
  · intro i j hij; rw [hiff] at hij ⊢; intro k; exact (hij k).symm
  · intro i j k hij hjk; rw [hiff] at hij hjk ⊢; intro l; exact (hij l).trans (hjk l)

/-- **Theorem 5, Part 2(b) (Proportional Interference):**
    Under **(A)** and **(B)**, if `i ~ j` and `k ≁ i`, then `a_{ki} / a_{ii} = a_{kj} / a_{jj}`
    and `a_{ki} / a_{ii} ∈ [0, 1)`. -/
theorem theorem5_part2b_proportional_interference (hA : P.CondA) (hB : P.CondB)
    {i j k : Fin N} (hij_rel : P.blockRel i j) :
    P.aMat k i / P.aMat i i = P.aMat k j / P.aMat j j ∧
    (¬ P.blockRel k i → P.aMat k i / P.aMat i i < 1) ∧
    (0 ≤ P.aMat k i / P.aMat i i) := by
  have heq_row := (P.theorem5_part2a_block_equiv hA hB).1
  have hEquiv := (P.theorem5_part2a_block_equiv hA hB).2
  have hnn : 0 ≤ P.aMat k i / P.aMat i i :=
    div_nonneg (P.aMat_nonneg k i) (le_of_lt (P.aMat_diag_pos i))
  have hlt1 : ¬ P.blockRel k i → P.aMat k i / P.aMat i i < 1 := by
    intro hnot
    have hki : k ≠ i := fun h => hnot (Or.inl h)
    have hDne : P.D_pair k i ≠ 1 := fun h => hnot (Or.inr h)
    have hLle : P.L k (P.vertex {i}) ≤ 1 := hB {i} k (by simp [hki])
    have hLne : P.L k (P.vertex {i}) ≠ 1 := by
      intro heq; exact hDne ((P.L_singleton_other_eq_one_iff hki).mp heq)
    have hLlt : P.L k (P.vertex {i}) < 1 := lt_of_le_of_ne hLle hLne
    rw [P.L_vertex, Finset.sum_singleton] at hLlt
    rw [div_lt_one (P.aMat_diag_pos i), P.aMat_diag]
    have hqi := P.pos {i} i (Finset.mem_singleton_self i)
    have : P.aMat k i * P.q {i} i < 1 := hLlt
    exact (lt_div_iff₀ hqi).mpr this
  refine ⟨?_, hlt1, hnn⟩
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hki_rel : P.blockRel k i
    · have hkj_rel : P.blockRel k j := hEquiv.trans hki_rel hij_rel
      have h1 : P.aMat k i = P.aMat i i := (heq_row k i).mp hki_rel i
      have h2 : P.aMat k j = P.aMat j j := (heq_row k j).mp hkj_rel j
      rw [h1, h2, div_self (ne_of_gt (P.aMat_diag_pos i)), div_self (ne_of_gt (P.aMat_diag_pos j))]
    · -- k ∉ B(i): strict monotonicity of f(c) = (1 - c) / (a_{kk} - c a_{ik})
      have hki : k ≠ i := fun h => hki_rel (Or.inl h)
      have hkj : k ≠ j := fun h => hki_rel (hEquiv.trans (Or.inl h) (hEquiv.symm hij_rel))
      have haik_eq : P.aMat i k = P.aMat j k := (heq_row i j).mp hij_rel k
      have haik_lt : P.aMat i k < P.aMat k k := by
        have hnot_ik : ¬ P.blockRel i k := fun h => hki_rel (hEquiv.symm h)
        have h1 : P.aMat i k / P.aMat k k < 1 := by
          have hLle : P.L i (P.vertex {k}) ≤ 1 := hB {k} i (by simp [Ne.symm hki])
          have hLne : P.L i (P.vertex {k}) ≠ 1 := fun heq =>
            hnot_ik (Or.inr ((P.L_singleton_other_eq_one_iff (Ne.symm hki)).mp heq))
          have hLlt := lt_of_le_of_ne hLle hLne
          rw [P.L_vertex, Finset.sum_singleton] at hLlt
          rw [div_lt_one (P.aMat_diag_pos k), P.aMat_diag]
          exact (lt_div_iff₀ (P.pos {k} k (Finset.mem_singleton_self k))).mpr hLlt
        exact (div_lt_one (P.aMat_diag_pos k)).mp h1
      set ci := P.aMat k i / P.aMat i i
      set cj := P.aMat k j / P.aMat j j
      have hci_lt1 : ci < 1 := hlt1 hki_rel
      have hcj_lt1 : cj < 1 := by
        have hnot_kj : ¬ P.blockRel k j := fun h => hki_rel (hEquiv.trans h (hEquiv.symm hij_rel))
        have hLle : P.L k (P.vertex {j}) ≤ 1 := hB {j} k (by simp [hkj])
        have hLne : P.L k (P.vertex {j}) ≠ 1 := fun heq =>
          hnot_kj (Or.inr ((P.L_singleton_other_eq_one_iff hkj).mp heq))
        have hLlt := lt_of_le_of_ne hLle hLne
        rw [P.L_vertex, Finset.sum_singleton] at hLlt
        dsimp [cj]
        rw [div_lt_one (P.aMat_diag_pos j), P.aMat_diag]
        exact (lt_div_iff₀ (P.pos {j} j (Finset.mem_singleton_self j))).mpr hLlt
      have hci_nn : 0 ≤ ci := hnn
      have hcj_nn : 0 ≤ cj := div_nonneg (P.aMat_nonneg k j) (le_of_lt (P.aMat_diag_pos j))
      -- Helper f(c) = (1 - c) / (a_{kk} - c a_{ik})
      let f : ℝ → ℝ := fun c => (1 - c) / (P.aMat k k - c * P.aMat i k)
      have hden_pos : ∀ c, 0 ≤ c → c < 1 → 0 < P.aMat k k - c * P.aMat i k := by
        intro c hc0 hc1
        have := P.aMat_nonneg i k
        have := P.aMat_diag_pos k
        nlinarith
      -- q_{k|{i,k}} = f(ci)
      have hqik : P.q {i, k} k = f ci := by
        have h1 := hA {i, k} i (by simp)
        have h2 := hA {i, k} k (by simp)
        rw [P.L_vertex, Finset.sum_pair (Ne.symm hki)] at h1 h2
        have hki_eq : P.aMat k i = ci * P.aMat i i := (div_eq_iff (ne_of_gt (P.aMat_diag_pos i))).mp rfl
        rw [hki_eq] at h2
        dsimp [f]
        have hd := ne_of_gt (hden_pos ci hci_nn hci_lt1)
        exact (eq_div_iff hd).mpr (by nlinarith)
      -- q_{k|{j,k}} = f(cj)
      have hqjk : P.q {j, k} k = f cj := by
        have h1 := hA {j, k} j (by simp)
        have h2 := hA {j, k} k (by simp)
        rw [P.L_vertex, Finset.sum_pair (Ne.symm hkj)] at h1 h2
        have hkj_eq : P.aMat k j = cj * P.aMat j j := (div_eq_iff (ne_of_gt (P.aMat_diag_pos j))).mp rfl
        rw [hkj_eq] at h2
        rw [← haik_eq] at h1
        dsimp [f]
        have hd := ne_of_gt (hden_pos cj hcj_nn hcj_lt1)
        exact (eq_div_iff hd).mpr (by nlinarith)
      -- On {i, j, k}, set wi = a_{ii} q_{i|{i,j,k}} > 0, wj = a_{jj} q_{j|{i,j,k}} > 0
      let S3 : Finset (Fin N) := {i, j, k}
      set wi := P.aMat i i * P.q S3 i
      set wj := P.aMat j j * P.q S3 j
      have hwi_pos : 0 < wi := mul_pos (P.aMat_diag_pos i) (P.pos S3 i (by simp [S3]))
      have hwj_pos : 0 < wj := mul_pos (P.aMat_diag_pos j) (P.pos S3 j (by simp [S3]))
      set cbar := (ci * wi + cj * wj) / (wi + wj)
      have hcbar_nn : 0 ≤ cbar := div_nonneg (by nlinarith) (by linarith)
      have hcbar_lt1 : cbar < 1 := by
        dsimp [cbar]; rw [div_lt_one (by linarith)]; nlinarith
      have hqijk : P.q S3 k = f cbar := by
        have h1 := hA S3 i (by simp [S3])
        have h2 := hA S3 k (by simp [S3])
        have hsum3 : ∀ g : Fin N → ℝ, ∑ r ∈ S3, g r = g i + g j + g k := by
          intro g
          have h1' : i ∉ ({j, k} : Finset (Fin N)) := by simp [hij, Ne.symm hki]
          rw [show S3 = insert i {j, k} from rfl, Finset.sum_insert h1',
            Finset.sum_pair (Ne.symm hkj)]
          ring
        rw [P.L_vertex, hsum3] at h1 h2
        have haij : P.aMat i j = P.aMat j j := (heq_row i j).mp hij_rel j
        have hki_eq : P.aMat k i = ci * P.aMat i i := (div_eq_iff (ne_of_gt (P.aMat_diag_pos i))).mp rfl
        have hkj_eq : P.aMat k j = cj * P.aMat j j := (div_eq_iff (ne_of_gt (P.aMat_diag_pos j))).mp rfl
        rw [haij] at h1
        rw [hki_eq, hkj_eq] at h2
        have hcbar_mul : cbar * (wi + wj) = ci * wi + cj * wj :=
          div_mul_cancel₀ _ (ne_of_gt (by linarith))
        dsimp [f]
        have hd := ne_of_gt (hden_pos cbar hcbar_nn hcbar_lt1)
        exact (eq_div_iff hd).mpr (by nlinarith)
      -- f is strictly decreasing on [0, 1)
      have hf_anti : ∀ c1 c2, 0 ≤ c1 → c1 < 1 → 0 ≤ c2 → c2 < 1 → f c1 ≤ f c2 → c2 ≤ c1 := by
        intro c1 c2 hc10 hc11 hc20 hc21 hle
        dsimp [f] at hle
        have hd1 := hden_pos c1 hc10 hc11
        have hd2 := hden_pos c2 hc20 hc21
        rw [div_le_div_iff₀ hd1 hd2] at hle
        nlinarith
      have hle_i : P.q S3 k ≤ P.q {i, k} k :=
        P.mono (by intro x hx; simp [S3] at hx ⊢; rcases hx with rfl | rfl <;> simp) k (by simp)
      have hle_j : P.q S3 k ≤ P.q {j, k} k :=
        P.mono (by intro x hx; simp [S3] at hx ⊢; rcases hx with rfl | rfl <;> simp) k (by simp)
      rw [hqijk, hqik] at hle_i
      rw [hqijk, hqjk] at hle_j
      have hci_le : ci ≤ cbar := hf_anti cbar ci hcbar_nn hcbar_lt1 hci_nn hci_lt1 hle_i
      have hcj_le : cj ≤ cbar := hf_anti cbar cj hcbar_nn hcbar_lt1 hcj_nn hcj_lt1 hle_j
      have hcbar_mul : cbar * (wi + wj) = ci * wi + cj * wj :=
        div_mul_cancel₀ _ (ne_of_gt (by linarith))
      nlinarith

/-- Block quotient type for a MAC-optimal profile `P`. -/
def blockSetoid (hA : P.CondA) (hB : P.CondB) : Setoid (Fin N) :=
  ⟨P.blockRel, (P.theorem5_part2a_block_equiv hA hB).2⟩

/-- Well-defined block-coupling matrix `C(m, m') = a_{i, j} / a_{j, j}` for `i ∈ m, j ∈ m'`. -/
def blockCoupling (hA : P.CondA) (hB : P.CondB) :
    Quotient (P.blockSetoid hA hB) → Quotient (P.blockSetoid hA hB) → ℝ :=
  Quotient.lift₂ (fun i j => P.aMat i j / P.aMat j j) (by
    intro i₁ j₁ i₂ j₂ hi hj
    have hrow := (P.theorem5_part2a_block_equiv hA hB).1 i₁ i₂ |>.mp hi j₁
    have hprop := (P.theorem5_part2b_proportional_interference hA hB hj (k := i₂)).1
    rw [hrow, hprop])

lemma blockCoupling_diag (hA : P.CondA) (hB : P.CondB)
    (m : Quotient (P.blockSetoid hA hB)) :
    P.blockCoupling hA hB m m = 1 := by
  induction m using Quotient.ind with
  | _ i =>
    change P.aMat i i / P.aMat i i = 1
    exact div_self (ne_of_gt (P.aMat_diag_pos i))

lemma blockCoupling_offdiag_lt_one (hA : P.CondA) (hB : P.CondB)
    {m m' : Quotient (P.blockSetoid hA hB)} (hne : m ≠ m') :
    0 ≤ P.blockCoupling hA hB m m' ∧ P.blockCoupling hA hB m m' < 1 := by
  induction m using Quotient.ind with
  | _ i =>
    induction m' using Quotient.ind with
    | _ j =>
      have hnot : ¬ P.blockRel i j := fun h => hne (Quotient.sound h)
      exact ⟨div_nonneg (P.aMat_nonneg i j) (P.aMat_diag_pos j).le,
        (P.theorem5_part2b_proportional_interference hA hB (i := j) (j := j)
          (k := i) (Or.inl rfl)).2.1 hnot⟩

lemma aMat_eq_blockCoupling_mul (hA : P.CondA) (hB : P.CondB) (i j : Fin N) :
    P.aMat i j = P.blockCoupling hA hB (Quotient.mk _ i) (Quotient.mk _ j) * P.aMat j j := by
  change P.aMat i j = (P.aMat i j / P.aMat j j) * P.aMat j j
  exact (div_mul_cancel₀ _ (ne_of_gt (P.aMat_diag_pos j))).symm

/-- **Theorem 5, Part 2(c) (Universal Block-Coupling Invertibility):**
    Every nonempty principal submatrix `C_{B, B}` of the block-coupling matrix is invertible
    (injective `mulVec`, equivalently nonzero determinant). -/
theorem theorem5_part2c_universal_invertibility (hA : P.CondA) (hB : P.CondB) :
    letI := P.blockSetoid hA hB
    haveI : DecidableEq (Quotient (P.blockSetoid hA hB)) := Classical.decEq _
    ∀ (B : Finset (Quotient (P.blockSetoid hA hB))), B.Nonempty →
      Function.Injective (Matrix.mulVec (fun m m' : B => P.blockCoupling hA hB m.1 m'.1)) := by
  letI := P.blockSetoid hA hB
  letI : DecidableEq (Quotient (P.blockSetoid hA hB)) := Classical.decEq _
  intro B
  induction hcard : B.card using Nat.strong_induction_on generalizing B with
  | _ s ih =>
    intro hBne
    -- Pick one representative rep m : Fin N per block m
    let rep : Quotient (P.blockSetoid hA hB) → Fin N := fun m => Quotient.out m
    have hrep_mk : ∀ m, Quotient.mk (P.blockSetoid hA hB) (rep m) = m := fun m => Quotient.out_eq m
    have hrep_inj : Function.Injective rep := by
      intro m₁ m₂ h; rw [← hrep_mk m₁, ← hrep_mk m₂, h]
    -- Helper: for any subset B' ⊆ univ, W(S_{B'}) solves C_{B', B'} W = 1_{B'}
    have hW_solves : ∀ (B' : Finset (Quotient (P.blockSetoid hA hB))) (m : Quotient (P.blockSetoid hA hB)),
        m ∈ B' →
        ∑ m' ∈ B', P.blockCoupling hA hB m m' * (P.aMat (rep m') (rep m') * P.q (B'.image rep) (rep m')) = 1 := by
      intro B' m hm
      have h1 := hA (B'.image rep) (rep m) (Finset.mem_image_of_mem rep hm)
      rw [P.L_vertex, Finset.sum_image (fun x _ y _ h => hrep_inj h)] at h1
      convert h1 using 1
      apply Finset.sum_congr rfl; intro m' _
      rw [P.aMat_eq_blockCoupling_mul hA hB (rep m) (rep m'), hrep_mk m, hrep_mk m']
      ring
    -- Helper: for any B' and m ∉ B', (C W(S_{B'}))_m = L_{rep m}(v(S_{B'})) ≤ 1
    have hW_le : ∀ (B' : Finset (Quotient (P.blockSetoid hA hB))) (m : Quotient (P.blockSetoid hA hB)),
        m ∉ B' →
        ∑ m' ∈ B', P.blockCoupling hA hB m m' * (P.aMat (rep m') (rep m') * P.q (B'.image rep) (rep m')) ≤ 1 := by
      intro B' m hm
      have hnot : rep m ∉ B'.image rep := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨m', hm', heq⟩
        exact hm (hrep_inj heq ▸ hm')
      have h1 := hB (B'.image rep) (rep m) hnot
      rw [P.L_vertex, Finset.sum_image (fun x _ y _ h => hrep_inj h)] at h1
      convert h1 using 1
      apply Finset.sum_congr rfl; intro m' _
      rw [P.aMat_eq_blockCoupling_mul hA hB (rep m) (rep m'), hrep_mk m, hrep_mk m']
      ring
    -- Suppose for contradiction C_{B, B} is not injective; then its transpose has a nonzero kernel vector β
    by_contra hnot_inj
    let M : Matrix B B ℝ := fun m m' => P.blockCoupling hA hB m.1 m'.1
    have hdet0 : M.det = 0 := by
      by_contra hne
      apply hnot_inj
      exact Matrix.mulVec_injective_of_det_ne_zero hne
    have hT_det0 : Mᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
    have hT_not_inj : ¬ Function.Injective Mᵀ.mulVec := by
      intro hinj
      have hunit : IsUnit Mᵀ.det :=
        (Matrix.isUnit_iff_isUnit_det Mᵀ).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
      exact hunit.ne_zero hT_det0
    have ⟨β, hβ_ker, hβ_ne⟩ : ∃ β : B → ℝ, Mᵀ.mulVec β = 0 ∧ β ≠ 0 := by
      obtain ⟨v,w,hvw,hne⟩ := Function.not_injective_iff.mp hT_not_inj
      exact ⟨v-w, by rw [Matrix.mulVec_sub, hvw, sub_self], sub_ne_zero.mpr hne⟩
    have hβ_eq : ∀ m' : B, ∑ m : B, β m * P.blockCoupling hA hB m.1 m'.1 = 0 := by
      intro m'
      have h1 := congr_fun hβ_ker m'
      change (∑ m : B, P.blockCoupling hA hB m.1 m'.1 * β m) = 0 at h1
      simpa only [mul_comm] using h1
    -- Dotting β with W(S_B) gives ∑_{m ∈ B} β_m = 0
    have hβ_sum : ∑ m : B, β m = 0 := by
      have h1 : ∑ m : B, β m * 1 =
          ∑ m : B, β m * ∑ m' : B, P.blockCoupling hA hB m.1 m'.1 *
            (P.aMat (rep m'.1) (rep m'.1) * P.q (B.image rep) (rep m'.1)) := by
        apply Finset.sum_congr rfl; intro m _
        congr 1
        rw [Finset.sum_coe_sort B (fun m' => P.blockCoupling hA hB m.1 m' *
          (P.aMat (rep m') (rep m') * P.q (B.image rep) (rep m')))]
        exact (hW_solves B m.1 m.2).symm
      simp only [mul_one] at h1
      rw [h1]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro m' _
      have h2 : ∑ m : B, β m * (P.blockCoupling hA hB m.1 m'.1 *
          (P.aMat (rep m'.1) (rep m'.1) * P.q (B.image rep) (rep m'.1))) =
          (∑ m : B, β m * P.blockCoupling hA hB m.1 m'.1) *
            (P.aMat (rep m'.1) (rep m'.1) * P.q (B.image rep) (rep m'.1)) := by
        rw [Finset.sum_mul]; congr 1; ext m; ring
      rw [h2, hβ_eq m', zero_mul]
    -- Partition B into P_pos = {m : β m > 0} and N_neg = {m : β m < 0}
    let P_pos : Finset B := Finset.univ.filter (fun m => 0 < β m)
    let N_neg : Finset B := Finset.univ.filter (fun m => β m < 0)
    have hPN_eq : ∑ m ∈ P_pos, β m = ∑ m ∈ N_neg, (-β m) := by
      have htot : ∑ m : B, β m = (∑ m ∈ P_pos, β m) + (∑ m ∈ N_neg, β m) := by
        have hdisj : Disjoint P_pos N_neg := by
          rw [Finset.disjoint_left]; intro m h1 h2
          simp only [P_pos, N_neg, Finset.mem_filter] at h1 h2; linarith
        rw [← Finset.sum_union hdisj]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro m _ hm
        simp only [P_pos, N_neg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_lt] at hm
        linarith
      rw [hβ_sum] at htot
      rw [Finset.sum_neg_distrib]
      linarith
    have hP_pos_ne : P_pos.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hN0 : ∑ m ∈ N_neg, (-β m) = 0 := by rw [← hPN_eq, hemp, Finset.sum_empty]
      apply hβ_ne
      funext m
      change β m = 0
      by_cases hgt : 0 < β m
      · exfalso; have : m ∈ P_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hgt⟩
        simp [hemp] at this
      · by_cases hlt : β m < 0
        · exfalso
          have hmN : m ∈ N_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hlt⟩
          have hpos_sum : 0 < ∑ x ∈ N_neg, (-β x) :=
            Finset.sum_pos (fun x hx => by simp only [N_neg, Finset.mem_filter] at hx; linarith) ⟨m, hmN⟩
          linarith
        · exact le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
    have hN_neg_ne : N_neg.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hP0 : ∑ m ∈ P_pos, β m = 0 := by rw [hPN_eq, hemp, Finset.sum_empty]
      have hPpos : 0 < ∑ m ∈ P_pos, β m :=
        Finset.sum_pos (fun m hm => (Finset.mem_filter.mp hm).2) hP_pos_ne
      linarith
    -- Case 1: |N_neg| = 1
    by_cases hN1 : N_neg.card = 1
    · obtain ⟨m0, hm0_eq⟩ := Finset.card_eq_one.mp hN1
      have hm0_neg : β m0 < 0 := by
        have : m0 ∈ N_neg := by rw [hm0_eq]; exact Finset.mem_singleton_self m0
        exact (Finset.mem_filter.mp this).2
      have hsumP : ∑ m ∈ P_pos, β m = -β m0 := by
        rw [hPN_eq, hm0_eq, Finset.sum_singleton]
      have h0 := hβ_eq m0
      have hsplit : ∑ m : B, β m * P.blockCoupling hA hB m.1 m0.1 =
          (∑ m ∈ P_pos, β m * P.blockCoupling hA hB m.1 m0.1) +
          β m0 * P.blockCoupling hA hB m0.1 m0.1 := by
        have hnot : m0 ∉ P_pos := by
          simp only [P_pos, Finset.mem_filter, Finset.mem_univ, true_and]; linarith
        have he := Finset.sum_insert (f := fun m => β m * P.blockCoupling hA hB m.1 m0.1) hnot
        rw [add_comm] at he
        rw [← he]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro m _ hm
        simp only [Finset.mem_insert, P_pos, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_lt] at hm
        have hnotN : m ∉ N_neg := by rw [hm0_eq, Finset.mem_singleton]; exact hm.1
        simp only [N_neg, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotN
        have hβ0 : β m = 0 := le_antisymm hm.2 hnotN
        rw [hβ0, zero_mul]
      rw [hsplit, P.blockCoupling_diag hA hB m0.1, mul_one] at h0
      have hlt : ∑ m ∈ P_pos, β m * P.blockCoupling hA hB m.1 m0.1 < ∑ m ∈ P_pos, β m := by
        apply Finset.sum_lt_sum_of_nonempty hP_pos_ne
        intro m hm
        have hβm : 0 < β m := (Finset.mem_filter.mp hm).2
        have hne : m.1 ≠ m0.1 := by
          intro heq
          have : m = m0 := Subtype.ext heq
          rw [this] at hβm; linarith
        have hclt := (P.blockCoupling_offdiag_lt_one hA hB hne).2
        nlinarith
      linarith
    · -- Case 2: |N_neg| ≥ 2
      have hN2 : 2 ≤ N_neg.card := by
        have := Finset.card_pos.mpr hN_neg_ne; omega
      let P_blk : Finset (Quotient (P.blockSetoid hA hB)) := P_pos.image Subtype.val
      have hP_blk_sub : P_blk ⊆ B := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩; exact m.2
      -- Evaluate ∑_{m ∈ B} β_m (C W(S_{P_blk}))_m = 0
      let g : B → ℝ := fun m => ∑ m' ∈ P_blk, P.blockCoupling hA hB m.1 m' *
        (P.aMat (rep m') (rep m') * P.q (P_blk.image rep) (rep m'))
      have hg_P : ∀ m ∈ P_pos, g m = 1 := fun m hm =>
        hW_solves P_blk m.1 (Finset.mem_image_of_mem Subtype.val hm)
      have hg_N : ∀ m ∈ N_neg, g m ≤ 1 := fun m hm => by
        apply hW_le P_blk m.1
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨m', hm', heq⟩
        have hmeq : m' = m := Subtype.ext heq
        rw [hmeq] at hm'
        have h1 := (Finset.mem_filter.mp hm').2
        have h2 := (Finset.mem_filter.mp hm).2
        linarith
      have hsum_βg : ∑ m : B, β m * g m = 0 := by
        simp_rw [g, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro m' hm'
        have hm'B : m' ∈ B := hP_blk_sub hm'
        have h1 : ∑ m : B, β m * (P.blockCoupling hA hB m.1 m' *
            (P.aMat (rep m') (rep m') * P.q (P_blk.image rep) (rep m'))) =
            (∑ m : B, β m * P.blockCoupling hA hB m.1 (⟨m', hm'B⟩ : B).1) *
              (P.aMat (rep m') (rep m') * P.q (P_blk.image rep) (rep m')) := by
          rw [Finset.sum_mul]; congr 1; ext m; ring
        rw [h1, hβ_eq ⟨m', hm'B⟩, zero_mul]
      have hsplit_βg : ∑ m : B, β m * g m =
          (∑ m ∈ P_pos, β m * g m) + (∑ m ∈ N_neg, β m * g m) := by
        have hdisj : Disjoint P_pos N_neg := by
          rw [Finset.disjoint_left]; intro m h1 h2
          simp only [P_pos, N_neg, Finset.mem_filter] at h1 h2; linarith
        rw [← Finset.sum_union hdisj]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro m _ hm
        simp only [P_pos, N_neg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_lt] at hm
        have hβ0 : β m = 0 := by linarith
        rw [hβ0, zero_mul]
      rw [hsplit_βg] at hsum_βg
      have hP_val : ∑ m ∈ P_pos, β m * g m = ∑ m ∈ P_pos, β m :=
        Finset.sum_congr rfl fun m hm => by rw [hg_P m hm, mul_one]
      rw [hP_val, hPN_eq] at hsum_βg
      -- Hence ∑_{m ∈ N_neg} (-β m) * (1 - g m) = 0, forcing g m = 1 for all m ∈ N_neg
      have hN_eq1 : ∀ m ∈ N_neg, g m = 1 := by
        have hsum0 : ∑ m ∈ N_neg, (-β m) * (1 - g m) = 0 := by
          have : ∑ m ∈ N_neg, (-β m) * (1 - g m) =
              (∑ m ∈ N_neg, (-β m)) + (∑ m ∈ N_neg, β m * g m) := by
            rw [← Finset.sum_add_distrib]; congr 1; ext m; ring
          linarith
        intro m hm
        have hterm0 : (-β m) * (1 - g m) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun x hx =>
            mul_nonneg (by have := (Finset.mem_filter.mp hx).2; linarith)
              (sub_nonneg.mpr (hg_N x hx)))).mp hsum0 m hm
        have hβneg : -β m ≠ 0 := by have := (Finset.mem_filter.mp hm).2; linarith
        have := (mul_eq_zero.mp hterm0).resolve_left hβneg
        linarith
      -- Pick m0 ∈ N_neg and set B' = insert m0.1 P_blk ⊂ B
      obtain ⟨m0, hm0_N⟩ := hN_neg_ne
      let B' : Finset (Quotient (P.blockSetoid hA hB)) := insert m0.1 P_blk
      have hB'_sub : B' ⊆ B := Finset.insert_subset m0.2 hP_blk_sub
      have hB'_ss : B' ⊂ B := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hB'_sub, fun heq => ?_⟩
        obtain ⟨m1, hm1_N, hm1_ne⟩ := Finset.exists_mem_ne (by omega : 1 < N_neg.card) m0
        have hm1_in : m1.1 ∈ B' := by rw [heq]; exact m1.2
        simp only [B', Finset.mem_insert] at hm1_in
        rcases hm1_in with h1 | h1
        · exact hm1_ne (Subtype.ext h1)
        · rcases Finset.mem_image.mp h1 with ⟨m', hm', heq'⟩
          have : m' = m1 := Subtype.ext heq'
          rw [this] at hm'
          have := (Finset.mem_filter.mp hm').2
          have := (Finset.mem_filter.mp hm1_N).2
          linarith
      have hB'_card : B'.card < s := by rw [← hcard]; exact Finset.card_lt_card hB'_ss
      have hinj_B' := ih B'.card hB'_card B' rfl (Finset.insert_nonempty _ _)
      -- Two distinct solutions to C_{B', B'} x = 1: w1 (zero at m0) and w2 (W(S_{B'}), positive at m0)
      let w1 : B' → ℝ := fun m =>
        if m.1 ∈ P_blk then P.aMat (rep m.1) (rep m.1) * P.q (P_blk.image rep) (rep m.1) else 0
      let w2 : B' → ℝ := fun m =>
        P.aMat (rep m.1) (rep m.1) * P.q (B'.image rep) (rep m.1)
      have hm0_not_P : m0.1 ∉ P_blk := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨m', hm', heq⟩
        have : m' = m0 := Subtype.ext heq; rw [this] at hm'
        have := (Finset.mem_filter.mp hm').2; have := (Finset.mem_filter.mp hm0_N).2; linarith
      have hmul_eq : Matrix.mulVec (fun m m' : B' => P.blockCoupling hA hB m.1 m'.1) w1 =
          Matrix.mulVec (fun m m' : B' => P.blockCoupling hA hB m.1 m'.1) w2 := by
        ext m
        simp only [Matrix.mulVec, dotProduct]
        have hLHS : ∑ m' : B', P.blockCoupling hA hB m.1 m'.1 * w1 m' = 1 := by
          rw [Finset.sum_coe_sort B' (fun m' => P.blockCoupling hA hB m.1 m' *
            (if m' ∈ P_blk then P.aMat (rep m') (rep m') * P.q (P_blk.image rep) (rep m') else 0))]
          rw [Finset.sum_insert hm0_not_P, if_neg hm0_not_P, mul_zero, zero_add]
          have hclean : ∑ m' ∈ P_blk, P.blockCoupling hA hB m.1 m' *
              (if m' ∈ P_blk then P.aMat (rep m') (rep m') * P.q (P_blk.image rep) (rep m') else 0) =
              ∑ m' ∈ P_blk, P.blockCoupling hA hB m.1 m' *
                (P.aMat (rep m') (rep m') * P.q (P_blk.image rep) (rep m')) :=
            Finset.sum_congr rfl fun m' hm' => by rw [if_pos hm']
          rw [hclean]
          have hmB' := m.2
          simp only [B', Finset.mem_insert] at hmB'
          rcases hmB' with hm0eq | hmP
          · rw [hm0eq]; exact hN_eq1 m0 hm0_N
          · exact hW_solves P_blk m.1 hmP
        have hRHS : ∑ m' : B', P.blockCoupling hA hB m.1 m'.1 * w2 m' = 1 := by
          rw [Finset.sum_coe_sort B' (fun m' => P.blockCoupling hA hB m.1 m' *
            (P.aMat (rep m') (rep m') * P.q (B'.image rep) (rep m')))]
          exact hW_solves B' m.1 m.2
        rw [hLHS, hRHS]
      have hw_eq := hinj_B' hmul_eq
      have hm0_eq := congr_fun hw_eq ⟨m0.1, Finset.mem_insert_self _ _⟩
      dsimp [w1, w2] at hm0_eq
      rw [if_neg hm0_not_P] at hm0_eq
      have hpos_w2 : 0 < P.aMat (rep m0.1) (rep m0.1) * P.q (B'.image rep) (rep m0.1) :=
        mul_pos (P.aMat_diag_pos _) (P.pos _ _ (Finset.mem_image_of_mem rep (Finset.mem_insert_self _ _)))
      linarith

/-- **Theorem 5, Part 2(d) (Block-Independence):**
    For every nonempty `S₁, S₂ ⊆ M` with the same active blocks and the same intersection
    with block `m`, we have `q_{i | S₁} = q_{i | S₂}` for all `i ∈ S₁ ∩ B_m`. -/
theorem theorem5_part2d_block_independence (hA : P.CondA) (hB : P.CondB)
    {S₁ S₂ : Finset (Fin N)} {i : Fin N} (hi1 : i ∈ S₁)
    (hblocks : ∀ m : Quotient (P.blockSetoid hA hB),
      (∃ j ∈ S₁, Quotient.mk _ j = m) ↔ (∃ j ∈ S₂, Quotient.mk _ j = m))
    (hblock_i : ∀ j : Fin N, P.blockRel i j → (j ∈ S₁ ↔ j ∈ S₂)) :
    P.q S₁ i = P.q S₂ i := by
  letI := P.blockSetoid hA hB
  letI : DecidableEq (Quotient (P.blockSetoid hA hB)) := Classical.decEq _
  let m0 : Quotient (P.blockSetoid hA hB) := Quotient.mk _ i
  let B : Finset (Quotient (P.blockSetoid hA hB)) :=
    S₁.image (Quotient.mk (P.blockSetoid hA hB))
  have hBne : B.Nonempty := ⟨m0, Finset.mem_image_of_mem _ hi1⟩
  -- Helper: any S with active blocks B and S ∩ B_{m0} = T_m has q_{i | S} = q_{i | S_max}
  let T_m : Finset (Fin N) := S₁.filter (fun j => Quotient.mk (P.blockSetoid hA hB) j = m0)
  let S_max : Finset (Fin N) :=
    T_m ∪ Finset.univ.filter (fun j => Quotient.mk (P.blockSetoid hA hB) j ∈ B ∧
      Quotient.mk (P.blockSetoid hA hB) j ≠ m0)
  have hS_eq_Smax : ∀ S : Finset (Fin N),
      (∀ m : Quotient (P.blockSetoid hA hB), (∃ j ∈ S, Quotient.mk _ j = m) ↔ m ∈ B) →
      (∀ j : Fin N, Quotient.mk (P.blockSetoid hA hB) j = m0 → (j ∈ S ↔ j ∈ T_m)) →
      P.q S i = P.q S_max i := by
    intro S hSB hST
    have hSsub : S ⊆ S_max := by
      intro j hj
      simp only [S_max, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hm : Quotient.mk (P.blockSetoid hA hB) j = m0
      · exact Or.inl ((hST j hm).mp hj)
      · exact Or.inr ⟨(hSB _).mp ⟨j, hj, rfl⟩, hm⟩
    have hSmax_B : ∀ m : Quotient (P.blockSetoid hA hB),
        (∃ j ∈ S_max, Quotient.mk _ j = m) ↔ m ∈ B := by
      intro m
      constructor
      · rintro ⟨j, hj, rfl⟩
        simp only [S_max, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rcases hj with hjT | hjO
        · have hjS1 : j ∈ S₁ := (Finset.mem_filter.mp hjT).1
          exact Finset.mem_image_of_mem _ hjS1
        · exact hjO.1
      · intro hmB
        obtain ⟨j, hjS, hjm⟩ := (hSB m).mpr hmB
        exact ⟨j, hSsub hjS, hjm⟩
    -- Block-weight vectors W(S) and W(S_max) both solve C_{B, B} W = 1_B
    let W : Finset (Fin N) → B → ℝ := fun U m =>
      ∑ j ∈ U.filter (fun j => Quotient.mk (P.blockSetoid hA hB) j = m.1), P.aMat j j * P.q U j
    have hW_eq_one : ∀ U : Finset (Fin N),
        (∀ m : Quotient (P.blockSetoid hA hB), (∃ j ∈ U, Quotient.mk _ j = m) ↔ m ∈ B) →
        Matrix.mulVec (fun m m' : B => P.blockCoupling hA hB m.1 m'.1) (W U) = fun _ => 1 := by
      intro U hUB
      ext m
      obtain ⟨r, hrU, hrm⟩ := (hUB m.1).mpr m.2
      have h1 := hA U r hrU
      rw [P.L_vertex] at h1
      simp only [Matrix.mulVec, dotProduct, W]
      have hgroup : ∑ m' : B, P.blockCoupling hA hB m.1 m'.1 *
          ∑ j ∈ U.filter (fun j => Quotient.mk (P.blockSetoid hA hB) j = m'.1),
            P.aMat j j * P.q U j = ∑ j ∈ U, P.aMat r j * P.q U j := by
        rw [Finset.sum_coe_sort B (fun m' => P.blockCoupling hA hB m.1 m' *
          ∑ j ∈ U.filter (fun j => Quotient.mk (P.blockSetoid hA hB) j = m'), P.aMat j j * P.q U j)]
        have hstep : ∀ m' ∈ B, P.blockCoupling hA hB m.1 m' *
            ∑ j ∈ U.filter (fun j => Quotient.mk (P.blockSetoid hA hB) j = m'), P.aMat j j * P.q U j =
            ∑ j ∈ U.filter (fun j => Quotient.mk (P.blockSetoid hA hB) j = m'), P.aMat r j * P.q U j := by
          intro m' _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j hj
          have hjm' : Quotient.mk (P.blockSetoid hA hB) j = m' := (Finset.mem_filter.mp hj).2
          rw [P.aMat_eq_blockCoupling_mul hA hB r j, hrm, hjm']
          ring
        rw [Finset.sum_congr rfl hstep]
        exact Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (P.blockSetoid hA hB))
          (fun j hj => (hUB _).mp ⟨j, hj, rfl⟩) _
      rw [hgroup, h1]
    have hinj := P.theorem5_part2c_universal_invertibility hA hB B hBne
    have hWeq : W S = W S_max := hinj (by rw [hW_eq_one S hSB, hW_eq_one S_max hSmax_B])
    have hm0_eq := congr_fun hWeq ⟨m0, Finset.mem_image_of_mem _ hi1⟩
    dsimp [W] at hm0_eq
    have hfilt_S : S.filter (fun j => Quotient.mk (P.blockSetoid hA hB) j = m0) = T_m := by
      ext j; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hjS, hjm⟩; exact (hST j hjm).mp hjS
      · intro hjT; have hjm := (Finset.mem_filter.mp hjT).2; exact ⟨(hST j hjm).mpr hjT, hjm⟩
    have hfilt_Smax : S_max.filter (fun j => Quotient.mk (P.blockSetoid hA hB) j = m0) = T_m := by
      ext j; simp only [S_max, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hjT | ⟨_, hne⟩, hjm⟩
        · exact hjT
        · exact absurd hjm hne
      · intro hjT; exact ⟨Or.inl hjT, (Finset.mem_filter.mp hjT).2⟩
    rw [hfilt_S, hfilt_Smax] at hm0_eq
    have hdiff0 : ∑ j ∈ T_m, P.aMat j j * (P.q S j - P.q S_max j) = 0 := by
      have : ∑ j ∈ T_m, P.aMat j j * (P.q S j - P.q S_max j) =
          (∑ j ∈ T_m, P.aMat j j * P.q S j) - (∑ j ∈ T_m, P.aMat j j * P.q S_max j) := by
        rw [← Finset.sum_sub_distrib]; congr 1; ext j; ring
      linarith
    have hiT : i ∈ T_m := Finset.mem_filter.mpr ⟨hi1, rfl⟩
    have hterm0 : P.aMat i i * (P.q S i - P.q S_max i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
        mul_nonneg (le_of_lt (P.aMat_diag_pos j))
          (sub_nonneg.mpr (P.mono hSsub j ((hST j (Finset.mem_filter.mp hj).2).mpr hj))))).mp
        hdiff0 i hiT
    have := (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (P.aMat_diag_pos i))
    linarith
  have h1 := hS_eq_Smax S₁
    (fun m => by simp [B])
    (fun j hjm => by simp [T_m, hjm])
  have h2 := hS_eq_Smax S₂
    (fun m => by rw [← hblocks m]; simp [B])
    (fun j hjm => by
      have hrel : P.blockRel i j := (P.theorem5_part2a_block_equiv hA hB).2.symm (Quotient.exact hjm)
      simp [T_m, hjm, hblock_i j hrel])
  rw [h1, h2]

end MarginalProfile

/-! ### 3. Theorem 5, Part 3: Stratum Dimension Formula, Global Dominance, and Measure Zero -/

/-- Combinatorial identity in `ℤ`: `∑_{∅ ≠ T ⊆ Fin k} (|T| - 1) = (k - 2) 2^{k-1} + 1`
    for every `k ≥ 1` (including `k = 1`, where both sides equal `0`). -/
lemma sum_card_sub_one_powersetZ (k : ℕ) (hk : 1 ≤ k) :
    ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, ((T.card : ℤ) - 1) =
      ((k : ℤ) - 2) * (2 : ℤ) ^ (k - 1) + 1 := by
  have hsum_card : ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset, T.card = k * 2 ^ (k - 1) := by
    have h1 : ∀ T ∈ (Finset.univ : Finset (Fin k)).powerset,
        T.card = ∑ x : Fin k, if x ∈ T then 1 else 0 := fun T _ => by
      simp [Finset.sum_boole]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ x : Fin k, ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset,
        (if x ∈ T then (1 : ℕ) else 0) = 2 ^ (k - 1) := by
      intro x
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : ((Finset.univ : Finset (Fin k)).powerset.filter (fun T => x ∈ T)) =
          ((Finset.univ.erase x).powerset.image (insert x)) := by
        ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
          Finset.subset_univ, true_and]
        constructor
        · intro hxT
          refine ⟨T.erase x, ?_, Finset.insert_erase hxT⟩
          intro y hy; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ y⟩
        · rintro ⟨U, _, rfl⟩; exact Finset.mem_insert_self x U
      rw [hfilt, Finset.card_image_of_injOn]
      · rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_fin]
      · intro U₁ hU₁ U₂ hU₂ heq
        have h1 : x ∉ U₁ := fun h => (Finset.notMem_erase x Finset.univ) (Finset.mem_powerset.mp hU₁ h)
        have h2 : x ∉ U₂ := fun h => (Finset.notMem_erase x Finset.univ) (Finset.mem_powerset.mp hU₂ h)
        have := congr_arg (fun S => S.erase x) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [Finset.sum_congr rfl (fun x _ => h2 x), Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hpow_ne : ((Finset.univ : Finset (Fin k)).powerset.erase ∅).card = 2 ^ k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset, Finset.card_fin]
  have hsum_er : ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, T.card = k * 2 ^ (k - 1) := by
    have := Finset.add_sum_erase (Finset.univ : Finset (Fin k)).powerset Finset.card
      (Finset.empty_mem_powerset _)
    simp only [Finset.card_empty, zero_add] at this
    rw [this, hsum_card]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcast1 : (∑ T ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, (T.card : ℤ)) =
      (k : ℤ) * (2 : ℤ) ^ (k - 1) := by exact_mod_cast hsum_er
  have hcast2 : (((Finset.univ : Finset (Fin k)).powerset.erase ∅).card : ℤ) =
      (2 : ℤ) ^ k - 1 := by
    rw [hpow_ne]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have h2k : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  rw [hcast1, hcast2, h2k]
  ring

/-- Exact stratum dimension formula `dMonZ(n_1, ..., n_r)` in `ℤ` (valid for ALL `n_m ≥ 1`,
    including `n_m = 1` where `(1 - 2) * 2^0 + 1 = 0`). -/
def dMonZ {r : ℕ} (n : Fin r → ℕ) : ℤ :=
  (∑ m : Fin r, (n m : ℤ)) + (r : ℤ) * ((r : ℤ) - 1) +
    (2 : ℤ) ^ (r - 1) * ∑ m : Fin r, (((n m : ℤ) - 2) * (2 : ℤ) ^ (n m - 1) + 1)

theorem dMonZ_all_singletons (N : ℕ) (hN : 1 ≤ N) :
    dMonZ (fun _ : Fin N => 1) = (N : ℤ) ^ 2 := by
  unfold dMonZ
  simp only [Nat.cast_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    Nat.sub_self, pow_zero]
  ring

theorem dMonZ_single_block (N : ℕ) (hN : 1 ≤ N) :
    dMonZ (fun _ : Fin 1 => N) = ((N : ℤ) - 2) * (2 : ℤ) ^ (N - 1) + (N : ℤ) + 1 := by
  unfold dMonZ
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
    sub_self, mul_zero, add_zero, Nat.sub_self, pow_zero, one_mul]
  ring

/-- **Theorem 5, Part 3 (Exact Global Dimension Dominance for all `N ≥ 4`):**
    For every `N ≥ 4`, every `r ≥ 2`, and every partition `n : Fin r → ℕ` with `∀ m, 1 ≤ n m`
    and `∑ m, n m = N`, `dMonZ n < dMonZ (fun _ : Fin 1 => N)` strictly! -/
theorem theorem5_part3_global_dim_dominance {N r : ℕ} (hN : 4 ≤ N) (hr : 2 ≤ r)
    (n : Fin r → ℕ) (hpos : ∀ m, 1 ≤ n m) (hsum : ∑ m : Fin r, n m = N) :
    dMonZ n < dMonZ (fun _ : Fin 1 => N) := by
  have hr_le_N : r ≤ N := by
    calc r = ∑ _m : Fin r, 1 := by simp
      _ ≤ ∑ m : Fin r, n m := Finset.sum_le_sum fun m _ => hpos m
      _ = N := hsum
  -- Step 1: Upper bound dMonZ n ≤ dbar n := N + r(r-1) + N * 2^{N-1} - r * 2^N + ∑_m 2^{N - n_m}
  -- Note: for each m, 2^{r-1} * ((n_m - 2) 2^{n_m - 1} + 1) ≤ (n_m - 2) 2^{N - 1} + 2^{N - n_m}
  -- since r - 1 ≤ N - n_m (because ∑_{m' ≠ m} n_{m'} ≥ r - 1)!
  have hterm_le : ∀ m : Fin r,
      (2 : ℤ) ^ (r - 1) * (((n m : ℤ) - 2) * (2 : ℤ) ^ (n m - 1) + 1) ≤
      (n m : ℤ) * (2 : ℤ) ^ (N - 1) - (2 : ℤ) ^ N + (2 : ℤ) ^ (N - n m) := by
    intro m
    have hnm_le : n m ≤ N := by
      rw [← hsum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
    have hr_sub_le : r - 1 ≤ N - n m := by
      have hrest : r - 1 ≤ ∑ m' ∈ Finset.univ.erase m, n m' := by
        calc r - 1 = (Finset.univ.erase m).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]
          _ = ∑ _m' ∈ Finset.univ.erase m, 1 := by simp
          _ ≤ ∑ m' ∈ Finset.univ.erase m, n m' := Finset.sum_le_sum fun m' _ => hpos m'
      have htot : n m + ∑ m' ∈ Finset.univ.erase m, n m' = N := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ m), hsum]
      omega
    have hpow_le : (2 : ℤ) ^ (r - 1) ≤ (2 : ℤ) ^ (N - n m) :=
      pow_le_pow_right₀ (by norm_num) hr_sub_le
    have hnonneg : 0 ≤ ((n m : ℤ) - 2) * (2 : ℤ) ^ (n m - 1) + 1 := by
      have h1 := hpos m
      rcases eq_or_lt_of_le h1 with hm1 | hm2
      · rw [← hm1]; norm_num
      · have : (0 : ℤ) ≤ (n m : ℤ) - 2 := by omega
        positivity
    have hmul : (2 : ℤ) ^ (r - 1) * (((n m : ℤ) - 2) * (2 : ℤ) ^ (n m - 1) + 1) ≤
        (2 : ℤ) ^ (N - n m) * (((n m : ℤ) - 2) * (2 : ℤ) ^ (n m - 1) + 1) :=
      mul_le_mul_of_nonneg_right hpow_le hnonneg
    have hpow_add : (2 : ℤ) ^ (N - n m) * (2 : ℤ) ^ (n m - 1) = (2 : ℤ) ^ (N - 1) := by
      rw [← pow_add]
      congr 1
      have := hpos m; omega
    have h2N : (2 : ℤ) ^ N = 2 * (2 : ℤ) ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
    calc (2 : ℤ) ^ (r - 1) * (((n m : ℤ) - 2) * (2 : ℤ) ^ (n m - 1) + 1)
        ≤ (2 : ℤ) ^ (N - n m) * (((n m : ℤ) - 2) * (2 : ℤ) ^ (n m - 1) + 1) := hmul
      _ = ((n m : ℤ) - 2) * ((2 : ℤ) ^ (N - n m) * (2 : ℤ) ^ (n m - 1)) + (2 : ℤ) ^ (N - n m) := by ring
      _ = ((n m : ℤ) - 2) * (2 : ℤ) ^ (N - 1) + (2 : ℤ) ^ (N - n m) := by rw [hpow_add]
      _ = (n m : ℤ) * (2 : ℤ) ^ (N - 1) - (2 : ℤ) ^ N + (2 : ℤ) ^ (N - n m) := by rw [h2N]; ring
  -- Summing hterm_le over m gives dMonZ n ≤ dbar n
  have hdbar : dMonZ n ≤
      (N : ℤ) + (r : ℤ) * ((r : ℤ) - 1) + (N : ℤ) * (2 : ℤ) ^ (N - 1) -
      (r : ℤ) * (2 : ℤ) ^ N + ∑ m : Fin r, (2 : ℤ) ^ (N - n m) := by
    unfold dMonZ
    have hsumZ : ∑ m : Fin r, (n m : ℤ) = (N : ℤ) := by exact_mod_cast hsum
    rw [hsumZ, Finset.mul_sum]
    have hle := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hterm_le m
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsumZ] at hle
    linarith
  rw [dMonZ_single_block N (by omega)]
  have h2N : (2 : ℤ) ^ N = 2 * (2 : ℤ) ^ (N - 1) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
  -- Enough to show 0 < (r - 1) * 2^N - r*(r - 1) + 1 - ∑_m 2^{N - n_m}
  suffices hgap : 0 < ((r : ℤ) - 1) * (2 : ℤ) ^ N - (r : ℤ) * ((r : ℤ) - 1) + 1 -
      ∑ m : Fin r, (2 : ℤ) ^ (N - n m) by
    linarith
  by_cases hr2 : r = 2
  · subst hr2
    have hn01 : n 0 + n 1 = N := by
      have := hsum; simp [Fin.sum_univ_two] at this; exact this
    have hsum2 : ∑ m : Fin 2, (2 : ℤ) ^ (N - n m) = (2 : ℤ) ^ (n 1) + (2 : ℤ) ^ (n 0) := by
      rw [Fin.sum_univ_two]
      have h1 : N - n 0 = n 1 := by omega
      have h2 : N - n 1 = n 0 := by omega
      rw [h1, h2]
    rw [hsum2]
    have h2N_eq : (2 : ℤ) ^ N = (2 : ℤ) ^ (n 0) * (2 : ℤ) ^ (n 1) := by
      rw [← pow_add, hn01]
    have hp0 : (2 : ℤ) ≤ (2 : ℤ) ^ (n 0) := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) (hpos 0); simpa using this
    have hp1 : (2 : ℤ) ≤ (2 : ℤ) ^ (n 1) := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) (hpos 1); simpa using this
    -- (2^{n0} - 1)(2^{n1} - 1) - 2 > 0 since n0 + n1 ≥ 4 and n0, n1 ≥ 1
    have hfac : ((2 : ℤ) - 1) * (2 : ℤ) ^ N - 2 * (2 - 1) + 1 - ((2 : ℤ) ^ (n 1) + (2 : ℤ) ^ (n 0)) =
        ((2 : ℤ) ^ (n 0) - 1) * ((2 : ℤ) ^ (n 1) - 1) - 2 := by rw [h2N_eq]; ring
    change 0 < ((2 : ℤ) - 1) * 2 ^ N - 2 * (2 - 1) + 1 - (2 ^ n 1 + 2 ^ n 0)
    rw [hfac]
    have hprod_ge : (2 : ℤ) ^ (n 0) ≥ 4 ∨ (2 : ℤ) ^ (n 1) ≥ 4 := by
      by_contra h; push_neg at h
      have h0 : n 0 ≤ 1 := by
        by_contra hgt; push_neg at hgt
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) hgt; norm_num at this; linarith
      have h1 : n 1 ≤ 1 := by
        by_contra hgt; push_neg at hgt
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) hgt; norm_num at this; linarith
      omega
    rcases hprod_ge with h0 | h1
    · have hm := mul_le_mul (show (3 : ℤ) ≤ 2^n 0 - 1 by omega)
        (show (1 : ℤ) ≤ 2^n 1 - 1 by omega) (by norm_num) (by omega)
      omega
    · have hm := mul_le_mul (show (1 : ℤ) ≤ 2^n 0 - 1 by omega)
        (show (3 : ℤ) ≤ 2^n 1 - 1 by omega) (by norm_num) (by omega)
      omega
  · -- r ≥ 3: bound each 2^{N - n_m} ≤ 2^{N - 1}, giving g(r) = (r - 2) 2^{N - 1} - r(r - 1) + 1 > 0
    have hr3 : 3 ≤ r := by omega
    have hsum_ub : ∑ m : Fin r, (2 : ℤ) ^ (N - n m) ≤ (r : ℤ) * (2 : ℤ) ^ (N - 1) := by
      calc ∑ m : Fin r, (2 : ℤ) ^ (N - n m)
          ≤ ∑ _m : Fin r, (2 : ℤ) ^ (N - 1) := by
            apply Finset.sum_le_sum; intro m _
            apply pow_le_pow_right₀ (by norm_num)
            have := hpos m; omega
        _ = (r : ℤ) * (2 : ℤ) ^ (N - 1) := by simp
    -- Suffices 0 < (r - 2) * 2^{N - 1} - r * (r - 1) + 1 for 3 ≤ r ≤ N, N ≥ 4
    suffices hg : 0 < ((r : ℤ) - 2) * (2 : ℤ) ^ (N - 1) - (r : ℤ) * ((r : ℤ) - 1) + 1 by
      rw [h2N]; linarith
    -- Concave quadratic in r: min on [3, N] attained at r = 3 or r = N
    have hquad : ∀ k : ℕ, 4 ≤ k → 0 < ((k : ℤ) - 2) * (2 : ℤ) ^ (k - 1) - (k : ℤ) * ((k : ℤ) - 1) + 1 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ihm =>
        have h2m : (2 : ℤ) ^ (m + 1 - 1) = 2 * (2 : ℤ) ^ (m - 1) := by
          have : m + 1 - 1 = (m - 1) + 1 := by omega
          rw [this, pow_succ']
        have h2m_ge : (8 : ℤ) ≤ (2 : ℤ) ^ (m - 1) := by
          have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) (show 3 ≤ m - 1 by omega)
          norm_num at this; exact this
        rw [h2m]
        push_cast
        have hmZ : (4 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
        have hgain : 0 ≤ (m : ℤ) * ((2 : ℤ) ^ (m - 1) - 2) :=
          mul_nonneg (by omega) (by omega)
        nlinarith only [ihm, hgain]
    have hg3 : 0 < (3 - 2 : ℤ) * (2 : ℤ) ^ (N - 1) - 3 * (3 - 1) + 1 := by
      have h2N1 : (8 : ℤ) ≤ (2 : ℤ) ^ (N - 1) := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) (show 3 ≤ N - 1 by omega)
        norm_num at this; exact this
      linarith
    have hgN := hquad N hN
    -- Since g(r) is concave in r (g'' = -2 < 0), g(r) ≥ min(g(3), g(N)) on [3, N]
    have hconc : ∀ a b x : ℤ, a ≤ x → x ≤ b →
        (b - a) * (((x - 2) * (2 : ℤ) ^ (N - 1) - x * (x - 1) + 1)) ≥
        (b - x) * (((a - 2) * (2 : ℤ) ^ (N - 1) - a * (a - 1) + 1)) +
        (x - a) * (((b - 2) * (2 : ℤ) ^ (N - 1) - b * (b - 1) + 1)) := by
      intro a b x hax hxb
      have hdiff : (b - a) * ((x - 2) * (2 : ℤ) ^ (N - 1) - x * (x - 1) + 1) -
          ((b - x) * ((a - 2) * (2 : ℤ) ^ (N - 1) - a * (a - 1) + 1) +
           (x - a) * ((b - 2) * (2 : ℤ) ^ (N - 1) - b * (b - 1) + 1)) =
          (b - a) * (x - a) * (b - x) := by ring
      have hnn : 0 ≤ (b - a) * (x - a) * (b - x) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr (hax.trans hxb)) (sub_nonneg.mpr hax))
          (sub_nonneg.mpr hxb)
      linarith
    have h1 := hconc 3 (N : ℤ) (r : ℤ) (by exact_mod_cast hr3) (by exact_mod_cast hr_le_N)
    have hba : (0 : ℤ) < (N : ℤ) - 3 := by omega
    have hpos_rhs : 0 < ((N : ℤ) - (r : ℤ)) * ((3 - 2) * (2 : ℤ) ^ (N - 1) - 3 * (3 - 1) + 1) +
        ((r : ℤ) - 3) * (((N : ℤ) - 2) * (2 : ℤ) ^ (N - 1) - (N : ℤ) * ((N : ℤ) - 1) + 1) := by
      have h1' : 0 ≤ (N : ℤ) - (r : ℤ) := by omega
      have h2' : 0 ≤ (r : ℤ) - 3 := by omega
      rcases eq_or_lt_of_le h1' with h0 | h0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h1' hg3.le)
          (mul_pos (by omega : 0 < (r : ℤ) - 3) hgN)
      · exact add_pos_of_pos_of_nonneg (mul_pos h0 hg3) (mul_nonneg h2' hgN.le)
    exact (mul_pos_iff_of_pos_left hba).mp (hpos_rhs.trans_le h1)

/-- Exact global dimension and codimension table values for `N = 2, 3, ≥ 4` (eq. (eq:thm5-global-dim)). -/
theorem theorem5_part3_small_N_values :
    dMonZ (![1, 1] : Fin 2 → ℕ) = 4 ∧
    dMonZ (![2] : Fin 1 → ℕ) = 3 ∧
    dMonZ (![1, 1, 1] : Fin 3 → ℕ) = 9 ∧
    dMonZ (![2, 1] : Fin 2 → ℕ) = 7 ∧
    dMonZ (![3] : Fin 1 → ℕ) = 8 ∧
    (∀ N : ℕ, 4 ≤ N →
      (N : ℤ) * (2 : ℤ) ^ (N - 1) - dMonZ (fun _ : Fin 1 => N) = (2 : ℤ) ^ N - (N : ℤ) - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dMonZ; simp [Fin.sum_univ_two]
  · unfold dMonZ; simp
  · unfold dMonZ; simp [Fin.sum_univ_three]
  · unfold dMonZ; simp [Fin.sum_univ_two]
  · unfold dMonZ; simp
  · intro N hN
    rw [dMonZ_single_block N (by omega)]
    have h2N : (2 : ℤ) ^ N = 2 * (2 : ℤ) ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
    rw [h2N]; ring

/-! ### 4. Lebesgue Measure Zero of `V_N` for All `N ≥ 3` (Appendix C via Fubini) -/

/-- The index set of all active marginal pairs `{(S, i) : i ∈ S}` (cardinality `N * 2^{N-1}`). -/
abbrev MarginalCoord (N : ℕ) := { p : Finset (Fin N) × Fin N // p.2 ∈ p.1 }

/-- The set `V_N` embedded in `MarginalCoord N → ℝ` (ambient space `ℝ^{N 2^{N-1}}`). -/
def V_N_set (N : ℕ) : Set (MarginalCoord N → ℝ) :=
  { x | ∃ P : MarginalProfile N, P.CondA ∧ P.CondB ∧ ∀ c : MarginalCoord N, x c = P.q c.1.1 c.1.2 }

/-- **Theorem 5, Part 3 (Lebesgue Measure Zero for all `N ≥ 3`):**
    For every `N ≥ 3`, `V_N` has `N 2^{N-1}`-dimensional Lebesgue measure zero. -/
theorem theorem5_part3_measure_zero {N : ℕ} (hN : 3 ≤ N) :
    MeasureTheory.volume (V_N_set N) = 0 := by
  classical
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; simp [i0, i1, Fin.ext_iff] at h
  have h02 : i0 ≠ i2 := by intro h; simp [i0, i2, Fin.ext_iff] at h
  have h12 : i1 ≠ i2 := by intro h; simp [i1, i2, Fin.ext_iff] at h
  let S3 : Finset (Fin N) := {i0, i1, i2}
  let c0 : MarginalCoord N := ⟨(S3, i0), by simp [S3]⟩
  let c_0_0 : MarginalCoord N := ⟨({i0}, i0), by simp⟩
  let c_01_0 : MarginalCoord N := ⟨({i0, i1}, i0), by simp⟩
  let c_01_1 : MarginalCoord N := ⟨({i0, i1}, i1), by simp⟩
  let c_02_0 : MarginalCoord N := ⟨({i0, i2}, i0), by simp⟩
  let c_02_2 : MarginalCoord N := ⟨({i0, i2}, i2), by simp⟩
  let c_3_1 : MarginalCoord N := ⟨(S3, i1), by simp [S3]⟩
  let c_3_2 : MarginalCoord N := ⟨(S3, i2), by simp [S3]⟩
  -- Every x ∈ V_N_set N satisfies x c0 = f (fun c : {c // c ≠ c0} => x c.1)
  -- because L_{i0}(v(S3)) = 1 solves uniquely for q_{i0 | S3}!
  have hne_0 : c_0_0 ≠ c0 := by
    intro h
    have he : ({i0} : Finset (Fin N)) = S3 := congr_arg (fun c : MarginalCoord N => c.1.1) h
    have hmem : i1 ∈ ({i0} : Finset (Fin N)) := by rw [he]; simp [S3]
    simp [h01.symm] at hmem
  have hne_01_0 : c_01_0 ≠ c0 := by
    intro h
    have he : ({i0, i1} : Finset (Fin N)) = S3 := congr_arg (fun c : MarginalCoord N => c.1.1) h
    have hmem : i2 ∈ ({i0, i1} : Finset (Fin N)) := by rw [he]; simp [S3]
    simp [h02.symm, h12.symm] at hmem
  have hne_01_1 : c_01_1 ≠ c0 := by
    intro h; have := congr_arg (fun c : MarginalCoord N => c.1.2) h; exact h01.symm this
  have hne_02_0 : c_02_0 ≠ c0 := by
    intro h
    have he : ({i0, i2} : Finset (Fin N)) = S3 := congr_arg (fun c : MarginalCoord N => c.1.1) h
    have hmem : i1 ∈ ({i0, i2} : Finset (Fin N)) := by rw [he]; simp [S3]
    simp [h01.symm, h12] at hmem
  have hne_02_2 : c_02_2 ≠ c0 := by
    intro h; have := congr_arg (fun c : MarginalCoord N => c.1.2) h; exact h02.symm this
  have hne_3_1 : c_3_1 ≠ c0 := by
    intro h; have := congr_arg (fun c : MarginalCoord N => c.1.2) h; exact h01.symm this
  have hne_3_2 : c_3_2 ≠ c0 := by
    intro h; have := congr_arg (fun c : MarginalCoord N => c.1.2) h; exact h02.symm this
  -- Define the explicit measurable function g : ({c // c ≠ c0} → ℝ) → ℝ giving x c0
  let g : ({c : MarginalCoord N // c ≠ c0} → ℝ) → ℝ := fun y =>
    y ⟨c_0_0, hne_0⟩ -
    ((y ⟨c_0_0, hne_0⟩ - y ⟨c_01_0, hne_01_0⟩) / y ⟨c_01_1, hne_01_1⟩) * y ⟨c_3_1, hne_3_1⟩ -
    ((y ⟨c_0_0, hne_0⟩ - y ⟨c_02_0, hne_02_0⟩) / y ⟨c_02_2, hne_02_2⟩) * y ⟨c_3_2, hne_3_2⟩
  have hg_meas : Measurable g := by
    unfold g
    fun_prop
  -- Show V_N_set N ⊆ {x | x c0 = g (fun c => x c.1)}
  have hsub : V_N_set N ⊆ { x : MarginalCoord N → ℝ | x c0 = g (fun c => x c.1) } := by
    rintro x ⟨P, hA, _, hx⟩
    have hL := hA S3 i0 (by simp [S3])
    have hsum3 : ∑ j ∈ S3, P.aMat i0 j * P.q S3 j =
        P.aMat i0 i0 * P.q S3 i0 + P.aMat i0 i1 * P.q S3 i1 + P.aMat i0 i2 * P.q S3 i2 := by
      have h1 : i0 ∉ ({i1, i2} : Finset (Fin N)) := by simp [h01, h02]
      rw [show S3 = insert i0 {i1, i2} from rfl, Finset.sum_insert h1, Finset.sum_pair h12]
      ring
    rw [P.L_vertex, hsum3, P.aMat_diag, P.aMat_offdiag h01, P.aMat_offdiag h02] at hL
    have hq0 := ne_of_gt (P.pos {i0} i0 (by simp))
    have hq01 := ne_of_gt (P.pos {i0, i1} i1 (by simp))
    have hq02 := ne_of_gt (P.pos {i0, i2} i2 (by simp))
    change x c0 = g (fun c => x c.1)
    dsimp [g]
    simp only [hx, c0, c_0_0, c_01_0, c_01_1, c_02_0, c_02_2, c_3_1, c_3_2]
    field_simp [hq0, hq01, hq02] at hL ⊢
    linarith
  apply measure_mono_null hsub
  let I := {c : MarginalCoord N // c ≠ c0}
  let J := {c : MarginalCoord N // ¬ c ≠ c0}
  let j0 : J := ⟨c0, fun h => h rfl⟩
  letI : Nonempty J := ⟨j0⟩
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : MarginalCoord N => ℝ) (fun c => c ≠ c0)
  let G : Set ((I → ℝ) × (J → ℝ)) := {p | p.2 j0 = g p.1}
  have hG : MeasurableSet G :=
    measurableSet_eq_fun ((measurable_pi_apply j0).comp measurable_snd) (hg_meas.comp measurable_fst)
  have hpre : {x : MarginalCoord N → ℝ | x c0 = g (fun c => x c.1)} = e ⁻¹' G := rfl
  have hmp := volume_preserving_piEquivPiSubtypeProd (fun _ : MarginalCoord N => ℝ)
    (fun c => c ≠ c0)
  rw [hpre, hmp.measure_preimage hG.nullMeasurableSet]
  change Measure.prod (volume : Measure (I → ℝ)) (volume : Measure (J → ℝ)) G = 0
  rw [Measure.prod_apply hG]
  have hzero (y : I → ℝ) :
      volume (Prod.mk y ⁻¹' G) = 0 := by
    have heq : Prod.mk y ⁻¹' G = {fun _ : J => g y} := by
      ext z
      change z j0 = g y ↔ z = fun _ : J => g y
      constructor
      · intro hz
        funext j
        have hj : j = j0 := Subtype.ext (not_not.mp j.property)
        rwa [hj]
      · intro hz
        rw [hz]
    rw [heq, measure_singleton]
  simp [hzero]

/-! ### 5. Strictly Interior Base Point Witness `θ_0` (Appendix C) -/

/-- The uniform-split base profile realizes the prescribed block labeling.
    Its active marginals lie strictly between zero and one. -/
theorem theorem5_part3_base_point_realization {N r : ℕ} (hN : 1 ≤ N)
    (blk : Fin N → Fin r) (ε : ℝ) (hε0 : 0 < ε) (hεN : ε < 1 / (N : ℝ)) :
    ∃ P : MarginalProfile N,
      P.CondA ∧ P.CondB ∧
      (∀ S : Finset (Fin N), ∀ i ∈ S, P.q S i < 1) ∧
      (∀ i j : Fin N, P.blockRel i j ↔ blk i = blk j) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hε1 : ε < 1 := by
    have : (1 : ℝ) / (N : ℝ) ≤ 1 := by rw [div_le_one hNpos]; exact_mod_cast hN
    linarith
  let activeBlocks : Finset (Fin N) → Finset (Fin r) := fun S => S.image blk
  let blockSlice : Finset (Fin N) → Fin r → Finset (Fin N) := fun S m =>
    S.filter (fun j => blk j = m)
  let W : Finset (Fin r) → ℝ := fun B => 1 / (1 + ((B.card : ℝ) - 1) * ε)
  have hW_den_pos : ∀ B : Finset (Fin r), B.Nonempty → 0 < 1 + ((B.card : ℝ) - 1) * ε := by
    intro B hB
    have h1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
    nlinarith
  let qFun : Finset (Fin N) → Fin N → ℝ := fun S i =>
    if i ∈ S then
      W (activeBlocks S) / (2 * ((blockSlice S (blk i)).card : ℝ))
    else 0
  have hslice_pos : ∀ S : Finset (Fin N), ∀ i ∈ S, 1 ≤ (blockSlice S (blk i)).card := fun S i hi =>
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  have hB_ne : ∀ S : Finset (Fin N), ∀ i ∈ S, (activeBlocks S).Nonempty := fun S i hi =>
    ⟨blk i, Finset.mem_image_of_mem blk hi⟩
  let P : MarginalProfile N :=
    { q := qFun
      pos := fun S i hi => by
        dsimp [qFun]; rw [if_pos hi]
        have h1 : 0 < W (activeBlocks S) := one_div_pos.mpr (hW_den_pos _ (hB_ne S i hi))
        have h2 : (0 : ℝ) < ((blockSlice S (blk i)).card : ℝ) := by exact_mod_cast hslice_pos S i hi
        positivity
      le_one := fun S i hi => by
        dsimp [qFun]; rw [if_pos hi]
        have hW_le1 : W (activeBlocks S) ≤ 1 := by
          dsimp [W]; rw [div_le_one (hW_den_pos _ (hB_ne S i hi))]
          have h1 : (1 : ℝ) ≤ ((activeBlocks S).card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr (hB_ne S i hi)
          nlinarith
        have h2 : (1 : ℝ) ≤ ((blockSlice S (blk i)).card : ℝ) := by exact_mod_cast hslice_pos S i hi
        rw [div_le_one (by linarith)]
        linarith
      zero_of_not_mem := fun S i hi => by dsimp [qFun]; rw [if_neg hi]
      mono := fun S S' hSS' i hi => by
        dsimp [qFun]; rw [if_pos (hSS' hi), if_pos hi]
        have hB_sub : activeBlocks S ⊆ activeBlocks S' := Finset.image_subset_image hSS'
        have hB_card : ((activeBlocks S).card : ℝ) ≤ ((activeBlocks S').card : ℝ) := by
          exact_mod_cast Finset.card_le_card hB_sub
        have hT_sub : blockSlice S (blk i) ⊆ blockSlice S' (blk i) :=
          Finset.filter_subset_filter _ hSS'
        have hT_card : ((blockSlice S (blk i)).card : ℝ) ≤ ((blockSlice S' (blk i)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hT_sub
        have hW_anti : W (activeBlocks S') ≤ W (activeBlocks S) := by
          dsimp [W]
          apply one_div_le_one_div_of_le (hW_den_pos _ (hB_ne S i hi))
          nlinarith
        have hT_pos : (0 : ℝ) < ((blockSlice S (blk i)).card : ℝ) := by exact_mod_cast hslice_pos S i hi
        have hT'_pos : (0 : ℝ) < ((blockSlice S' (blk i)).card : ℝ) := by
          exact_mod_cast hslice_pos S' i (hSS' hi)
        have hW_nn : 0 ≤ W (activeBlocks S') := le_of_lt (one_div_pos.mpr (hW_den_pos _ (hB_ne S' i (hSS' hi))))
        calc W (activeBlocks S') / (2 * ((blockSlice S' (blk i)).card : ℝ))
            ≤ W (activeBlocks S') / (2 * ((blockSlice S (blk i)).card : ℝ)) :=
              div_le_div_of_nonneg_left hW_nn (by linarith) (by linarith)
          _ ≤ W (activeBlocks S) / (2 * ((blockSlice S (blk i)).card : ℝ)) :=
              div_le_div_of_nonneg_right hW_anti (by linarith) }
  -- Compute aMat of P: a_{ii} = 2, a_{ij} = 2 if blk i = blk j else 2 ε
  have ha_diag : ∀ i : Fin N, P.aMat i i = 2 := by
    intro i
    rw [P.aMat_diag]
    change 1 / qFun {i} i = 2
    have hB1 : (activeBlocks {i}).card = 1 := by simp [activeBlocks]
    have hT1 : (blockSlice {i} (blk i)).card = 1 := by simp [blockSlice, Finset.filter_singleton]
    simp [qFun, W, hB1, hT1]
  have ha_val : ∀ i j : Fin N, P.aMat i j = if blk i = blk j then 2 else 2 * ε := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [ha_diag]
    · rw [P.aMat_offdiag hij]
      have hqi : P.q {i} i = 1 / 2 := by
        change qFun {i} i = 1 / 2
        have hB1 : (activeBlocks {i}).card = 1 := by simp [activeBlocks]
        have hT1 : (blockSlice {i} (blk i)).card = 1 := by simp [blockSlice, Finset.filter_singleton]
        simp [qFun, W, hB1, hT1]
      by_cases hblk : blk i = blk j
      · rw [if_pos hblk]
        have hB1 : (activeBlocks {i, j}).card = 1 := by
          have : activeBlocks {i, j} = {blk i} := by
            ext m; simp [activeBlocks, hblk]
          rw [this, Finset.card_singleton]
        have hT2 : (blockSlice {i, j} (blk i)).card = 2 := by
          have : blockSlice {i, j} (blk i) = {i, j} := by
            ext x; simp only [blockSlice, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · exact And.left
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, rfl⟩
              · exact ⟨Or.inr rfl, hblk.symm⟩
          rw [this, Finset.card_pair hij]
        have hqij_i : P.q {i, j} i = 1 / 4 := by
          change qFun {i, j} i = 1 / 4
          simp [qFun, W, hB1, hT2]; norm_num
        have hqij_j : P.q {i, j} j = 1 / 4 := by
          change qFun {i, j} j = 1 / 4
          simp [qFun, W, hB1, ← hblk, hT2]; norm_num
        rw [hqi, hqij_i, hqij_j]; norm_num
      · rw [if_neg hblk]
        have hB2 : (activeBlocks {i, j}).card = 2 := by
          have : activeBlocks {i, j} = {blk i, blk j} := by
            ext m; simp [activeBlocks]
          rw [this, Finset.card_pair hblk]
        have hTi : (blockSlice {i, j} (blk i)).card = 1 := by
          have : blockSlice {i, j} (blk i) = {i} := by
            ext x; simp only [blockSlice, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hm⟩
              · rfl
              · exact absurd hm.symm hblk
            · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
          rw [this, Finset.card_singleton]
        have hTj : (blockSlice {i, j} (blk j)).card = 1 := by
          have : blockSlice {i, j} (blk j) = {j} := by
            ext x; simp only [blockSlice, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hm⟩
              · exact absurd hm hblk
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
          rw [this, Finset.card_singleton]
        have hqij_i : P.q {i, j} i = 1 / (2 * (1 + ε)) := by
          change qFun {i, j} i = 1 / (2 * (1 + ε))
          simp [qFun, W, hB2, hTi]; ring
        have hqij_j : P.q {i, j} j = 1 / (2 * (1 + ε)) := by
          change qFun {i, j} j = 1 / (2 * (1 + ε))
          simp [qFun, W, hB2, hTj]; ring
        rw [hqi, hqij_i, hqij_j]
        have h1e : 1 + ε ≠ 0 := by linarith
        field_simp [h1e]
        ring
  -- Compute L_i(v(S)) for any S and i
  have hL_eval : ∀ S : Finset (Fin N), ∀ i : Fin N,
      P.L i (P.vertex S) =
        if blk i ∈ activeBlocks S then 1
        else ((activeBlocks S).card : ℝ) * ε * W (activeBlocks S) := by
    intro S i
    rw [P.L_vertex]
    -- Group sum over j ∈ S by block m ∈ activeBlocks S
    have hgroup : ∑ j ∈ S, P.aMat i j * P.q S j =
        ∑ m ∈ activeBlocks S,
          ∑ j ∈ blockSlice S m, P.aMat i j * P.q S j := by
      rw [← Finset.sum_biUnion]
      · apply Finset.sum_congr _ (fun _ _ => rfl)
        ext j; simp only [Finset.mem_biUnion, activeBlocks, blockSlice, Finset.mem_image,
          Finset.mem_filter]
        constructor
        · intro hj; exact ⟨blk j, ⟨j, hj, rfl⟩, hj, rfl⟩
        · rintro ⟨_, _, hj, _⟩; exact hj
      · intro m₁ _ m₂ _ hne
        change Disjoint (blockSlice S m₁) (blockSlice S m₂)
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [blockSlice, Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [hgroup]
    have hblock_sum : ∀ m ∈ activeBlocks S,
        ∑ j ∈ blockSlice S m, P.aMat i j * P.q S j =
          (if blk i = m then 1 else ε) * W (activeBlocks S) := by
      intro m hm
      obtain ⟨j0, hj0S, hj0m⟩ := Finset.mem_image.mp hm
      have hTpos : (0 : ℝ) < ((blockSlice S m).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨hj0S, hj0m⟩⟩
      have hpt : ∀ j ∈ blockSlice S m, P.aMat i j * P.q S j =
          (if blk i = m then 1 else ε) * W (activeBlocks S) / ((blockSlice S m).card : ℝ) := by
        intro j hj
        have hjS := (Finset.mem_filter.mp hj).1
        have hjm := (Finset.mem_filter.mp hj).2
        rw [ha_val i j, hjm]
        change (if blk i = m then 2 else 2 * ε) * qFun S j = _
        simp only [qFun, hjS, ↓reduceIte, hjm]
        split_ifs <;> field_simp [ne_of_gt hTpos]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ (ne_of_gt hTpos)]
    rw [Finset.sum_congr rfl hblock_sum]
    split_ifs with hmem
    · rw [← Finset.add_sum_erase _ _ hmem, if_pos rfl, one_mul]
      have her : ∑ m ∈ (activeBlocks S).erase (blk i),
          (if blk i = m then 1 else ε) * W (activeBlocks S) =
          (((activeBlocks S).card - 1 : ℕ) : ℝ) * (ε * W (activeBlocks S)) := by
        have hpt : ∀ m ∈ (activeBlocks S).erase (blk i),
            (if blk i = m then 1 else ε) * W (activeBlocks S) = ε * W (activeBlocks S) :=
          fun m hm => by rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hm))]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_erase_of_mem hmem, nsmul_eq_mul]
      rw [her]
      have hcard1 : 1 ≤ (activeBlocks S).card := Finset.one_le_card.mpr ⟨blk i, hmem⟩
      rw [Nat.cast_sub hcard1, Nat.cast_one]
      have hden := ne_of_gt (hW_den_pos (activeBlocks S) ⟨blk i, hmem⟩)
      dsimp [W]; field_simp [hden] <;> ring
    · have hpt : ∀ m ∈ activeBlocks S,
          (if blk i = m then 1 else ε) * W (activeBlocks S) = ε * W (activeBlocks S) :=
        fun m hm => by rw [if_neg (show blk i ≠ m from fun heq => hmem (heq.symm ▸ hm))]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]; ring
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro S i hi
    rw [hL_eval S i, if_pos (Finset.mem_image_of_mem blk hi)]
  · intro S i hi
    rw [hL_eval S i]
    split_ifs with hmem
    · exact le_rfl
    · by_cases hSe : (activeBlocks S).card = 0
      · simp [hSe]
      · have hBne : (activeBlocks S).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hSe)
        dsimp [W]
        rw [mul_one_div, div_le_one (hW_den_pos _ hBne)]
        have hcard_le : ((activeBlocks S).card : ℝ) ≤ (N : ℝ) := by
          have h1 : (activeBlocks S).card ≤ S.card := Finset.card_image_le
          have h2 : S.card ≤ N := by simpa using Finset.card_le_univ S
          exact_mod_cast le_trans h1 h2
        have hεN' : ((activeBlocks S).card : ℝ) * ε < 1 := by
          have := (lt_div_iff₀ hNpos).mp hεN
          nlinarith
        linarith
  · intro S i hi
    change qFun S i < 1
    dsimp [qFun]; rw [if_pos hi]
    have hW_le1 : W (activeBlocks S) ≤ 1 := by
      dsimp [W]; rw [div_le_one (hW_den_pos _ (hB_ne S i hi))]
      have h1 : (1 : ℝ) ≤ ((activeBlocks S).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (hB_ne S i hi)
      nlinarith
    have h2 : (1 : ℝ) ≤ ((blockSlice S (blk i)).card : ℝ) := by exact_mod_cast hslice_pos S i hi
    rw [div_lt_one (by linarith)]
    linarith
  · intro i j
    have hCondA : P.CondA := fun S x hx => by rw [hL_eval S x, if_pos (Finset.mem_image_of_mem blk hx)]
    have hCondB : P.CondB := fun S x hx => by
      rw [hL_eval S x]
      split_ifs with hmem
      · exact le_rfl
      · by_cases hSe : (activeBlocks S).card = 0
        · simp [hSe]
        · have hBne : (activeBlocks S).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hSe)
          dsimp [W]; rw [mul_one_div, div_le_one (hW_den_pos _ hBne)]
          have hcard_le : ((activeBlocks S).card : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast le_trans Finset.card_image_le (by simpa using Finset.card_le_univ S)
          have := (lt_div_iff₀ hNpos).mp hεN
          nlinarith
    rw [(P.theorem5_part2a_block_equiv hCondA hCondB).1]
    constructor
    · intro hall
      have h1 := hall j
      rw [ha_val i j, ha_val j j, if_pos rfl] at h1
      by_contra hne
      rw [if_neg hne] at h1
      linarith
    · intro hblk k
      rw [ha_val i k, ha_val j k, hblk]

open Lean Elab Command in
run_cmd do
  for n in [``theorem5_part1_symmetric, ``theorem5_part1_perturbed_orthogonal_fails,
      ``MarginalProfile.theorem5_part2a_block_equiv,
      ``MarginalProfile.theorem5_part2b_proportional_interference,
      ``MarginalProfile.blockCoupling_diag, ``MarginalProfile.blockCoupling_offdiag_lt_one,
      ``MarginalProfile.aMat_eq_blockCoupling_mul, ``MarginalProfile.theorem5_part2c_universal_invertibility,
      ``MarginalProfile.theorem5_part2d_block_independence,
      ``sum_card_sub_one_powersetZ, ``dMonZ_all_singletons, ``dMonZ_single_block,
      ``theorem5_part3_global_dim_dominance, ``theorem5_part3_small_N_values,
      ``theorem5_part3_measure_zero, ``theorem5_part3_base_point_realization] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
