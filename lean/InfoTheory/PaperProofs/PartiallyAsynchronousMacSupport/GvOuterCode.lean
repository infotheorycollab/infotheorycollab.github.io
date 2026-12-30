import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import InfoTheory.Core.Entropy

/-!
# Gilbert–Varshamov Greedy Packing and Bounded-Distance Decoder (Theorem 3(1))

Elementary self-contained proof of the Gilbert–Varshamov greedy packing bound over any finite
alphabet `Fin M` (`M ≥ 2`):
- `hammingDist`: Hamming distance on `Fin L → Fin M`.
- `hammingBall_card_le`: `|B_H(x, r)| ≤ ∑ k ∈ Finset.range (r + 1), Nat.choose L k * (M - 1) ^ k`.
- `gv_greedy_code_exists`: for any `L, M, r` with `1 ≤ M`, there exists a codebook
  `C : Finset (Fin L → Fin M)` of pairwise Hamming distance `> r` with
  `M ^ L ≤ C.card * (∑ k ∈ Finset.range (r + 1), Nat.choose L k * (M - 1) ^ k)`.
- `gv_unique_decode`: if `C` has pairwise Hamming distance `> 2 * t`, then nearest-neighbor
  decoding uniquely recovers every codeword `c ∈ C` from any word `y` with `hammingDist c y ≤ t`.
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-- Hamming distance between two length-`L` words over `Fin M`. -/
def hammingDist {L M : ℕ} (x y : Fin L → Fin M) : ℕ :=
  (Finset.univ.filter (fun i : Fin L => x i ≠ y i)).card

lemma hammingDist_self {L M : ℕ} (x : Fin L → Fin M) : hammingDist x x = 0 := by
  simp [hammingDist]

lemma hammingDist_comm {L M : ℕ} (x y : Fin L → Fin M) : hammingDist x y = hammingDist y x := by
  unfold hammingDist; congr 1; ext i; simp [ne_comm]

lemma hammingDist_triangle {L M : ℕ} (x y z : Fin L → Fin M) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  unfold hammingDist
  have hsub : Finset.univ.filter (fun i : Fin L => x i ≠ z i) ⊆
      Finset.univ.filter (fun i : Fin L => x i ≠ y i) ∪ Finset.univ.filter (fun i : Fin L => y i ≠ z i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases h : x i = y i
    · right; rw [← h]; exact hi
    · left; exact h
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Closed Hamming ball of radius `r` around `x`. -/
def hammingBall {L M : ℕ} (x : Fin L → Fin M) (r : ℕ) : Finset (Fin L → Fin M) :=
  Finset.univ.filter (fun y => hammingDist x y ≤ r)

/-- Exact Hamming ball volume `|B_H(x, r)| = ∑_{k=0}^r C(L, k) (M - 1)^k`. -/
theorem hammingBall_card {L M : ℕ} (hM : 1 ≤ M) (x : Fin L → Fin M) (r : ℕ) :
    (hammingBall x r).card = ∑ k ∈ Finset.range (r + 1), Nat.choose L k * (M - 1) ^ k := by
  -- Partition `hammingBall x r` by the error support `S = {i | x i ≠ y i}` of size `k ≤ r`!
  have hpart : (hammingBall x r).card =
      ∑ k ∈ Finset.range (r + 1), (Finset.univ.filter (fun y : Fin L → Fin M => hammingDist x y = k)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext y; simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro h; exact ⟨hammingDist x y, Nat.lt_succ_of_le h, rfl⟩
      · rintro ⟨k, hk, rfl⟩; omega
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- Partition `{y | hammingDist x y = k}` by the subset `S ∈ powersetCard k univ`!
  let supp : (Fin L → Fin M) → Finset (Fin L) := fun y => Finset.univ.filter (fun i : Fin L => x i ≠ y i)
  have hfiber : ∀ S : Finset (Fin L),
      (Finset.univ.filter (fun y : Fin L → Fin M => supp y = S)).card = (M - 1) ^ S.card := by
    intro S
    -- Bijection between `{y | supp y = S}` and `∀ i : S, {a : Fin M // a ≠ x i}`!
    let T := ∀ i : S, {a : Fin M // a ≠ x i.val}
    have hcardT : Fintype.card T = (M - 1) ^ S.card := by
      dsimp only [T]
      rw [Fintype.card_pi]
      have hsub : ∀ i : S, Fintype.card {a : Fin M // a ≠ x i.val} = M - 1 := fun i => by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        have : Fintype.card {a : Fin M // a = x i.val} = 1 := Fintype.card_unique
        rw [this]
      simp_rw [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [← hcardT]
    let f : T → (Fin L → Fin M) := fun g i => if h : i ∈ S then (g ⟨i, h⟩).val else x i
    have hf_inj : Function.Injective f := by
      intro g₁ g₂ heq; funext ⟨i, hi⟩; apply Subtype.ext
      have := congrFun heq i; simp [f, hi] at this; exact this
    have himg : Finset.univ.filter (fun y : Fin L → Fin M => supp y = S) = Finset.univ.image f := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hS
        refine ⟨fun i => ⟨y i.val, ?_⟩, ?_⟩
        · have hi : i.val ∈ supp y := hS.symm ▸ i.property
          exact (Finset.mem_filter.mp hi).2.symm
        · funext i; dsimp only [f]
          by_cases hi : i ∈ S
          · simp [hi]
          · simp only [hi, ↓reduceDIte]
            have : i ∉ supp y := hS.symm ▸ hi
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
            exact this
      · rintro ⟨g, rfl⟩
        ext i; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, f]
        by_cases hi : i ∈ S
        · simp [hi, (g ⟨i, hi⟩).property.symm]
        · simp [hi]
    rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
  have hbi : (Finset.univ.filter (fun y : Fin L → Fin M => hammingDist x y = k)).card =
      ∑ S ∈ (Finset.univ : Finset (Fin L)).powersetCard k,
        (Finset.univ.filter (fun y : Fin L → Fin M => supp y = S)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro h; exact ⟨supp y, h, rfl⟩
      · rintro ⟨S, hS, rfl⟩; exact hS
    · intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [hbi]
  calc ∑ S ∈ (Finset.univ : Finset (Fin L)).powersetCard k,
        (Finset.univ.filter (fun y : Fin L → Fin M => supp y = S)).card
      = ∑ S ∈ (Finset.univ : Finset (Fin L)).powersetCard k, (M - 1) ^ k := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [hfiber S, (Finset.mem_powersetCard.mp hS).2]
    _ = Nat.choose L k * (M - 1) ^ k := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Gilbert–Varshamov greedy packing: for any `L, M, r` with `1 ≤ M`, there exists a codebook
    `C : Finset (Fin L → Fin M)` of pairwise Hamming distance `> r` with
    `M ^ L ≤ C.card * (∑ k ∈ Finset.range (r + 1), Nat.choose L k * (M - 1) ^ k)`. -/
theorem gv_greedy_code_exists (L M r : ℕ) (hM : 1 ≤ M) :
    ∃ C : Finset (Fin L → Fin M),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → r < hammingDist x y) ∧
      M ^ L ≤ C.card * (∑ k ∈ Finset.range (r + 1), Nat.choose L k * (M - 1) ^ k) := by
  -- Pick a maximal `r`-packing `C` (maximizing `C.card` over all `r`-packings)!
  let IsPacking : Finset (Fin L → Fin M) → Prop := fun C => ∀ x ∈ C, ∀ y ∈ C, x ≠ y → r < hammingDist x y
  classical
  let packings : Finset (Finset (Fin L → Fin M)) := Finset.univ.filter IsPacking
  have hne : packings.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  obtain ⟨C, hC_mem, hC_max⟩ := packings.exists_max_image Finset.card hne
  have hC_pack : IsPacking C := (Finset.mem_filter.mp hC_mem).2
  refine ⟨C, hC_pack, ?_⟩
  -- Maximality implies `Finset.univ ⊆ C.biUnion (fun x => hammingBall x r)`!
  have hcov : (Finset.univ : Finset (Fin L → Fin M)) ⊆ C.biUnion (fun x => hammingBall x r) := by
    intro y _
    by_contra hnot
    simp only [Finset.mem_biUnion, hammingBall, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and, not_le] at hnot
    have hy_not_mem : y ∉ C := fun hy => by
      have := hnot y hy; rw [hammingDist_self] at this; omega
    have hpack' : IsPacking (insert y C) := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hab
      · rw [hammingDist_comm]; exact hnot b hb'
      · exact hnot a ha'
      · exact hC_pack a ha' b hb' hab
    have hle := hC_max (insert y C) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpack'⟩)
    rw [Finset.card_insert_of_notMem hy_not_mem] at hle
    omega
  have hcard_univ : (Finset.univ : Finset (Fin L → Fin M)).card = M ^ L := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  calc M ^ L = (Finset.univ : Finset (Fin L → Fin M)).card := hcard_univ.symm
    _ ≤ (C.biUnion (fun x => hammingBall x r)).card := Finset.card_le_card hcov
    _ ≤ ∑ x ∈ C, (hammingBall x r).card := Finset.card_biUnion_le
    _ = ∑ _x ∈ C, (∑ k ∈ Finset.range (r + 1), Nat.choose L k * (M - 1) ^ k) :=
        Finset.sum_congr rfl fun x _ => hammingBall_card hM x r
    _ = C.card * (∑ k ∈ Finset.range (r + 1), Nat.choose L k * (M - 1) ^ k) := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Unique bounded-distance decoding for any `2 * t`-packing `C`. -/
theorem gv_unique_decode {L M t : ℕ} {C : Finset (Fin L → Fin M)}
    (hpack : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t < hammingDist x y)
    {c c' y : Fin L → Fin M} (hc : c ∈ C) (hc' : c' ∈ C)
    (h1 : hammingDist c y ≤ t) (h2 : hammingDist c' y ≤ t) : c = c' := by
  by_contra hne
  have hgt := hpack c hc c' hc' hne
  have htri := hammingDist_triangle c y c'
  rw [hammingDist_comm y c'] at htri
  omega

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
